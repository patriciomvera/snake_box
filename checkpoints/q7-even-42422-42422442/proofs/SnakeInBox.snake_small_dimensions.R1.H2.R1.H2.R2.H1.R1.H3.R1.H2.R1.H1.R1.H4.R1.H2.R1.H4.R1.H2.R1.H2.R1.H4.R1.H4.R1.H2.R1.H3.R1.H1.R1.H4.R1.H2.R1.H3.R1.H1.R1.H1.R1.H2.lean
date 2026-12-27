import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 10847144904496058220550) (lf 1080947481506611224) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129756332400842) (lf 950352989393338382) (lf 129756332400842) (lf 129756332400842)) (node (lf 15772246187) (lf 7674593222366639472676) (lf 15772246187) (lf 15772246187))) (node (node (lf 92919001325703) (lf 1080958479508570156) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040419495) (lf 8265006128515753967656) (lf 16040419495) (lf 16040419495)) (node (lf 8855446076609906966672) (lf 87970057519112) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145169) (lf 936842186350624810) (lf 16175145169) (lf 16175145169))) (node (node (lf 1225023080250851340) (lf 6198817656675055681552) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105565532897448) (lf 123157516910646) (lf 105565532897448) (lf 105565532897448)) (node (lf 778333) (lf 855774093314916364) (lf 778333) (lf 778333)) (node (lf 17249067233) (lf 8560172060188781084734) (lf 17249067233) (lf 17249067233))) (node (node (lf 7969822190145161576584) (lf 8855391997673941401616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302198343) (lf 7822338327135587500096) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 828752501322055700) (lf 1597603) (lf 1597603)) (lf 3391789))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 9371720695450234617886) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297806) (lf 122606552842276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 7674647265562168016932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (node (lf 16174653609) (lf 9371873823335123632168) (lf 16174653609) (lf 16174653609)) (node (lf 134704470204565) (lf 765686707470549000) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 101167015624754) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 8855193839290336739344) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 9371900852629469298742) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 140748897206284) (lf 1728715) (lf 1728715)) (lf 3514795)) (node (node (lf 34636696870927) (lf 8855193843688383250456) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535120437257) (lf 1080969471739166784) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 855765297222090772) (lf 15906676901) (lf 15906676901)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 774702703288090648) (lf 13221568645) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 8265006123018195828766) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388905489) (lf 1062965521945559082) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 140748494700580) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797121270329483268) (lf 1335416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852236837) (lf 113261241024556) (lf 7852236837) (lf 7852236837)) (node (lf 1777875) (lf 1062924286098374664) (lf 1777875) (lf 1777875)) (node (lf 1693419988264484952) (lf 130854232637500) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3691192343) (lf 9371765723749927010320) (lf 3691192343) (lf 3691192343)) (node (lf 141300197744801) (lf 131954818023496) (lf 141300197744801) (lf 141300197744801)) (node (lf 2089183) (lf 936856480001851404) (lf 2089183) (lf 2089183)) (lf 3326223)) (node (node (lf 123705863954585) (lf 819738703118647320) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595131529) (lf 927853681478058060) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 91270203015206) (lf 15503777959) (lf 15503777959)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 774711502937882664) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 132506252353743) (lf 1044951125180874820) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171728) (lf 101166210318374) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671497359) (lf 1008916280780783688) (lf 10671497359) (lf 10671497359)) (node (lf 135802102669479) (lf 918828890037256236) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 738668406630367244) (lf 6510288981) (lf 6510288981)) (node (lf 17181917420) (lf 1062957271447273532) (lf 17181917420) (lf 17181917420))) (node (node (lf 1261056275853262868) (lf 864770301345923088) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 97926681115941660810297348) (lf 14228062292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 765690006005432334) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 417827) (lf 7527172385566955733016) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 116007604027400) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 104464342564924) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 7379454321087469649950) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523106831) (lf 140752454795278) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722662989) (lf 6567806592340562624548) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 110510650499205) (lf 1144008874291871788) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417385) (lf 7527172394363048755240) (lf 1417385) (lf 1417385)) (node (lf 1745107) (lf 7231862342004387381256) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 1098971775351881770) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715087) (lf 7379409277394614468624) (lf 10805715087) (lf 10805715087)) (node (lf 105565532782744) (lf 7379562420672666271798) (lf 105565532782744) (lf 105565532782744)) (node (lf 761883) (lf 1062939679260966924) (lf 761883) (lf 761883)) (node (lf 17248952513) (lf 1153049061109858372) (lf 17248952513) (lf 17248952513))) (node (node (lf 2080595979) (lf 9372026932528314974224) (lf 2080595979) (lf 2080595979)) (node (lf 15503794375) (lf 9371864829330008408128) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 9002749779680795328532) (lf 7047258149) (lf 7047258149)) (lf 3244349))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 44535523156041) (lf 1099000915631702052) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906480301) (lf 1044936279626416164) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403045515) (lf 13691543628) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 9372026945722454507560) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8707628889501600137224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 855781789896507442) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893637) (lf 94567664025616) (lf 1677893637) (lf 1677893637)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 129754720993292) (lf 1663131) (lf 1663131)) (lf 3227913)) (node (node (lf 10551960982613777367054) (lf 94568200896536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135164195684672269221896) (lf 8265060189303468556360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1098959680723976212) (lf 7449944167) (lf 7449944167)) (lf 3342663))) (node (node (node (lf 882795696851320965) (lf 878307490654584856) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1053936882281627786) (lf 900806794946347038) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 122607492366386) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 1153029267752779812) (lf 16040943823) (lf 16040943823))) (node (node (lf 43431850270727) (lf 17046683715) (lf 43431850270727) (lf 43431850270727)) (node (lf 34638307680295) (lf 11543707692) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 1153025967338799112) (lf 1777815) (lf 1777815)) (node (lf 1702429936633921642) (lf 1044939579503476798) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 10268893331) (lf 113259361976336) (lf 10268893331) (lf 10268893331)) (node (lf 17248559265) (lf 116561923440716) (lf 17248559265) (lf 17248559265)) (node (lf 12986944728738600517712) (lf 140751447654412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457297)) (node (node (lf 12953329817) (lf 113259898847256) (lf 12953329817) (lf 12953329817)) (node (lf 7969930299079227113608) (lf 8855392031758801862734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 1062942981286101034) (lf 66528037642341) (lf 66528037642341)) (lf 3391829))) (node (node (node (lf 13745036271621) (lf 900827139132686376) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (node (lf 132505178579145) (lf 738665108095467528) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 140748628918310) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113810124955787) (lf 1144027565989544014) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322663) (lf 927836089292013612) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 1062927584632881164) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 1062963868517138492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462613) (lf 8265042144118633463824) (lf 101715094462613) (lf 101715094462613)) (node (lf 112713432342661) (lf 139653010145376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 936826793187835918) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 1466531) (lf 8855337958876459368472) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 116009482878988) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 134151156957244) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 9371702681051725103134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 116012436684880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 7674611236765148987428) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (node (lf 1581225) (lf 8855337967672552390696) (lf 1581225) (lf 1581225)) (node (lf 1744981) (lf 8781388844198808289288) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 8560172049193664806954) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14027071633) (lf 9371657637358869921808) (lf 14027071633) (lf 14027071633)) (node (lf 35738356211743) (lf 7822320307239519846454) (lf 35738356211743) (lf 35738356211743)) (node (lf 679963) (lf 801734195516096524) (lf 679963) (lf 679963)) (lf 3162371)) (node (node (lf 10671579275) (lf 86871619387416) (lf 10671579275) (lf 10671579275)) (node (lf 15503777927) (lf 927847084408291392) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 801722101559345172) (lf 7852564517) (lf 7852564517)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 116558836432926) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412361) (lf 122606687060006) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 140749837729828) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 909820593553129611) (lf 14227767331) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 133052920774802) (lf 7600878308063751618604) (lf 133052920774802) (lf 133052920774802)) (node (lf 974937) (lf 9002812823478508863496) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 140749434224690) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 8855211853688846254096) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028284) (lf 123158187999296) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321741) (lf 114354578489356) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 8855211858086892765208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147973) (lf 9371873840927309676616) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 801730904363253796) (lf 6912794663) (lf 6912794663)) (lf 3457353))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 8855355976573503766558) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901283135817486237712) (lf 122609505796156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 8707908128071660404772) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961376916589078724614) (lf 918839888039215168) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11437512784544503480342) (lf 7822320301741961707564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827015) (lf 8560226073697495678984) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 1098992670636671056) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546515) (lf 9664659472) (lf 10671546515) (lf 10671546515)) (node (lf 614467) (lf 139651667968076) (lf 614467) (lf 614467)) (node (lf 123709622460577) (lf 140753326931980) (lf 123709622460577) (lf 123709622460577)) (lf 3473689)) (node (node (lf 15101075617) (lf 10201530392) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443753096) (lf 1144027563506466894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 140749435043890) (lf 66527500509225) (lf 66527500509225)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 11544059948) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400975) (lf 123156577386536) (lf 1400975) (lf 1400975)) (node (lf 132505178579089) (lf 936823494652559368) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248952559) (lf 8707908129171172032550) (lf 17248952559) (lf 17248952559))) (node (node (lf 13892706439) (lf 123158389522528) (lf 13892706439) (lf 13892706439)) (node (lf 9076626847213796245654) (lf 1080958476622889004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 10737909772) (lf 5973286937) (lf 5973286937)) (node (lf 115457101795695841518534718) (lf 1071984262045827132) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101715094446217) (lf 7600977371862391160848) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 8781695092272004923406) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 774711505958748292) (lf 918817894920978456) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100344237589254090412032012) (lf 14965768204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 140750240350270) (lf 7449960491) (lf 7449960491)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 7527046288075924013086) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 17181179999) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726061) (lf 1153014974101405732) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379382255801213173892) (lf 927841584031383587) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1974465) (lf 8855355982071061905448) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632852) (lf 7674593206973476683784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 1153035865225297962) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 7527028265980833103888) (lf 10134659219) (lf 10134659219)) (node (lf 12953575607) (lf 9371846809433940754486) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 936842186350477324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619)) (node (node (lf 1310874) (lf 92369177608216) (lf 1310874) (lf 1310874)) (node (lf 40136939708425) (lf 9371900858127027437632) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1153019371074240532) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 15637749897) (lf 139648580960286) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412305) (lf 122606955495466) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 1044925280483246116) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797105876965343236) (lf 15033720928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3422855189) (lf 9371765739143089799212) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 140749837500424) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 107764488110140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408773) (lf 7084369458605781860368) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389089) (lf 112163608428616) (lf 106115691389089) (lf 106115691389089)) (node (lf 1040479) (lf 134148203708428) (lf 1040479) (lf 1040479)) (lf 3162383)) (node (node (lf 10805829777) (lf 7084369463003828371480) (lf 10805829777) (lf 10805829777)) (node (lf 119311039013061) (lf 1080973869785677896) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 1062939682751217700) (lf 15638257831) (lf 15638257831)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 8855446048566051340318) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858316945) (lf 134155384815676) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946257) (lf 8781713118765142343716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113809185431691) (lf 1008911880586788928) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669491) (lf 9371846803936382615596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1630359) (lf 8707908112678497615880) (lf 1630359) (lf 1630359)) (node (lf 16846332141) (lf 1062953972912341052) (lf 16846332141) (lf 16846332141))) (node (node (lf 12282159239) (lf 7600923328666862616592) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 13825409102) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 6272631653468280750094) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440927)) (node (node (lf 8265006124671624741008) (lf 7600923333064909127704) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893214411) (lf 9372026969911710318676) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 127555698163816) (lf 132506789404841) (lf 132506789404841)) (lf 3318163))) (node (node (node (lf 79791760605869320014209030) (lf 918828892922937388) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1958055) (lf 7379562412976084877352) (lf 1958055) (lf 1958055)) (node (lf 132506252353681) (lf 1152999579059339272) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952557) (lf 1062950678538584106) (lf 17248952557) (lf 17248952557))) (node (node (lf 9346855575561) (lf 83572547584016) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 765702099425329164) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 1099008059235991612) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789122479188201341064) (lf 9371864802941729341456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412634141899923931268) (lf 8855337980866691924032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 87970862825492) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 1026915284114751620) (lf 927825094175735832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 122609505796108) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 140751448309840) (lf 15906726059) (lf 15906726059)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1143997876692516888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756131049668) (lf 116008006680590) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224444023324234301610) (lf 8707610890496253411364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370119) (lf 1080971124496269356) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419471) (lf 8855301938875533361192) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906933904) (lf 140748226887688) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248952529) (lf 1044928579018129450) (lf 17248952529) (lf 17248952529))) (node (node (lf 1225023080250851336) (lf 6346391609265000529936) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105565532897432) (lf 131953610063926) (lf 105565532897432) (lf 105565532897432)) (node (lf 761939) (lf 882795691481792524) (lf 761939) (lf 761939)) (node (lf 17249067201) (lf 1153029269497610302) (lf 17249067201) (lf 17249067201))) (node (node (lf 7969822190145161560200) (lf 954842293893496848) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6912860231) (lf 8265060184905422045248) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 738671706776043540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 100066161770526) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 950373881590972452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 9002812838871671652388) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 16174653585) (lf 8855446054063609479208) (lf 16174653585) (lf 16174653585)) (node (lf 1098997070630109380) (lf 7231889363602151653384) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147507) (lf 1071957878330212402) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677893651) (lf 756683910288834576) (lf 1677893651) (lf 1677893651)) (node (lf 12819292319) (lf 8855446061760190873654) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 97860561813516) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 756688308335345688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 9372026958916594040896) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 936830091722719252) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (node (lf 1342130965958639626) (lf 8855301933377975222302) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192781) (lf 1071972721200316458) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 8707718976887310499876) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 1597560) (lf 1171471) (lf 1171471)) (node (lf 7852236821) (lf 116559775957036) (lf 7852236821) (lf 7852236821)) (node (lf 1827033) (lf 1071931485487333384) (lf 1827033) (lf 1827033)) (node (lf 1693419988130267224) (lf 134152767569980) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2080563219) (lf 105562780467216) (lf 2080563219) (lf 2080563219)) (node (lf 12953526433) (lf 13422755912) (lf 12953526433) (lf 12953526433)) (node (lf 1826975) (lf 140750642249740) (lf 1826975) (lf 1826975)) (lf 3375377)) (node (node (lf 123705863954577) (lf 105563317338136) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107668971721) (lf 8855446073854818779212) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 140748629737510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211601))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 100066832859176) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573265) (lf 1062965523690389572) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792662138960) (lf 882796790993616934) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 113810124972175) (lf 1080973874818842696) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 765690004797243404) (lf 5973385289) (lf 5973385289)) (node (lf 16779215084) (lf 1071964470836232252) (lf 16779215084) (lf 16779215084))) (node (node (lf 10330573011789929414664) (lf 9371810759746200797200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 101164599705614) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 1351843) (lf 7600959361861928157208) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 122604673794056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 107762877497404) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 8264898036627138740254) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806735) (lf 950352989795991572) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 828755800930730020) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 92919001325701) (lf 1144021519279570988) (lf 92919001325701) (lf 92919001325701)) (node (lf 1581229) (lf 7600959370658021179432) (lf 1581229) (lf 1581229)) (node (lf 1728707) (lf 7674584199774221926408) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 140748897353770) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940559) (lf 7526983229984559317008) (lf 14026940559) (lf 14026940559)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1071946878649925644) (lf 778315) (lf 778315)) (node (lf 17248821441) (lf 8707908152260916215888) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302683) (lf 1143993478646005776) (lf 1302683) (lf 1302683)) (node (lf 13490512007) (lf 7822347334334842257472) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1153011674492731412) (lf 7315693637) (lf 7315693637)) (lf 3326269))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 109961766567966) (lf 11342749833) (lf 11342749833)) (node (lf 53331750412365) (lf 140752454975524) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1062950678135930916) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 100067571941522) (lf 100067101294636) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098995421161226388) (lf 1153014972222357512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 936846584397135922) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704458261) (lf 7379472327789397770256) (lf 5704458261) (lf 5704458261)) (node (lf 1144019871287656606) (lf 112163071557696) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056347) (lf 17181376524) (lf 2056347) (lf 2056347)) (lf 3293449)) (node (node (lf 86441664369572064459407374) (lf 7379472332187444281368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877768) (lf 8855355999663247949896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 140747420958740) (lf 7047274567) (lf 7047274567)) (lf 3375433))) (node (node (node (lf 1105927) (lf 918823944382414872) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9371846796239801221150) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 1099000916571226162) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 8560226089090658467876) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789811215) (lf 17047249022) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437260579116744491030) (lf 139649520484396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728711) (lf 7674728314962298044424) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 1062953978012991550) (lf 2089211) (lf 2089211))) (node (node (lf 10671562903) (lf 116557896908816) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620231119008) (lf 123158993305676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457348696) (lf 1062977062656868364) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375385)) (node (node (lf 15100813465) (lf 116558433779736) (lf 15100813465) (lf 15100813465)) (node (lf 8560226109437932765320) (lf 8855446074954330406990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 101167016443954) (lf 66528037642313) (lf 66528037642313)) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 1080971124227833896) (lf 22541666230281) (lf 22541666230281)) (node (lf 129753983303844) (lf 112161460944936) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724066449) (lf 101164196659208) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194349) (lf 1153029267886997542) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 1008922875703066708) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 8855392013067104190508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 81367887151116) (lf 8120967257) (lf 8120967257)) (node (lf 14093884496544902398014) (lf 1071971067906097212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88520954912905) (lf 8855337954478412857360) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 16107110512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1044913185855340558) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 1351717) (lf 900803496411463704) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 122606552645644) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992018976014504) (lf 17181179964) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 6715389548831227346974) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 122609506451536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 8560054952304818077732) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110512261177481) (lf 13087719478) (lf 110512261177481) (lf 110512261177481)) (node (lf 1384593) (lf 900812292504485928) (lf 1384593) (lf 1384593)) (node (lf 64327135043605) (lf 9002749773083725561864) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1153029268155433002) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 92368640737296) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823350956087) (lf 8265042165009354391606) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 101166478606348) (lf 1007691) (lf 1007691)) (lf 3187075)) (node (node (lf 10805797013) (lf 7084261376612771282968) (lf 10805797013) (lf 10805797013)) (node (lf 8486430125394151096454) (lf 9371873836529263165504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7010564470111323176980) (lf 6778560549) (lf 6778560549)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 123155906297886) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434569) (lf 950357389318963242) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 855774093315112996) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 24740152582155) (lf 14228414548) (lf 24740152582155) (lf 24740152582155)) (node (lf 4094058533) (lf 7822239236948668891180) (lf 4094058533) (lf 4094058533)) (node (lf 729111) (lf 101164197052424) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 1153025970157371442) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876933) (lf 774698308798349328) (lf 10268876933) (lf 10268876933)) (node (lf 21475369022) (lf 131954281152576) (lf 21475369022) (lf 21475369022)) (node (lf 6241820749) (lf 127550328635404) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 8191210140627843104910) (lf 774702706844860440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 101166076919844) (lf 16040927463) (lf 16040927463)) (lf 3375437))) (node (node (node (lf 2617368583) (lf 89620399194136) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898317) (lf 8855364983772758523934) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858317001) (lf 129757338239036) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017742) (lf 8781695104366632828964) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961593089371192508422) (lf 918841539252813888) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015777091763) (lf 8265042159511796252716) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 8707800026287440527368) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 140753059119208) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159251) (lf 139647641436176) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 116562057658446) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 87970460172302) (lf 141302345441441) (lf 141302345441441)) (lf 3490073)) (node (node (lf 123705863905425) (lf 139648178307096) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663051) (lf 1008922872817385556) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 12349341756) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490135))) (node (node (node (lf 79791760533807327459983364) (lf 13087637548) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1958059) (lf 131952670539816) (lf 1958059) (lf 1958059)) (node (lf 132506252353737) (lf 1062924286097981448) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 8781695105466144456742) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892837519) (lf 1144046257687216240) (lf 13892837519) (lf 13892837519)) (node (lf 9076653869361651826838) (lf 9372026947921477763116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 127554087092236) (lf 8120901657) (lf 8120901657)) (node (lf 141304358985975) (lf 1099005860212703292) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 119307280490633) (lf 8265060158517142978576) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182341) (lf 7600959383852160712768) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 738678309751390228) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 1026915284316102818) (lf 9371864807339775852568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 100344827885064449117683724) (lf 122608297689100) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 936856485370658884) (lf 16040960235) (lf 16040960235)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 7600833264370896437278) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 950352990869733412) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177957) (lf 828760198977306660) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454313395251101828) (lf 927841589735833654) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1974417) (lf 918826691014000680) (lf 1974417) (lf 1974417)) (node (lf 102762974708232082422267924) (lf 8707610875103090622472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662549) (lf 8707908131370195288106) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 7600815242275805528080) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 7822347328837284118582) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 1044928579017981964) (lf 1827019) (lf 1827019)) (lf 3260675)) (node (node (lf 1261716) (lf 7084306412609045069848) (lf 1261716) (lf 1261716)) (node (lf 57729796874311) (lf 8855446067257749012544) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 101165002358804) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 7379562407478526738462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843434513) (lf 950367284923760682) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 1062939679261163556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000834017446539126980612) (lf 15033983072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852154917) (lf 105564659515436) (lf 7852154917) (lf 7852154917)) (node (lf 581655) (lf 882780298319200264) (lf 581655) (lf 581655)) (node (lf 1693419988264583272) (lf 114361557975100) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954846693886673028) (lf 7379517363785671557136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197744825) (lf 113263120072776) (lf 141300197744825) (lf 141300197744825)) (node (lf 778271) (lf 17180360716) (lf 778271) (lf 778271)) (lf 3211535)) (node (node (lf 12953329823) (lf 7379517368183718068248) (lf 12953329823) (lf 12953329823)) (node (lf 128107132035269) (lf 9372026963314640552008) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1098968479770247204) (lf 16577847527) (lf 16577847527)) (lf 3440975))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 1080950780041494558) (lf 59927477723173) (lf 59927477723173)) (node (lf 123709085573321) (lf 17181597756) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 1153051257985663012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365063) (lf 1008913531800387648) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015777091751) (lf 7600977387255553949740) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 8781695088973470040072) (lf 2023575) (lf 2023575)) (node (lf 17248985325) (lf 140750239547452) (lf 17248985325) (lf 17248985325))) (node (node (lf 1253401) (lf 7822284257551779889168) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 139651802185806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564909216) (lf 738668408241160206) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473695)) (node (node (lf 303139) (lf 7822284261949826400280) (lf 303139) (lf 303139)) (node (lf 15772262603) (lf 9372026976508780085344) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 129754721419372) (lf 128108608430249) (lf 128108608430249)) (lf 3375457))) (node (node (node (lf 79791760605869320014209028) (lf 918841537910636588) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1564815) (lf 7527136365566029725736) (lf 1564815) (lf 1564815)) (node (lf 8855446076609906966728) (lf 666607515668217864) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177937) (lf 140749837778986) (lf 16175177937) (lf 16175177937))) (node (node (lf 44531361898509) (lf 7526956208386795044880) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107875993) (lf 112162400469046) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 801730896981164044) (lf 15101272265) (lf 15101272265)) (node (lf 9445881518900173848766) (lf 140753326932028) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7969714099905612644488) (lf 7822347307946563190800) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670170696942895236) (lf 900825486644019264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 140748226986004) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 1368103) (lf 9371873814539030609944) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 129756532932620) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 140753058922600) (lf 16846282987) (lf 16846282987)) (lf 3309933))))) (node (node (node (node (node (lf 90119) (lf 3342703) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 92369580261406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756332400836) (lf 122605076447246) (lf 129756332400836) (lf 129756332400836)) (node (lf 1941613) (lf 8781397866791225835556) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111943) (lf 94568939716652) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040386703) (lf 864783495485456424) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609772716176) (lf 6567779555349635563528) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014928) (lf 1062942977796046890) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9731956873) (lf 86871082516496) (lf 9731956873) (lf 9731956873)) (node (lf 101717040758936) (lf 12214796342) (lf 101717040758936) (lf 101717040758936)) (node (lf 761931) (lf 936838887815544844) (lf 761931) (lf 761931)) (node (lf 141304358904033) (lf 8707800059272789360708) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1269787) (lf 8855446040869469945872) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 7010501419716539875348) (lf 7315726437) (lf 7315726437)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 7084369466302363254814) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 1004417077119418404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 1153019372147982372) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885787659) (lf 13423108168) (lf 2885787659) (lf 2885787659)) (node (lf 16174620817) (lf 1008898683561574440) (lf 16174620817) (lf 16174620817)) (node (lf 972894631594852500) (lf 7674611221371986198536) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 1098979476094484530) (lf 8523817079) (lf 8523817079))) (node (node (lf 46730922074131) (lf 9371702673355143708688) (lf 46730922074131) (lf 46730922074131)) (node (lf 17114325175) (lf 9371954895824997842998) (lf 17114325175) (lf 17114325175)) (node (lf 1728667) (lf 12348522508) (lf 1728667) (lf 1728667)) (lf 3178761)) (node (node (lf 10551960982613777399830) (lf 9371702677753190219800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874249) (lf 1144019866925072448) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1044916484390223892) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 9371810767442782191646) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 1098994318964588586) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 1153025969217847332) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 17043571204107) (lf 17046683683) (lf 17043571204107) (lf 17043571204107)) (node (lf 7852040213) (lf 123156845821996) (lf 7852040213) (lf 7852040213)) (node (lf 1777863) (lf 1098953083654209544) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 17181376572) (lf 2056315) (lf 2056315))) (node (node (lf 2080563207) (lf 109960827043856) (lf 2080563207) (lf 2080563207)) (node (lf 17248559289) (lf 139651399532616) (lf 17248559289) (lf 17248559289)) (node (lf 1843297) (lf 1044949469739221004) (lf 1843297) (lf 1843297)) (lf 3408145)) (node (node (lf 123708011454623) (lf 109961363914776) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 1080976068808933452) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 93469226270762) (lf 1908841) (lf 1908841)) (lf 3244369))) (node (node (node (lf 1122313) (lf 864783498371137576) (lf 1122313) (lf 1122313)) (node (lf 15906218155) (lf 7084369471799921393704) (lf 15906218155) (lf 15906218155)) (node (lf 132505178595473) (lf 140751649931332) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792527921232) (lf 1062940778772791334) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13892722831) (lf 1008918479804039244) (lf 13892722831) (lf 13892722831)) (node (lf 135802505322675) (lf 8265069181109560524844) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 78069352218636) (lf 8120901717) (lf 8120901717)) (node (lf 17181868268) (lf 140750642249788) (lf 17181868268) (lf 17181868268))) (node (node (lf 1261056275853262856) (lf 7527172381168909221904) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111747322053) (lf 131956428636256) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 140749837549582) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 1368227) (lf 7822320290746845429784) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 950373879711924232) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 127554087092284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 8855193846986918133790) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929465414) (lf 116009886548010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144652) (lf 765702100633337892) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110511187370117) (lf 12214255651) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417361) (lf 7822320299542938452008) (lf 1417361) (lf 1417361)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 8707718980185845383210) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 7600770206279531741200) (lf 10805715081) (lf 10805715081)) (node (lf 173727132655660) (lf 8855301946572114755638) (lf 173727132655660) (lf 173727132655660)) (node (lf 680011) (lf 140748494503948) (lf 680011) (lf 680011)) (node (lf 141303419248833) (lf 1153052360450097232) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269907) (lf 6198817661073102192664) (lf 1269907) (lf 1269907)) (node (lf 15503843527) (lf 8265069192104676802624) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 765693304540315668) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 112160789856286) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434573) (lf 950352991003951142) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (node (lf 133053122240674) (lf 7379517379178834346028) (lf 133053122240674) (lf 133053122240674)) (node (lf 778329) (lf 801715504489578504) (lf 778329) (lf 778329)) (node (lf 17114783987) (lf 1062947375842558002) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876947) (lf 7527046280379342618640) (lf 10268876947) (lf 10268876947)) (node (lf 1581121) (lf 113262583201856) (lf 1581121) (lf 1581121)) (node (lf 1126021966727823514) (lf 104457765879820) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3326217)) (node (node (lf 88521357615247) (lf 7527046284777389129752) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485861384) (lf 8265069196502723313736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1153025968144105492) (lf 7047274535) (lf 7047274535)) (lf 3408201))) (node (node (node (lf 1006706695) (lf 927831143637172248) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898341) (lf 7600977379558972555294) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843385361) (lf 17181376595) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 8707800041680603316260) (lf 17114718439) (lf 17114718439))) (node (node (lf 43432789794827) (lf 900825489529700416) (lf 43432789794827) (lf 43432789794827)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023635) (lf 8707745983091911983112) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 140750240546878) (lf 2056435) (lf 2056435))) (node (node (lf 10268893319) (lf 123154966773776) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 131955086458956) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 140753058463756) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408153)) (node (node (lf 12953329809) (lf 123155503644696) (lf 12953329809) (lf 12953329809)) (node (lf 8560262138234951729288) (lf 1080977168320561230) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 97867272781874) (lf 66528037642281) (lf 66528037642281)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 1144006675268616232) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400999) (lf 113260972589096) (lf 1400999) (lf 1400999)) (node (lf 132506252353741) (lf 74770817318920) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 8560226090190170095654) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480967) (lf 1008922877850550356) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 954857687056285740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 90170691190796) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544365527102) (lf 140751447654460) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715631349909) (lf 900799098364952592) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111478853765) (lf 139654083887216) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1062927584633257998) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 3020234789) (lf 9371846792941266337816) (lf 3020234789) (lf 3020234789)) (node (lf 59928551661581) (lf 116009885581324) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 936853186835775550) (lf 7449976939) (lf 7449976939)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644899552838074382) (lf 17181179987) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177963) (lf 8707628904894762926116) (lf 16175177963) (lf 16175177963))) (node (node (lf 110512261243017) (lf 864791194952532022) (lf 110512261243017) (lf 110512261243017)) (node (lf 1974441) (lf 9371846801737359360040) (lf 1974441) (lf 1974441)) (node (lf 102762974726248130400632900) (lf 1153011673687425032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 8560226092389193351210) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 7084306408210998558736) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 8855337975369133785142) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 93462515236876) (lf 614427) (lf 614427)) (lf 3195139)) (node (node (lf 10738679956) (lf 7379409281792660979736) (lf 10738679956) (lf 10738679956)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 7674647256766074994708) (lf 15906709733) (lf 15906709733)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 131951999451166) (lf 12416524425) (lf 12416524425)) (node (lf 44535523123217) (lf 116010826154026) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584176538450182222) (lf 882795691481989156) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 42334217707533) (lf 14227767363) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094058517) (lf 8855256905078282829868) (lf 4094058517) (lf 4094058517)) (node (lf 974931) (lf 855785093397463048) (lf 974931) (lf 974931)) (node (lf 16577781943) (lf 1153055656971763762) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441557) (lf 9371720687753653223440) (lf 14295441557) (lf 14295441557)) (node (lf 21475369020) (lf 12885884992) (lf 21475369020) (lf 21475369020)) (node (lf 794719) (lf 129749620326412) (lf 794719) (lf 794719)) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 9371720692151699734552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 8855446071655795523656) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 90170691387428) (lf 16577798375) (lf 16577798375)) (lf 3391821))) (node (node (node (lf 4764852231) (lf 774708756708950046) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723179) (lf 9371873817837565493278) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573325) (lf 130856044576828) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 9003056033251550101540) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 954868685058244672) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957927) (lf 8855337969871575646252) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826967) (lf 9002947931467330224136) (lf 1826967) (lf 1826967)) (node (lf 17249034485) (lf 140753327554668) (lf 17249034485) (lf 17249034485))) (node (node (lf 10671546503) (lf 7379562399781945344016) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 1044923084010487822) (lf 141302345375905) (lf 141302345375905)) (lf 3522841)) (node (node (lf 123708011454617) (lf 7379562404179991855128) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302231115) (lf 9371954912317672259668) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 104465953980478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539287))) (node (node (node (lf 79791760605864921497911300) (lf 900814494413422636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564839) (lf 11275272232) (lf 1564839) (lf 1564839)) (node (lf 123709085524113) (lf 140746615259144) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856721) (lf 801734196187250730) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600770206283894702214) (lf 5829855753602429288464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653868811560468630) (lf 1144008871808794668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 129753110380556) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099734106334) (lf 140753058463804) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715631349897) (lf 8855355968876922372112) (lf 101715631349897) (lf 101715631349897)) (node (lf 8412670172896167502018) (lf 7822320312737077985344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 801728704534691860) (lf 1892515) (lf 1892515)) (lf 3457321)) (node (node (lf 8412490009117514285188) (lf 7822347312344609701912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 116011630624780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 140750643003460) (lf 16846266603) (lf 16846266603)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1333122667058085896) (lf 8855211861385427648542) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8781650092566125297862) (lf 1004400584444756004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177933) (lf 801730897652367396) (lf 16175177933) (lf 16175177933))) (node (node (lf 7379454317793767399558) (lf 927841584031490102) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953428137) (lf 9371864816135868874792) (lf 12953428137) (lf 12953428137)) (node (lf 134704738771141) (lf 8781397851398063046664) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 1153049059365027882) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 7822176171160722800656) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 9371873831031705026614) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 1062942977795899404) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 1310868) (lf 7379454317788934766616) (lf 1310868) (lf 1310868)) (node (lf 57729259986953) (lf 1008911877701107776) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1098979474081218580) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 107212048367632) (lf 10000343173) (lf 10000343173)) (node (lf 1342096881098178570) (lf 7527136360068471586846) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 53331750395977) (lf 950373881993625642) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 1071946878650122276) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797121270329483274) (lf 16107462768) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7852154901) (lf 109962706092076) (lf 7852154901) (lf 7852154901)) (node (lf 974871) (lf 936823494652952584) (lf 974871) (lf 974871)) (node (lf 1693419988264583256) (lf 127555697705020) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 7822239221555506102288) (lf 1237015) (lf 1237015)) (node (lf 12953575585) (lf 116561655005256) (lf 12953575585) (lf 12953575585)) (node (lf 1843423) (lf 936853181466918924) (lf 1843423) (lf 1843423)) (lf 3244303)) (node (node (lf 15100813471) (lf 7527091320773662916632) (lf 15100813471) (lf 15100813471)) (node (lf 114912455598217) (lf 8265069198701746569292) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 140748495519780) (lf 16040911047) (lf 16040911047)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 1008913529518686238) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 9372026940224896368670) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595529) (lf 17181696060) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 1153055656032239652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 1080969474624847936) (lf 9731956871) (lf 9731956871)) (node (lf 135802505339063) (lf 8265060173910305767468) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002143725928598) (lf 1153051256106614792) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140754267570412) (lf 936856480001851452) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1261021641035644936) (lf 8265006115321614434320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926090784102505085681668) (lf 123159530176596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564843680) (lf 8707601871202370748430) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490079)) (node (node (lf 319523) (lf 8855301930079440338968) (lf 319523) (lf 319523)) (node (lf 13758980235) (lf 1144046255204139120) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 134152767930484) (lf 128108474212521) (lf 128108474212521)) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 927836092177694764) (lf 84122371432583) (lf 84122371432583)) (node (lf 1958079) (lf 7600923341861002149928) (lf 1958079) (lf 1958079)) (node (lf 8265082710607389065360) (lf 7674512142180183867400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419314385) (lf 855777391849996330) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44531361898505) (lf 8855121781696298680336) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288604825) (lf 113261912113206) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272217) (lf 101166075904012) (lf 15101272217) (lf 15101272217)) (node (lf 9408965512754617893054) (lf 140753461166140) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7969822190145161576596) (lf 8265069165716397735952) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412670172895966150788) (lf 9371846814931498893376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 6272631656766815633428) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 10846928731713944436742) (lf 8855392002071987912728) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062963875027697860) (lf 129757338238988) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943819) (lf 6272640672762163413028) (lf 16040943819) (lf 16040943819)) (lf 3342701))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 7084306415907579953182) (lf 12282306727) (lf 12282306727)) (node (lf 1695823) (lf 1004407180038225934) (lf 1695823) (lf 1695823)) (node (lf 62129722712141) (lf 1153012775078117412) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 84122371432581) (lf 107213927415852) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176328683662) (lf 9371810772940340330536) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 696403) (lf 738665109706276872) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 1071950177185005610) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 7084261372214724771856) (lf 114908697059465) (lf 114908697059465)) (node (lf 864792845495894168) (lf 139650191573046) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007709) (lf 1044925280483049484) (lf 1007709) (lf 1007709)) (node (lf 17248952545) (lf 1153035866970128452) (lf 17248952545) (lf 17248952545))) (node (node (lf 2080595987) (lf 1080943083460100112) (lf 2080595987) (lf 2080595987)) (node (lf 13893181639) (lf 918839885153534016) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 7674584206371291693076) (lf 7047258181) (lf 7047258181)) (lf 3506487))) (node (node (node (lf 1089541) (lf 3277179) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 8855256897381701435422) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1062972118612672548) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 101166076100644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475229286544) (lf 9371954888128416448552) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1098997070630109332) (lf 8560054936911655288840) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147495) (lf 140749837844530) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425491) (lf 6715389541134645952528) (lf 5704425491) (lf 5704425491)) (node (lf 140200551833759) (lf 9372026953419035902006) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 104465953177612) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 10551960982613777399822) (lf 6715389545532692463640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754527527676485877828) (lf 7600977402648716738632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1062930883168141332) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 864780748853870616) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 8855337962174994251806) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418129) (lf 140751649718314) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718443) (lf 8560172045895129923620) (lf 17114718443) (lf 17114718443))) (node (node (lf 17043571204103) (lf 17046986878) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 140746615652360) (lf 2023641) (lf 2023641)) (node (lf 8523833451) (lf 936853188446388286) (lf 8523833451) (lf 8523833451))) (node (node (lf 3691241495) (lf 112159850332176) (lf 3691241495) (lf 3691241495)) (node (lf 141300197695649) (lf 113263388508236) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 1062963868517138444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440913)) (node (node (lf 10805780625) (lf 112160387203096) (lf 10805780625) (lf 10805780625)) (node (lf 8560262142083443769540) (lf 9372026965513663807564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 1044928582776586282) (lf 66528037642343) (lf 66528037642343)) (lf 3375445))) (node (node (node (lf 13745036271623) (lf 878307491728326696) (lf 13745036271623) (lf 13745036271623)) (node (lf 130303739125925) (lf 105564391079976) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085556937) (lf 1062965524495695952) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 1071947978161750054) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480971) (lf 1008919577168183374) (lf 10671480971) (lf 10671480971)) (node (lf 105015642742935) (lf 8855364991469339918380) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 936826793187459084) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 1044949469739221052) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275853246472) (lf 7600959357463881646096) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125907840344261) (lf 15033368672) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 882783596854083598) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 1400995) (lf 8265042148516679974936) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 1004417075240370184) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 129753110380604) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 756691606870229022) (lf 15503646887) (lf 15503646887)) (node (lf 100948774286038799349235726) (lf 107762877620292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144620) (lf 7010528450110397169700) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 92919001391241) (lf 12215148598) (lf 92919001391241) (lf 92919001391241)) (node (lf 1974445) (lf 8265042157312772997160) (lf 1974445) (lf 1974445)) (node (lf 1728659) (lf 8707601867903835865096) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 7674728333653995716650) (lf 16846315699) (lf 16846315699))) (node (node (lf 14026940553) (lf 711647914015047696) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 91263491948556) (lf 1007699) (lf 1007699)) (lf 1157564758318907584)) (node (node (lf 1269899) (lf 6346391613663047041048) (lf 1269899) (lf 1269899)) (node (lf 13893165191) (lf 8855365002464456196160) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 828760197903564820) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 113260301500446) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523155985) (lf 116009617293350) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 1098979475154960420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 7527091331768779194412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 7674647250169005228040) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 1098976173398392882) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108257235091) (lf 7600833256674315042832) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028284) (lf 116561118134336) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321749) (lf 107756703416332) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 8191075032088930599054) (lf 7600833261072361553944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 8855365006862502707272) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 765702107344224292) (lf 7449927719) (lf 7449927719)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 1080953530968047640) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 8265060166213724373022) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 116012436029500) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 1153035864822644772) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789794823) (lf 900827140743299136) (lf 43432789794823) (lf 43432789794823)) (node (lf 11437512784544503578646) (lf 7600959372857044434988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728663) (lf 1153029265873731592) (lf 1728663) (lf 1728663)) (node (lf 2056427) (lf 1062963873617641552) (lf 2056427) (lf 2056427))) (node (node (lf 12282175639) (lf 131951059927056) (lf 12282175639) (lf 12282175639)) (node (lf 581699) (lf 13691191372) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 1071986461069115404) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424537)) (node (node (lf 15100813457) (lf 131951596797976) (lf 15100813457) (lf 15100813457)) (node (lf 8560262142083443769480) (lf 9372026966613175435342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 1098976176351641650) (lf 62129453998121) (lf 62129453998121)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 1144021519011135528) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564843) (lf 116559507521576) (lf 1564843) (lf 1564843)) (node (lf 123709085556881) (lf 882780298318807048) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194345) (lf 1153035864956862502) (lf 16175194345) (lf 16175194345))) (node (node (lf 113810124955783) (lf 1080987068958376032) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653869361651925142) (lf 9371900847131911159852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 93469226123276) (lf 8120901705) (lf 8120901705)) (node (lf 14093884494345342271550) (lf 1062977062656868412) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119307817394325) (lf 9371846788543219826704) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377247941) (lf 17046683768) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 140747018305550) (lf 1925351) (lf 1925351)) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 7600977376260437671960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 14160461836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1044939577892864062) (lf 7315742763) (lf 7315742763)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 7379472335485979164702) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300615) (lf 17181597856) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726093) (lf 8781415881189735350308) (lf 15906726093) (lf 15906726093))) (node (node (lf 6198790635083801870468) (lf 878307492667850806) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1581201) (lf 8265060171711282511912) (lf 1581201) (lf 1581201)) (node (lf 102762089264516544363790356) (lf 747672308961034248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 8707800044979138199594) (lf 7852679253) (lf 7852679253))) (node (node (lf 3422724115) (lf 7379454313390888255504) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672799) (lf 900819989085880374) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 855777391849848844) (lf 1007643) (lf 1007643)) (lf 3227907)) (node (node (lf 10738679956) (lf 9371657641756916432920) (lf 10738679956) (lf 10738679956)) (node (lf 57729259987013) (lf 8855392024062220468288) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 9002812830075578630164) (lf 16443580645) (lf 16443580645)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 774708755769425936) (lf 2483200005) (lf 2483200005)) (node (lf 15637881001) (lf 10604183582) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192783) (lf 116009885728810) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 936838887815741476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887652990688889487364) (lf 14228676692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852236851) (lf 819749698234925100) (lf 7852236851) (lf 7852236851)) (node (lf 778263) (lf 936849886690279432) (lf 778263) (lf 778263)) (node (lf 1144050111280365750) (lf 104465953177660) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117108257235077) (lf 100065222246416) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575609) (lf 139650862661696) (lf 12953575609) (lf 12953575609)) (node (lf 778319) (lf 130849266171916) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 10805829785) (lf 100065759117336) (lf 10805829785) (lf 10805829785)) (node (lf 128106595147913) (lf 9371954905720602493000) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1044925284241702948) (lf 15638257863) (lf 15638257863)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 878296495940796446) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 8855392005370522796062) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595533) (lf 130856849883196) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 1153049058962374692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 954870336271843392) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 900814491527741484) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023623) (lf 1153035862943596552) (lf 2023623) (lf 2023623)) (node (lf 17249034477) (lf 140753864425588) (lf 17249034477) (lf 17249034477))) (node (node (lf 12282224791) (lf 7527136352371890192400) (lf 12282224791) (lf 12282224791)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 140748226936846) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359007)) (node (node (lf 123708011454609) (lf 7527136356769936703512) (lf 123708011454609) (lf 123708011454609)) (node (lf 7181279307) (lf 1080980466855444564) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 114361558630480) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835))) (node (node (node (lf 79791760605869319544422404) (lf 900827139401121836) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1368207) (lf 139649252048936) (lf 1368207) (lf 1368207)) (node (lf 132505178546321) (lf 639585917903945736) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177961) (lf 101166478753834) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 6346364587667236257808) (lf 1187857) (lf 1187857)) (node (lf 106115288719529) (lf 105565330604086) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368585) (lf 17181179916) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 1071986461069115452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119309428007049) (lf 918813496874467344) (lf 119309428007049) (lf 119309428007049)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 101165808386068) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 1026913085091496068) (lf 8855364980474223640600) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114897932) (lf 116012436029452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 1044949473497514064) (lf 15906726091) (lf 15906726091)) (lf 3195245)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 774706005379743774) (lf 11342766245) (lf 11342766245)) (node (lf 8191291231262545068174) (lf 116009483075620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177901) (lf 7010564478907416199204) (lf 16175177901) (lf 16175177901))) (node (node (lf 7379454317793767399556) (lf 12885426211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611218065) (lf 8265069178910537269288) (lf 11611218065) (lf 11611218065)) (node (lf 119311307415701) (lf 828755799051681800) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615636) (lf 1153051258388316202) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7748434236364146507923) (lf 8264898028930557345808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114341567) (lf 8855392018564662329398) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 1071950177184858124) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 1302559) (lf 7527028270378879615000) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 140749837598740) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 774702701744513048) (lf 11074084997) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 7600923336363444011038) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843418185) (lf 1044951123436044330) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735759) (lf 1098968476816998436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9887797121270128132100) (lf 16107724912) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4093943829) (lf 112161729380396) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038938879508502) (lf 1044909887320457224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 129754720993340) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080579607) (lf 8855256889685120040976) (lf 2080579607) (lf 2080579607)) (node (lf 17248559295) (lf 123158724870216) (lf 17248559295) (lf 17248559295)) (node (lf 1827023) (lf 1062953972912341004) (lf 1827023) (lf 1827023)) (lf 3293455)) (node (node (lf 88521357598865) (lf 7822239225953552613400) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107668906181) (lf 8855365009061525962828) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 101166211137574) (lf 16577781927) (lf 16577781927)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 89620801847326) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 94569274638376) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858284177) (lf 950373883738456132) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992464) (lf 765703200144965670) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113809185431687) (lf 1080971125838446656) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107859607) (lf 8855355984270085161004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1153055654153191432) (lf 1777753) (lf 1777753)) (node (lf 17181917428) (lf 1044942872669356092) (lf 17181917428) (lf 17181917428))) (node (node (lf 10330573011789929414664) (lf 8855301925681393827856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397715736690848) (lf 747675607495917582) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522847)) (node (node (lf 352291) (lf 864774699392434200) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 950352988990685192) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 17181376672) (lf 132506789159081) (lf 132506789159081)) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 927848737165393964) (lf 110510650499207) (lf 110510650499207)) (node (lf 1958031) (lf 7822284270745919422504) (lf 1958031) (lf 1958031)) (node (lf 8855378520966094717072) (lf 101165808287752) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17248952553) (lf 882798990016872490) (lf 17248952553) (lf 17248952553))) (node (node (lf 44531361882121) (lf 684626316250775568) (lf 44531361882121) (lf 44531361882121)) (node (lf 864792845495894168) (lf 116560447045686) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 90163980304396) (lf 14564270233) (lf 14564270233)) (node (lf 17249067249) (lf 140753863868476) (lf 17249067249) (lf 17249067249))) (node (node (lf 7969822186296669536392) (lf 8855364976076177129488) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 7600977398250670227520) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 6567779561946705330196) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 10847144912192706764834) (lf 954846691940007960) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114362968260804) (lf 17181696012) (lf 114362968260804) (lf 114362968260804)) (node (lf 16040943787) (lf 747687702123823140) (lf 16040943787) (lf 16040943787)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p30894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d64167878590361e12811c16120431f7c80fc81b0e9d3f0e4168fc2a03b3eec0d2501b8f1e1e5c41687e50eae1f8c0d285090a95406615b882d0f060b3a7ebc3131fae3f8a7d6cfad1055405e2a083211e2d3fc67f88756a02b1b4c3688582a02712343688690a0231224253500f86ca128a806c45907b20ffa04fc157013d402e24484a2a0131b2c36f50078fca1f8a7fac5410d963fd2802c135094d400e0e7855aa00317cc3338c8a9fff046c1554ffd9e4e058204fc1b91e2d027604e8009013d3fee365854106521bda7d4c5b30b2a3ea27fcc4b30a953fde323864d0b053fd632086f49fe71b2c37b46378c6e18ec2c14fef8a723fba7f8c82d0fb53f0e29c8fc29fdf152c3ed882d1f871d5c4158fc281b7055406d4191832203540d74fed8396065a7e3c4e7090e3f1a7f5cf19065e3fa63f187e50f2d1f2624384e7027e04ac0b0874b0e9a20b441487570f92069428484989fcf20b44154fe58c3a1b827f1c5390d560c4c3754fe1826a065a7efc5390d560c5c3754fdd841e0bd27edc4ed0a953f663758fd7905620b43c7832e9fab04cc09680249fa714f42ad4fd1870e0f3a7e7cf3909313f361d687ad8f9220a43d64fcb890e138424c8fc99e723c627e3c49902c23f163e488290e993f0e0d284bd0dd53f062d986f48ebb1f943ae4fbf8d7a3ef63f187e5103d3eee1978fb98eae3eb6416878e9ec314f47b041ef807607ba7d5c4f709493d561b284a48ed713cc0b245c180ea1dac41187248b7f17042df84dc99971acc37b4caf903e1d4e3f287529917165431541ff997a07fc6578ccb0566322a65bc0ad0a5907fe0ff8cb699ab19dc2ca85b9044e178a3fec1e90ff932662f8823e949313142638a48847f029c11f4c7d8b6e0f225f3c7770ec11e8e3ec87a297cb3e443b043b183d215a41574211844a08420ffc1ff068a335a0ffcfb91996322c0ed8f55058e0b5464c8c7d076233442c485ad042e07bc0ff876087633d5416c82d703d22f945f382371f5633543458f710b2e046c34f830909f20ec42524c7d83d2332c645803718fa046c7b88fac8baf16b42eb4fb9997a332c645825918e1184e2f786128c1f195c3074fb7871600927dac0a5017d3ece250869e8c1f17b43074f5583d23d54157868b1f5633527aacccb02363d521d8c3b109ba16dc2f34fb189ee13727d5cccb1f56322a7d7c5950bc53eb666a8fab858232f27d4c6670bc93d060228f408e6320943984fa7905a20527d2c77b0e323d7a388c711000d1c5638a80069f47204c3fc4fa1869a163c24983629f3f0fe42964f9d82ca1c8e39187549f37149c20041f783c6166c0fb4f998b423e5e0f181f686fb0d4c1be406180c213727cac5a503e7078c0f94f938ac61db441287e89ec7078c7b147fd82363dc238fc71f0ff93e46411876a9f1f078c02385a703ed3e362d985e28edf0f9405f47198e321dba2fac5f50bee14b27c5c68f0dc53e261c880249f0f1db43bcc8250ef107e60f181f89eeb1ddc3974f7386a6011c2d383788e270d4c02385a706f507fe389876b03fd3d9e0f1859b03e51dde41187769997332c0f18f669997078c134826319a631c46528f751ee6332c2d3828903ed3e161ee84009f0713fc1e74f819e7a066a7bfc0bf1efb1fec39ac7d90e693dee27b84a69ef31ccc7bbc8130f413dce638826919a60fb42c58263194a02942f781df0496184c7b987f49eeb02942f781df0496009c0238ccb07da02fc3978f738e261ddc1204f718d160ac27b7c0a504ae02fa0f8c1e303e13db60f180470b4e07d27b5c7f90ecb204c3b24f698c0202bc1244f679ece31f465b822903e6169466a82c319793d9e02181f1045232da3f5c7190fd6158a7b2c77710461fd27b1c2ab055a00342b481f89ec313d42ac4f5f83be014c1004f5d905a1d5a7adc59f0db93d6625f875910361f427aacc8b197a0afc63e4f539eb23d547a9843f085225fa7accf591ea625ac21689669eb33d645d5842f175d3d66223843b174d3d5e0f4818d05613d562268441086a2efa7a9c97112ea10cc4b24f51809e16b41004a6194c2173c56b4f4f898613040c780af0a593d3635286c11e970ccc7a4c81910361e4a524c53d0aa6154437a8527083928365068a09149217345234f47901e1ec27a2c53d09f611d42ac4a0f803200242d1837a81b7036c1e84a0d9e8a283c2e58a0c9e8b173c2e88a5a8bd719f42f4c5eb0aca17a27a1c53d091213d426e4f2f8a7a11541ec841e87a3062c0d743bf8a7e3cba1d8c3bf076213721e5c3d1098a0f2a7a0c3530942168c1be45fd83c6169c0fc45fb8bfa17ec2964f3f89fe05fa79ec18d031e009279dc4ff03013ce63ee8f3790521f2279ac3e108491efe1148cec8e431c843df44b7897a12dc3754f338a7e0e1c1ec8453083d3cc629e845b1e5f0e1c2114f2d8a7a119c2ab4f2b87b20ff2794c53b09e604fc0d481651e4f1d5c416874a83071bac3ae87e5106505e60c184c902f11f0e3cf88250f853c962cb85e09e47185c31185829e43186431285829e3f13cc35e4f1d86223c5278dc65b0cb23bba280c135038e05ec0be808f060112b624384ad0a02126278cc53509c214bc2a54f17831606c278ac14703493c4e29a844f09da153a788c5310a6a11142a3c4ed0a8d3c3e0ed81ee9a07340c019802d18dd340e68180291911) (ReplayFast.packedGroup 6 0x1e9a38bc8130e2d1ca640987288fa320943e84715904a1c523cfc8250f3d1d8e41287628fb320943fb4749901e1d223bac80f0ee91ea640d87a88f6b206c40c4519905214623c6c8290f691e0641487808e3b1e3438e47d78f1a20123eac78d0fe51e963c687a4870b1f641c2473f8fb21cfa395c7d90e551b2640186c88e23208c38847d390461ffa39cc8230e711b2641386c88ac71fb42b147d18fd2158a28cc7d70a3112fe3ea84be8f531f4425f47a78fa612fa1c2c7a707091c763d48384800f1c74003471b8e36001a38bc717000d44562d6820383ba080a889c147034b14ec0d245498a6a152216bc01b05610476345811d05ae0aba807c4f7201d44460c581b7029606c2377c5390ddd443e3548f1e9e3b14ec78e4fc18a823f02815c53d2055431e38390c6a13b1b2c84e507583ae41d27ffc1e91ffd3eae2448faaa08f150482350498a7a41227d0c0391f4132660ef8c9881b7150c06d43d18a860f427b8c1e91ee13cd629f8f3486eb0d4c1ba437b86a60dea348c48d0d21047e247811e83eb078c0fa455d8a7a15722acc53d0ab1155e29e85568957122425544a589121292254c48909510f8e1ab83e286ef0d4c1bb437986a60de220fc53f083d157e29e855e87270d541c9424983ce0922210c53f0841107629f841c884714fc21144258a7e109237ec5410df91bd62a086f48df3150437c42b183d20ac2157c1e9055d0aae0f482aa855b07a41564f178a863c5a0d7c543035d06c62a181b08367150c0d946f78a821bda37dc5410df53e8e27d8fa2a0271ab48094f6983ce3da2796c4fb1e5944360128fd5029205ea825c53d039e412a885c53d039e11e4383855ca213055c19181b58a8606d2883ced71c620b047625105827e440e0958160a2030e2426e50ff8346145420750fd870e117c1e750fb802a04ea2a3c4ed0a6a059481085469f3b13b47ce8f18a1f30f642004f9d9f3a1f9a04fc541064e027a87bc6db080943d62b885e2a127122434e90929f831ac47e050f38d3a1a6c31b50f1825642fa877c6a5210543b609c8194a1d7185480b50e98a7e0e1c26e50bd858a389a818c2191bfd06462a181909f4714f423385588f433e8c3d04fdb8a7a40c23f1c59b0bc91eb63d683a68e9f14d47ed87e30fbe1f9440d881f0e9e42f23d8c80f09721ec41d550bd89e601c42e890bca1cf0f2c1e485970b6e178a2a5c5350a95439623b809102f6438e26c83cea1c313cc03885d121bf059465786c0a1bb11541fe50db8a7604fc0d2480d8a821e4c3ca881b101e206440686c10cc61a8431686f4a1b3407c0b24fad9f5a0cca7d3c12120211ede7d387b6a1af1b3c3668582a1ab14ac37147af90361eba869d02102b9434617f8ec4a19b186c86650cf89e2059285ed0bd02c9433630a85829feb1bfc7fa4add88522b72865c6cb065242722adc53d0e0e156a416c6c1102a20ae416853910561baa864cfbd0d813fbe7f784b30962060a863c53d0386412a81ac5410c7e1bd426b80e52069431635486c0a18718143704ccb8a860c9c6654497890e125a860c54309fa07042ad44a38946403c1b5862aa17f1a647e350798a7641e23abc53b06661e3c3c9882d10361d5c40c81a5217b12f436050bb8be6405a85cc5cd0ba22b5285bc6652123206440d880aa1030c54352853b027e4244840502d8a7640b285ac13f02c1129e24484a6a1671a4c36150b180d6059278ac53b062e3c52857c179215b05ec0a78300a15713640bd50a99e8e1d4284dc6c10c5e327684d881c992317a46fd4747a03e1d1a3cdccdb1922085c64e4167905a1eda0aec167096605723aac7550a6e10443cd87c0a14f1c1c82e509d8a824272852c4690809428e80f8792a01f12248074f5589123d52850c7e7213f1e6419a509d8dfe190437c509b8cc64266407880ca12f187436e50958b9a1b02849c36b09454246416908f8f1e0cca846c45d077d407629d901c830714e40c142ed89e60bb283fd0710d793f6629c8fd886370c6c83f508b87b214b2844c28506120bca843c6050dc5421609a819aa10713ac78c86991f7d42063ab882b034a145c37542ed82c232bc35e42eb85d6136c1765033a0661ae20c1c183034941fe3598ff2a0fb04d40a784f902f93fce2a087031fe541ee090819ca0f306947dccfb9066541de0488f3aa0eb14f4386904aa0e73cf40ca50719e6e205a837c08700fa0092836c6990d7903562a1818b035e036c06a81071faa05ea7bdc4891ef51e0e4168782a0d7191c80b4fcf890e14bc78c86991f9d41a67f388148f9f20b43e784bea02f1ab43588582864306ec2a090170642136c37b50678fc61f7c3f2881b103e1d3c78f82c302c141967f48332a0c7145c7ef5061891204d4253c4f9094d417e34986bca0bb14f423984fb0aad416e1598db2a0b3048482bc52f0d323f2a3ccc79b0f3141561808ddea0a720c43dec80f0f7941460c58198a09f18742388400a09b01b40b2504b88f21572824c70b0ab5411e380855aa08b13bc821c5cb0d814106246852ca07f16e42f250058912401281ecf3d033140ee0738024a0730c641a550378d9a1b7a81ac465084540ce25c83aaa06311b42ab502f81ca3cca7fcc78f0f2e20b43f287570fc63fe40d2502d9fb604fc3f381a50ebf1e6c3af502b88de1562814c52b0dbd409e1608e24a04b)) (q (ReplayFast.packedGroup 6 0x1a7a838d0710931409e32784209d6b1e341fa4e5d9cba3ad48138eb09d6b0adc15d8e409cbb397475a8efe98b330a462c52378d32497a625d2370a9130a661482b718953f1e2998fc6a4c31a943548940a4bf14bc8d4525da0463c426f4c14102c131666f48c591b9d496e27292598d32495e29991a8a4ab0d6c24b52538d4a1aa459052518d7a3ef42a44b258d4a1aa4592524f89e61ed480f86c1097a0582926c0a7047931661598dba98970b046d84c2998523732624c4610ab930a615d8db4983b307462c8c210576312260ecc2918960b0460e4c29856e0acc614524b8a12141c0c14eb585663ad2924c14105d9491e236855ca48b13ec7e95243889e1532920c311028e2014197523f812a0bec0a78f3aa47b0db409c8faaa477108c2628556a47311b430e8f9b1fc93cae30e8f2aa46f20ac3ed52358c3a0ff2919c00b013126ae4d68f2d1355001e3d28006a4631064241522f8cf6155a916c13f2433486478c522ba2d61f6a914c2cf0f061d2a913c45708414896222844b1599488e32086fa872f0e5c35f522186b20ffa90fc52f0a913fc67f88f18a43b136c0da521b80da172c8af52198fbe407c88152178f0e1e143ae9063905e418a90ac6a50d7917762ed85dd0b0542ee80486cb0e061b842ce8ff321761be2804c7032011484e2ce869ea423002c7c0520f80d647b440f875302c9483632886fca36b032c8da8410a417032c0d152099eee0d7a325c7a50ed1191632586450b05481e2cf8378a40b0e4c26e514d819645328b8c7bb105e45c2901c7b50d811e9e3d3881ea4030d6420151bfa37e068a8ffc5a306e947f640f91fba00e152a8fcc14d013547de30e861b06f147d626b83cea3e7053c0c051f1870e10728f7c14d02f547b62e686c2a3d74044252869306b244728f4c7b50f5e44728f3c1c7012205e2875c61b21d5479626384db02f5478e26d817ca3c314a420051df8b460dea8eec3812035476e06f8024a3b301141bd51d7a01a0f648eac37b0b3e10028e9c1b523a3039c0768024a39f463c3714f2b88ae3caa8e6c08700fa41ca8e5c08f02f106460a5819101b63f528e4c4c509b205fa8e3c5a706f947163549082a38705ac0cd51c18f7a1f828dfc4bb081d46f6215901aa377068c8dcc185033544360a6910ca36f18bc2098411097646d628a81a281ab052c06a51b38be618aa8d8c4d7084946be36586ff22cd06c619381b0a35b149c37151ab8f7a20c43774755827e032c3aa81609f9b0d6c2998fcd092d46a683f8498a34f04848ab51a58c5a1ba28d1c64308394686206919fa0a61ba28cec13f0196057c8cdd01f22b103be07783d0a33311cc27d8558a32f062c0ab8323036146563498494a1b343648ac519382ae1acc19382eea32304840ae515789e21a4c255835922ae0ea28c7c5270805463610586b50b85462e0208098a3131acc19386fca30f01941e65185827e13cc1ea80cb03461d643ad87b5203e1ef40b0840f024212e482f9010a2eb1a948ba5183827e460606584a2a2ff1bdc37a830f0c5a06a4208917d8f7a1d6a8bdd0d70a5945e60b09177897a1af28bac62f0dd10f6e1ed8582a2e73c8c1ed83fca2e310348b7c5130dd145b628b86eaa2d73d747f39063a0c63c528b4c7010d96459e3599165864a1bda8b1c4f50aad458635286e8a2bf453c65790c4a2bb00f404c515b8ca210828acc7590f76128a8abc4bb02c9455604c803d03353e9e35286ea8bf71a4c7d3441b8bf6106c1f15153870e107a8a4c693229145461ee83fea29f05040b2514d8702103a8a5c513081d40ce2e59032a2930d6424a415382b2054a8a3c0e5084143de807836521ed45163218420a2871a4c3714f399e721252793cf270345450624b8f370fba152a897c52f225d44fe24b8f370fba15223d6c53306b61eb424b4811881a197c390c721102144f6276854ea277168c1bc5139a0e2125289bc3d5081d44d628a840ea267062c0ca51318b123c3a897c5490fba3cdc801512d8a923ce424c512b8d961be2894c0e50845449e1ce87cea24b0f541f786570819448e10382f2a1e71ed4879911b06b21a4c2555119a23205922fec0470bf9446680f9118a2431b2c37b511f9f7a153a88ec6bf09720e9a88dc5cb0d8544663ef854ea22f3d7487fc7db0a9d43ce3d787b50b960e9c25c86c0a1cb1b2c37a50bda1e61bd280dc3d50819400e34c84989ff30e743604fcb82ce10327e2c04506f13d467e28496905318bc20648278b320dd2412c7350181208e03a87150e4d206e1c383c6903300f402084a49027056402f84dc82a7054c012480f87de10340b387b2894714dc87f41bf8912128a06ac1bf01a9140627c8500900b14d480d48038a6a3fe23ffc4ff21c91fde2978fca8f9314ec3e447f3839241423f6c2c3217907be2c981ee8fd314f4801460f8b0a183a11fc1dd047d08460f282108fcb08647a841a78a76069a0fec1dd03f9153e29a854e84030774100420583ba081211ec1df047909060ef82408487077c121435f869a0d7a1b0c34d06c10d761a6835c86c70d341b1449b890e126a207c537081d12662438498892b121c24a454d8a6a1532375c5390dd506ae29d81aa834714ec0d141a98a7606a2376c5390dd91ba629c86e88de314e437844158a6e1052209c5370825103629b840c882314dc20847a78fca) (ReplayFast.packedGroup 6 0x4ba437153018ef616bc029871904094bfe2f78240a1bf04fc86f52fd8bda184297dc03d01354be618a831314454bde18b8a28a5eb013c9754203809e080a979c3a50ba94bc62f88240a5df014c97552ed862a29da975c5af04014ba630f870ea5cf014c2d68200a43f138490f52e584024b8e2ea92e18faa1dca5f3cbe704810b3627e8fd285970b3425e82caa5bf00d41af8f7901714b760168f0e9ed7163496d8f6b0c214a5e2d48589252e4b6e0198f0ea5b31e943964d8fa5b2363c15f8e1aa5b30ad41598d80a5af07240ce52d589fa074c8155117819610e488b81a6a5a70e04218840ea5a310dc2084baf975e2eac2188bbea59b110c96652cf885a10cc5d452cd886e11245d34baf885610f45d752cb839646628f4c4e90a9d42ee4ea900f13ad42e627785cb23d13fce31788290d5646aa691c4f9010e04dc0bd4cfb808216641e0837884cf17e42d082670c551ba613392be890f1a9437442118e0608448964321826a1292108c211064242ec36585790ad61c0c37c866b051618aa108c6cb0e060c8485d8ff30ad61be431484870c520c8485d80110ad607e4314832121763fcc01182110d5a0c6c69182af19f539d62758e750a9d42a684c87e09ceb42a43f04d23864221cc85d4321842207a40f181e7064233ec438432184960c82688c59f0b461b92530ca5f217229845784cfb99f6348c73a82591a21348e126824f1a4533ee7048e1d04a633ea963d2c71c32348412c8e8aa58f4b1c129824d1a194b1e4318e409c2b385471b824f1a613856129824d1a0938467408d1904b2384268ecd1d1c2a34541288cfe9c2b095c9634d1d9a6a38ec1278e849a13342412982591c29342668e824d1a114b1612b8ee8a57b13ac22192509caf223c44990168ccf3a741268e568bff199c7d7448783ce17fc2438248a25b1b2c37048e191e2172c4704e0782d6025a243c01f202d0c16270912c84231c0c365831b042215047f984c7099a121c18290bb06430a2c438430586ae0d4c29684a5032604d41a58305053a21ca108c29704961b2c38186f91fe61b8495e831b064242ec0f2888f04220acc703421184960c6c19090bb111e1b2c38186f91fe61b8495e81e7002e1ac443182109eab11542ab48639a76093c745432184961b2c38186f91fe61b8495e86b1063600644498321042207b414888628423389c7198211059237fa190c703090e3fcc2638353094a150426686cb06ae14b412586f90dc217cc00f8249257a0acc190819304a636ba3dfc1d520910c8636587030df23fcc37084c7090e3d6c96592c506363d5409a832106960c1467882b30f7d0c863818487026a048436583210df218b47f984cd0a8207440c9852d07a60d5c1ec90bb115a210c42c8839117210e427987549eab1b2c3818fe51fe6131c18d819d094a3d540e483532176210c4478839117a486c45252cb8be6092c320862aa59333bc1268ceca58f097470652c59182230c85d52c385220c1295ec5f30b424af40fc4f5b8d3a3d6c8054e079c8a0b2470350c989d61734864854aa58308ac0f852bf8b4207ca95ec00f0022405a95dc4f51fa54ae60dd9050a56f13ac2a552b58c361a7436e52b38a0a1522958c53108861522957c4ed089601b42a79021229d3c463ef8f10800f001c1b052ad8b8a4a4a925c043008e1292924c1470d5213ac18b924b245748ac2a545638dc2158c36f511f8f6a407c924504389d6112488f9042a07713dc8078f550d26048481d50a9a1321982286c50d08190eb627985cb00da059485483aca55713cc0b0521b89e6486a924c4f32492443a954c51308194a9e1ac83aca49317ec0b0503b8d5249220aacf210dc105460a891331e2e062c0d9813902aa40ea374c6bd20d21ba2952c483253e1202951c3e100494a86211842109b214a40da529f89ee3d5294ec5f707c54a6e2e286c0a17b15bc2f0506b827206722b1c6cb21d642f21ebd0170df50e1637b906b0df1014628683d507ae1f3c2b1805107094a66276854aa52f175494ac7d50ed14a4e26484d907993fc67f8911281bf0e3c06f841ea5232f941005213801a0aba6e6c5770d3d36c604992129aeb1a9492f4d739aea35cc15c82b51b6935d66ba8dcd057e36c2947c6df251b14ac0cd5067a0ce152a325c64b06bd05460a88f16a51718a437052898baa01d4943c72b0fe14a1620c8480a50710ac940c3d5082149fe34982eca4fb187c370527b8a4e1be280cd0190e9520a621f83d5070220a293cc0e1036549de231855c9b270acc6c947a78f4e1b0293ac62d0de949ce2e58dfaa4e311bc2ae455f89f611cc2af526f81e606ca83fd07f092949b62bb862a9af306340cb4d739af20acc6b943978d320e5a7fec1471ffa444a8cec381233949ae3b28732a427177c23b83caa17f14bc09f90bea1f7420c5b147cd801243ea3e3c0430d7f16940fc46898016006c09d4487a0121b2c7f986e10d12484a1cbc487072e1f1c3e68f370f9e1c8c40b8163073a1afa934c13f1ffa436a256c6cd0dc1126e022837c873318bc4e44397890e12b424d839902c61d2c39187cf10420e5a1ccc39907461f3c40a86bea33b01b48ce52678a0e152a2dbc533093116d62db85b509b9499629784989f9b10fc7e64bd3a4ca2f4c27584f309de279a932c4e109ce138c4f34bd393fe13b45e952638b4a))) (q (q (ReplayFast.packedGroup 6 0x3ce29e4c4eb0a961f7c3da901f22f14f1e0e3923f21594d8e9b18b7891fb23f459953c58b3e126a9e1c6a90d794f061ad8f069e7310f41ad8f390a914c4e1c390e92626054a9dfc421084a0e1c24253bd824242d29ddc92100da2a429dcd0f116bd289e7b984aa91fb289c47e53af887a25aa513ca2703920be483e93af16c94ede3da909aa75f14c49d7812125ad4ebe275854b0fba3cdc8018b5e944f4ebc52c8a270a6213ac354854b0fbe1ed484186bd14ae4ec63499060a75f2d949d7831f16d923f651a89cf276223f44e78b6527661f7c80f87b5027e13cc18d92ab21e204845b686a50d7a2d7c3498f7aa76b04840cd41bf89ee06fa47ec8fd14694ec65b293b3275e2db4804869327614ebe9248b0291fb23f44e793af20121a4c9d88b65276714c494c53b18fbe1ed48878b02a75f2d045b2813f09e614c421e91e90a8e1f7c036901f275e42d40e6907aa75f2624924893e91fb23f44e78b4116ca13cc21e91e9275b1f7c9d5d01f20f642d29d4d021253123f618d83e5039a12145a089cf027e13cc9d488fd00da059480f87df23d22d929d4c43d0882261247ec4ef130a23f44c485310e9e04fc352892120ce0bdc75d53a7826a40149d2c81902f54e8e2e59202a7432d8c5a2939f8d324d929cec311160d4be697c8a38a1e34d4425e90f0a73713ec22d8fd0a4eb1e4c3ca87b521321af433086a124e94e6618a882b09663d329cbd0b70d814e367ae8fe727194e561858334a7270c447a5910e9fb30c5480e85171fb13f7e0a081611ffa1d2c28b8fe71fbd4e4615882f4a1e314cc878538f826204e4012482b8d4a0c5419990790f1e145c415474587aa032c0d181010a123ad43a2538d862a3b567d3851721b5182630486070fa13b3e76a85551d9d4e2e7ae8fe7034e145c7d3538989e61b0286fc4f321bd44863809120961f1aa43528b0ea70f063c0cc538586aa122c26e53838c16198289cc4e522714e067d7859526094dfe13c82750df9401619084f922764012886c4c92219037606e820d26654df60a4811ea3c7131c8f1537b829a018a9bcc56d0aea126c9bc50ad89fe024485691e6a6f3178c9494f0986b617447844aa7831e0f840584a8f951e2a9c9bbc6a520fd4dd60f481e505e14dce2958198a157131485553338716018a70ac091266638529b8c3cf079216641be48ed826a23ac4768fd4a6df13fc0bd817d012a0c02157c18d03d20abc2be8f3ca13713948364fcb89fe0c8409a83bd02f525f62238443085a25f2403c62f00f6198c2578fcb100d1c8694087210cc501ee352909a80f301e4000807a8d771aec25886c2a6db190c8f8536b8d4a4da631786ef20a64a029b2c53309ca4d929b3c69909ca32762e68c9d23d94d962e5835b227344e43614d2386424014691913aa6c71aa483f5361829e023c17d8180a55b0d64956535f864a1acc0a782fb22453cd60758f34a6bb0c4449b535b829a020c0bd5359826a067283fc4ef0a660d6c34c907e9ff73f4c2638ffa9b9b159c6e6515388be454a9abc6cb0dee0e142638f5aa6ab40a40cc535389f6116c2ac535189e604ac92c534f81ca1944211534d92a60c4c49b4f938c5e10b433046878d0e3e4c100534b8a723f9c3e7850f1f4d06be2318559098a132420f8529035d4d262e685cb13393dae12e8f6a9caf1acc72b5347838e3f826bac4eb1ae948e638392389f9b13cc85844e389c63f320c8c1b903214d1627991eca2bf13cc8af47ad89c61eb288dc4e922353a8e2fc8ea2a607043c98152f786264bda5d7d2cd175d4b3e21b92ce9c0f00f470343058a5e0c128a7c4f321891c76279914e869f0d3c38e530f8b464c3a2ffc5b30bfd4b0601f92c08363055c0d841ef83b607ba89fc4e10a5e44fa9a1c4f509494d060e582cc8f7f13f43df509389ee424a06dc1b901b54a8e2118421071e4a8a99fc18b036e065a7d8c4891f614cf621883810819106e24480ab8a5a02ac20d533b839e3d1299cc05f07660e4a407c3d5101d49e60dc818b24f14cde38592ba863f0c7c10853358562316266dc35306aa15cc2b584f719b54cce2b9856b0bce4c9c2f1533186a60d5c23883fea1bb0d4c1ab90dca65f13d48054e0586ae0d5423180e5083d336e1e383c90126178a43fc87f111618bc441479b99b61e6c10c821b1c094c6623593189ae3172c6b8532d86a60d5c201512f89d644ba995c46b07fd4ca611581f4a57b14ac0cb4d718c5e032c6b84e738332394e29586e099b7336c73982151ca523be29892bc91c32384477532788ee4c6270ac35306aa13fc1e64e119c2a3842992c6eb264712f40d2532183d6347412d8d08a62f150424583550d664c5a98fc457246b0d4c1ab9234864313e4190531d8d96150498dc3570916062c296531986a60d5404884ff07914c5e0a784dc9d4709943154e2d9d4638b41598ec0a62b07e414e8f96a62703641f0841ea623118c0e7855c9037117440d530f89420dea816c4fd208d30ae2838517205918f618b8aaa8c7318f431c8582984f081c1784bfd97fe30ac62e4beb984e2fc45f5825b17f9180e30185828fcb07743f2530d97c6308410a8c30a617079c124857900494c2618a89d2985709646154c538b3608cc01f81f4984f309c12e825918a54c1e3958766a60b15bc3154c279842097c613530384721a0415352e98dbe) (ReplayFast.packedGroup 6 0xd641f7543189e601b42e58165195e1aea86cc13f12862ca4596806d01960e0486c542f88c63d82a16c045240d50ae382904a8bc316542f054298fca013c2e054278e5601d26d8c35906b636c458954258a52066aa11c69d2021409634e86250dc53b567ae8fe71da9202e10e880b166227345808ffd89e604fc354831125720cbc7fe818503360484955901927f13ff609f8ffd22260ad481252b98d5213cc3c787930f061ed480f82cf221e0af40b050eb8d961bfc763d2b91fe93a9e7fa86ff0d5a0ab47534ded8d963fd437f90eb0db9202e10e819f07ca202c59889cd21022da436586b3064a46bc37e8b650ca22d542168ded043a2cc44e6908116d2202c8d78b650d661b2c19286fd0ca22d542168293061237540888ec683fb1b2c37f927c80f301e402781fd0e4937b60ec84811bd9508637086df0d363c829a4c18f0a59480e04983ce901708749bc830f0d961acc37e86510c5a42744e6813f09e62d945aa83d5085a43c45ae880b02421d54955894d0e961c8c0b38821203612e436085cd052629c2405c30f043a4de484e8b650d961acc37e865116aa10b41ea89cd0c5a1504279880b052629c42e6865f0c1620461468ac4901710b445c88bb043a067c0ec894d2692032c59f85cb0e41197e32f8811101612e4901540587aa13cc9a88699025612e42db840d27771ef43e553858d363fda848c6bb2122197a9bccb31062a2da29bac31116014d2691e8195031e3cf4717c1532811363e76182bf1c5d0a766c78e271d420ae46cd421d853a1efc10e52578ad615cc2f151c78ae615f435b9384a24715b42ba85e0a07315ac2b985e0a0130d5c1f08fd49d93035c7ea4b25831e14940a79375270a204c7ea421d853a448c09a821d063e048459282ee843b087414e81c911db0be481c421d8e060a7410e82f9164a448c090813505df496c5ae421d8e060a748049123043a0a4419f832d0e1223f40e48a71280a0bbc45d8ec901064e1c4764ec982660f9479d8775829a4de481e42ef865a23f42e685e91d91087619f829d224604b4804832d0e1223f40e4814f192207ec14882ef1e76019453885cd043a1dd440e8f990d750bbe096814f192207248e382ef098e060402e829725f5471e096814f19220724158857d041a495a476c121238e23b4272853309323cdc40b91ed14e1495e0f491e3a70e3f528e3c69911d9448e96b829ca01307249ac4e7389ca46a2546ca8d025a081c648c2f305d61abc1584a8d829e478c891429d853a40247398a8d0e16074482484fb0caa0a449a48c90951b39cc32a81d1209213ec38582910bd237ec2e585cd21e22a32784c047238d39ce0e883e524ae412438584fb283639cc4fe89e905223c22739c70b03a2157433d8e72a4af07441f290490e1613eca0d8291052e027492b942128464eec6415421930225aca0f8920a4af0f94a0d855d09e619ec37286e10d2614ac36581972842048435294252846495c4a54f09934217a478454259226320c0368a68a84350845b1941f12de508e0358c82a843249454a806d1905507e1ad8071199d507604e8c82a83734441ba54198ace505e2b785e2a82b010c7cb54138b3a3a8aa08c60b0cc9402680489cca42f485c18b82cea7cf1af440a8f5d1fce45b486d5009853a402299ac06b21bd4c561e285e8a01343c45ae4f998d322d726edc04323b50a7698a829d0d26376c1a183490dbe14ac3668f9903363f7e08d82b09f333b1415b8ea69bb70a74349832d27aa3e6437283451bb6182c1458ac49f330a743499009033a048409c81311fbe4cd41a282f70dbe3e649f353358516067409c8ac523b64cd419f826f281f38c473d824d1d894cd614e8693065a4f5432a83e5033a04c409c91db266a49b415888b905d6083481e540d8d6a1abc790540ba6e61b8a99ac57d2669500e2b6857b0c553f7e4e68b691fbe2c0299bc6cf04910a7614e931583a24cda6cfc4f5202244ec9a1429d863e367c090832d27aa0a5ca05829d05ee500a14ecd9f052e04e419693d5053a3b5c1a48ddc853b1ff434e829d262a3a9c76282b31c610a761a486db1bb6182c562829d2805502e59293f9139950261c58fb0a4db15a493654078bf209221fbc2b31c5d0fce1f9850507ed50165b483171601500e4e6813f09e625349078a709b3f367c768c3430339367e19693d527a206747688d9f06924f8a6cfc69b0db63b146cf819b1eae500a768cf7b1da1500e15a8ea6a803367c76282bf1c614ffe03585cd22bd41a68349044a7fb083417a53ed8cca42643a841fd9f2207f2768c65507ca12149f68ed0a7f71a9409f90e0a7f304fc17653f78196103a9fac13f0d4a0bb29f9c059012d2c9e3548b26a7e3194424053ed887e4fb2905c13f24150b8e17282e309b94fbe261852ca7db111c4b44bb389ca13bc5d953eb87160f3a7efc4f31fbd476e2d081f89fbf0c5c7ef40d981b2476a9f3c6cd27cd4fa62d28f96a7cf0ac472e4a279ef6289a831c75920c54f961c7842486730ce46f553e3a51a1b829f0cb3f0ba229c29efc5d10a660d6c89c53dd8d4a43829edcf3508464f660788024a7af14c42a553cb89d614c49e553d5853223f29e9caf900da24da9e8c1cd03394f3e3529350a6db0a4453752b9a1d61b8222ec45d26d923f647e92b916654f362158b8e964f1a9459353cb8d32)) (q (ReplayFast.packedGroup 6 0x2cfc206880b0c6e1a9483f8b5c93db0bec8e5463797aa2edc34c93650c6e0a945ed48279e7a4d1a407c21d12ba2e7c10e840d10162e54352880d0242496a406c1c70339202e0e393588c6f0e54299835b151e174489c440d843a202c2068637229a07f4406880f104e1c044e480cb22d226dc18183111aca09ec76648278e0244744e2480f83fa453431b880d101e18fc27789cb0a661a647db480f939e4e7c4e5480d901e20344f690a713a61a9418a882721be0ccc4fa93b70f25209e35289f7104e27f24f6c9ed13c627943528315104f032c84d938b1029203e406880f13a6272c35283151492205484d480f93da279435283151e96426a406c9d326ee272a31bc637101e07f438089c910862114065916926ae0c0c13d8d648c6f07f48a6880f0c6e2714853880d0d4a0c544e790df1391203e31b81fd101e1c048b1845b1389203e0fe914d0c6e271440683151492423a406c1fd13a518de27a914d01ee07f41f28395101a18dc23f880f0f6f1c042ab463783fa453440683950e0e209c36592b51d9e1a4c34d89c9108621143db86a10c6d209e40684ef072a274c3528315104e3b3c34987b70d7a20843cc864f272a26ba767c70709ea4cbc80886dd027247da413c6c51f4e272441887bd1be5203622084ef0f72203c3658701104e172c4068333061e448437086a10c0a4e5a413c7b9139d203e4e785cb2732274a3dcc70708c2458a206c21d081a202a32fc7190e6510360fe882711f207f499d81cf22163b3c3658701208e4aec2ae84c709be109c37a862d138a1ee42e5880f07aa0e0432f840d0c0a1eec36e87b52165203e9cf89f48f7327dc4fe83d5070214cc1ad840d101e1ee43028f37232a1b72767d33b03fa27140fe915913a61a948229405139129263528fe7271629243774827904e07f447c482783fa45640e784631d9e4cec1f289c51396172c21f8826a2b3442c4e7514d83fa270a88ec4fb08b6155a86fc4472187032c9b44e57835245f472b47b789de37cc3db86bca1231acc1928f308f9712543e58f371e8e205c88e4fc78b9a1aea300cf4b0d790f8e30083e29f6f272c4e4835b1be64eec24a4f5b8f6a45da413c35b104d3b3e0e7942e9caf10bc2074df388820f548a64d9f8b96453a3aac4f520211b561aa8fb68ccb0c3ca1b464f8e0e49f21cec39d0f51192622380cb1d9d0eb629985cb24aa1eb479b84b9102e41120fec64903fa0eb427d864f0e021b2c2ab86df0dc2109c349859d0c0a1b2c38084f3272649d4199830f22421be42f98e568c9f13ec99d813f1be6111c41588c71196193c7fe90f1160e2d8c84986650aae116c5ad83d5230a061436a8751a1ae508236ac0cb027e13cc35a8389041e066c09092ab0eaa407c391862d22b220842e184b92535199609f933b1be620ac8788b631ffa2c1c32788cb118e111c33287510dc618149f686d48ea304fc2798693241e1b561448a768ccb48f484984fb0daa1b5c86b900b0d6a0e247a18153048a09ac1448f8e875b07f432a813f075a1c0436586df0dc21a4c2ce86651b3e1b2c38083e521be458c34d875108fd367e09f943127261fa68b48af88ea320e441d86451ffa1bd435989368ccb18140e787e92576157426384270dea18b484885cb28722cf40908fc6875b07f4332813f1be6111c4158b45075a4e82332c1fd027e42043324745902a4112332c1cf09e60f945a293a10b9610fc8358f611b3e118c0908b5b25560e043a887231e8e20841d394350d85193e09f8acb1be602d43059395088e1e3c3c987951eba407c84c87450ed619943278b5a83fb07f4853908116da3ff48cf41fd9eb642048618ffd22fe07f48cfd1691605430e861828f16d945fe09f8ffd22fe4e543c9901f0ed645a49e9517fa2d22aaa861c13f218637ca86cc6a51fb1430e5a28acb00da4e54851876a9eb7073c88593b909ea42048238b6c9d9f18bc94087c10f7a1d7c41881a30a2e45823a6c59f0b2a0f1a327c5c500ca4e6a324c8a1114604fc279853d0c922cdc38086cb2622250c8788b2f091213d495d91631eb643642138b33075a430c594845b165a0f548c280cb030a45fc29686b3202e0c0c2fb8ece8c9313cc3529351165e13d4a15894321b22ccc2238649165a18bc8c280cb2502145c8cf4649827e13cc27a942b21b22ccc4a18447075a2ca491e909309121a9445088a30a7a4d4c22d864f0c92402c80886e306b2048409881930c0a0584296874b0e9a0f4c7f3878d07de488c28391a48c93116c35288a1114604fc27986930d361af4907881f14ce1d4c0b28065273617741ef864923e1193e45088a30a4e435c32791f0a1b3250c85387071652458c220846121b150ae352933b039e442c59485591666118c8228b2d280b20540b38828a6231b2c38084f32676073ca1593110fd24aec2ae84c7084e1bd431694412186510ca02939f16e5510e5ba8b8b0b960f5432f5441972e50145c7543f86b611046fa85511e0d50f611b8308a8771cc43935439839e06729f6cfcd0b9a4fb2a1bc79306654f9e35983250df94f6e27986a5062a4f9a911c38727b5437e878894a9e631c149114df3a102254a524c0c30c5a3cc2413cdf3104e37da3d8d0df0f621d4231fc7050c7e11846248a490aad18de31b87050de950260a986b328110eb61d69431286b0d64349932ea867) (ReplayFast.packedGroup 6 0x10340a481cb09fa1f2c3248321026a48f41a9819726b60abc79e81e31ae51926206814903964d4c7a284fd0ab219043e5902d1b62109c929891d1272051c5b18b530c92252a49ccb21163624f418a90c2923b494c5ec8b1f13022f2418a814720c6485c5db90d90f6a12bc15b86bc8f9710340a481cb205a0f9427e814f0f964e9c6d88641100f2d7c59e85cb27322d8a3e5c40d029e36c4320814909fa072c2ac84271e8a4d4c91f8fcb0f9624e448e897b100e260249ccdb1029210340e5935309fa15640a78fcb0c821f2c18a86a516be437c5a947cb881a05240e5902d0c822d8a361c31715ed190610e86410d8636c43e58a871ac91f2e206814903964d4c7a2821d162636c432086c3161e1f2c49c8b3315ee25245964939976624e24a4c31721bd1f2e10e8b130c822cda361c641081a052427e821d0f9650ac3e586a5081a053c320814909fa072c2ac9341043a0f94383894908fe101c92d812102fa0bec3618a87a73e2ca2361c6990d85252610e8149081a072c9a084fd0ab219043e58707084e4d4c91f8b33165a18bc2728a670d3232723e5c641162610340a484fd0396156410e86990f96258c23a936108f22df49cf8b948f971a64589821d0c821394206814909fa072c2ac842712922e8c3e58b7d247e2a1c8f688171e6e41ec2db494988e611845be8b9306b637cc9dd82a8900f0f542e688068c831a644a48b1309ca10340a484fd039615642138b9f0ab62c9c3e586410d4a0c5435e88151eba3f9c37585171e2a2be2320c64116312c9e2728b271bd92e7e4a484e5029210340e59353173e2f6c35283150d7a20547ae8fe70dde1bac31785171e2a2bf25edc949162619045834b9f881a05240e591991292190458149498d3210340a48b1309fa072c2ac894908f211d49b0846309ca109c5ed87cb173e1a9418a86bd102a3f9c377862f16752e7e3e584e5152a2e7c305828d15b12f6e2728bdb0d4a37b635e88171e6e0aa41ad8b4097b72eec9ef8aa892931a645ed8ded081a052427e81cb0ab2109c3e5894517b637b42068149162613940e5935312a61a9418a86bd102a3f9c377862f12912f6e34c8ded162612445ed8e1527412f6e18a8bda9c2b10340a481cb26a648fc6f68b130a66139427e8559084e29dc5ad85cd173e47b40659139103a0fb43a481009bdb2c4c6d8869909ca2db435283150c0136c620681491b5b1c1c9a04d65a6c62c325cacb7927be2a0a589c149081a292638093408f9714cc1ad85cb0f951b0e5418b8f27be116c5bc41fb94d217345a04149881a0524349906116ba1a640a4c1fb172a10340a486a90622190459f84ef0d7a20545ae8f5d222606148424641862229220a4cb01081a359475981fb029210341098b3f27c2110427793df00de1b0c5898b5c85531394299849483f710346d6840d02922e5432093751b622c0452481470d523594300833320f212bc3c78185117222ec5388b5d176e3d743c18095247a04d45aa81a905a20b3c1c386511e6a030c0fd82a91bd929260a386a909ca14cc8d48a490d7937b69bd937d004936c63208d6502922e542068db10d2641845ae869326ea0ccc3c987b509ca2c0486288b9117617346f68b649b634dd419987930f6a1e3c7ae8db10d762c042e6814716ca06a406180cb211a2d52390c6a90c01190620687210c8229c45ae813505dd19060a48b950e423594359840d09fe4c5c0a7854111722d7424483211f6243a41b5837f07122d5480a80cb085e0f5420787c10f320ccc18786410df91c866b281491c8a1032320c62d1c2a19043288b650e422d52722ce451d674d7c5384e459c8a395e36593e69c8b18b43208e1526ce2d92390c5cd01961c826d8c3331c8a1e4c25984af1b61391619986010f2612f425c8db18f6a2edc35d85cd1b61385621784471b6319043288bca9acb2da42068d651b5b1a4c8308f989acb2e5410e937917b71a9441584b30c012f5635a9100976f032c1ea8e5697671a9484d87b520c52e7e8f685cd216d2e5610e8b30964720640bf4b13903a0c847a392a6951f13e409a900510321dd2524c81510421e0c3cc82cf056a0cba0a4c149129923ae2cf83748f9713bc3e54775829e0bec0bf41498eea0522407c1c7026a42b23ffc4ff038e04d491e935b104d1dd6206880f012213fc0e3821d07ca0a4c8568e15026a04cc3ff830120ee13649b884770ee91ffe206821d101e071c14990ad026a048404883e511d61394299869909323cdc40b86bb0b8a1ffc53891ed16c91ffe36587fe91d71acc206814f101e08740e38293215a04d427f8133025a15044758199270e149436a84dc904f0c841a98826901f203c2068a49026a2ecc0908a8f0a661a6424c8f37102e4f8435d4a8f881a292409a8b5c901f0f942068a49026a04cc1bb8bb30242071c5478b5d24b21aa440786ff1b6237d2547d35f08192926406840c901f2c4c9cf8b228fff11dc37f83cb09363d0430d86dc8c6f0e1c22f93708293203c0a4894c85df053c04a82fb1e7d0526206821d101618dc5b486a5062a1ffc0a4812105dd0526387809109fe071c0cf935b215a4f1c8f3817b11720cac0a48dad11760aac759819505723cf47228231008e4a4a3ffc09109fe071c1f2932708ee1ffc090813324b64dc44758a488fff071c85685df0ffd29261c5903c8c6f)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec40881771bf5305e1c091e90fb6059c8de4177829e377c0bb8df90cd21b8258cc149152d05de60b83a5073e320c6fa817726721372408c39510211d5e1878315213a29da157c079072a1d5c2f482af134201e42e88dfb0e1e151496a814927322d423abc757055e01e40cf832b24aa17446f8867f1bdd1d5e23c82af00f2174458c875727322da23abc5d109de1d5c9118332a3f747ec3cb51fd8d4a20b4360850723f920b6352882c963326840a78479055e01e42e8839526f20c549078b631e322c643ef4aa9808607c2551c199033a18a429481330dc64c3c20148118dfe1b2c55142af80f217441ca8aa90bd237641808325055d1fa60c28198855f01e42e88395155217a44d0920d1bb20c04359814f205a1b2c85486fd0c5a1fa415788bb10222d2c34c8df316b91fa622487e923d1483603c85d1072a17a46ec83010d66268481686cb24fa4a9c187920ca4fb22f445f8b65072a440494d91e91be61f7c5af8b198f6a2c62554c6cb0dfe37ec551cfc10bce186c2cb86dc93432684551899893432a8c4d0847924fa01e453b86a5271a20548228a72954701e41ca89a108f217a42e883091bb10e7609f84ef0a761a949c68315030620543a590db0a1e1b043b5839d0eb1268693e8079072a0a6c38785e91bf6172c2e88aa915463acc4d05309a10229da93ec30900f2377c37f927ca56b3c8c37152a7864a37ba8ebc45923ad4a6e23d8baf1bed49f61ca85e9061237642e585d114e51c8637f8dde80f31c8403c8f4525aa151493ac149167149663878ddea29b1bfc82a50b789d642da7a5c4ff026e3d2a85bc78f0f2e42b67f39007216d36de0f68db6a15307a40f282f48c8311dc7fa84db229a1902534c1990c5247824c0c27f27cd1c86854807914d222e43ff8b5d09ca1a6414d8811247e2c049ba872090232d94538898106162042854c07914d242b40cf829b0e1e42a41958df124ab0c549ce50a9853642a427593c7247e04847e78b6314de2d7c2e69398a4a71a7c62c52238f2e14248fd50ad80f242a4365829b0f0e0a4c27590ad02423f3c90bc4eb14de46945af8aff086e4f9c2a7862d0fd31fa43f050a9901e1ffc91f8787111d29a603c8a692151483e27c81351a46480e0ca8529209d42a659f88a7114a2d14352924921062be459e814f1be613e46914a6980f21b2c14d8b3f168213ac3c38af914d24f9c2e6862d0ca244042a790a90cc529a657c935f14d11fa684c91dc88f31c1c23c855c80f301e47a287e91389279e0a489e08fd301e47a287e909e6279a3f4c311062a1fa45a25195846e0f3a4f3c13f20f20ccc0c28793032a407c9de407980f2279c8ca89cca3df437c8275195a32a42045b4519582920a4c18484f3027e0a6c8ca8dd5064a0ccc95c8b00a32b0c448ca90b5203e1e4c9ca8810a32b2d2c2358121025646545ae494982b225228add38f1ef501e64f3915b01ee1e1c4db91ef26120a6c3878ddf1be20c2416d82130126370c03c8c82a3df0a6c8f789ce8f0f13ac188924117920adc3c351ef8d96150442188450d664f9c32889c9086e06749c38121176644bc4e5420984124cca8eec5cd0cc547561c3934ea39701fc06ec15901b9456e4f3915b05361c3c6ef91a985260c228c2c04327d1456e14d84eb22b6153c21392990a123c649d99185086e3ff4365813f234a336c8ca8121216a1d2c7ae81a3018646a457d8f3315f946a636585410d664f9c32888ad270e2eca8d2caff233f24745a951958d96424c7bd929f19b61a6c57d88a91d9d461636588bf117a2d345af8ffd201e424c581917f8d363b3a8adc4eb275943b69ca812b1585425e9c28f7a93cf2cfc4e2909713ce3acc8ad90ed1689456e9d58758a1db04fc9d692992766153c2848b39084e44040d183d90186456a84bc9e7212e2cfc78c87df203e44144e2509793ce2cfc59e89c5212e109c9d6854ea12f3acc5a2917f0dfe1b2c30e904f212e14a4202819521da4c3a8bfcb39168a1bfc36590351bf210ac59d49e789d613cc4f3517784f61bf28aec5990bc545660a793a68f831f043af81a28f4f13cc35487a6a29b135c26385df240544e63549042a26f17a46fd91218b9617445415101a20211242188b56a2032cec21b8b40a1bf14a40cc50c59f1e100a861c5291e7a0dc41ff43ad887e0eb285bd2671f4d42ce8ea83fea13f0c440a39078a11b11bc7b0506f8e961daa831caff253e2be47e5c44921e53ede090924e9f3311b42ac4f5b8186069a79fc3711e7d3d2e1b68f3f9032492c0244f1588524772767cff727cd3ace27583150d4a04fc9c68c2b173f1f6c5cf81829c8b174435d4e2f86ca0c8270ac7cd22b937ce9a384f9026a0c840c7818d06e2009483791ee9bdb132c2964db186ca13dc36a807f079135961b2929f22a22eca64ecc9d1756174454c4c9d8b9a172c5444bdb88aa15625d9d23d1c5e4e3a3c3c6a9028e0b3c3c390070eba2eca5e4d3c3102a207c7ae900717673c745cfc5090a952e563108400964f13ac9284b198d321aea589c2370bd12a1e57d935f14d526067e3897ba13e20824a4c6b327f924e62599176923b19449f34807888a19223e5c4b31eb5192606592808c830c0483b440d885644da10ec4eb24810526206814903964d641578641043a2cba157c40d0292072c32082af26b240b46d88806855f) (ReplayFast.packedGroup 6 0x475c53488271faa0f7408790b290cf0e54238861d209e48d420283dd06f615b47ea4865901e0c1c280808f00fa021c048847700f2480c89083950bd22a8c8eb8195157607c453488651e7a235c541886690cb2e24432450180f20c1c23b92d50a022cc253fc62d1cad1406149829b01220e5423b830700f217a48908501060205e48fe8aa302662aec0f891d714d229fc0f68e2894d311245344501860e468403c830701220a6c280842714fe31fc099819c95071a6490f8fbd1c8929fe5418a7f0d32487c3ef87b522352a8e0cc852b154531fe03c8091053644841ca85e9051a2aec0f88db6971315b42bf88d50d3e1a640f68e54904f44bc46b4501860e01e4048829b22420e542f4847725aa42b46fb844918fd035e6688e4b042a39b2048c30708ee4b5403c8b31171211dc413846b060e4c64048829b0a0201e40898c9d024204cc149809106022c3c83b80d72219327627f809123ce42bc85591949713209c183847725aa01e464e88d9171132761838827012213fc0a7817b024248fc23b829b0a0201e45878b89812213fc0a7817b08d64c6408980dd1d912c3e46a886520aa23724f6c43716e5140618384771c5e0c1c23b8079119e23346f94477860e01e4280847709de27b45c184fd205a11e42ac8b89170a109c23186a516fe0e0431793a322e111de280807908ee3d140a48b7093db14040a4480fa6b20c1a320c38d09b9140603c8b2b0a8a11dc03c85010c6f4f2c597450180f22cac31b83070a8a11dc2758079087a14c42a487df0f6a140458786408a0313ac298854508ee10f42a4830700f218dc3ef84eb0a8a140409a84db1fea3f2c1cb4641a0be418231bc30709f2151423b839522b111de03c90350c8201e44138b2b0a620c1c407863708ee01e45878397088613ac2a487df0f6a49f223bc09108ee0a9427f8301215e060426c9371008a0f2231bc80f060e13fc04884eb00f2053c0bd81210c6e2e245c086a5246d18de4078307012213fc0a7817b024201e4099863713da1a9492d8b2e93db2e645c9842b225d203e1838079101e23443ff480f80f227b4183880f0a6213ac1cb84430a921f7c3da87ff20c23fe444a480f854a203c18349ed860e48fc407482780f22ca2320c079206a0c1c03c8641011e02445b88531104e0c046ef86ff193a47ba413c079060e19040488b710a62023c466807d010e46bc41391ee8c8301e44f68b71052601e43208b85060e13fc4688a7b215e048482a87ff17014156275852f0d3241c47e34641860e415491f864093db0c1c03c914d237a27b4907922300f20e5c2219259024244bc597525989d614c422185490fbe1ed4183807926de4964354807924fb426c59752598fbe1ed43ee8f3716161a6415492ad0d75488e5848b7916ea1aa434c88eea41f01e4183914d237a27b464e8307026a0c1c27c807920221a4c1cb88ef0d5222543ff4c9d96122de435493b111dd27b691f936113da2de427c8121193a44bc5ba51fd860204d40bc51bda29a14c403c91bd23fa47ba906cb9723ba29fa8fec079072e13ac29884430a921f8484c830709fe42bc090912f00f229fc2e69411051a2aea8f7c4eb14f22de45ba8c9d0d3215247de8fc6a37b0c1c8d0c4f9026a42ba8b9c443279945361838079235e190459450558dfe46bc82a50bb87ca417c85d51378d961bfc7f250ad872a1c3c89b4ed388d6024c80783650d360f2c2ed91730bb920a621f88290c5e0f541c087bb2342143c3d44dd9965643c45974dd78a5e04ac34c93c89b7f05245954c9d8892110c5b8430785260c1a46fd33111bd31fe36591af27ce2de43288a6988622e3a4cdc59f06f90e5e47e8b84860f0c1c03c83090caa266c2a2933b029229a43808b2b08de40ac7b084df138614ec09f8b3716522cbc352812b072d29a62f49271193a3b4a4cdc3090caa4964184899b00f2299c59886550b9a37642f4846b1bae10dc8ea8b2c933701e481a84eb00f20c2432a8a691336275c2e68531088637642a58dd70bd20f0c1dd87df0f6a3f1c34986992016276a534c4eb00f229a48568a7a94d313ac32a80790b9a376463f907b14d131fe2f486cb247a424c7cb85e31b661ac42d985b90dfa36fc1878215055e31fc0908cfb1f5529a685a901f0fbe268478c8b8093bb01e45cd8a81206a11c430e904f14d210147b48abb1f1e07b467e8e2b04ae382a183c30713b944a6090869327f1277603c912908f24cec4ee8a8317464fec5bc5129861201e44e18ddf0e1e47bc03c903509d62cac856d3ad276537be99d8dee8e4309446e2430780f242b41838721166542b603c91af166540d60a48b829ff31a4c9e14f259ff21ea26fcc463225137c67e085e18bc23c9436e4def88de066429490b2953b100c537c045261d29ae3878dea94c742dc19749a1a766052203cc29300f11d5e224854e8deb1af431dc815215a207a157d269216a14249d441778fae1dca03cc177055e268403c863b14e24b540a48a6a8c7718ec8f487df0f6a29cc88d869320c21a64537463b889229ca0bbc2af02ee11e4538417782ee0abc31d914d14ed18ee9248a6282ef0abc03c81770eae11e41ca86f527c218ec83291e88c771d5c218843d0c76204685b83328c772a8431d8a9c8deb13bc53891fd14ed18ee1ec904e82ef268403c85410d961bfc35990350dea)) (q (ReplayFast.packedGroup 6 0x26e627590b513a922560fd8b3703f622740fd8895137226ee4e18df7166526e60fd819f0a8a0764238861d209e14a444b819a912b1a943ef889d203e1ed444a49798f5e1ed427c91ea927f039422c889b87b21082182c3d901be430a062c3050f0e031235cc6290dc503160fd86b9038e227406284eb03f60c1435c81c71136153c21b8757249212244008193127a21bc81d89d8927b2df45b985410d96422a44dc7df0f6a407c89c889b113b2cbc6eb89c291371aa444ac4eb1002048485a90ba90034a7c59446b9818a07ec27586b91e32153c3ab844f086e25544ad886f12b11ae60cf854503f6076418284eb0fbe1ed45138b2f092b1a649e140c5818a07ec5994305818a07ec2758305038e125409086b91606225440087dd0fbe3cdc80f86c7137e22662979002912b0c140e38495024213ac44a8629112e109c2a787df203e1b1c4db4897880a100425091ac912b031418281c7092a07ec09086b916060c0c2758895134e0c2c9ca8ec50f2e044480390f70eae26ea44ac1fb018a0c140e3849502421ae458184eb1d6637dc36382af203e0c3c3c987df0a9e109c21b889510de336c87b8b1d11364d5a44ad39515591ae65868897112a26e435c8df716123b4c6578a64892b07ec18281c7018a22642758b03092a20043ef89b71bae418a24ac4eb253e12543ab8af8892b124424a87de91332c344dc8dd716164a7c6fb8b08900313ac78c854f0eae26fc213843716223acc58d91d516411b1e09f92aa8d7326e485f8b0a892b13ac8314305926e1ae40cf854503f607640628495024204d40c986c7089e2bfc3148a83060a149c8a146c789d63f3c58f44958d7218a40cf854503f6076406284eb03362e242948aa30d2610041ac84270a9e1f743ef8f37160612540d28afe8d732a740cf854503f6076406284eb0d7224fc49393950f2e401c78c8757127a38bc49d46b9953a031427586c70d72113c2a787e70f324e5455546c7818a2a740cf854503f60764090816b026a05b4363844f09d6153c3f38799225e4e5455946c7956a2c7c185912f196603fc69246b989d62ad418583350f2e401c78c854f163e112c94f8b14892b0c84830929f06b21a4c85c8af888ef2a8c0cd41a58a5e12520a1c3d91bda1092062c4770f0e11dc06281c702863acc4db40c5818a050e89b8b06818b24dc23b8315033e15140fd81d90c3a13ac0a1908515fe3c6434c80c482870c5427581850a52445c200845715f903163ed80c5018e4e2a062c6a50caa1f6c3ee87df1eba3f9c9c58f370f6a3e9c37780c30196031435c85170a0e1b1c31685a90c660694400814312f22c6c44c889d092a126401c871488ef07ec54e9249166e1bfc23b4a9d83f62bda513cff920c126861ec8457080107ee14c81fa8bbf177c1e3497987b2489a4a0d0110956131c264837105e608347c0480f8a7e422a22ec3d908b90c1e384861d1fca203c37241fb839207ec4e781fb039a0c1c2a2832d27aa04fc352894f11de13ac5a688671c522d02477cdd716bd0c1e09f8545065a07ec9ea831f039a13ac4c48bc71bae2f644338bbb201e4a7c437869302422f3c9e48509060d21be1ec84530121219e225806d223117ee06591b683f713ac2fd844f0a9e219c35281fb0fbe1ed40e4829110db42544cc486783f60c7c0e489d28bf707340e488f903f704fc18f81cd09d607ec433886d089e3c4c3ef87b50f5e407c2fd90b5024221bc35292490d7a1a4c7bd8af890df3c4c3ef901f09d604fc22787b50f5e17ec5a284f7223e2c1a436c13f24c237dc64e84f71c5223bc09f894112f2447c3ef89a090cf07ec18f8dd7153907ee18f81cd03f633422fdc06d10ce469c0af41fb827e13ac2a285fb089e3c4c3ef87b5203e21b435281fb216a289c35e41fb9e261f7c3da84eb1bee1b04714829103f521b62fd813f1e261f7c80f8fcd0f6a1f6c0b38f5d089e122427585451caa37dc85a8121144e1af435084b923060a44437886d152a2a8491e84f721d205647c04a2782421a4c16282c31ef6289c2428e369cab3c4c3ef901f09d637dc85a8e4b82424a7c5a245fb91de0a444898df70b9a25bc27b8caf128e26843ef87b5249e17ec9a24caf89d64a7c80781210d2642d46578fc691df04fc27586a51bee25147148947134223bc3ef8693203e4ef47bd4e29a53e403c090927e9bef13ac2e5875708921f7c7db90f299a30734668813f1e261f7c80f8fcd1bae4db26dbcdd716c533466eb894a993b24ec924896e98ff03ac9ec4b898c522c3e86a819a954714a42014a9d95fe49245b14a838c52066c0909201227d277626b8062892f0484910849691b713ac85a4827904e236621c91b490cb032c432486780da40ca432d1b5104f12ec209450187b2114c8f8440f87b218a437086e50802114c2804307819610e409f84eb060e068c5e387591eba103c80f87db0702487c5dd8bd9277a4a7a207c75b1eba1ef43ed92b3081d203e293840108d214062958527153a066a23bc8a311421b2c7634307887214c42a487db1eba059c1ea80cb237d02461b283fe811f50941ff4087860e140403c84770122021c03e808f101e4b544138171150217441ca8aa313ba2aec0f8865503da17a47144827a5aa236446d9072901f203c183850100fa021c048847700f22194433808f02422c3c1ca807d010e) (ReplayFast.packedGroup 6 0x13ac2a2819f03b2117c59585310a961f6c3ee87df02ce1e343da901f138604fc6ec88db053613dc0908165072e1294808806508860d6434992510d7612e42e290fd224a2cb222fc19f0a8a07ec0ec8b29166e270c44e86a5027e26ec87082a514cd0dbe615813f09d61a9476a8b9e860b117c8ea42818b761ada0b7cb3724922bda06fc4ff252605fa062c311066502460b781c7018a024406f81930d964f9c32883250d661bdc14d8541058e13ac1408f190a9e126421390f722010a06316812109d61f6c3ee87df02ce3cdc80f86c7050222644e54281891214b41e98357108627241b7933d1389037e04880c502de1b2c9f3865105360b1c275819b0a52037c78c854f084e44041ff83650526485a06fc16f012203140fd8305038e1b2c9f386510c8e1934316829b064a1f9c3f087992132037c140828d0fce1e643ef901f11aa375c9ca89a891ab272c87686c685030a3414086f5a72a21c2140c2811e46160c34e86e285031a6c8d4894082df0314048819f0a8a07ec0ec816f1e3213ac2a786cb058e46bc9af93e70ca24404717921682df024436580c5033e15140fd81d9029e1acc19293e721521bd4099812d02da064c0b782f3262e08341408285004a0f7405846f58122031436593e70ca218b435983250dee067c2a281fb03b24d7c8d787df0f6a1f7479b8305058e13ac0cd852911ae485c297869912721bd43f3879911a9235e83092a50db6100246ac8d5272a24a246ac7e70f321f6c0b38f5d272a2364560486d8c5209aa37ac62917124524551449996be10dc8d240df917e4cb44578605086e1982048c0c50122071c06f86f50932254c5b18f190fbe1ed41cccb6d089e1a64897911b1f8e04841cc449981be1bd430e8b631e321f7479b852f09d61a6424c81a502420d6423b46f5860a103e18a881087332d141778a7681bf031404881c7060a07ec27585451c5e1bd438780df168a0e642a78757089626221ccce2f20c21a4c06f8b4506420d6409a87db0fbe1f9c7ae816710da1e641cc8bcf081e4e5457948cf889e153a436c44921711bd604881c7060a13ac06f86f50a9e21b4225895290db037c7178b448deb03141828091038e037c30e832106b241843498e2f026a1f6c3ef8f5d02ce2d141cc89a116b50e663d787b509f213ac218838112f20ea42e880650eea249449c918081bf418434984eb0d4a0c5437a4091860a07ec2a2819f03b2276c04880df13a613ac1cc886d1e321d5c4fe486d862a1a943ed8fe70dde18b44e7862f127e27221ccc3150d4a13ac1cc854b1e32153c284850713fa279421b86eb13ea20cc1ec91530eba3d6a1ccc3150d4a1f6c7f3938b0dde030c4e289cf1e660e62428c69324c9037e18280911d6636da048c9db01be02444e9436f88d613dc1b2929f201e3b4c8a890e700fe4e3a048c9db01be02446fb8b6c812303140cf854503f607644ed813f01be13ac1b7854f084e2d14437809119b638a45b6851b0d4210dc4748d6486df1f7c80f8e4b0d8d037e244819f0a8a07ec0ec830509d63acc3528315119e152c2a785090a0e109c37588330eba069c061886d0eae10c4428884f13ee14fc80683d901be0dbc1b8841f1e7a0e348bd486d860a0c5435284eb03f6067c2a281d9119e152c28386eb105e1ed4759886c919f1a9475984eb0fbe1ed44369043139d21b64e789c5108a21b44218ed2919b2db46fb8b4490030c54197430583f613ac4008f190a9e256c18281c7226e26e2182c95b0a8213ac400854f084e3c6406281fb0a8a067c0ec89db060a235446b8b970d961d5c21b8b75171640341ec80df23e20da41b38f3d20821912182c5410dce153c21384890d962334182875714d2237c46e900d07b2037c1b88f3d0a59233636586b321ee4592182c489084e233c4668b79086e2dcc182893c93b7067c2a281fb053607624adc4eb1002153c78c81fb13b6071c4ad861d1373289c7178a6492b7109c202840107b22c244ad836512aa10e45b9495b9372256a4edc80103f615140cf81d913b62acc275854f1e322e5c3ab843716ea40bc5c54ab383f620044ed84eb15661d5c5994ab393b613ac400854f03f62ca44378b2d086e2cca4edc19f0a8a07ec0ec84eb1002153c78c84270c3a413c29385290dc6066c3498121112e276c9fa8b9894cb256c2278b96944f289c4aa844f16f126e621c8b8a90032acc3658801038e03140fd913713721a4c371862926be0a9a4dcc1fb0fbe26e455991370f6a2994062880126be2ace4dc88010fbe1ed43ee8f37018a07ec2758545156a2cbc34c81a524ca39145598a669617100c20283d909052ace090835903360634551861d0c461c3c5598f710d3e1abc5504b09889610c44ac4ab583f622844dc88010fbe1ed4062906109f20c8409a83710d260d4c7228a6715063e02559c6bb1dae0e8c0ba8cde9543053c17d8c26953b15ac2be869e950702043ba4a65a2421aea513c44b0892257a4dcc1fb018a20044dc87df0f6a1f7479b84eb16522cbc2978699093206941ac812105de225430e90a4912b225459949d58c3a11a41fe49bf891a1a7a4dcc32106ca2ca244ad1ed14cd20060fd889d03f6067c2a281d910020a6c4dd480183f6227444a81fb0fbe407c36580c50d6615043da84eb0912200409081930a5a0d5c1ee89b9201e2ecc3499179108d))) (q (q (ReplayFast.packedGroup 6 0x19240af87db1e322d820afc02b0c920c1c0af81671eba27445b086a70bf604fc276852f0fba0f6479984531e6e030c24b91ba82bf03dc2a28bd3081e1f7c80f89d116c204ac0af464980560c1c32487db0d4f27447898b6a8c930c1c0158f5d02ce192443785fb96de2dac5ac844f0bf519260158b4309d2274409f8866860f067c2a280f7060e07620afc9d10c9204fc276815e8c932d0c03689d08c8f0c5431784b4896f0c5431784b68a33032c21c85190a9e142428284af034e45f49fb4637896618da31dc5090a9918de06587c10821182606584390a32153418787db0dfa3d740b3862d104d16de18a8fc28a8f112c8f445198872153406687da8a03408c2a744b79e321f6c25acf5d1fce1bb437785172645128e18a878f0f2e20147f3900724ce12da1c6c38d1e6912660118011027512568118f1288bf1f1c6ed86e2881f3c642a78bd7089e260a1ccc92300da2a4a1cbc4cb083d0bbe276924082471d2c80f8f5d0fbe048a0c1cf3304fe14020b7c3d927c904a60948a6916f104a622489ec82474a6428490da81bb13b409f83170d5648ac61585090305033e2708850819b059c7ae80cb0352069c25d9134812304fc0d4402b89d6024406786cb02de00ac0e380cd235e0374298854b0fb61f840b3909926be4f9c31686510246110c8ee89130c9229b2091c94f100e2d5a06ec787169a4f9c316865101ba113c21b897081bb13ac2a787e12132477454340cd8f0e1b2c27580dd0a62152c3ed87e71eba059c3cc8937088a0ccc18780cd0d4212f425c86fd2302194457e40cd8f0e13ac84180cc81bb1e1c57d40cd8fbe1ed435e869320c22bfa015c02b02de067c2a281fb03b203dc3c380cf0d96024427593e7235e194431680dd072e14c42a587db02ce03344e789cb1392110c17740cd89d614c42a587df203e1f6c0b3813f1bae1dac36388ef16a6485c45a88b1024604a42218c1720364a04066821300aa208a1cbc9c71bae2d2206ec16f0122033c01586cb27ce46bc31684eb072e14c42a587e70fc21e6484c80dd139e110c9ca91dd13520a244cc40dd82de0244067819f0a8a07ec0ec802b0d964f9c8d784eb072e14c42a587e70f321f7c80f86510c5a04fc3b586c700ca04841cc8df7272a0a3437a8abd10e603721cccb57117e22f42158c171682037691e80dd1f010e5e4e3865109d622a44558b4d168e37dc21b8b390a9e424c3ef8ff7203e1a6c36381211ef50c16275889885df406c25c9082805705bc0cf854503f607643c380cf012226dc0158dd715fd00ae27580f70f0e2bec298854b0fbe407c4db86c7024204fc3b5802b11222234449888f0f6a1f743c682ef1606110c6fb8af9247a0c147bd8fab1f022bf4349835900960f547e386bd07de01d435386a30c121c9a177c30309d63fd4753909d0d420c3c57d85310a961f7c3f387b50f321af415b832e82df033c04881fb02de0bbc27583970a62152c3f090990fbe1ed41cc86cb26be4f9c8d7862d0ca245cc906869911290e5e1cc854517023c6434c87df0f6a4d7c8d78a7b1f8e0e5a1ccc14f0d96418427c869d0d364c5c359832521523b3a177c1fb012213ac59585310a961f7c3da82ef165e125457b42ef83f602440b784eb165614c42a587df0f6a418434993c315ed05be0fd889d033e15140fd81d9019e1b2c04884eb05de424c27b8399081e21244eb88470a62152c3ee878d235e0c1476789d922e61a6c1ea816e881f033c0fd80910d960bbc1cc9093081e4ecc3ef901f11b604847bd8fab0d360d4c4508ece881f033c0fd809105de0e6435984f7247a12240cf854503b213ac46988d1081e153c21391af072e10dc9898b7e881f234446990930d961f7c80f88db0242425c9f34399938613ac59585310a961f7c27b813f223e2bda177c1fb1386033c0fd80910a8a0bbc8d783971bee2ca2177c303165614c4594843d138613ac2a587df0f6a151429d813f1bee151c1cb86ff1fea31343508f2482df1b8c80586052865033e048816f05de033c0e3840f16a2117c27585310a961f7c3da87dd1e6e1f6c0b38f5d09fe254c5b18787088a420c34c81a5160e12f425c86bb06b20e648c085c510362d6a22fc4eb0a62152c3ef87b50fb6059c7ae84ff091241843498bc90d7a24e458386a10972053c4a990e9088a46045ad440f96a2103c5a293cb16c5103e2758b510a62152c3ef87b520c21a4c5e486bb160e2a3c5a285d114ed06867f4854e819f0bbc0b7809103f613ac2a2853b033e07645a885310a961f6c3ee87df13a63d740b3878d0f6a407c09f86c70ed60484032802b119223146eb812316c6103c22f8f7b09ee3eac34983590d7a1aec25c84b50d46171487e8b5b08560f5480d84a3019a033c1f781a10e3617b4364851888bf14c44e98dd716c62d14466874f054a4c22207d1b921b50bbe207816e855313ac31d416f812207ec275854508be071c24c84ff0c8e2cac298854b02de1f6c3ee87df1eba059c79b87b5165e1a642db82a902420d641778a670d7617342e286bd12720e5c25c86a5103618da323c49909fe13ac24490610d262cac298854b02de1f6c3ef814f1eba059c3da86bd12721a8425c86a521d218de4b18b93088a460224cc499165618dc594449989d641843498b2b0a62152c0b787df151e1ed453386bb0ba22ca222fc09103f6) (ReplayFast.packedGroup 6 0x17cc335862a9c4b0eec62647ef8b5217546c887ee8e8319642d7840b01a618cc3eb87409c47077c053804d0e21386e3e986329c0313e48054df3843216b41d1802f0b1622443f2860b25c537be12581f09bdb18146774dd9849617f26e8c24b2581262613d89889b8f085c2d6805325c9362e113903e8f431e843064cef9b1633c4677825519e936be6d78db904aa36d26e2c53d0a821c3a6ddc27d21c91c866dd825b0e4136ee6e4824d1bcd322e33b8c8a8ba716b42e94db1846a05c41844da9807e4ca26cec041240d366e01483e90ac136666cc8daf04b237126ccc253049e36d26cbc229257d36467c887e49b1f371c1298de49b17362c6e482531bcd362e12f82571b8936262738d81828248623d8c13f09e6172c226806d0f62258a309c58d1eca184a6bfc1d3010d35ee106875c9a470eac4b14c4b82824ae2559c141223d20d62648d22896b0c5425a475fa00a0dda3adc1cb156506be3af88350eb61ef4065862f035d200e25881648a93071c03c417f826a13e40bf4413a356104a289c803243d141627584310a0a4b4c0b387bd0fb620c42a485071f4d141627586a50a2614146254d65829606dc691c0e107a103be0db818b1fc103a62a19197238d03560db8ab309fa03542ad814b07a211fc07780e91faa062c7f64d1da1460572183d27b060d342622a83fe9a071c2c2ae41c5838a412267cd19122ad226e06186511135337e015808699b7052c624827b2221334699f814b189204cc09691d099971b9c3874cb7a03e50da657c33f1d15227688681808323062c0c881948fff22743ff9004994b18a48e74c9da1be100a3a7c1e903ca0baa2b0c5870e9d00162d785f1000908fe7c887771ebe158411f43b789a2131426c84cb0b6a08e41db85e4989b08dc2f240d7989a380410c80d6989b07ac10d80d6989306dc1e845d384024b842e94c27862a04fc5db4c178d4a1bba609ce8f07463292608c02f1a052f660158148828714fc0a14bd7865203cc37e85270a56109426c81b497a71a945e340ef829a03ba5e4d0d30a952f1e34c8e72973f3da42fc8cb704912e66240900f090501ee21d807a972b00cc5c9c5ef014a02fc5c5cf7504812e0624682b08363062c0d84b7d80ba4bea5bacb85148605245d04957920e05244ab4b399ef202fa590c3a325bd02a6054818b01e92c7e352909a963b173499a4b1b89fa074c9b047ed8fda3c6c77386571dd11fb67758ef10cba3bda38dc71b0fda363a58ac2c11c352c4615b83f6961b389c15d8ea0961308b47b346c988761b22101c02d04062f947874aa18b1a097496d470d839e1562347c4430a99157e386855e882f053c550923f01020ac42b8848d0d1e137429684170725234606188d09137115444d4afd837a414255ac32922212ace27e8558900720943ed44a38f1e128c4018fe7154712c48b6492586462492547c14d01063cea543cefb1c8209447454a6d88d229ba534c62f090d068627681a1065d29960de86b693fb487437e49f79f76444a4facfa5047d180e245848d0a42148c30149ed9ba635dc1618ddc93cb0f9c1d0835e93b7092c31549d98cb2102c22842bd85720af46dd49bb93b626ec4ec82c10566365a4edc9db13ca38fc15e8e1c93cb0ad41618e2293b735fc6c182b71b1127664dd8d91057636a24ddc2c5057e0ae475749b98026002c04b49a19a3a342412f825519f1266632c92fc93134fcc02c911101e90f0e1e185e8918b00bc46280749307029c64c80d30e7e1df2002c201000a09024bcc4fb0aad258e278904c92b711ac91e929f06ca45440988db1271d250607b806d283924fe18e926e927b11bc49e8199033a14a402283fe927b42346f7492582ae03cc489c18b03691b76475837706ea01142d192bd0db923be3838c4882f305f48fc817891d313e43ff81c7113a348a46fc3232221184e128861285a70b4c15548dd9af60ae46e848d991b223746c582b51c49237615f82b31b3123667208dab05723ac246bccc707463b9246ac03b0ec61e7c0f7860b06bd234e1ef842491a310b49b548cd87da3daa464c62f1049231698381ee916b4b641af48b189f204dc9d2468b8d160ab222bc3d908ae2e5244ec1c71be5226636586ff19952256026802901f201d2448c5870fca22361af879f0ed921be11a885182ea025a1d5c4b309760eaa1fbcea507ee3b0a424cc11182614b2423c543263520ce09992d6904f13ac2a7482582ce3f9c0d7482383920be483e481b807e07da3d4c611104a1fea0d9c18b03651d762df92048de31b2c38086de85a31aac168463b831606e40cc46378a6211142a6450f865a021a208c6b30df906be2098411097245ba071c0e3035d06ae28786eb105e20cc3d4875d0a2206aa287c5170a1e3d640d5441588721b243ed863b0c6d069e0d481a7097612f428a8517082a414c378480783a23f4a3e0c1bd1e2d1dae014858507da1d3e1d1835e8e37366c6ce82c11b011bee850924282bf057c0e4802b16691bde3288e568deb405476746ed966e18bc59946c982ce3d7443246378a9a153c28286368a3303343ed851882bf03dc2a2819f03b20c7c0af46c7a5860c0a35bc7011ff51a9e92a92f8835f070c0d7450b89c249920d2c4e10349014628580508c9313b483345fb89e645e224bd06b2079103e272925e860f46c437d415f8056)) (q (ReplayFast.packedGroup 6 0x3cb2062c54502922aec168870106220b740628c4b13550b461888147018a20ac62589b482cb01b42788cb702c906ae1898150834f02a403c8395034e11e41bf8a1f142628743ae84ef0d520e0c50c846d1442138c3858abb05a241144c781ab1029138e29c8079059a15744c78463028220a450d446d8e0215ec6fd438388f2287450f807924e24b543858701131e2aec1688a2086ff2b2429d847900f2151427780870e161efc56e855d24e20dfc0a386a9070626c44d789ad0b9620a46fd85e113690e0e35490e10522297a1bfc149155d0b460a086a9208a20547f3816709de0c4c3c282e5269618b450d837f1bf106ae7f3816708f2287450f8079205a13f4510855905ca118c50d41a781520b4427e855b205a01e40d389331206249c49a92610dde24c20d3c4fd0ab2109c2ad87bf157640b42a281ab14262c0c55c8ab7034e05245588455155d06ae27e855b0f7e2aec8168079072a06ac50f8a210eba13bc1898f4c835713f42ac855b0f7e2aec816807909c62b240a3853b0a8a13bc35482dd10ea2bcc22a8ae70702032c0d542dd8d5241147a480c485a302a44d482dd00f20e54278806d05a2287c50981410e3a457c35487230eba1c1c4778c19182a391450d42d185ba01e4036839505a2250464182351bbd0b4603c87070e020b4436e42dd80f21514499890311ee0e0c49384ef08da157438587070e022aec49886dd073a138c2e582dc88db04fc29d89330d5201e42368455126224bc2e59045070220543d3916b182a1c0449a42d185a22c0c3d88ab685a304fc8b582d08dbb2bd455c8935136a486c57945eb8d8e377a271c311062a2ae2054c0a909c515ee3658df089c745a456544179026206404b42e5870210cc31792a922c105f603685cb089a411440e881f1e8e1d4c69140a9815205f44d442dd8a2e20b20bec2e515760b740be42e5882e0b9403c839501521c2c9388291128224a220bc54502fa0b9405484e310ea01e420b870b1592052404387b11259105e1728079072a05f42a292bb082e2bb4570835b0dba37d2271c079072a067c32a8707221620fc14a8940882f052455f42e582fa074455d82dda1022b220becec9037a2852054c1cb232e28540e58079072a13f42ad87bf1576053c18a80a902fa0b74172817b002e003c4428d7f013505f60e5814f09fa06040be807d054d0b960e58079072a13f42ad8a610f7e2aec18a814f05ba05ec17284ef1e990b960e58887239a0a9a16ec1cb00f20e54530875b268217ac213814f09fa14f40908135054e35fc96a8e4b15da2b841ad87ad18c23c041bf82dd09b905f60e58079072a29840a784fd20fa05f40c0812100ca4bec6bf92d515e22bb42718ae0815313f40e5814f05f60604040817d025a04cc1038b1b0ab601e43ad853d0a8a324420b86b505ca21fc295845f0152115443b8f3d110e052443d40a98dce02a44208f3d0af62212420c5790ca621022bdc3950dce15ec891888110fa20dc3298d7090ff072c0cc4877910a052443c487595e2052456f484190fe38b220bc14f05f605f40968181164a105a41fc54512060e0c92389308f0b1a948348c168e8b073c04346efa2d61d12343c1410d52453c893871c8ccb0ca493c440f8d321aa4207460785f247ca168c74b12c506860a084ed0a9e0684167c7db0fbe1e0c80f82cf056a37a20d4c43b034d03265f292f480f301e47d180c90a8a29240d48ae30c0e29249658af31f460b4457141a9819201e43df8abb26a64cec9658fa30cca1a1c0d48a4905a11a1e50c814b222209ec1e846658eb6109c3328adf125a069c56d46658eb6109c2a2814915e224a457481a7862a069a303c14915e90e0e496814912650b469a98acb15922854560814b22220f4418788d08367052c62441a980f246645634079819201e43df8aba80f3032427e80790ab62b5203cc0c90eb6109c5248ad915ae21d443b8079142e052c07780d507a22b4422a80c3159e2c7c3178825102901e619680c90eb6109c5248ad915ae151403c8149062a24ac5668455159e069e31781af0196069a0a8cc4b0665032655e8eaf1d6205447d184fb15764cec9a989af11ee1564213883f108226b42a29047136626d40a486a50c5e263c377882f10621ed43c287bd21324a0480d86631f26477406180c9097612bc1c185c90c0e0f440d98157061e269c9e182d10d0e0b3a0a8ceb11f4613ec757854526764d4c2ac9047157e2b0455d8427125206a4445888915ea05245109197157205048788aef223e19940a841a983523b0c35286ab1d9d06a609f80cb062a06bc0d44ec39d8e1e3c31786ef10621ef494080c31d860cca767ca1f232e2ada377c6ef06262aac764d19714293b1e31781671fce191c412901b018612e43778ec3861e06cc50a4be597ca4b72758ceaf23323e8c56f8eb120a22872758c9b103fa2bc2757cabd09f64122613c381184d3a9e0658435070204fc8cd89629d4b492c35f45e18d963f047e99245098e439433685e08ebb287450f85cb142d0186030875c9d434894496843d12553a3e6e5905b1ba5158601785609cdb01c48674e55807a04ea725c04506ed35ee0dd831d02a10b8695f8f950dc90b7e16f82e11af52b760eb92768ac71b2c2b14ad395a610c456e4ad395a610ac5664e45870212fa717c0531ebe034439f87709c53) (q (ReplayFast.packedGroup 6 0x20fe2f892f51f0e090241bc02901fe01d20d3c0530146069a41ac3a319a520be1d18360905b19cc94244a3862a128a415c02f112120a62c988d4903713c443345eb807617aa403c4f31bd11f062c589e48f770434437455d8aba256a2bdc5310af5007600f801c86c7164c1b1420980ca30420acc15904111e9e192894887c7381407440af815e0f8a3c2d0dd01d10d4698f80e880a30d4402847578a7220a2272c51f16490eb627283ac8e3b13b492e46f389f24e9a157c4ed055d007600e92108d8713a43ab468789da42d2104c0850411192e18a86c286c700ec1b1463fa13e0ccc2848797200e490a179c20f05e517ae2c9864b03dd177e2ef926b1541177e01983eb01f602ea2afcfd309051466215897e83e307cc0f884798ace002c12444738b1a4b721d4c4cf0a590c1e200848306d2100a0fdc56921e90756194865101e60c1c5eb86f313f907168438e7482c7131c87240e983aa232c0e2816301d222bc3858709117622fc3178415052e20ea0eac1c50e06058a0e2c0e91186071404381cf010e00ac45d41c59146058c07488c3115e20ec0e288bb0872146420a8315062218b44658e571125071641d88a3038a211475388a70bd622fc0d487011195071627e85450292072c52488ab11963e640d488be82c707140b180e9118622bc45d9341029221144558f2d114e3a9c3a2883a838b058c07488c319be230c074802b0751058e07488c30abe058c83a816308e603a40cf88af003e006407a87bf114e20ec06580110032211404c847882c703a40cf88c3115e007c00c88bf03aa04842ef88a7207213bc21985cb03f6071407a883b019646740b18d54838b075c0e241fb9186177c07488bb03f607122efc0e9118612a42afc8bb03f60a5c1d444a989f6201a0e2c1c5117d07560ea88c3117603a40fd819c875303a40cf88af003e006407a883b0196355a0eac8bf1186201c0e884fb038b229c81c927282c7075442240e990b6211c36588c301d221140e288a310b60ea445d88470d8a06f427988af06a60d5446584a9099204f40ab855b11264af445f83131fc60484317882d105e1e142e2901f02c6229a254c85b075222ec46180e9108a232c42386c50f820c3c7d3882f0f6a0d4c27986a50d7a1a4c9978b1f116d071642d83a9038a22ea074c85b075222ec52480e885cb1eec41782e487a31aa40a087ce8753216c46184eb115e0d4c1aa855f108a0ea42ef80650c7e152c3ef83d10d261a1c45b84f7079a12a42e28fb68d0f21146eb88c287a3230c27588af0c7e152c3ef87b50a860d549e18f1f11261a840ab8fb107a118fe275835306ae18fa2efc4eb06a60d5c2ef863f8a0e14c429788ab116e403c4ea931d0d2622fc53488ca8bbf13ac1a98bc902423eac1e8cdd7116d0ea642288a7086247a43ef901f0f5e1ed41c084eb07a206e441d806d10ce0ea40ae8939092633e445b43d1886247a43ef901f0f6a1f6c275853706a6177c449815703623c5c1e888cb061e18fa2efc71d229e1a1c1d18c0e8abf216c46188af02964444624830f0186157c4538505263a232a2afc85b09fe06dc8cb87a688e713ec1a9801106aa00642af85df08e60f240eb81d5012d06be21d81ae8a23144488944b5a3d212d43ed47ad80d6040a2e8c7ad0b96174443547ad91c617344344163a30e058a3d3c5430296444419491c68ea713dc80545eb86a600441aa801909f6177c23985ea8e8321740a488e48e434ac48e08f148ddf05043d346dd908e06f49b946b782ae244a31fc0c30a0917ae04b83c88bc34d0c3e3932e8bbf0d4c1aa84fb08e6177a2bdc4e11e7115761a983572655144e99089a089c70fdc58a8b0c88f301b463c41c19eea4bfa074c4fd0382052c074446d89f21292209c23310350dfe3908dae863b148c28e84dc85a3081c15341c38d661c3a0d3c5ed0e81051e1318da8819f048406740e39b1e33ca06ac1412556408495b40c58242103a054c4370c5e144a03cc0c5028e02a486381c300f20c740d380d515e2220444180db01c62b7c83f849715d5035606a80e3838620d481540d583860c740d3807901c6431c1bf870b15760b4406a831315e90b461688aca86ff070c41a8fd2863b070c35b42d1a08a20540b38fe705ca2b0206acaf515e22ba47f98ae0815302a4062814705a206f438087070a7a01e418e84fd029615648e3837f15961c2c55d831309fa1564213814b00f20e5438081a70e0e3124061846d15e2221406a845515d20e04317841288db1c2c55d814b1892030c07784fd0ab2109c03c83950e0e11b44408aeb01aa2c7c22a881515ce059c7f3838122963f8a236c07909de172c03d80f315810dfe213814b072a069c41b8933126a24c406a8c49208a11540618815119224ba18ec70b00f21c0438389a915760dfc49442d181520b4406241c5838a132418e87c0870705040b242d1837a0b421bfc37f034e05f4563437f93662bd416ec14106260592168d0c10bd5069e35586a915e9051e0548aaa818b069c0e88a15034e02a40e789290396073c0628aab13522aec1888545028e052484082d1214e1c1c565863f1fea131c7ed8adb1d4e2b32168c54510ea2bcc3808f2d15aa01b47538f2911362b9a0a3c14715e2429c56b4147828e0c440b240c5957615145648149018a249c4d38aaf0f6242045568ab90e02) (ReplayFast.packedGroup 6 0x2a662e68fcd097a4e22546c14d030129a622081fe94c34efc2404a4b89d6275251dc6a521910d1e1a38de0943710940744a13886e20924f2c31309da0cbc4f28fd693db18bc96849e58a0e47ea4ead065119d26c6196874485d33eb47f142e785ce0ba471c825f1a0d0ba612d825d1a650b9e6a58e5104b23bba030c2e705d201824d7d031190d26b66638e4104363bd24d5c4ed1791269e8ed86bf0dc9268602785ad2511258e1d186d292b70d541ab841d01d111961aa835701d211948d14949a66e1b8249cc249015a0662499c6cd0d361b7a498cad315ca2b6c21e8ace8c73190c0748638925f15c435a93908bcf13e42f3492b829e2a32493cded1b91179e2fe8ea520150b5e36682d7266d16d62da85e682c7058c7e9492180da2822477c8f70331239695d9341027515a6490856911ca1ff447745698ad224866e98dcb1d1e0ad415b8d77230a377247bc52b251523be6e98db3057e35da472cdd31bba0b046d948e38a52431246ac8d51242110c48c48d5889e111454c45698ad227b47b8800d27d115a60218fdf0ad23e5a464c2c32785121e28384868bbf09742ef40ab815606d245bc1570646474a44dd32f1f8a1d52448c65725f922162c5803506bd220e4b78bb10196292a43bc5a104d236a41fd887690f72204393487784d21c4c7b6822d079d21762c4821b1e1d2146027821500e91da61278253183d1c7e2b293048da7086433a46d1814a0854127883e8ceb00a4a1445e58b3608b42f2460f8b3608b42f143d78da21b4c7fb83d68c071c6c7ef83f68b230fdc0b689ba899f16642cb900a8917003404d40e182ae03840da4479891e2e021fec37708f20dd2117c22f10f6319a118c175013908be1f4887683ef00fc1178850817708c40fb4037986e123424782b1186600dc60d8489056e498c62240378912123c61a80bb006e23446054037981a122c600803707fa30fc2678c2d042e16b402992910b21133e05d810d186a05d411a809d06860ff426584c111c601041e38525099e09d40da88e503b1122e3018c0d186a02ec0ba8c3b1106041402c83fd187e092c246848b0996133411a87bb013a003c1ca8bed04fe09dc2e18c2d042e17ac1f68f211881180e61a80bb00b2010446445218082266a218c589042e16b42ea43fd87fa302c42e82c518890ff605d848911aa30d205dc521099613045ef80bb0cea30f43078c0101fa23bc21885950b3231041fe8c3b07920f9c1d08964886302ec5ef8431042a30b42dc81e51106180c145871e8c0719dc3378602886323bc33a8c3d17be183c60080fd009a132c290841f186a02ec11b88b7005a164448d891f0ece10c4a13460f97be09dc6168215005a183a33acbdf005a19d413b8c2d042a183a33acc3511362f7c600804d01761a0461a8237116e00b4441824b0a42132c448871f181a16443b3872b0ed230ec4428395090a120c21285b30cea2c2a442c02d0a4a148426584cf00ee17ac0ad83e503b212040da827d08491da6340852109960eec2cc8e25090616cc212471f97be085461688b70a4613349bf870f188d02ee5ef888303d630fc05d83a5187a24ac13540bb987e02ec5ef802d043616443b487d50b1222dc61a8523099a1c7c62185a90baa195462383450e1e2fb444286fc8e3f30fc05d80f717be00b410d85910ece1cac45b8c350a4a133c38f8c01009a01dc606815b0686076413e81b48e3f30fc5ef802d0436183e2c887611f22249a05dcbdf005a086c2c887670e561cd445b8883049624bc61e860f188623dc339839517da1c7c1f280bb0146300408592308e3f0e5444884848c1f2f7c016821b0b221d9c3958769125e30f438f87611f22220c12589311256183c620493180ea01344938c00925f0e9447bc075009a013c6008277185923962aa8c468ceb165433a85e4916f2f7c0168c35116e23941098237044a164461f8c2d0ece013c39588f7187a0e9441b8bec91ef23dc623492b89120e541d18c3b07f623aa45bc02d0caa22dc620858d125630fc10d85910ed21f5462386710d06310c61e85a925e524ae260867f0d02155a472c8ef188e23dc47245919106092c2c848e597be00b4441824b11ca24ac2c8cf0f0b221624622885d187d24ae61e852109961d843b38f910e56249c600841f009a03f448d8921086601d2493c27f04ee310c97a8c2c91ef155460648ef851a220a472cbdf0996130410d8215187e30b42f485b922ba0f22441c883058230da471c48b091e079402e80250a4a148404b81050161235624788d182e23952464c7bb181920ae1d1882a9107311444186db188d22de2608679245d226e1a18c0c9107226c4418c3690bb1234244885c9137226c62248af8a4a066a44dcc35188e0d14620858d091a122434f85970b4630fc44d8c3b007630fc61a8a5f1e1e08d4112876117be3644616489b986a084c10d830917be05d4606489182223032443c03d02d604ea442c0f904f63002441c25b049a31023e1c4c127dd11461af87c308a1220639880b8834f03ec0d3487f80a6102c39fd2ef0ee21cfc069487d8d06121243dc3ed18bd21de1f58c6290eb112c2278baa90df1224296486b96ee2dec0158a3a90d313fc04a8fd090cf219c223844312d1219e4b2844f1751138e22093c087ef138c58683f689c72c44271485d8b2e1a7a420cb0b0909)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2c0cc852b173d0d7669d820303be049477a8cc700ce109c5d780ff074a0d7422183e90c1625ac7728f730b3e481c7e2819b148241ac2948a910212108414f91b286bb0e9407f8029175602e432d87331dfa1d947bb8d9b1dca3dcc2cf8e412366092c42e41df814a028c5d64125998e00a403385450b2a3a8c6c58e8b1cd2029402781251dda121423d810b01ee101c6b780d30e761cc44c6824b049e1c7c2f28e40824b16547518e8b198e019c07f8125088610f41f4896b1dca3dcc7208a41049e2a4414f8ad4824b331c07f85951b1639a40278ea31d1602940ef802900ce02e4399872f1eee1ca460681251dca3dcc47592071c822904835824f047e04246b74125998e0d341d0835d0e220d7c03a8073024a163c5208dab1dfe09a43e34203998e34ec0338efb181e080c5d88eec84073bec1f582031dea19741d28baa8407019c5d784271df6080c125825d04ae390474585e504e23da4813420387d6019c60780f70052030439987651eee1f047728f730b3239046c5858d04064b6a607c545090a3bb407f83eb181b25d42248964981704346f54c0187d60fa477d8d9d1dc92ec60888dea975b2b4c6b74ab79c82097455b4b9d87d60fb47768b4b877a3b92574c2771cd12b7613b8efd0da239a2520ccc71c8226b410a85951b1639a24cac2831add263605180f9016d16c64c6899480af16c402b820086630cc4520460b87d60fa460042d99c0e066a033c06715d2019c56e80670c1625341919111124a055c0c581b501ce03b44e680e918ba3b1445c8b4b16aa2d9c21790f11dda2d7423e923d09ee4e3c25288b7075e047c16c8fb08c172e74033860b05320a3c5d8827b1db62a645d64bb1852a0a640d990d0975b2e0c4ae8c0d15752e7603390cb0c152c6612582a68c17019c3058ae9837a37aa4f3d2cf175a10fc5de460b8c16279c56e80668c17182c0334add837237aa552c43f12e52a6656e8b688c17182c07981b3124a306a508c18b03a9279e2408eed13ce2f0c4c2842f1795279e2408eed12fa302a305c1bb1bd5080e10a8e6880cf019c5d88deb04ea182c5088203209630cc82e89e715322a945a18b4f16de309c5ac4aa588c23bb45528441169d2a9682e8b42953304fc0a490d916a1279e9a086ee931b279c4f5492192422654037898c9423412c4829341209641744c88a2b00da331c14a809c93bf1db43b192db1a75182e305909104e9248603589208c17182c13a46ef93a205244e3460ba682306a1f9cb1915490cc65c18149173909d66168a3280cf30445d88c0f13be019c1018deb039e0fcc3778b6b12a204fc5b78b4f062a111c76d8331203a09d43c885090a2a182c05a8eb48ddf27441f9c14916a21a9437789c6840736fc59a4067945230d40e78a35146e2ba44c884f300ce1a94482817d066a1af4515878f0d2644747f386df145e1b148ba40679d8a0b1c5a88911088e0cd43c887930f1a1ed480f8a99142208d411b82250452331c77a8e691c8243c4033806d00d217242e3911504061db430580b50f3e0d841f94c35a5764914a0d8ee515b72b6c5184c3392a22f644a349df98222ec46198c0e93af275c0a489de91f723fc0a488fa986745a460d4c2d969605245b34c1b86063b125d8cbb1181d30661278d3a982f09e47344c11a682303e6f58a3316ce2f645a54c0d816a34ea605c97309022ef421d8eec98033bec4758ee497db241418a895297cb42045b54bdf844e39a24aac95513852f5e51a8bd716d92f1e5e38b5097af0c545994275865609bc13e827b04ea0b1c7458efd1ade39a49808c98979325dc1ad896c978f0c545954bb183a237aa2e9c5850ba52ea66f68de69703092c37193370a252dee6928e27049e39da0c0cde7030236d21a3cd251c4e097475f42f38d6a0bca1a0c5f723e10cee71e8d37049e3a1a19cc341068e0cec19c43419ba63b141a08eb68a6f18bc29b495596f62454038895496f701b40358a788ddb1bb45964347868e3b6a592c24704d5104e2098cc69637158c56340ab8a8602aa318c32b1d9905de2d7820102ee18c2509c62f14252c563498fc692f718b48c646bd92f61af23c2c4f506a603a43c2900b0db63d524d2c06d00de2692101c215040505ce0b8817292b7256c95148918b0a2242417c587105d177e05185de905b042c41641638e02058a42ec02d10b922161f6888481c30c8c0704ae784d2365a3e0c02f0f810076009801c931313e45734941820a26223f7c3951281139610c87ee83fb056c0fe417382e613921e8c4f307a11c8627487209623029c7174b0b8b12371a06bc06501ad06460db819095e704ac5e34549865a1522577c6d5079d01ee2e6807a95db035c0ff46418a7e1ad432045638dfe158a575c35506ae286a1ebc6cb284645fc808438587ae0e1231fc3110c7d2ba619586a71db52b9e09b8f3e882f122420b4ae5813a331a2a6d013156110ae215928323821532571c52b25d12b7e18a8a3695bb0c4c580418184ba33c203ec14d00fa060256dca2b06b628b21edc40508020d9c1ed4ad384e23a2a568c45521f12b3e2cf83ca959b1b2c37e4abfa1ca186480b4ab7935a297a558c65101d23fda557c10f080927de18889f6955b44045b29101167e44042198b548ddf04fc7ec4537885a4a02286c5370d52172c21990450702205437781670a19) (ReplayFast.packedGroup 6 0x9c41368d6f1cd216bc2ea8eed0cb226642058e1b0fe9175611c868126290326720858d1dfa019c2ea8e8b01920f9413b8d6f0c2632622eac58d04da0326734821501911466977865f0171041e02c810684070f1410144318052028c43d8894840719b410143b58cd246ca152c681078a0a92092c12506bf111443a435d8a3225d2082c215020908fe414876c820b09b47344067847e3b941ae859f076a0d7c11f8ee5076a33ec77a8105077a3bb41ae859f072a34ec72080670496093c7148e8b1dfa09c432d8d6f04da2c2c7344067847e3b941da8cfb1dea04141de8eed00820d4c03385891a7600cc0ef84310e661d9478782171d8a39a40f2805d1e7a1eec0cc4431816e111405f43b5847e3b941da835d04d217f21dac23f1dca0d740828e411a76331c014859f072a10c41da80ff1dda19cc1dd85891de910c67208cc70496093c7148e8b1dfa17e41388ea3191635bc32a8ef5135a16242d48895250e17521dacd3b03be390401480b70e661cbc3b287290eee217477a83b51ade09dc4288e68876b19dc7518e8b1c8234ec44a8c99042a0ed21aec23f1dca04141ca8d3b1df60d741de8cfb173a10c42ccc22b1f1d11f605285ef1b5618440188f7e88633bd477d8eed0cba34ec72084311cd211f42394431842e10c494a8aa088fb0974019858501f6177c3058217076b305c77e435d9df6041411f8ee51a760d746ec823f1dca34ec082835d198e0e540338545076a3bb41dd8ef50b0a11f46b7882d1dfa195c2728e69043e3e3a23ec23f1dca169c0238d3b005204141ca898d0e661ca444a82131f2d0ed611f8ee51a7604141ae85a7008e331c014839501fe0fac06087330e523e5c109821f106e013c734435d9c8209746638029072a019c2a2835d1dda0eec77a89ad10ba1d9c39a898d1ade20b477e8657252d0d76720825d0b1a331c01480ff07d6182c0608efd0e661d947878213135a16643378f8c847f08fc23e835d1df60d862d0835f84d236a21aec23f08fa04141ca8d3b173a0d7477683c51dea374444287a30ff6162c033854506be22440518efd105a35ba1aec3610496095c6298e8b1dea09c46b780a306b90d8644287a30ff6162c1af8999014a028c77e89951d1508fe69d810508fa17ac77d8e4100ce15140ef823f0496093c74585f904e2322c6b78ef506ba3bb4087867b076a19d4240435d81f60d7211fcd3b020a11f42f58efb03be39042c9839500ce15141af83e91dda043c33d83b5078a120477a86751d1608fc77e85a906c21a1410b8ae88d0b17c45f381ee86c33bf42f8859303b634ec01a834d1ade109464c85290ef6066c7bb87eb02420d8434b87f6847f20b413c8d6f1cd2085c11f876103dd19d613282731e6a501a1afc03516720d7a2f5ce41006a0e545ce888504ba1e9439b81df017d11f623e85eb15ce3b122f5c47d198e34ec01a8105072a3bec2c583ed110a1e8c3d287f10e6e1cb42f5824b04ae3a2c1368e6916123bd410c85ad112a17546b7865705063bf22f5c98d017e35bc0528ad288fb331c69d8035020a0e54720859308fa3bec0ef85eb1dda19ec339824f1d1609c4751826d1ade165473480f91dea26b433a467383be019c2a286731dea21743b087670eee1cd44c68d6f105a09c477e92f11d1519ce33d81df00ce15142ca8ea31d1619cc05b87330eca4b7410a8cd51cd119ce07b80f9090235bc20c8adc8bd703fc1f492de88fb3904663803507da221412e85eb0f4a085439b8e69131a11ce13b8d6e8467092c8ed4107820e026a101c5b304661f8a092cc0d08864eba082cd3b024a080c08286770cf6077c77a8eed1b3a3b941ae80f7024a34ec10181050cf63bb460086771dea077c3358067006a0d741cf858701f610e41af8d6f174e1e9413886850e6e3a2c720824f017d04161018655024a34ec03385451df60414776810f0ce611f477e85ed0d0a39042398ee500821d7c04e82351d891a16115803f013a026c02f8059084a14a48e1819888e734ec4668213076d0a8e0ba81710339041677d8427180211cc07b82a3020a35bc05187111dea1a1413c8e6906ba3b947b98e41042e177a1aec39f06b91c463378cfb18a63bf47728e41006a162c12e860a88e730042138efb08e63bd4342871112ca0e7c7728f7300821d7c720809d04ba0a84496471181f609fc6b7460b81823df44cc447384720ede04e8deb02ea3b12101c1251a76019c2a282a51dda2ebc600820310ea3bec60681df021a04140ce8711007a39049038ee50b264b7c1cf8ef5047216547d483b708450a9608784848407049469d806707d621d46058c0c824b34ec09282031df60a6c152435d87d2161c96f42a5998e19ec77680ff0cee3bd41d2896507d23b947b989ad052a245a101c655198e019c2a282031dda1a043398ef51dfa0d74203847d01ee0a8c152810b1ade028c2398ee51ee62ada239c58507da2c821aec5ed1dea16a4663835d1dca3dcc72089ad04ba11cc70d876086bb17b42c283ed0f421daa101c0ff07d6080c14d896484070fac07f865500520e941d08ef51dca19bc7b98efd1c8217b412e858d0f5104966638d3b00ce151410181251dea0d7477684850222042c07b819d1ade0134305942d1dc9182e3888cc70746182a388c19d04d21f1c9aa460b998e34ec62d8c5d1c822904462824b049e)) (q (ReplayFast.packedGroup 6 0x121e31784868e73462c1ff409980be3cba02dc4f51032016c04c4245848a2a9a02dc05b00be3d0a243c4f30d4a2bcc34c84868e6f11bc2024733932e05244f9472989fa47ca38bc14916911c567b482490806159c8ec47118ace42f234bc95712c1192e59b864b25ee2892342c315120919d613e82ea8ce710ec066466f93ae264a336c66d00d601bc4f5466d92da01c447f460b91f623d21ccc399134513962c284e4847308e4305466986ba261232fcd61049e356a2fec5fd18d919666438c7b057232b2319c02f105d184e2178445171910a65d78bb5178610a45e54611831a14b2305cee7197a0e8c76e45ffa59a279a2fecca1049e321a2f7cd0f1a6631b44158d2e8bd73a0c1278e388bcb062c19545df802648ca26dc4db033916ce01b876917dd163671c8d33049e3a0a2bece331cfa093c69641059b3233c201ec03d0209157e3128abe8a33111453d44db8336062c0ec43c38786320205fd3e9008e461405f41778bda05da248c4db13b911f674092c51a6111ce365928a88db04246f343c58222379a1e1ccf101f2354a1dbc27b225505be241816f09090d8e6508cc104ae31b2033c57d06ae2ac40334355889a219a128c919151201b44cf423984723b7c1d28cba84730e7c1d08cbe828f051c77742039cfa38cc1288ed883df2aa476841df9ada339412e8d5a8383097469641479c72094474141279dd238dc12e8d30822b3aac71b82b91b4503060b681d8817b028c0934003817a000c06041058f9a025a05fd26308da0c22002c777000902860ba8de680cf0d5450d402d805a0414050836104d2331c5848ef500ce086460b4067805a0414050826916123bd41b08cc700ce0f9469d81df005209e4734804f017e0fec77680ff074a02e4a1d8074817f019c1f2802d020a02841348361198e2c2477a8279038239a2050c02d020a3904050821304f239a410b85ff1de902867208105005a019c1f280a1198e04547458d3b0066093c2c687330eca3c3c0f785891dca3bd411c83c11f510286720802d020a19ac03383e5014239a402781471dda04547458d3b049e163405f87331dea1ca42ca85b3106e0e546268ec4828f3904082806707ca0fec7728d3b0b260454745824f0b1a49ac96e410580ce0f9477d81051dea161469d82030786084c1b18cc7076e3bb4202865d0b4e3db40a39415049611f474543b7805a0d8c66383c30426019c77d8d3b07ca043c13f82731ade3a2c051825725fe1df439a8f6f006a2d2c1db43c3805a3bec0828ef51a7609e473485ad04f239a413f8d6f04e63a2c2f7825713e90d8e0828ef5014239a40338d3b00520f941b18d6f014603e405c87330e321f921b1c27f005907064158ee4820b3bec01680670cde16cc69d82030bca041401682731d16095c052806707ca00a40e0420380ce34ec77d83e51c82097408a8b951d150456139802c820b331c10183c10809028613c802d80ce0f9477e80a1005a0d8466381051dea045473482191a76077c014882b25ea3b943b683fb0e623bb407f80b8824f00a407c8518822b041477a80a1005a0d84663826900ce0f9410f8f6d1a763b9446b81df0b0e4b7c07c8472820b02840168269161100b6720802d020a35bc1388862820b39040828ef5078a39a410b81db01423bf403383e500a64bbc3b687310f3e34ec0ef8033078602e407d8eed1bd60fec772834d06c61c542488115024e221c6d543c59c8200b4136886287873bd403383e5198e26b407c8431074a235c1fd8eec820b00b4720810510c500ee2c9803b042a013c1d0888d25d5041603380a11c8217ac66a8e690cee3bf41f282711ade014c69d81df0066041405c87330e5e1c6439c92ef01a6084c7628215080e102c6638eed021e0f1498183c30686157a082c67701f203ec6638eed04724c52064c04d01fa034a016ce41005a3a2c77e85f100ce0f9406440bf80ce0f9442e80bf0ecd00b6720802d1dea162477e82711ade09b4734821713be4bba016ce411dfa019c1f2802d0bbd032669d81df019102fe39a858d1a7500b60508e411dfa019c1f282711ade00b41368e6900a63b1469d81df006602fc399872f0e72041477283fb1dda102c07d80d2820b3ddc0ed834d06c61c5c2488115024e23446d5402d9c8217ac1388d6f1dfa331c0168d3b131a1ccc38c810514be4bbc5ef45eb81423bf403383e5049609942efcd3b1d16077c2f880c997161632050c0a10bbe092c9608efb019239022efc0a104963bf477d85df0bd63a2c12b8d3a89cb0e9427245eb998e019c1f2826d1cd22c2477a82191a7600a41388d6f01f2028c28c45df9c820284209cefb0193097469d40a19dfa3bec2f6806707ca032477a85a90cae22443fa87f90eee1f4c7bb84130bbe331c115803f0bd63a2c64c92f10c6635bc0508407128117ae115814704c616942d38eff1dca3e845548daa8bbf3bf403383e511221fec39a87f51f22177c3f28e688bbf019c1f2826d1d1634ec0528029017d104e77e806707ca22443fa87771f2239042098e8b193235bc13b8e69042e00122c6c0331f69104e03383e511221fe43b28e4104da39a410b8aa11a75032677d80c9082634ec03383e50052163411682631ecd032677d806707ca390469d8033019216365c98e8a8383070405f40c980ce3bf477d80c9198e39042c685ed07ca) (ReplayFast.packedGroup 6 0x1b0c5784339a53e0ac403c8a17226e287c6fb8a1c862f01e43a5901f1eba1f7c2a58509226e3c7431d807910aa28742ae86c3142d0ac60e6805515722bd455d80790562375c56142b180aa01e415889350c761e1c51042b180aa01e49578ad909ee40ec559882e839b015418f8aca82f30504881405595920ac45618391026a0c5c03c805515763acc4d4405582f20e4419682b1158604d4090831700f226a435284eb0a6a04fc46d8649203e1c8c18685090a061f7c41084bf0f1620dc41386c10b560154204839b069d05e61c882b1158604d40bc8deb0e12374c19c8317039a18f449489a9158e0bdc3f88a5e87e7128c4004391833a05e60bc8a1500f200ac56441cd839a0c5a1b9d06b0ffd073603c81cd0663337c56441cd839a4f42179c5e71ae50736179831700f200ac1588ac3026a26cc17981cd15760c5c18a833085e70ac4561813505e60c5c4d9833d852e021a179c31705e60cc609082af00f10c5e0bc8a1485e705e450a887105622b0c09a8315062e2aec4d48aab027e21cc1588ac3092e0a448e58a5f15924f7455e41798c7605e41588ac301de26a20bcc17905622b0c43881bb031624fc0748d7a82f301e427682b115862aec56486a502f20c3c189892910e621c45558157124a244c56080ed01ce10e42a787df0f6a1ebc80f8f1f0eca1a4c179417995922aec352807909da0ac456190b705520cbc78f869310e621c40bc8aab02ae24941918ac11226030c07680e70a0a0bce8ad8abc85e31a9483642db89c214bc161d0650a950ac603c90ef15910a9e270922c819f397406788d880f301e4562420f887213b441290fe841748f436a8fb081b7036c24b41d382421a1a0bcc14105860adc9148de882ab2a1c0aa8e5b04aa38620aac24d04b63a7a09bc43b086a2de2058cc0701f62fca04dc09b091213e40a7889117a9026e2b880d701360ac400a81368137053c35a8fdd02f2082c10780d702aa0a9c04d91f70641026e105820f02f2055413d826f0aea15c42b282a70c72074c16d886709f212240a786410d6a035c289807914be02c4341867f0b860e4404d8aed1262047e44b91e1033502c635a85750ae6035c0a784f90dc2394c293831d023e02c47c4415583a60b6c10586b501ae0a3c13e85e902aa170a16fce71042a33620e9c6b5029e074a0bcc20b041e1ad42b880d7029e13e417c82f1067a0b7c303887b02f10bc617c814f05e50b7e19e8fdf02f1082e27c857105f61ad40a7820b05e23f7c54185750ae6035c7c0420f829e15d42b988e883a7083c1784155872204de2ba8573026a3e0206bc1d3029e122427c88910d6a13742de864102aa003c008924b026e0dcc253869b01ae0cc44c48f4b1032003416f828f1ea607fc274826b0db63a647278e6f1e1a1b446a442df851a035a0e9c4f9001e0044925813706e6129c34d82df01ad055606b8137094e1a6c1b9814f11623d2c4c48011001e074c1f9815483a7122427c814f001e0044925813706e6129c34d889101ae0cc44588f4b1312003432081d30c3e16d20e9c47b03a611fa2dac26b09d309bc49743f38222155443e43318b7e0b7e2c18f211649035e09b83731e9612240a784f910ee0bec44885b51162492c40c89890022003c0e5908511d214a41988a5f01ae3a8456240d785f60be415380d70d0619ec9f140d783fe035c16f827722890cc609b84a70d363d2c4c490851eae13e40a7800f002223a443b82fb267e22c40e58373091222442da869305f2492c40c82a70ac60fcc198830b135a1b6c28982e704da07b48188658866321ac198876909d223142988796918b28f40158b868f2f152c3ef87b5242a2cd21f9c3f30f2e29ec5428bd9140d1e5e1858335118a1e5c25890070a9614c448c85471511231619a8797200e1af4491863715351af627586bc87d733fc71d83eb1c6d224628f9084911b2234670825f1ab9223612d825919d11f363e6825b04b233d23e6cced04be36e218cc3190f99221e6cc8cf690ef13e443b41059b324b24082488584e609c4575487b96fa0bc243bc13716450d561a9900d01d104961aa812512d22a944c242ad8d1640dc15648758c524a2c47b819b231e1b943668d111f65055686b815490cf13e47c7924b27d238023fdc7fb16d50d7e279909486ab0d7c1aa8bb508822f0a431c149137921461fb8fff0e35021604293ea825f0204546411f825e047a41bc13f1e4e1a1a417cf1116a120b62988b26905314c42978b48900f04ac4d547fba4922db23fcc8fd16991fd67ff8d7905551fc63528b1c8e671ccc50143f387e6282a3f7d3a90d0d1f2e3e587de857338cc15c8ea88fd72324176c141100e406417640e581d20394033448b802a122a033c56b00cd1f8e19f8ec48d0b1bfc6f5461188722e3a080c42f020117fe3428942886303e421842e986260ba2214c5ff08510d5607b8354891f123c3084029805226321b9c69d06e50f6e99683da8fa708644d047cd85f624aa3ddc15b0fdd10ae298842a8f5321dc78447a384d2238a3d0c0f301d247423b5c4f715650dce1b984aa80a301441f744a3862a128a3b4ca4500562e92251c78f09463d747f385090a0e4c923b3c32722211d960368cf88e870c9c35b4101819603343a180b502011d86278853302560d6c7a891048ddf1bbc4c846a7852a0c22325c6a70c95))) (q (q (ReplayFast.packedGroup 6 0x7a434f88b311821a6482b802b057a373a054c14f05e900860548021001e231c0e68858815322f4010800f118e038444781a1108606cc07780c301e622cc05488ac83430c4c3558545034218ec0d840e18042231c0c588bd001e038446f884281c3055c0708323124a20e448988ad018618bc10741e5a142233a0ddc6db013d00860dd800f11821b2c3738097117a079442c802104d6199441c426b8d5213ac52588cf061e410c3ef9111114a1dac42141e599be20e4525863f061e223c208862d0ca2105445641bb918215fc2b6869f0dce003c45981bb10b2471401041bb83c607a40158c588043231c010888e801f003c45c40218d6607940f4832702ae0bd2007c26b0de21c040dd81cf225a29242bf856d001e1a7c8b188430cf622f446088390f6205244528f2d1151003e135870110b200840078191037a2392135c09704d62282144c67b013d09ae45c8afd10b222e4463826b05121c1c9a0884284d7231c1358289a1022302135c8b904d61d6c421426b84d620e4088850f118109ae46388b904d6214c42781a9109a052422a884a84d715fc0f1856d03d2072c62c8d73026a1a7a0eec28900a9025e04b81e703c6007e19f8337003d06ee2bf856d25761a7a0d8c8391172113c45e409785320a2c02a81e3012e06c4129824d1a1a0d1467e41b1851601540f381e303d206ec0d88e08837722f40f381e303ca15d42b682b31c16383c6fe82c9111e0bdc43088c10bc61734709409783760a2c02a81e3001e079400b8297052220e443081ed1c6637fc164888f0e9e0be4421809700d6321a0ddc1e9051601540f18e1d036307b41488860832306f489940e98f26407c3c78fe71eba436c55190b481cb1ff47c58fde80cf09647094023802206640ce81331e79007e14580551c621f8c1268e7a8033067409a84eb2786205c79b81210a161fcc5184011832200441a881b08023064414b856b0022064414581f90032008c00f930b00aa055403383530ad600440c8828b03f20064011801f26160154074853f06ae039436d86d7095621bc0afc1930209039607280190046007c008819105164c2c0d880e903060a440af41918322228a072c19101ca228a0c8c8c300ce064445d87850dba22ac0a4885a8323064419688c31076337c31d885a8323230c03380e906a60d5c0c88693037607744538fab02424f2429888ab08a60ffa0eec8c30a8e1f2c40d41bb80ce0d4c19088448323019c1a98321108a019c1a984ab02421d4c453854700da434a033c06711960644451828d0376151407488c3029222ac84084550eb621120ddc1bb10b6019c4658191114622ec0e6c31509460cca0aac15506920dfa0c8c1cd03760064011801f00220a2c98581b106a603a479580550ad60a440c181f502be0d24082415f832200442b5828b03ea495c02a832d005a221c33385d111c220f40af8a0c83630a2c2bc856b03620a6431541b1851600442b581b0839b0a5c0e641b1852207d40d841cd86aa06ec0e681cf03ba230c66f885a839b0d540dd8067039a09ac16681dd051a337c461428d8376216a135c46507c61c3a0e6c499033906ee4239051251a06dc24c40e5831606ec07440678b02039418f81cd263a1b2c13586ff0b0222ec033898110b6228c45f883b0c7e224a135c0e90b0219441db806683bb1d0447841cd953a1bc20e2c28d00a906ee0dd893e8363221404f419181d20d4c1ab8d08819f072c5ed409f84d6144c02a40798a82502202ac1c512520154565807903ba202c5618f190fba3cdc04f81c700f20c6c38188330fea269c067409f839a027c02a8191056226d20c8c2cb00aa064444481b110a90b2e02a888b263a215a0c8c19100f20b2c5618f190fba3cdc4068121060a287a165c1c70c7641ac42b88550ffd0ac6332898e83c3071c1b941c5813e07140f089a903631b2c03c81b701de4cfc0d88ac30242117c3fa8c290fed07860e2809f00aa222c4448cd11369071650a81dd038a01e45558ac90d5200ac8418ac30fea04d417941c583ba071456486cb06362aec0f091af158d078603c84eb089e233c52587e1061e4264208862d26be477452f41dd813e26a20b0c1d90331027e0b0809f15760c6c0e2c0551595027e04f813f038a078204fc0551596058404f8327142907160b0807900aa0c3c0e28acb0d6607744948acd0c5a194420a8ac083bb071419681cd866201e20e2c30f013f28540b080551596027c49481cd0fbe407c3da815b065a01e42a286b303ba2b1c22786cb09b62b2456681210bf618b434981c483bb015444c8aca839b21cc4388055159601e478c8f1316362b0a0b0c1cd15762aac0ee8161062228520b0c1cd0562058455581dd157601e427682cb10aa215c48190eb13aa2872165c14103c301e42768805066507761588aab02c2432c0a0807912522b1c564881b1e26375c55e87df0ed62b0a0b0caab00f213b46c08160832f07740f082ca82c30504158807909da2b0c18b8339031606e40cb812102c2407c3ef854b0a624c7443c80da86730ce45618317056201e4276885510ae2864298854b0fbe1ed42b18a1f229e2acc27b875c86732b0c03c81cd15760c44157812119be0c5c57093b30fb63d748dc8f1c862f0ac40e68abb00f213b418b8de902424a7c0cd819d030a062c19c802b1e3a3d743ed913715ae) (ReplayFast.packedGroup 6 0x15de2308643247515be0e5935887b7079c2b785770bf20f6a353c679013d02661ec80988d1b010c11984048a07140c20245138802143c2894685873e0e94651824d191119a60e7893c8ccf066c33c91e089170efc245895a8cb324440fe898a8c9f01bc534439988c2190c138870724750946490825102920e62324ca9514122a4c840899c8c8b29e42208a7a8bb317648c6464189561012308c3a10861161e59a8b31005628a2261c0530e7d026639c8059013111461cf80350b0e0fa422844a98a8612a2251c02b12c111ee3468fde8697130c26a817a83671acc17a4195831606cc0db80ed01ce065218cc2fd0c22257a17ec2fd171a10ec4ae42fd889e10dc4ac42f996ca45cc5c2419586720652166c29303e90b0e2c383a30fa50ab67498d43049e392214bc359034b3f240d2428789562b420ebc1d7003e2ccc5b689cf1d662daa0ebc297129d033e3fc8b6a803f033c0eb801f00320a1c3fd8b02850f033c17c81c9063215a200fc0cf039223b406781d703920a1c00f834a850f0ab458182fd03de2364090813516d6103c5af401f852209bc170801e819f2ccc14384a3033e0b0c0e5935917ae1d6c2138545010e13f45b58b6d16be052458f8b4d102a033c0668b5685871c3c143408b82d60204045833080fb01f41664287a68200b45b2828708f60a1c5b58b4d0a620b0c077933f02422db45e98b5e85872f5c29884eb058511ee5c288fd17410a1e31c826586162cca125c2870c0e099203cc24b00f10916125847a80ab091402a463da04a0152232c46500a918e643a805485170a2c02a462b84961c52314c24b127111ce23980548c4f092c80045e78496179a1dac24b0769189657180548823104402a462184961c7a16bc24b05ad178612585e08c3f1e8c02a461991de0152303c24b173d0ff612583fc8bbf092ca0341f1849607c2168c24b05a117761258aa88ba3092c64545cd849646ca2dfc24b1c5116f61258da88b6b329402a45ab84962c222c1c24b1f291606125933688af115c02a445f8496117a2bfc24b0d7d15e65c480548aeb193c02a45738496376a2b6c24b24d915ae125940286bb0d7402a456584964e022b1c24b2615157e12592be8a9f092c3e341bf849606fa29ac24b1ed9143e1258f688a0f092c7b1431b86360152282c61900a909a6134805483f3092c0fc426384c60152132c26500a9091e123805483e7092c0f941f5849607d2150c2a100a90a3e14780548a07188402a424984960922274c62700a913063128054853f0a7c02a44bf8d720152255c62900a912a60ab8bd488ab344434e932e81b303644ad4087929e2d940e781d716d641440438a3483af2d940e881d7051601543df870b095211544c38a01177201b43dd8c830bbe11ec115888688ab2d940eb81d10e16340c82884a90f7e253c4e78b41146a05247538b4d08aa2d5a253c1d91ba9052e43680548033006446f84ab00321fcc5d08b030d52444418780ef172e426c34c88151fce052c52481911746048437585071ce5052e00c84ab0fe62e8458186a901de2e5c84d881f200e052c0db8b9b081e487c0908d6526de289a00cc4ab148600643858a58803312ac52181c90e06297452d84bf160600643498699094d12fe4118a5725ae048434c8d748957128c55a8a34894f418452b44a3894629740d988f3267e04cc09687a089470cb4373870f146a06cc0c880e701da003c19c449993d22eec5bc8bb92102291a24bccc71956094c63a447ba80e2522170c28b00aa0b8495f81f1069233ba0f7c28b03dd01e6554819c800b3e440024011802201e206dc01101b51196008875088a7004463f443380224ad2209c0110de90f5e00883d6882300442af4409802222da1f1c01123a50e160088384876f0044866439b8022158a1c8c0111139036600880d886ff00445d94373802243aa1aec01128190d5e008910c86ab00449c741538022054a1a9c01122f50d460088496869f00442ee43458022191219fc01121ad0ce60088fd4866f004480b433180223e02191c0111e790c7e0088f228637004479043178022160a012c01100490bde1a292c683af075c179c53d05160154824870b098206740cc852b2052394c3e38b9f02090b3600891e283c300440f041b1836239441268e9a8363096c12a8e12824f06c409342cb9dce097c6a241b18362096c12f8d04807700ec73042bd84b6097c67e42b184e6027a094c12916ee2e342198b9a851b385c12c8d1e841f083c135c26b049a3062135ce4104a634320f4c1e91c82343412f8e5a83d3104c12d81e8841f0cfc14580551a42386412c8cae83d309646a841b19c9a09646a341818f9a0602070c28b01c106866118c250a59038614881f0812f038404b81a1085e10e45e141a18cd203864be80e1086e10ec4b940e192fa25c42278bbc812f2f2c1ae8445177d008630f8054801f025c45081b111821a9404b800f004203840d080550616056c0f181e90d7a1a9c58641b1801e00840d08055061606c44608859118e00ac34241b18342015418580e102b6008404b88c70dfe226460d41a1851e0082070c0e10afe078c2b681e90342217c42981b701de494a0d0c0e10042068486588588343003c07088591086231c07786a5210622ca070c00f01c2078c0f48843118204d40158d7281c3003c2bf81e30ada)) (q (ReplayFast.packedGroup 6 0x3b322ecc25f1a4d148e4aa8cb883ff02744aa81fe8a3314bc40344e38a322a02054c30101520c22266c9af0436085c64b44339c06394410c8c8e87df0fbc219825704be39da219cd1304aa138a1f7ce791a52094c75f41d583aa0ca436585410dc6181473a862d159a27f426686ad0d62039c296843325390cee841894a845f08bc5fa8bfb07ce2fda133c8af04ce15cc1344267915e148c13386e303ba4612133c8af0a9e099a01cc34d007218cc711879c84cf148c37141c986761b6c13386170516072412485d885e30bc412983ee8c1709345f441c984ce0cec36c818f07ba00740cc81c90d1221bc19d86db17fa0a2a2c6c60b1c1e09642c6433b80f2441a133c28b0b6217e403c829904ce18a41a1833a8c574a340cd85250c0d18961ad82591ab1182e2be82530b191766963828a8b6301e414582910b61174e2e9824f04a6360a2e9cd8d04b235f22d8c2e1258d16362be8d17049a340219dcec51a560964718428d86760a34129824d1a1515de646824d194d15d621c8a4c8287050c9df42f185e234922a8ca8f067114ce7218d3f04b23b621eac65d0cb60f52271cebf04ae3492259c19d26e6153c371434991aa2d9454b8447123d01e61488349051601e425984c58b42010a259c07906920a2c2588349020a0a2a021c04303e912c62fc862880f312c4148834900f20a2a021c043033912c61a481810515094626284c900c5080e1288202895f351c1298e9688c3197c1ad4347812e212215ec2bd1a36097c74d42bd84aa094c6a541b1857a0d1a033c58d00ce094c0d843ef9c16344c12c8e7687ab353c77b82591cb10ec623f8f53024d0d6e6718ce1049a33920d8c24d1a0d051e0d88146857b0af469482591c550cb612a8d5085e3344c1268cfc85bb0414303818080cf019c68d41df911a077a161c57303390ab66f781f3001a0ec2128c25104aa093472142519c1e096c74641ef862a45ac84741b98a621a3a0bccd1d0665051609f8315066641e43c787930a2e3f9c80f88030dd502fe17080be820308a40f740eb805e0b0a074c1cb0045036e2738178819b06e406d405581d60152037c3230a5901862ef862a80bf0a2c312405b862a040200bc0610e0e417457e8a2b00c21c1c9a08afd13220184074806f0e0e417457e92390a7a01b4066805b2836005c2ba86e115b63194667860706c20ab200bc70720ba48e403780e900da033402d941b00c2412c57e93410a561b340a2801715b6333a00bd155002e017c1db866b0bb1051636786cd0a56149c291941b00da4d0429e86e515b6333c6fa9155002a005c02f8059028a154440986b5062e169470a8f7111b10516783841f086a1104526405ba0ba4d048259239091224cc22a889b001e051435a805b198e31d412886d919ba097c15042518a7a15d43708607092d05161db833f0dc103360748afd00c20b745114061819a018407483150e0e417491c814521022d640808b4e828b0084372869327b62d645a78c271685033603080e90e0e417491c854508c21ee4a0d80cd24ea2d0a066c06d019a2d3c2718b60819b04fc18a8ed520dd0186074870720ba2bf49a092390a8a033403084610f72506c4e3814908824f044ff40cda47215142d840618e0e41749a0923900c2115444d8693019a1ae44f840cd8a8a052412840618e0e41749a092390a8a506c030871713fd018691c8707268203a418a84af00c250fc18a89f113de032c9c5814480c3151491c870726820cb4258806f01d20c5425782130aae109c03089f113de03340a2c81505e101862ab842720ba4d0432a853d0a8a0524299835b13f231947818381019a0f545db80610f561ecc1f781451cd6174c1d344b190c62702257d05d268248e426f84b3095e155c2308577096213bc1284577a0ba13cc2788b42865b1c1c163831515fa4d04373832d060618c2258c9e1176e278a128d34113a103a6383905d20962bf491c854501d224244b2814912d903a638380e920ba412c57e923904a2252c22a889b0d2625449ed890484a31c1c82580e924720944840876112ed0946383923901d2412c57e890b279e243a074d04b15fa4d0491c85450c1501be383904b15fa4d0491c854501d2182c12880e90e0e4d0491c854500de267c0a489a280df03a4383905d15fa4d0491c8545096201bc2d844b184a20c54074870726824174825809d199209ec63c80cb0aee2722128c0e90e0e4d040b2cafd132103a6383904b15fa4d0482e80e902ca1af4185828e82cb4d0482e904b013a2bf41968909120201c41848cb881d31c1c82592390a8a059407489190292248a074c3150e0e4174825908104a2436c0c28333276a03a2128c13f0eb2407c736896c82cb0c54128816501963ee404842518e0e4d0482e904b013a2bf491c854508c2458c25886430cda094466b86e7210219242208a9a8cdb0c54383806b199209ec2bb4643813a252c84089231792506c3368cce89631c1c230916326824174825809d15fa48e4258890b1212252c480941b283d12c638384610aae13141cc934120ba412c04e8afd1242190c20e8527092e15d20b2c70720ba412c57e9341051e1b0418a813f0962246c0b28a8a896304fc18a833320f21e3c3c985171fce407c3758e6d096242c44b346c1921a0c2c35e46bf851e19ec0f446bd92422b9235cd3db138d) (q (ReplayFast.packedGroup 6 0x14d477083e90c2100e601c8153865a330201cc1c5007216ac7774039842611b46b682191d7e39941368e850072071208bc3c51dd100e629a85830bba3b8477c8da7092600e408b81531d590ea62058b5687230f9405c438f94de06721abcf731e120b0c7d8434b9dde03ac6ec8ee0865b04346f3416994a642045e7412594562d0c5a28eb3138904560b4811481b310a406c8124863b00b418e8e9f04be348218ec25306590c66124800b03f10c5e24491e521560d2c27c835709b90bf619b84dc85e7111c2228b64836b150c0c583a903690b562f9854d0ca50b0e26391f483a300540e882f284ab11f4257825f04aa3462160c69b0d3a0c5a15dc67d09050ade651825718dd0ace2768500855b13b424a428186320bf45b24269846a02fa110c4eb1f7e151a106c489137d080e33f8237163106ce19381b283970cdc37e41b382ae06ca0ddc079287905ce33f8b1282d305a46ca82bf1c4105a615a82b31b0d054e16a8221055904ce2ce86db070a0cdc6dd410784424612074c15305e902fe0ff8b1881533a241278d3880c3373434f89db0959005600a81c5039614f40cc819d26e6149422f82dc802b01f427e81cb0ab61d6c29e8061001e02a49c384ab033206740748525026605a400a84dd06ba077418040a9839613f42ad807d00c2292458c82c319b60bec0cc818f0bca177c32580638b1a15f2030c1cb281601f4030800f0602018c10680e880c715bc27e81cb0ab601843ad807d0602053c0549387033a003c099812d11a20ce40319333002a29bc64e40a98396018403e827b04ee09c4083838f01ca02a43578199013e02fc86a412f825e321c64982b7190904be0978cb1058232b2097c2b305763312083c061060201f2030c07d14920bec114806119b6077413d82710c96080a030c07d001e08a41128235020e07740e590ab026613642b784fd0ab61d6c0cc80e9013e063c00a933300c1041e03e800f044a08d49bd80e880fb003c07484fd0396156c007838f00fa06ec1f0813314921d6c009814d025e2a3c00a8391163211fc5be8107050209a40b942818dc6039429386cd063a109433a828087c3003c011812f163212aca0541bb8396003c1c7856f26821b6c9c383390aa206ec5078c9c8377072c007838f09fa156c03e83e1270e15443ad81330722041c19c801508fe06ec13990df084906ee1f0838f02664fa40dd934087c3003c0e584fd025e03a20b9c3f7071e072c3fa847b0e5205cc0cc438f8396067200ac015071e1b5423f4137826e2e3c2268b72876f1b8c36f83b70e1d0e6622993e500490a8e09e83e2853703b4073835509b50a6612481c4852b1c04896428f8a4e10820ffc295051e02742af8295051e07fc04e425b831610220ffc5830bba2c3a0f8c30b0b0d051e2ff8952813b051c2de826f013a3cc438284c70d7e155a04ec1471b5a051c14d8afd2472151414c809d11f21a5c00b865916a102760a385bd073209c414d8afd24720a3c14c829503e2005c5a880b5013a10bc5e88a5503fa27ea04ec43307c24174441809d134a31d20f8c1470b7a0e64138829b15fa48e41478299052a07c4219905d03fe02744aa867b03be0a8c05a825b1a7510ce3418679024d0f860ef867b19cd07c60a385bd073209c414d8afd247215141478299052a07c482e86790cde077c151842f147e07f45c842a396fe032c51e41f1884e027425381f10c9e10d45bf41f196e210bc5b94147851e051c29941c183b204120a3c1f1054619ec0a381c1051e0fac14c829b04e609c433d83e10bf20a3c30e86290866184c4ae84a3120d10ce4628b8287d7185477642a3828e148a12dcc7304b631a20a3c26d04e209cc0f881c105360a3c14c86830cf219fc09383e10bb2077c173845d03620a8c266879b028e102c219895904be03f463441f183160fac353827103e10fae147818b07d607c20e0c28f038219e41f5861b051e070433c83eb0cf619ac14d8299052a0f841858d3b1c823bf47768d6f01f607b4205891a87c3003c1f043eb84e24b1a1f0c421084614a486f838f033640240ec41c185360a3c14c809f03ce09cc137827103d21a0c09381c12542108421185d90a520f841c7833903350706147809f03d209c414d8299084e186c2ec81c123c2199c0cc816d0361070604f82710c360a3c0ef829b038206041f586310aea293a318c0cb168d0fae4b9890b005625da0e0c09f051e0a6c137827104da186c21381c103d219fc17381df0caa1bfc18583eb17da02d42208b0b1a1d186e0c581f1a21207c230ace4f04b235222ecc1d9030116f614785338d4e4b1a0f8c299052a0c040f842df98d6094c64f414784b6051c13682df0436085c64d414784b609340f58147043632a2271c271013d117614d8299052a2a0448a84390896138c53e845d14f1148e0f4828e838314cc0e0825f04b634020e0c1c11c65129e322891483e3003c0f88679094e148c14742f185e22dea291c30b1d8907c6291828f052a07c41f7452383620a3a253c5d9094e2bf414d828f05320a5431886790cee19ec30d86150a4616f44dc8249281d148e29183cb0a6a503c137827112261324871463185320a3c14d82950362177426d44a78bb20dcc14d8299052a192c1958631214e129a318c09d12aa32d22ecc28f0532336c1b9864b06563adc2ec8ecb0cf2) (ReplayFast.packedGroup 6 0xde963814a801b027c30e804b007e1c3c01b804b016e052c10180bf013e1b6c3118053001e1d54006808f033a0cc41bd85530109003601f814b013e1b6c01b89bb009602dc101806700a63844134861d001a01241b4826903220b4c0318bd7028e196c226828d04fe029c1858b28806f012c05b814b0406019c0298e11006e027c30e80bf044a084c13486d70db600fc00783e50176032405e80b90012002c02283ff07960f4c1ec90df01a22bf42a9830301ea02842b88fdf025e0e9424c865b051a09f40318147014e0c2c09b40d187963844140830b066a17f411c85ef0f1e03fc218816712de25ac4b389ed12d1032600a870e8173052c01b809f0dae1b6c30e8053009600fc09d80b9093e02f47cf818b032615640e040bd8a8614f40e040bb809602dc0a5820300ce014c7088037017e0894134809f0dae1b6c311861d007e003c00d800d031a046408d880f183a04bc7cf83a5079602ec146865b168102ee13e827f05aa018c48985bb01d2192a05cd32f0e1d02de178814a814f17f407e846080a71a0c0a58053014b155408240a18c2e0c7c1c986530d5e1a44171824a80a7012c01f870e806f00dc2d982530c15012e0a5815502960bdc0e4403f807e08440a58703041d00fe01f8105029500fe029803f0096052a029c03f001e027c30b813300a6214203ec27b1599017627f809507120d3c1e6405382da066c0c682ab0b21012e18182f0807f052c01f82930096071c082404b86120bc201fc6cb029602fc192898122d24d7c35b81c0807300e415c8da0807300e46c282b51c3d00e615f8d92806b0cdc56640338b12085c2eb40319a86094c74940299d3a094c6a6400580a605da001cd0f04ae397a000c0011dee09f400182951db2000c002803901a6379c0de81468007034c6f380031df600140008ef7007202fc13e8ed90052067c0ec819f1286051c9af935c8053000477b803904fe35b41398e8504f2399405f8213000a2c442d68eef04063afa001c00500023bdc001819f04fe09e41398d6d1cca3a1402980a701a21cec3bc924c80073bec0008ef70ce200e400280011dee000c13e81471db1000e00180011dee00e40148ee90ca2025a014c0011dee000c01c93f080070f940028d3500061cbc3bb80011dee09cc74280a50479001606980011dee00a469a80f91bce3304018822b000a3afa018c00105623bda014c27f1ad900160ba83088003000400280330072087c19640019cca001401c832d000a00cc018802919820004774822d1e360d2a018c0291982000477480ff1a6900a60028033007200a2002c0011dd200cc01c8d350062001407f8cc11bce01640fb8ebe800b00c405c8033006a330401f80311a6a0004774804b0072098c1158e8527e60014397800303fe1d6c1f28348806b00d4732803304c60174742403584ee00c669a80011dd2012c019862d007235b4051840b01f6130c7328031198201344c180c88063078c01f822302e500a6115832c800300cc00082630072034c01480be800300cc7428001005308a475f400181a617c401c80bf1a6a0294120877b0efa1c6439a8029198200043b78de701a600e477d8029198217c405f8d35014a09043bf87d70aaa1a0c15284811dde101c2d48ccb0c6900060258039000200c401a92eb1b4e3b8473283bd16f900a62f88039017e34d405282410efa1cd402e8e6504ee00a46b6405d809620fc0528d348097379c0508d6d042600e406980bf006634d41318e8500ba3ba40ff804a80bb32643be87350146102c07d80b70002260a025c213007202ec06980bf014235b401982631d0a32643bd8719007e078c31680bd0096017473285af040a0b1c03e82ff1d7d01f60ba807d010605ba05ec32305b102ee01980bb017a03261318e84817b02846b680bb198234d464c877d0e6a00a205dc21300720cb2050c0330142084c0648ebf0176166c0ff85e2817700e40198101017e330413b8e65009e02f469a857104e209ec7428ed90be20294120877b0e32081416382c91d5a484c05d40c9814233047778219017102860198213007200fc9f980a11d7d02f62d780b984ee3992019c4e30065027620580c8806735b471d8d35013e02e404e815319821a0402680f90066028c01c826d1cca085426192ef080e1dc43958075072a11fc1f280bc82a7175404ec09f1c763bbc04e821702a5027604e8ee11dde34d404f823119820e8c44a87251f224bbc0a94231813e09b471d8eef1a6a00cc01c8e6525de1db43b1913101a609a475f409d9dde00e475f809d19820ef411a82311bcd027671d80390436027439287271f221d8c977885d1cca0894196c0bf01a701e477d409d9c76086c69a80f9009a00cc03a83950072028c0698e6525de130c3b684070ec61cc442e809d07220ec2069c26d013d02e60f38d6d1a6a18b477480fb08160cb466080b91dde1fb42288ee101a63afa0b9c48b1235034e0208039046a122c0ff897e81730cb46608d6d1a6a3ba407d840b0066028c1368e6500a6034c75f873b0e6205cc77083e9017105ce1e081731df50cb66b68ee91a6a03ec0518ee9065a08540a9432d9ada21fc0a9c26d1cc9045e1d083e9116a225201cc15308da35b401c809f04da39941398ef71c7634d405180f7042a21fc08b4039822e0cb466080391a6a11b46b681c50526))))) (q (q (q (ReplayFast.packedGroup 6 0x12345f08c1f07520f3c18f8a9f05fb16e417e438b87a6029a037c51f0a4a0da41fc804b0716239c037408583fe029c0168369010a1b5c1c583c507a7376400643c583ce09c419183c11f3e313c62a840b18050f066288c57081630121c5c617002607d4124800c83eb0e2c36b83690b3e07d410f87a9098e09448bb8230810b00b41b483f9009719a405f84fb0a7a185c36b80d1075201bc02580850bbe08b400643a9899612341a783ce814f07fc2cf85bf0c42276c751899b278a3c242fb828d0012002c70891f1005a1b6c053865b00ce3ebc11b871a814f38440538097033a04241d48460814f38442a284fb0ab2021c0de870d01ea029a18cc5a10bf20c621dccbe117c600b41dbc6d70c0d0ec62c086e2875f11a400a439b8aaa0d221c9c6571986399c6f98ee2870b32046f283a31bc50dfe2c2860c81d734bc0758d3286e704246f54367868a10920b0c51f02c10d4637e82f506010d26118833b8d961b8a197cda51dbe124c77942fd842a30ba11cc3cb04720052152c3a3002908ce06880230d9615049ac8233033212ac25f85250a5232740ce84011b9a29bc1b383af07720bf2119c013001205bc00682330afe1b8a0b7c5df04923734371415592a205bc47c832f10720a944a681551bae24dc4a58125129e37dc00a84f720762acc4a387df037105561978839054a25340b788f90d961504359833b1bae24144a58899091205544a7804b1bee00541bf929e86770cbc41c82a5129a05bc47c819f03b2375c4a58125129e37dc00a8011a47a4e1c0088350854b0d240c8416f865e07444a6895102de24dc3b3890500564d7c1c2416f854a07444a689510f0e241499f80ef02dd0cbe4a8839b12a61a9419783b100564d6419d432f854a0e6c27589530d4a23e41b9934d126e42dc15487eb065d0dce1cd82a512a623e475989050316375c4a588390726442407680e706e50ec6482883903290e6e4a6839392a60a940e888f9072642044a84393872606f44824393a0a224121c8c38700290e161c2894b0d320e144a58f190fba3cdc83d850a870b15a49ac823c86e70d5417f435b801e0dca1a5c4fb00290d2618781ff054a253c0e888f912a20d0e27982950c0a1bc434987010c020ccc35087930f2a43943da90990c5a1aec33085cb084e25e400a42cf82820b3a072c4ab01ca066a1a0c43714261f6c89e43358b7e0d042e8432d848a44fc14442bd89f60f1a15bc23904aa030615e839f074a0adc666407980f2030205ec0790179099603c8264809301e4024432b80f20eda0e0c079038107c603c81f0861301e45ba430380f2161a17cc07905f104a603c8128860301e432542ff80f2136a17bc07917ad0b8e03c8bc685c301e437642d980f2422216ac07914d5070e03c81c285a301e416842d380f23712164c0791b6107f603c81fc857f01e418040bf80f202fa0ecc07903b10ae603c8b7e856b01e45c242ab80f22e0a152c07912850a6e03c8b8e852301e4596428b80f22e32144c079165d0a0603c8b3484fb01e4533426980f2227a131c07915ed096e03c8b2a849701e44e1424580f22cc2120c079114108f603c8308846301e4387422380f228a210bc0790655084603c8b36841f01e45994205821a06020eac06b0a3106ae1448e1082c301e42a1816083231bc414a87010b3a0e12092c00f073500560928b41001e0dcc00a4125824a00545158665024a28ac00a819103aa27144a281ab02820494515820383164ed415641d5824a28ac55a801483931f7c3da8ff903a906465328b3e82ef419489e412582ee04940c881c91276080c59f89b1162d080e03c81770322072449d8cdf162d07de3f48ff0839304940e48787168507265a18079167e06443a28944832300540c881c9167e29244e241c9824a18fc0d5c17715f106465a1812502ee3ff457c4015802a2d120bbc015168a2d0c0668a2b02ee45a459f84eb0d962514467891d27ce1f6c59d862d0d9105de5a1807922d22cfc0668cdf145503363a1827f1cad00565a1807902ee2cfc0668125002a27140e481ab032105de092854502ed06468cb8af8828b01ac0a240cd968601e40c88125019a00540e4ca2b024a42044e24191824a06f40bbc0cd168504e6098813904b505ce3808472824b01e4594410188aa458c27a900b0dca0fec44d40cd819a28ac37381250d4a2cfc01592492106040457c8b3d01f6053c37941258dce2cfc09280cd80f2062c59f800f19b605cc59e80cd10220c4c57c829b221105ce3529083167d05be062894a82db01e466f41558316150c8c4841b0e85054e2aa8cc682970fb41d18d32828f32ec1f68c6c826f1a4c14b413381762c0208dc07905fd0466088810482030c2c1f940e980f2038418a8b6f005603a45a880fb061607fc53540fb80f2066430c84ab033a327402f91e114da1c3a074c079033e038418a8b6f19be051c01586370fbe1f9c3da8799272a07fc5b6870f03ba4d5458a92ec81c301e49bc40d38316066a068c1e303ce0032064c00f0026002c3448330817314d42628c9c80f30a2c03c85b1048a038405681990686072405c40bb960a00ac51140b980f20a2c14882e103d102de371854f033502861ad846104a61892029c0a30985012e1ee9348806f2ac401a400d801a012c01f80370cd21a9c38740498c960cac031400d801a) (ReplayFast.packedGroup 6 0x258c6af4073806a029401380f902aa01cc2d58239022203d46e080f90da6038a07ac11b02a901ce001803785261ba2001c0a5006a009c0008003006e08e40ff8073005a052c0a980f5028d054e01a80a5004e00dc0008003047207fc039802d029634bc07a812e8297052c6978e631dbe04bc07b86d28297051c07b8111029637944b18dc0829734cc6f98d0e828f02fc1398271008634dc6728d331a1e195c002404384e2055402180f91be6357a039c027006e08e40018001014a00d4039801508ea05541388159008603e405a8d671056357a039c037000600d401380731a5e046c097c15501f209c46b3411b804e08e407ac111070901ce01380370bc2000c00080350746052c69980430e6e2d2414985dd0b060cba021c15501f209c46b5403780060004052822d017e09cc01b86810cfe34ec7348efd1dda069c1b98d6e806f08b405f8027006e08b42f4860f08ea13ec63e4037800608b4137859b03c600b40fd8231283200da001c001014a00d40138003009e03d4017812f0b3608b405f80f702a6010c016814704aa1f041d087a50e5a01cc0ad83ef04623e3472b811a828f08b40a380be808704bc11680bf0b360584088804282c304bc11680bf004e00d400080f504aa0e8499d801482a719fc18e412f804e000407a80a5000600d46f9812e81eb34bc12b8e7e814b087c13680bf014a03d40a3c111175104be74182571a6503d601380bd8b5608e2052c21f0abd00d605e80350bfa009c2d580a4817b00d42fe80bf045232ca054c8810e7500d61dc8c6d004e00040a3826d192e02a465f80bd042609cc01a839319861db42f687d906fd02960528238817b009c6368001015208e405280be81530974643826d192e08b405f827304e2330c63b81a7197a02960888c80806b09c49738c76804f009c000803502aa02fc05e80f518da0d8c12e8c87043e09cc13883c30152054c05240f5817a00d4013812f02c203d46988d3b0aaa33c20b0c12f017a00d40aa802700020566136827304e20f0c05480a50aaa34ea097c03502aa03fc07c8159025d057e2aa81e882b302f401a815504e20f0c05285551add04be01a815501fe009c0008257017a249c12a8555063902f601380bd1bb2027a07ac001017e027c10f8003045a055421380a701fe09fc6998d370fda139205ec1ff006a02fc0aa8027000200b4136827304e202f407a80f91a6e343c00286571a6608b411b81b0800b084c00286e7046103d60138dd903bd02f6013800118da09746ec8c868153029c6368cc3192e069c63b40a781fa03fc67240a5997a01bc6b4403583fe00d2050c2730091014e0888180809334dc12e8e3c806b009c01a800b008a011c158809f033a4a340888109039e049c01685130a1e0924210826f052610a401fc2310dfa50641614035804e00d401f804906fa168c99d83490059012623591e11f3602dc289403f8e260dec1bb91df001a159c1d8862902223e1201ac027006a00fc0888109039e047c7b9809f024e44ec21486e304e60a3a01fd387071e37645c04035804e00b46ec800f26760d9427b836b013e060408883491e82066c056818d04922bbc1499416804f167c0ff8027091200d401f805313b602842fe80a70bea0124903802d0db6057c7bd404986da41ac00a81110e220122050c03f010b0a4c29a4053807e00d4013859f06e20b3400640499c220e94033403f83fe02fc01a80270912167c0298dd9001a029c2df856d13b60a342fb85f503163d5c01f804905a2021413d82eb046e0bec03392c70382196c0528e10810b17f40aa83c308c201bc07c8a611a2a1554135403f804e00d404281ff02aa00d42cf8dd9007e17f423085bf13b601bc2fb8a610e024b1a042c6cb04fe09ec4c086f90db641843638dd905e1014e02981ff006a009c2cf808506e207e400640858d961504244859f0b7e276c9f385f5160606140c5820f13ee28d2029c1ff017e055401a80270912167c00f800f1bb2003405e89cf0bfa276c2fa806d0316005402482f706da018c191827b02b100d601381ff0b3e079c13885f91d460fec1b2801500a60554050826f04e600d400f80850a7a0582042c62b0ae60054244862b14de04d430389cf05ae01b40974053804e167c0ff8ea307f609c424480f7005a1b5c1368273052614d43038bf1078230149868c5700a630c2013c59f004e1c4c1bd837500160212050c44d197a01bc2268d688097397c1278d0e804f07fc2cf839500960fec1dd86210ad6276c751899b278a3c24033833f0bee16cc2fe80090016009c053852d015233fc0c18155017e03e410980a11b6a09dc0d68dff01ea1f94027845b0ee20764395815b00ed060e0888db481533a8c0c18ceb1d464b1c36d82c5015107d60aa8a61078607b62aa92c68307174c12782c51d121b6c96340a797e230e41278c2080df03f407c8d308097029c0c180a700de063c2ef818d06d2012c13c800d03c60c8c36a87a904fe0942025c0a700de07fc0168369009615140f681e303ea0c8a0f6c06f031e02162ef800c80df07fc01686d71bb20fe43e1802d07ca0e5400681e704e20b4c7cf84cb091a2f8460f8bef18060f3c18f82fd0861012e04281ff014e00b436b836907f20f941ca838b03ce09c42fc804b00de37643e183a90a5a2f8c5f88c05184207b421843a98996)) (q (ReplayFast.packedGroup 6 0xffc042800c803b016c213801d007f376403b401d807e109c00683db003a4544124401d807e109c2898623001a079c1fc85df015a007426584d107120d4a00ec427007e016c05f8513001a0f6c138861d06d20fe42ef836504e609b4137862302aa027400e854309aa134c28e83510161007600685df003a02b400d827304da188c0f380bf0112028404b409d803a006c3fe809d0143025409d407f8ae201fa04ec0ad03ce025c1a7808905a640da04bc1e705860f3c2e1833f1e9d02261a785db00ff12341a9405b807e109c002800d07b618a40e381e70aba032402d4063800231d412c8c9480b700fc2138005001a0f6c14c403f80b605542138063007e16ac6ec83ca807f016c0aa8063084e00fc0cc81090112027c03f809d015d01fe02d815500c600fc0cc810903fe01fa044c05b02aa07fc21380890bee01fa044c9db0ba22b3a03fc0012676454c03f830b05f210dc21682aa80ff0c2c17c82b908860a2a01fc5250a3e14ac16e805b02aa07fc2138063007e15b428f81930c564b1c36d8f57137500fe0c7852b267607fc0f4809f056209bc14c8293007d018e0ff8089021a01fc9c38199031a0c8c2b181e30ad6027a02dc0f7084e07fc03180970a8a074427d87b70ab206f40338309011e296c5e28bdd00b62f32047c0f7012e15140e880670612273c047842f14a242045a8408f977e05245294067888e10ec5e089ef16a2293484082b880c703dc05f8427070e019c047806309fe21a43a68334811f109c04e80a080c7027404781ff0ad6029413d80f300c607040c882f680cf109c04e80f7011e07fc05180a504fe47c414683df0cb6174403340a58ad618842b68387077e107c2e686270ca2149c2cf859d057a0caa051c427014303dc047809e813b09c413983be811f0e1c29f80bf00ee08ac116835709923f4203dc3d505cd01de05f822b045a0f2a039c68300e501d6087822b017d01ce240827104e64efa037cd4118e235141e582a480a713cc03d404f88b60052025d0b10e8e1eb2024c4ff0029010e0868cee806b0814173812700020f2c00a83a5073e00d201dc8351e0900d6637825f199900ce5fb8259034100be1e582b7002900b62979140804f0a4c0028111033202e430f4005800a1904002868d011d00166ec829f1f1d000e08681988003009c01a8003041207fc0008005005e00ec71a8d5b005a00cc11c8e110b2a012414683e9014603e4054809c806700ec001802d000a00d40178d5b01f200cc0aa402d800a00d401780030076356c07c8155000201340008005006a00bc001803b1ab6028c0138e35041238dc1d083e904e600b471e86db013a38fc39e858f241100ee0008035004e010c2fc804b009e09b4139804d047217441f28ebb1d7200ec760404f809600bc002803502aa03e46b1404b808600bc0028035004e012c0aa80bf025e03e405a8237044a357c4158d6a80970004021804b009b0444258404b805e009c11c8113038e06ec0164043800a000400180350086086c10a85eb19aa012a021c005006a00bc001846101f2055412780271cfe164c10481171c2200ce0888d98805f001401a8027000609c413b827f051a00bc0858155017e02d4019824f009639fc41585eb046e0bc2019c213016638346ff85f125ea1db43bc8242805f000c0008271000a07fc01a80270472384407f8155052600342b24005800a339413b800519ca09c468a80271a5e000c67f859303b60d3401a82091a1e013c10a802f1a660e8c2d6827f1a6e4bd42f785f10eda1dc43b9879f0fa21cac3ea863300ee00cc3519350805f00d40018cff1a1e0854027800519ca009c697820904fe34dc2d782010ee21cac0178043017d00be07b810b00ea0e846984005804e34bc01a800501ee02fc01780150746010c6994049801a1732017c00501ee02fc1ca802f008708dc692402f800a03dc05f80351a6600bc3ce8f910fca343c1128d24805f000401a8027000607fc6978cff000a03dc05f8d33005e34e42ce806f018615841f2941313b60ed42fb81f4805f084c69282251a1e4b9c3b687730f3e1f543198699006500160aa80a502aa030c08980270472055469d81c703763492000c035004e000c1048001013e00bc00281270742010c13880a70091010e000809f008603fc3e08f770f8a0e841f389d9014100160018035000a014c04f815501f2010e13881de800b010c0138003000200bc0ff8035041201cc01680e3072a001407b810b0093077c0268cff013e000413682731a1e012410a85c125e9001667f809f000202fc109822704e609c4687804903be001411f92f481c707fc0398027014a2102039c04303fe01cc23a80bd852617a2039c003013e02f40004043804e000c000802f013e00d417383a3002a010c0398475017b05640aa4073804e000c1738035000200bc1d1809f03fe01ca052c11119e1010e00182e7006a009c000802f0746005404f81ff008611d4039c02d04da052a021c26d008500be697825d1c69000e013802f000602f2017c073017e08a46924003884e07ac001860500e609843c08809006a0294687804f004e34bc01780f7021633940718d3301d60e8c10c80750e4a3e44977866081c7044411684c480e700d405280730b56009c11c80e3017e08a47308ebd02aa02d44158eb881c703dc0858d671ad6) (ReplayFast.packedGroup 6 0x2daa00ec00f00061b2c25f84ab004632740ce8a6f06ca1ff43d3801c804b2d9400c802f019e00c40aa802500522daa018c54916d5009600f86cb00322d9400e81c3004900be2988829178a00a60159358804f0cf40aa80258c1224745ab401d96062dac8e28b5e803715145a88733147207f45b74011808e169c7cb800b80060772002c00500821d7c041800b02d604b400793870049002e00280410ebe020c0078330800b002c0018011000a077401e4005800a0104005837d0b462c3a005c0050b32002c371928d0d9a0b24301400b800a16640088155001e01047a0869b22764f8c0cd82ff06623d5c1de83b30a52062c14a870700b2107c0058114802300140868199033a3d0486a400b811e019c5a7842f179900166ce83b3077a14842cc800b0db63d04a0086db22c6000c282800f058213dc2448021047a1b1c049835d095200140ec8fb11b7a047446e400b80160044049823c8023003c00186c706ba13dc0108005046a105a005c8510016441c007800326760084118810d0021002e007800306ba13dc010800503ba105a002c53d0a36147428f853f068e150c29e81d88007000c00580051c220464001800b000a384400d800d0356121405f8105003a0254000809f0ad606540f8401d8006002c0028e11003600340d58481258e070450882308037002c00180051c2207b40058105000b002c00181ff003a067401783610b42006c05f85350222009c002941913b5006e017801d033a0a4c116803100521b6c2aa85532022006a014c031045a00bc2d08361003a066c0c6818f0a3e4a340ff800b006600a426b84d90dbe078c796820b00c100ce018822d005e0d8401984fb1bb20f32019c22d005e0d840058029802a37640148000806308a41168293005e0d84000801d0336062c0ce800b03b2179c8e4803301be005401a8029806200a41d18496806b078c00e819b0316067414981d903fe000c005802f06c208b42f38229239200cc00280df0906121430b85a10a524a3436d803503fe08c42a6901306ce0cdc03e40358a0e247411840339e121c4c1fd8f82805f00740ce928d03fe002c00182550dc201d40888555017e0bfc11682291bb2037c420401d83fe002c001854f08be4dcc2b9803504a9006e1b0800b0006001401f8712800b0f2c00280148017143c001802f003a00cc36b83eb005e00cc36c86d70b02006c005928d03fe1b3c13982710d9a079c026803703a204ec0df8100806f02fc00d800b03fe298418f83fb071a2e64241805d027500ce00e802f03fe4dcc3658033046207a2019c00302be049a00ec02f03fe4a349b980030a9e00cc01a8dd9003a0a4c2ee403587361b92019c02f0ae64a32017c0430632010c2fc862904e200ec01b803503ce09bc0da81d9011600ec01a80430bf218a4138826f036a09b413981ff006e079c01986df00b600bc315807300f2064c311823b028601fc1a782ba80b707fc1694033808609c401d81550db6018c0198c0901f22ffa019c033008700ec01b803500061b84371804317d610cc093848f00e609cc136826f04e2100c0da805b0332066c0ec807914de05ac1dd823a80b7100c0f3818f0492016c02083bd0732120a02dc2310dfa135c24888d3060e0092021c6e3016e153c0c782ff0bce05ba01dc293006f000c05f803b0bf20134314810d000200dc0178bf904b2309201dc0bf00061b8c02181110b06049a01ac035017e073c01d40438966060201ac2930a7a000c01a8043005e099c1db8dd90039010e2aa803b8332067425890d50a9e060201ac53d0dc21b7c019c5f90c5616743148193041a14b2017c003024e17e43158629032614b40198c4e803b02fc116801d0456000403b806f002a097c01d401d85963c2a002c001000a01bc1298c12800b3b9c6a282531d29000e0018005005e48e400e801502aa113421381d1006a02641328000806b007400a800302aa1134002802f247207444e7806d01a210d45e6829b006a09bc0c88afd02d100d60028003017e0034114822b05be0002017c01d002a000c0aa844d089607fc5b2400583fe007400a800302aa11042268b4c8007109c0178271000a044c0028001000607fc00e8015039e00d45b2843d06160ad201ac43f08920c2c1554005800a00bc2fc810d0c5100be0178005003a005401a85950b3e010c086810480870004021805b0742391c1268e9080b715dc00040438d0a000201ac003000a16fc01781ff13b617dc00e8427228e10a40e78104805f0a4c002800303fe16844ed85f70b7e007421391470852073c26240058006007400a8005013e3dcc2d5804301820002002c273000a000c00e81ff00b6160437185a5052607ca002c02f003a109c002803480b7079c213800b003603640e79386805f079c00181ff01ee0074213802f0dc62e04293800b003609cc1fe914706f2036427a8baf099e01ec043402f8006007421391ff2276127440c80010c760e3c38681f08007007421380031f0a00bc1d891e1080a29bc0cd402f80b6109c001801d001a00bc115800d002a376415b402f801a14d4557802e80b70074002c1ff0179000e0ff80030a4e00742138669000a2ab40068273228d000e0ff801d084e016c00180010cd200140068271010a0c2c0944085901e0f641cb405b8c2e016c01382990019016e2948427015a))) (q (q (ReplayFast.packedGroup 6 0x28da008c06f001e00440528195007102961888021014a0b6c5b040a5862200843549249149600641ad90fa8073008451b91c5146100460378021058e03bc830813506421a4c3458011146e13ac35493c30442207c01f90070c6e28b2008c021058e0c4431f801906b6004410b8038813f00fc1d7840480df01bc010809710860064227863f1322062c04f89d313a213ac0e48826813f00841898a4b13a101be010835b00de050440d809f16de029c6db406f86b600844e989d106262042016c7f7005a1a4c1ac806e8003029400080ef00020084056807f015e00644e884eb03c902be01080ad014a04944e889d30626298a056c0a50042025c4f2800100fe050440d80a7806a0084001812516de2acc3ef8637227a2d44213803f0a0500060108001014e264404b89e506b628e2053c00100420bbc10e89d08003029409a84f920c20b1c007868b00020a749258867066202040a6817e80030294163935902ea0afc00081dc814b0b1c01080a5014e02b41808fea815b008427092410a5e0d6c00c8097146e1bec4c88087018a0672053ca31043a2d82052c02119b602944e5809713ca0d6c5b140a5804201fc2708feb1e32079418987df0032407c1ad80db13a502461ad8018804300840058a70804300840508091139a2d9c1ad801927fe2c043598213047a15a404a8157064e1d0c16c8e56812300840488ab51465024604887930f6a00840cf8b6704ea44dc0148b150031024612280a7146602441888b01004202843658e5716ce09d448e862d00ba2d5434980a5226e0062052c6c9102a3f1a048c3330489008612280a1001629c45b48b67015a02944e684f3004202445aa8053015307fc00c40a5814a02a2056c24516d222e458080ad03de27340ca8a3280431a9430083330d261e3c7f38fa70d8a1b8c36f8021046102b61228b0115320542054ca33014f22e40ca40a58006067c13a80e101422da403b823108ae2d54065938b102a2c7c5ae9061064200fc34984ef2429028e119807a8143000c0494091862a249451940698032025c04c800700d22bf451c8343146d01a6199809718962d9a003c3110666312c5b3831106661e3c7ae8091018e030c3c181970f26407c3c8878d0ce6312c84f8189030e145428481850706067c16393b5216a05e4273806901fa03e40038b4f004a34f40508216800f0fd41f8858b069a001a050cb590ca20e44211409d810a02743f49268813b137c27880318062156204cc019012e026403f809d010a02845b386a904ea01648f08f9b033644a437140a1813a0214188853b00fe2d9c13a803d0116367c5aa881507023d7428883d0813b06640c2909e813301fc04b8019146602140018a37033a437c0908047145a02647b0855914620eb41a54099946e1aa42798141011200c4517850d0eae18b40b18a38808f02347b0855908020ffc1a584e9008a011a04bc097013202741888787055e04840cd81851fe22d8204ec07f1b1228c204cc019012e01fc04c809d145a01e401e8df7146d027627692b10fbe28dc3549043006a2aca04cc01909da0c443c382af0242066c0c28f1d1eba1f6c95886c3006a129401f8b4e812f050400c82ad024215140ad8097012a067204bc0190282080a00fc12101a5006604e8b6d00322c0c04e801f139e02645b2809f041d006600580190316442407680e70142027400f89cf001e025c04c8b6506aa29cc0ea8b5e8143034c00c409f86261aac27689e505d20b3c933409d80320ca400c809d0e861b2c8c486b30006055c0c5828505ea11e407280aa813b02645b28097003244444e78b030282062c5088b5708724ed4159409995fa006204bc07f0031025607b81d8807b00f40aa4093838a0552047c47102a902362378154811711640aa408988c60552043c1c702a902160e7815481070a7c0aa407f8c76055203ec135062d01ee00180fa80f3016408f402d89c200b203bc0030c71017e001805e80eb000c143407380061902037c0030b69019e02c840080c7000c2bc406180060c6a02ec003097d016e001850480b3000c255402180060082026c0030981011e1ca837a802b0f3c00a4043878e0052020c3c9002900fe1b28014807b11ac00a403b8106005201bc08d002900d627b801480670e2400a40278d520bb200ec1e102a90066107801916da006451a801f17ca273a00cc033146a000c365870116ca00644e780350dc600a42608505003a03dc0ec88bd16d62d3419b82f30a62009c581831102ed00d6019870116ca28d401a801d803a2daa01ac0330db61a4c38080190d9628d407b81d9006a2d945a68b6b05e614c441686a10d52009c58140358d262d9464e82ff06b212840d28b5e806700cc36f86cb006a2d9400f89cf00061b942558a35169a07f45b54035946a00cc36f86cb003e273c17b812303a64a3a019ca35006600d401b80f703ad00de01a85450066007c0ec89cf146a067409082f7055d00d6019801f139e28d45b5869300064f6c0a4863916a100ce00184730d961a4c51a803316d600d427588290a961f7c3da93c322ce2c0a01ac00f000611cc5b28191061e2d940e88149139e1f245a44033801e000c365863d08ca19340018411225900c600a847502a900be00181728053000c255833a804b119c00a401d82da055200cc01f16ca0064012801d0056) (ReplayFast.packedGroup 6 0x9f2005c0050502002c57e82228017000c00581ff0032151410880090292096c03a829105c206bc753843b10ca00dc3de8517106245d2005c54500fe0214111819d21be0524023825a800b003c010801b000a2bf40108009002228dc0a2800a800b003c010801b0012004400b80190d4a42040be801f000a01d40128a2f00f2121c51840058012006c0078021002e00640089081003e2164352817d069613cc0018a2d088e00ec00a8a2f00aa0e4400285c527124e5c40e86050e924264331862d0846107406180f10a4e14a408186e300ca165c0cd804106aa126a00ac0190012000c01940058086001400a403b80121a940be8003009e28bc019c053004f0774502401f801e2bf40104011810a01fc0048003033a04840088a3715be0272008c085033a437c023812103320614008807f002e006400486a5073a411451687b5075a0b945188a2f01123d8200dc00f004200240ad8afd0036009c004800f00422dbc0018afd147204fc0ad801b2472006403a8b5b09e6032c21d804b03ba29da007c0090a8a13b40008003001e231c5b78b07003e28e403f818b0336048401d806b00da29dc0228b5127ae111438e87df097a1ed49278f1f0b8a1a4c1508545003208c436f86e50d9a18140308e75006625ea022c19b0242151402c802d16c6027c037403b801213b40ae89ab203e14c429787df16a22d8c467854700b2027c00c401f8a8a00ac074907b055d003e00185450012003c03f801f1d661a948418a31007628b4298804501062812022ca3b015100ee03c8077011e08c200fca3715be00240918c2b0d0e0a9c0908b61033606142db8fef0fb614c489e8b4f003b109c03c400f8012056c007801d16c2007c5a7803b054e28da01dc18b088a002478c87db02ce15140008b05007624948848b590186103425d82b2807704ac004401f8a8a01ec016801f01290076007854500022c1401d818b1182007201dc00f001215140ad809515be01ec5a7844502ed003e2a280010012056c75986a5001e025403d803b088a20b4349805f0331003e0548a4b061e1a9400484ed1e261f7c3da92150d2605f4007818b03360484156813d1226030c079834121062d4a007c18b001200d48059011001e0114090813105460ab201dca2d232e2bea01bc009027e482c0d1829101860e44797403180e21b0c22485cf0fbe1ebc80f83ab1cd9008e01a83d680230d2c0184009802200240e88020801b18b40e5400980220034011800f029e15140048037010e06dc0094037a0c204d427c881926b21a6c0ba819b06623d5c04088670539002601b80090046237c51b8f190fce02843cc852f009100de0079059033a018c9e5803b006e0cc2011c545001200044478b050116008c57f400d802215140048001001a022c03e8afe81171514004800101de02ec9ac407d8a8a0024000800d160a223c011c195017641ec82b400d80120284006852f1e321f9c3cc807d036e008c0909057009228da005c00b14e901262a2808a80470034011869900fa06dc51b8545001a3c643f387990a5e002404580a08047003403e806307ca06dc2a28f190fce1e642978009014215ec0248775004600ac045c333012603a2031c1b70116023402c8063026e11da046cb4f005628b203ec00d00fa0674045c121005a415c5a7407d81160034297814f0012028403e808d01271b2c3598609123a2d62046c54501d20b6a045c00d029e01f446f8a3680fb415c9e58121009205ea006c14f0a8a00349c3800f00fa021e045808711be28c203ed06b00f9022e0518b48810f00242a280a10a6218dc9ac87e70f32021c0748332810f1b2c3598609233d003600480a1036e004c830813509f2508c06b809b0d261a6c3ba800f1f2e0b040068023005607342098b6e804728dc50280231459003600182470019008e31b8445105a1f7c35287b514723f1c048401396c200ac51840098a8a021c181907b0142002412d86370fba3cdc9ac8289060a0a02004c08b0482008c004801300fa0a240ce81210059022e0438545060609049c3819d067205c40408568810f09040ca401d8272066a008c0a9002200744e380210886022c0dc87e12132021c31693830125021e01080871392092c045807f132200044db801d138e06e43ed86471cae274a045c0871392092c00089b7004202344c881a901161052046c087139200744e380210a62092c92187db02ce00044db818b2212030c29b9283011729fc4e940878116021c4c8408b849600044db808b0dee274a045c021039a092a043c24b000224944db401d803a1954008806f846201da00ec06f003a2642037c06f00220082037c24b0a8a00044db80398e86062c3658029033646243fe8283232606cc083800c803b01640088021003a274c01489d10056067464e8121094200b44e5401d833e004401086e70072007404a807a807301640088021049601e487c89cb096e272200ec24b084e022c01e89c90c5e12d2008c24b0022274c00e89c700ea272457e89910352009e042808d21be019a00ec9d10a8a05240b240118a8a299401786ee8003004403f8001058e008400e8039132213b404b835b146e0c0451c80270552232201cc01d00421e1c4e8809701ba0d6c5b7401d8022003c03f8021010e00740ce812100720c443c381f716c100e60108a31081e)) (q (ReplayFast.packedGroup 4 0x3c0088017002a00242768427011e00f489e80190b9637dc82187df249e12e43da87af0242446c1d3819d0926004a00bc0110012003c002800306b6006400a803d0062020c53a4015800a00a4349806700f201cc86f829700250046007800500221f7c3da901f002a1514004815b012a00140ce8121005201640168693193a17ec01f8b60802b1514004815b012a01b42a387df203e46440ce4011801213b44678090801f0334002400b800a0a0400782230022002c0104011801204fc015819d21be04843f782b30a62109c033825a801f00141ad80190d96003c120854100fe062c53283270e86395c01c815703360084061862d0156106c12d8121089e10ac246832d05220d641a28419009a08ba007c0090502098c35484f3000a07fc00c800f20861b2c0088289006a2acc3ef92b1227a007412d401180121aa4821814109e609a478c852f1f3a1f6c3ee87df01aa1e343da914f221e17242e386930d2a124c02e86e304b618142218050801f0084140800514ca088c005c149005e096a002c0a9001600840028003042214e414086a5001213cc32a8231001e088c181813f06de01ec16a8c1506020b8c18693b30a621e243ed90c90e321f3c13e8057040e370a007c00b000a0a04001800904221a94010807f1e261f7c3da835f03ba) (q (ReplayFast.packedGroup 3 0x4842fd86930dc61814026805b001a39d2008c00b00022bf4005800100120014373885906b606441878068801f000c0058b050002003c57e8a36801f002c0018b0503fe002400c80990002151400380088007005c090800f000628dc0088b4f0012004c01085310fdd005e002835b0006004c0108005064a003c51b8011169e2304359800900322b34316865116b21c84153802316c1004e8b4800480070014048800522d20014001800909e600440078021002628b49eb84430fc2426472b862d23ba009a009c0210056002409f8021000a1b2c008891d033a04843f782b30a6210dc5a34011800a004401780208023) (ReplayFast.packedGroup 2 0x4800b001a000c000854503fe006400380988007000c0068009001e001400881fd005e2bea008c009001a04fc0cf8003004204cc0ce81210fde0acc2988427002a2bea006c0090016003c00180050022223c511835b0d9601fc53280190042113c7898a4b0fbe0c3c3da901f01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30894 : (runProg 6 (evenMask 217) (s30894,get4 s30894 0) p30894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h64 h70 h78 h87 h88 h90 h93 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R Z5051 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1993 u70 70) u110 110),Z6118,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),Z7405,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z175,Z4354,Z175,Z175⟩,⟨(R u87 Z1187 87),Z5377,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2099,(R (R Z6770 u16 16) u94 94),Z2099,Z2099⟩,⟨(R u88 Z2885 88),(R Z7599 u94 94),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4768,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5658 u29 29) u93 93),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2297 45),(R Z6938 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3293 126),Z7798,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z616,Z4890,Z616,Z616⟩,⟨(R u43 Z1789 43),Z5762,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z7192 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z5221,Z1017,Z1017⟩,⟨Z2046,(R Z6316 u94 94),Z2046,Z2046⟩,⟨Z2776,Z7438,Z2776,Z2776⟩⟩,⟨⟨Z194,(R (R Z4514 u29 29) u93 93),Z194,Z194⟩,⟨(R u88 Z1240 88),Z5402,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2201,(R Z6809 u94 94),Z2201,Z2201⟩,⟨Z2999,(R (R Z7688 u28 28) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4795,Z459,Z459⟩,⟨Z1608,Z5697,Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩,⟨⟨Z738,Z4948,Z738,Z738⟩,⟨Z1850,(R Z5783 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7257 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1067 u29 29),Z5272,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2062,Z6434,Z2062,Z2062⟩,⟨(R u87 Z2822 87),(R (R Z7460 u64 64) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z273 u14 14),(R (R (R Z4542 u29 29) u93 93) u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1325 26),(R (R Z5457 u29 29) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2226 107),(R Z6852 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7738 u28 28) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4848,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1661,(R (R Z5721 u29 29) u93 93),Z1661,Z1661⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7016 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3390⟩,⟨⟨Z810,(R Z4999 u124 124),Z810,Z810⟩,⟨Z1879,(R Z5820 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4270 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),(R Z5324 u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7522 u28 28) u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u87 Z334 87),Z4604,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1395,(R Z5485 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2243 43),(R Z6886 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7778 u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4865 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1755,(R (R (R Z5740 u29 29) u93 93) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z7098 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5021,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1931 109),(R Z5994 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2675 u124 124),(R (R Z7362 u16 16) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z5199,Z970,Z970⟩,⟨Z2003,(R Z6168 u64 64),Z2003,Z2003⟩,⟨Z2746,Z7412,Z2746,Z2746⟩⟩,⟨⟨Z180,Z4366,Z180,Z180⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5382,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6786,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7603 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 Z387 88),Z4775,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5663,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6942 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3305 126),(R Z7826 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4900,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1818 107),Z5767,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z7200,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1026 88),(R (R Z5258 u29 29) u93 93),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2050,Z6344,Z2050,Z2050⟩,⟨(R u126 Z2780 126),(R Z7448 u28 28),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4522 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,Z5414,Z1254,Z1254⟩,⟨Z2205,Z6814,Z2205,Z2205⟩,⟨(R u43 Z3009 43),(R Z7697 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4802 u29 29) u93 93),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u87 Z1618 87),(R (R Z5708 u29 29) u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2326 109),(R (R Z6997 u28 28) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩,⟨⟨(R Z749 u16 16),(R (R Z4955 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1859,Z5791,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z7263 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4084,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1093 u93 93),(R Z5282 u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2066,(R Z6500 u94 94),Z2066,Z2066⟩,⟨(R u87 Z2829 87),(R Z7473 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z307,(R (R Z4551 u29 29) u93 93),Z307,Z307⟩,⟨Z1371,(R (R (R Z5461 u29 29) u93 93) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R Z6862 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3127 u29 29) u62 62),(R Z7743 u28 28),(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4852 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u88 Z1671 88),(R (R Z5726 u29 29) u93 93),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R Z2457 u16 16),(R (R Z7026 u64 64) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3395⟩,⟨⟨(R u78 Z815 78),(R (R Z5005 u29 29) u93 93),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1885,Z5839,Z1885,Z1885⟩,⟨Z2639,(R Z7328 u16 16),Z2639,Z2639⟩,Z3708⟩⟩,⟨⟨⟨Z152,Z4280,Z152,Z152⟩,⟨(R u88 Z1134 88),(R (R Z5364 u29 29) u93 93),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2087,(R Z6716 u70 70),Z2087,Z2087⟩,⟨Z2869,(R (R Z7538 u64 64) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z341,Z4670,Z341,Z341⟩,⟨Z1404,(R Z5491 u124 124),Z1404,Z1404⟩,⟨(R u43 Z2247 43),(R Z6897 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R Z7783 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z594,Z4871,Z594,Z594⟩,⟨Z1770,(R (R Z5746 u29 29) u93 93),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z7139 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5025,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1956,(R Z6042 u70 70),Z1956,Z1956⟩,⟨(R Z2679 u124 124),(R (R Z7368 u16 16) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5207,Z986,Z986⟩,⟨Z2020,(R Z6270 u16 16),Z2020,Z2020⟩,⟨Z2757,Z7417,Z2757,Z2757⟩⟩,⟨⟨Z185,(R (R Z4471 u29 29) u93 93),Z185,Z185⟩,⟨(R u88 (R u87 Z1232 87) 88),Z5386,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2155,Z6790,Z2155,Z2155⟩,⟨Z2942,Z7613,Z2942,Z2942⟩⟩,⟨⟨(R u88 Z399 88),Z4783,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1578,Z5674,Z1578,Z1578⟩,⟨(R u45 Z2308 45),(R Z6960 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3317⟩,⟨⟨(R u109 Z659 109),(R (R Z4926 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1830 107),(R Z5771 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7239 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5262 u29 29) u93 93),Z1030,Z1030⟩,⟨Z2054,(R Z6368 u94 94),Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R (R Z7452 u28 28) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4529 u29 29) u93 93),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5447,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2213 43),Z6837,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R (R Z7704 u64 64) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z492 78),Z4809,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5712 u29 29) u93 93),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R (R Z7003 u70 70) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨Z773,Z4962,Z773,Z773⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨(R u49 Z2591 49),(R Z7296 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5288,Z1102,Z1102⟩,⟨Z2072,(R Z6580 u94 94),Z2072,Z2072⟩,⟨(R u87 Z2833 87),Z7479,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z321 u23 23),Z4558,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1385 u28 28),Z5475,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2235 107),Z6869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),(R Z7757 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4856 u29 29) u93 93) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5731 u29 29) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2479,(R (R Z7033 u64 64) u70 70),Z2479,Z2479⟩,Z3436⟩,⟨⟨(R u78 Z819 78),(R (R (R Z5009 u29 29) u93 93) u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1889,(R Z5851 u124 124),Z1889,Z1889⟩,⟨Z2648,(R (R Z7352 u16 16) u64 64),Z2648,Z2648⟩,Z3719⟩⟩,⟨⟨⟨Z161,(R (R Z4326 u29 29) u93 93),Z161,Z161⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5368 u29 29) u93 93),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2091,(R Z6725 u70 70),Z2091,Z2091⟩,⟨(R u88 Z2875 88),Z7557,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4700 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1410,(R Z5503 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2251 43),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3237,(R Z7788 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z605,Z4876,Z605,Z605⟩,⟨Z1775,Z5753,Z1775,Z1775⟩,⟨(R u113 Z2512 113),Z7164,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩,⟨⟨(R Z930 u90 90),(R Z5033 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1965,(R (R Z6068 u70 70) u94 94),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z5214,Z999,Z999⟩,⟨Z2032,(R (R Z6291 u16 16) u64 64),Z2032,Z2032⟩,⟨(R u126 Z2769 126),(R Z7422 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z189,Z4485,Z189,Z189⟩,⟨(R u88 (R u87 Z1236 87) 88),Z5393,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2178,Z6800,Z2178,Z2178⟩,⟨(R u26 Z2962 26),(R Z7622 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4791,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1603 87),Z5679,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2312 45),(R Z6965 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R Z4941 u29 29) u93 93),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1841,Z5778,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z7247 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4006 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1034 88),(R (R Z5267 u29 29) u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2058,(R Z6416 u94 94),Z2058,Z2058⟩,⟨(R u87 Z2817 87),(R Z7456 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4534 u29 29) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1315 26),Z5453,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R (R Z7734 u28 28) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4839,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1657,(R (R Z5717 u29 29) u93 93),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7007 u70 70) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3382⟩,⟨⟨(R u78 Z805 78),Z4992,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1874,(R Z5811 u124 124),Z1874,Z1874⟩,⟨(R u113 Z2605 113),(R Z7303 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4210 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,Z5303,Z1112,Z1112⟩,⟨Z2079,(R Z6596 u94 94),Z2079,Z2079⟩,⟨Z2843,Z7483,Z2843,Z2843⟩⟩,⟨⟨Z330,Z4570,Z330,Z330⟩,⟨Z1390,Z5480,Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z6874,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3189 126),(R Z7772 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4861,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1731,(R (R (R Z5735 u29 29) u93 93) u124 124),Z1731,Z1731⟩,⟨(R Z2483 u110 110),Z7069,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3463⟩,⟨⟨Z828,Z5014,Z828,Z828⟩,⟨(R u109 Z1918 109),Z5859,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,(R (R Z7357 u16 16) u28 28),Z2661,Z2661⟩,Z3756⟩⟩,⟨⟨⟨Z166,Z4338,Z166,Z166⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5373,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2095,(R Z6747 u64 64),Z2095,Z2095⟩,⟨(R u88 Z2881 88),(R Z7593 u28 28),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z354,(R (R Z4740 u29 29) u93 93),Z354,Z354⟩,⟨Z1445,(R (R Z5654 u29 29) u93 93),Z1445,Z1445⟩,⟨(R u107 Z2272 107),(R Z6933 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3261,(R Z7792 u94 94),Z3261,Z3261⟩⟩,⟨⟨Z612,Z4882,Z612,Z612⟩,⟨Z1780,Z5757,Z1780,Z1780⟩,⟨(R u113 Z2516 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨(R Z934 u90 90),(R Z5039 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1975,(R Z6080 u70 70),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R Z5055 u124 124),Z960,Z960⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6134 u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2731,Z7407,Z2731,Z2731⟩⟩,⟨⟨Z176,Z4356,Z176,Z176⟩,⟨(R u87 Z1190 87),Z5378,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2100,(R (R Z6778 u16 16) u64 64),Z2100,Z2100⟩,⟨(R u88 Z2886 88),(R Z7600 u94 94),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4769,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5659 u29 29) u93 93),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2298 45),(R Z6939 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3294 126),(R Z7802 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z617,(R Z4891 u124 124),Z617,Z617⟩,⟨(R u43 Z1801 43),Z5763,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R Z7193 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R Z5247 u29 29) u93 93),Z1018,Z1018⟩,⟨Z2047,Z6326,Z2047,Z2047⟩,⟨(R u126 Z2777 126),Z7442,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4516 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1243 88),Z5408,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2202 u110 110),Z6811,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3002 43),(R Z7694 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4796 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u87 Z1615 87),Z5698,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2323 109),(R (R Z6983 u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R Z746 u16 16),(R Z4949 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7259 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4078 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5273,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2063,Z6438,Z2063,Z2063⟩,⟨(R u87 Z2823 87),Z7464,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z300,(R (R (R Z4544 u29 29) u93 93) u124 124),Z300,Z300⟩,⟨(R u26 Z1326 26),(R (R Z5458 u29 29) u93 93),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2227 107),(R Z6853 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7739 u28 28) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4849 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u88 Z1668 88),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7021 u64 64) u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3392⟩,⟨⟨Z812,(R (R Z5002 u29 29) u93 93),Z812,Z812⟩,⟨Z1880,Z5828,Z1880,Z1880⟩,⟨Z2626,(R (R Z7319 u16 16) u64 64),Z2626,Z2626⟩,Z3690⟩⟩,⟨⟨⟨Z139,(R (R Z4272 u29 29) u93 93),Z139,Z139⟩,⟨(R u88 Z1122 88),(R (R Z5352 u29 29) u93 93),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2084,Z6638,Z2084,Z2084⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7532 u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z335,Z4608,Z335,Z335⟩,⟨Z1398,Z5487,Z1398,Z1398⟩,⟨(R u43 Z2244 43),(R Z6888 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7779 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z589 u28 28),Z4867,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1756,(R (R Z5742 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R (R Z7128 u28 28) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5022,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1939,(R Z5996 u94 94),Z1939,Z1939⟩,⟨(R Z2676 u124 124),(R (R Z7363 u16 16) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,Z5203,Z971,Z971⟩,⟨Z2006,Z6182,Z2006,Z2006⟩,⟨Z2750,(R Z7413 u28 28),Z2750,Z2750⟩⟩,⟨⟨Z181,Z4368,Z181,Z181⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5383,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6787,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4776,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u26 Z1530 26),Z5666,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2303 45),(R Z6943 u70 70),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 Z3306 126),Z7833,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4902 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1819 107),Z5768,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z7201 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),(R (R Z5259 u29 29) u93 93),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2051,(R Z6348 u64 64),Z2051,Z2051⟩,⟨Z2783,(R Z7449 u28 28),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4524 u29 29) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5443 u29 29) u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R Z2206 u110 110),(R Z6817 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3018 43),(R Z7699 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z475 26),Z4804,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1621 u93 93),(R (R Z5709 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2327 109),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357⟩,⟨⟨Z750,Z4957,Z750,Z750⟩,⟨Z1862,Z5792,Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R (R Z7264 u64 64) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3652⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨Z1095,Z5284,Z1095,Z1095⟩,⟨Z2067,Z6528,Z2067,Z2067⟩,⟨Z2830,Z7474,Z2830,Z2830⟩⟩,⟨⟨Z309,(R (R Z4552 u29 29) u93 93),Z309,Z309⟩,⟨(R Z1381 u28 28),(R (R Z5463 u29 29) u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2232 107),Z6863,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7744 u28 28),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4853 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1674 u94 94),(R (R Z5727 u29 29) u93 93),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7027 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3432⟩,⟨⟨(R u78 Z816 78),(R (R Z5006 u29 29) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1886,Z5843,Z1886,Z1886⟩,⟨Z2645,(R (R Z7343 u16 16) u28 28),Z2645,Z2645⟩,Z3712⟩⟩,⟨⟨⟨Z158,Z4300,Z158,Z158⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5365 u29 29) u93 93),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2088,(R (R Z6721 u28 28) u70 70),Z2088,Z2088⟩,⟨(R u88 Z2870 88),(R Z7551 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u87 Z342 87),Z4674,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1407,Z5495,Z1407,Z1407⟩,⟨(R u43 Z2248 43),(R (R Z6908 u70 70) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3234 u64 64),(R Z7784 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z602,Z4872,Z602,Z602⟩,⟨Z1771,(R (R (R Z5747 u29 29) u93 93) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z7140 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨Z883,(R Z5026 u124 124),Z883,Z883⟩,⟨Z1959,(R Z6044 u70 70),Z1959,Z1959⟩,⟨(R Z2680 u124 124),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5210,Z989,Z989⟩,⟨Z2021,(R Z6272 u16 16),Z2021,Z2021⟩,⟨(R Z2759 u62 62),Z7418,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z186,(R (R Z4472 u29 29) u93 93),Z186,Z186⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5387 u124 124),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2175,Z6791,Z2175,Z2175⟩,⟨Z2946,(R Z7617 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4788 u29 29) u93 93),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1579,Z5675,Z1579,Z1579⟩,⟨(R u45 Z2309 45),(R (R Z6961 u28 28) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3318⟩,⟨⟨(R u78 Z698 78),Z4927,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z7240,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R Z5263 u29 29) u93 93),Z1031,Z1031⟩,⟨Z2055,Z6406,Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R Z7453 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z250,(R (R Z4530 u29 29) u93 93),Z250,Z250⟩,⟨(R u26 Z1312 26),Z5448,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2214 43),(R (R Z6839 u28 28) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),(R Z7711 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4810 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R Z5713 u29 29) u93 93),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z7004 u70 70) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩,⟨⟨Z774,(R Z4963 u124 124),Z774,Z774⟩,⟨Z1867,Z5802,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z7297 u16 16) u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4110 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1103,Z5294,Z1103,Z1103⟩,⟨Z2076,(R Z6588 u94 94),Z2076,Z2076⟩,⟨Z2834,Z7480,Z2834,Z2834⟩⟩,⟨⟨(R Z323 u23 23),Z4560,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1387,Z5476,Z1387,Z1387⟩,⟨(R u107 Z2236 107),Z6870,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R (R Z7762 u28 28) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4858 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5732 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2480,(R (R Z7059 u16 16) u94 94),Z2480,Z2480⟩,Z3437⟩,⟨⟨Z821,(R (R Z5011 u29 29) u93 93),Z821,Z821⟩,⟨Z1890,(R Z5854 u124 124),Z1890,Z1890⟩,⟨Z2650,(R (R (R Z7353 u16 16) u28 28) u94 94),Z2650,Z2650⟩,Z3722⟩⟩,⟨⟨⟨Z163,(R (R Z4328 u29 29) u93 93),Z163,Z163⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5369 u29 29) u93 93),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2092,(R Z6727 u70 70),Z2092,Z2092⟩,⟨(R u88 Z2876 88),Z7558,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u87 Z346 87),Z4718,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1411,Z5505,Z1411,Z1411⟩,⟨(R u43 Z2252 43),(R (R Z6927 u16 16) u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3238,(R Z7789 u94 94),Z3238,Z3238⟩⟩,⟨⟨Z606,Z4878,Z606,Z606⟩,⟨Z1777,Z5754,Z1777,Z1777⟩,⟨(R u113 Z2513 113),(R Z7173 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩,⟨⟨(R Z931 u90 90),Z5035,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1966,(R Z6072 u70 70),Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z7377 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z5215,Z1005,Z1005⟩,⟨Z2038,Z6298,Z2038,Z2038⟩,⟨(R u126 Z2771 126),(R Z7434 u28 28),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z190,Z4486,Z190,Z190⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z5394 u124 124),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2179,Z6802,Z2179,Z2179⟩,⟨(R u126 Z2978 126),Z7623,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4792,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1605,Z5687,Z1605,Z1605⟩,⟨(R u109 Z2319 109),(R Z6966 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3323⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4942,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1843,Z5779,Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R (R Z7248 u28 28) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4008 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,Z5268,Z1039,Z1039⟩,⟨Z2059,Z6422,Z2059,Z2059⟩,⟨Z2818,(R Z7457 u94 94),Z2818,Z2818⟩⟩,⟨⟨Z270,(R (R Z4536 u29 29) u93 93),Z270,Z270⟩,⟨(R u26 Z1316 26),(R (R Z5454 u29 29) u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2223 43),(R Z6849 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7735 u28 28) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4840,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1658,(R (R Z5718 u29 29) u93 93),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3384⟩,⟨⟨(R u78 Z806 78),Z4993,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1875,Z5813,Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R Z7305 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4212 u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R Z5307 u124 124),Z1113,Z1113⟩,⟨Z2080,(R (R Z6598 u64 64) u94 94),Z2080,Z2080⟩,⟨Z2846,(R Z7485 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z331,Z4572,Z331,Z331⟩,⟨Z1391,Z5481,Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z6875,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3195 126),(R (R Z7775 u64 64) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z565,Z4862,Z565,Z565⟩,⟨Z1742,(R (R Z5737 u29 29) u93 93),Z1742,Z1742⟩,⟨(R Z2484 u110 110),(R Z7073 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5015,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1924 109),Z5865,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R (R Z7358 u16 16) u28 28),Z2664,Z2664⟩,Z3758⟩⟩,⟨⟨⟨Z167,Z4340,Z167,Z167⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5374,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2096,(R Z6755 u94 94),Z2096,Z2096⟩,⟨(R u88 Z2882 88),(R (R Z7596 u28 28) u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z357,Z4743,Z357,Z357⟩,⟨Z1447,(R (R Z5655 u29 29) u93 93),Z1447,Z1447⟩,⟨(R u107 Z2273 107),(R Z6935 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3262,(R (R Z7793 u64 64) u94 94),Z3262,Z3262⟩⟩,⟨⟨Z613,Z4883,Z613,Z613⟩,⟨Z1781,(R Z5758 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩,⟨⟨Z936,Z5041,Z936,Z936⟩,⟨Z1981,(R Z6086 u70 70),Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3825,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z962 u23 23),(R (R Z5197 u29 29) u93 93),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6136 u94 94),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2734,Z7408,Z2734,Z2734⟩⟩,⟨⟨Z177,(R Z4358 u124 124),Z177,Z177⟩,⟨(R u87 Z1193 87),(R Z5379 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2101,Z6782,Z2101,Z2101⟩,⟨Z2887,(R Z7601 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4773 u29 29) u93 93),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5660 u29 29) u93 93) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6940 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3298,Z7819,Z3298,Z3298⟩⟩,⟨⟨Z618,Z4894,Z618,Z618⟩,⟨Z1807,Z5764,Z1807,Z1807⟩,⟨(R u49 Z2523 49),Z7194,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1020 88),Z5248,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2048,Z6328,Z2048,Z2048⟩,⟨(R u126 Z2778 126),(R Z7443 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4518 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1246 88),(R Z5409 u124 124),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z2203 u110 110),Z6812,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),(R Z7695 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z463,Z4798,Z463,Z463⟩,⟨(R u87 Z1616 87),Z5701,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2324 109),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩,⟨⟨(R Z747 u16 16),Z4951,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1856,(R Z5787 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7260 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4080 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1071 87),Z5276,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2064,Z6442,Z2064,Z2064⟩,⟨Z2827,(R Z7467 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z302,(R (R Z4549 u29 29) u93 93),Z302,Z302⟩,⟨(R u26 Z1327 26),(R (R Z5459 u29 29) u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2228 107),(R Z6854 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4850 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u88 Z1669 88),(R (R Z5724 u29 29) u93 93),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨Z2435,(R Z7022 u70 70),Z2435,Z2435⟩,Z3393⟩,⟨⟨Z813,(R (R Z5003 u29 29) u93 93),Z813,Z813⟩,⟨Z1882,(R Z5832 u124 124),Z1882,Z1882⟩,⟨Z2628,(R (R Z7323 u16 16) u94 94),Z2628,Z2628⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨(R u88 Z1125 88),Z5353,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2085,(R Z6650 u64 64),Z2085,Z2085⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7535 u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u87 Z336 87),Z4632,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1399,Z5489,Z1399,Z1399⟩,⟨(R u43 Z2245 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7781 u64 64) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4868,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1768,(R (R Z5743 u29 29) u93 93),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2677,(R (R Z7365 u16 16) u94 94),Z2677,Z2677⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z979 87),Z5204,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2017,(R Z6242 u16 16),Z2017,Z2017⟩,⟨(R Z2755 u62 62),(R Z7414 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z182,(R (R Z4469 u29 29) u93 93),Z182,Z182⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5384,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),Z7608,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u88 Z396 88),Z4777,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),Z5668,(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨(R u45 Z2306 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3310,(R Z7841 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4921,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1827 107),Z5769,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7218 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),(R (R Z5260 u29 29) u93 93),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2052,Z6350,Z2052,Z2052⟩,⟨Z2787,(R Z7450 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4526 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5445,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2211 43),(R Z6830 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3037 107),(R Z7701 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z486 78),Z4805,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1625,(R (R Z5710 u29 29) u93 93),Z1625,Z1625⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7001 u70 70) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3359⟩,⟨⟨Z752,Z4958,Z752,Z752⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R Z7271 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4094,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1100,Z5285,Z1100,Z1100⟩,⟨Z2068,(R (R Z6565 u28 28) u64 64),Z2068,Z2068⟩,⟨(R u87 Z2831 87),Z7475,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z315,Z4554,Z315,Z315⟩,⟨(R Z1382 u28 28),Z5473,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2233 107),Z6865,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7747 u28 28) u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4854 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5728 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7030 u64 64) u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3433⟩,⟨⟨(R u78 Z817 78),(R (R Z5007 u29 29) u93 93),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1887,(R Z5847 u124 124),Z1887,Z1887⟩,⟨Z2646,(R (R Z7344 u16 16) u94 94),Z2646,Z2646⟩,Z3715⟩⟩,⟨⟨⟨Z159,Z4310,Z159,Z159⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5366 u29 29) u93 93),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2089,(R (R Z6722 u70 70) u94 94),Z2089,Z2089⟩,⟨Z2872,Z7552,Z2872,Z2872⟩⟩,⟨⟨(R u87 Z343 87),Z4676,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1408,(R Z5496 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2249 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3235 u64 64),(R (R Z7786 u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z603,(R Z4873 u124 124),Z603,Z603⟩,⟨Z1772,(R (R Z5749 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z7141 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩,⟨⟨(R u26 Z894 26),Z5028,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1962,(R Z6050 u70 70),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7371 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R (R Z5211 u29 29) u93 93),Z992,Z992⟩,⟨Z2022,(R (R Z6289 u16 16) u64 64),Z2022,Z2022⟩,⟨(R u126 Z2762 126),Z7419,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z187,Z4474,Z187,Z187⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5389,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2176,(R Z6792 u64 64),Z2176,Z2176⟩,⟨Z2949,Z7618,Z2949,Z2949⟩⟩,⟨⟨Z406,Z4789,Z406,Z406⟩,⟨Z1582,Z5676,Z1582,Z1582⟩,⟨(R u45 Z2310 45),(R (R Z6962 u70 70) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3319⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4928,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1837,Z5774,Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z7242,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1032 88),(R (R Z5264 u29 29) u93 93),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2056,(R Z6410 u28 28),Z2056,Z2056⟩,⟨(R Z2813 u23 23),(R Z7454 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z263,(R (R Z4531 u29 29) u93 93),Z263,Z263⟩,⟨(R u26 Z1313 26),Z5450,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2217 43),(R Z6840 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3045 107),(R Z7732 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z498 78),Z4812,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5714 u29 29) u93 93) u124 124),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7005 u70 70) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3378⟩,⟨⟨Z776,Z4965,Z776,Z776⟩,⟨Z1870,Z5807,Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4194,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1104,Z5297,Z1104,Z1104⟩,⟨Z2077,(R Z6590 u94 94),Z2077,Z2077⟩,⟨Z2840,Z7481,Z2840,Z2840⟩⟩,⟨⟨Z328,Z4566,Z328,Z328⟩,⟨Z1388,Z5477,Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z6872,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3185 126),(R (R Z7765 u28 28) u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4859,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5733 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2481,(R Z7063 u16 16),Z2481,Z2481⟩,Z3439⟩,⟨⟨Z822,Z5012,Z822,Z822⟩,⟨(R u45 Z1892 45),Z5856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2651,(R (R Z7354 u16 16) u28 28),Z2651,Z2651⟩,Z3724⟩⟩,⟨⟨⟨Z164,Z4334,Z164,Z164⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5370 u29 29) u93 93) u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2093,(R (R Z6730 u64 64) u70 70),Z2093,Z2093⟩,⟨Z2878,(R Z7579 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z348,Z4734,Z348,Z348⟩,⟨Z1412,(R Z5507 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2269 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3258,(R (R Z7790 u64 64) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z608,Z4879,Z608,Z608⟩,⟨Z1778,Z5755,Z1778,Z1778⟩,⟨(R u113 Z2514 113),(R Z7177 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3512⟩,⟨⟨Z932,Z5036,Z932,Z932⟩,⟨Z1967,(R Z6074 u70 70),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z5218,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z2043,Z6308,Z2043,Z2043⟩,⟨(R u126 Z2774 126),(R Z7435 u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z192,Z4487,Z192,Z192⟩,⟨(R u88 Z1238 88),Z5396,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2195,Z6803,Z2195,Z2195⟩,⟨(R u126 Z2989 126),(R Z7626 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4793,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1606 87),Z5692,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),(R Z6967 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4943,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1847,(R Z5780 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z7255 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4040 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5269,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2060,Z6426,Z2060,Z2060⟩,⟨(R u87 Z2820 87),(R Z7458 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4538 u29 29) u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1317 26),(R (R Z5455 u29 29) u93 93),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2224 43),(R Z6850 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7736 u28 28) u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z512,Z4843,Z512,Z512⟩,⟨(R u88 Z1659 88),(R (R Z5719 u29 29) u93 93),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7010 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3385⟩,⟨⟨(R u78 Z807 78),Z4994,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1876,Z5818,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4236,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5309,Z1114,Z1114⟩,⟨Z2081,(R (R Z6600 u64 64) u94 94),Z2081,Z2081⟩,⟨Z2852,(R Z7488 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z332 87),Z4574,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨(R u107 Z2241 107),(R Z6880 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7776 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4863,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1753,(R (R Z5738 u29 29) u93 93),Z1753,Z1753⟩,⟨(R Z2485 u110 110),Z7078,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5017,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1925 109),(R Z5870 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2670,(R (R Z7360 u16 16) u28 28),Z2670,Z2670⟩,Z3759⟩⟩,⟨⟨⟨Z172,Z4342,Z172,Z172⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5375,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2097,Z6758,Z2097,Z2097⟩,⟨Z2883,(R Z7597 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z360,Z4747,Z360,Z360⟩,⟨Z1456,(R (R Z5656 u29 29) u93 93),Z1456,Z1456⟩,⟨(R u107 Z2275 107),(R (R Z6936 u28 28) u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3263,(R (R Z7795 u64 64) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z614,Z4884,Z614,Z614⟩,⟨Z1782,Z5760,Z1782,Z1782⟩,⟨(R u113 Z2518 113),Z7189,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩,⟨⟨(R Z957 u23 23),Z5043,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1990 u110 110),(R Z6088 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2719 113),Z7398,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z967 87),Z5198,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1996,Z6140,Z1996,Z1996⟩,⟨Z2737,(R Z7410 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z178,(R Z4360 u124 124),Z178,Z178⟩,⟨(R u87 Z1200 87),Z5381,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7602 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨(R Z1464 u124 124),(R (R Z5662 u29 29) u93 93),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2300 45),(R Z6941 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3304 126),(R Z7822 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4898 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1815 107),(R Z5765 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z7196,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3870,Z35,Z35⟩,⟨(R u88 Z1022 88),Z5254,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2049,Z6336,Z2049,Z2049⟩,⟨Z2779,(R (R Z7444 u28 28) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4520 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1253 88),Z5411,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z2204 u110 110),Z6813,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3007 43),(R (R Z7696 u28 28) u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u26 Z469 26),Z4801,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1617,Z5704,Z1617,Z1617⟩,⟨(R u109 Z2325 109),(R (R Z6993 u28 28) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨(R Z748 u16 16),Z4954,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1858,Z5789,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7261 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1072 87),Z5281,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2065,(R Z6446 u64 64),Z2065,Z2065⟩,⟨(R u87 Z2828 87),Z7469,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z305,(R (R Z4550 u29 29) u93 93),Z305,Z305⟩,⟨Z1360,(R (R Z5460 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3119 45),(R Z7742 u28 28),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4851 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1670,(R (R Z5725 u29 29) u93 93),Z1670,Z1670⟩,⟨(R Z2456 u64 64),(R Z7023 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3394⟩,⟨⟨(R u78 Z814 78),(R (R Z5004 u29 29) u93 93),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1884,Z5834,Z1884,Z1884⟩,⟨Z2633,(R Z7327 u16 16),Z2633,Z2633⟩,Z3707⟩⟩,⟨⟨⟨Z146,Z4276,Z146,Z146⟩,⟨Z1128,(R (R Z5363 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2086,Z6658,Z2086,Z2086⟩,⟨Z2867,(R Z7536 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z340 87),Z4654,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1403,Z5490,Z1403,Z1403⟩,⟨(R u43 Z2246 43),(R Z6895 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7782 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4869,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1769,(R (R (R Z5744 u29 29) u93 93) u124 124),Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R Z7138 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5024,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1955,Z6008,Z1955,Z1955⟩,⟨(R Z2678 u124 124),(R (R Z7366 u16 16) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z980 87),(R Z5205 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2018,(R Z6265 u16 16),Z2018,Z2018⟩,⟨(R Z2756 u62 62),Z7415,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z184,(R (R Z4470 u29 29) u93 93),Z184,Z184⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5385,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6789,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7612,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4781 u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1572,Z5671,Z1572,Z1572⟩,⟨(R u45 Z2307 45),(R (R Z6950 u70 70) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4922,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1828 107),Z5770,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z7238 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R Z5261 u29 29) u93 93),Z1029,Z1029⟩,⟨Z2053,(R Z6366 u94 94),Z2053,Z2053⟩,⟨Z2795,(R Z7451 u28 28),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4528 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),Z5446,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2212 43),Z6833,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R Z7703 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z489,Z4806,Z489,Z489⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5711 u29 29) u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2330 45),(R (R Z7002 u70 70) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨Z772,Z4959,Z772,Z772⟩,⟨Z1864,Z5798,Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R Z7294 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5287,Z1101,Z1101⟩,⟨Z2069,(R Z6578 u94 94),Z2069,Z2069⟩,⟨(R u87 Z2832 87),(R Z7478 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z318,Z4556,Z318,Z318⟩,⟨(R Z1383 u28 28),Z5474,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2234 107),(R Z6868 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7755 u28 28),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4855 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7031 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3434⟩,⟨⟨(R u78 Z818 78),(R (R Z5008 u29 29) u93 93),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1888,Z5849,Z1888,Z1888⟩,⟨Z2647,(R Z7351 u16 16),Z2647,Z2647⟩,Z3716⟩⟩,⟨⟨⟨Z160,Z4312,Z160,Z160⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5367 u29 29) u93 93),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2090,(R Z6724 u70 70),Z2090,Z2090⟩,⟨(R u88 Z2873 88),(R Z7556 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z344,Z4696,Z344,Z344⟩,⟨Z1409,Z5498,Z1409,Z1409⟩,⟨(R u43 Z2250 43),(R (R Z6919 u16 16) u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3236 u64 64),(R Z7787 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z604,Z4875,Z604,Z604⟩,⟨Z1774,(R (R (R Z5751 u29 29) u93 93) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩,⟨⟨Z906,Z5029,Z906,Z906⟩,⟨Z1964,(R (R Z6066 u70 70) u94 94),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z7372 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z5213,Z993,Z993⟩,⟨Z2023,(R (R Z6290 u16 16) u64 64),Z2023,Z2023⟩,⟨(R u126 Z2768 126),Z7420,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z188,Z4476,Z188,Z188⟩,⟨(R u88 (R u87 Z1235 87) 88),Z5392,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2177,(R Z6797 u94 94),Z2177,Z2177⟩,⟨(R u26 Z2956 26),Z7619,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4790,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1591,(R Z5677 u124 124),Z1591,Z1591⟩,⟨(R u45 Z2311 45),(R Z6963 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3321⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4936,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1840,Z5775,Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z7246,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1033 88),(R (R (R Z5265 u29 29) u93 93) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2057,(R Z6414 u94 94),Z2057,Z2057⟩,⟨Z2815,(R Z7455 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4532 u29 29) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1314 26),(R Z5451 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2221 43),(R Z6842 u28 28),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3047 u124 124),(R (R Z7733 u28 28) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z500,(R (R Z4838 u29 29) u93 93),Z500,Z500⟩,⟨(R u88 Z1656 88),(R (R Z5716 u29 29) u93 93),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7006 u70 70) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3380⟩,⟨⟨(R u78 Z804 78),(R (R Z4991 u29 29) u93 93),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1873,Z5810,Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R Z7302 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4196,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,Z5299,Z1105,Z1105⟩,⟨Z2078,(R Z6592 u94 94),Z2078,Z2078⟩,⟨Z2841,(R Z7482 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z329 87),Z4568,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1389,(R Z5478 u124 124),Z1389,Z1389⟩,⟨(R u107 Z2238 107),(R Z6873 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3186 126),(R (R Z7768 u28 28) u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4860,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5734 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u110 110),(R (R Z7067 u16 16) u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3460⟩,⟨⟨Z823,Z5013,Z823,Z823⟩,⟨(R u45 Z1898 45),(R Z5857 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2652,(R (R Z7356 u16 16) u28 28),Z2652,Z2652⟩,Z3735⟩⟩,⟨⟨⟨Z165,Z4336,Z165,Z165⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5372 u29 29) u93 93),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2094,(R Z6739 u94 94),Z2094,Z2094⟩,⟨(R u88 Z2879 88),(R (R Z7588 u28 28) u94 94),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z353,Z4736,Z353,Z353⟩,⟨Z1444,(R (R Z5653 u29 29) u93 93),Z1444,Z1444⟩,⟨(R u107 Z2270 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3260,(R Z7791 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z611,(R Z4880 u124 124),Z611,Z611⟩,⟨Z1779,Z5756,Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨(R Z933 u90 90),Z5038,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1969,(R Z6078 u70 70),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z7383 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1016 88),(R Z5219 u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2044,(R Z6314 u94 94),Z2044,Z2044⟩,⟨(R u126 Z2775 126),Z7436,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z193,(R (R Z4513 u29 29) u93 93),Z193,Z193⟩,⟨(R u88 Z1239 88),Z5398,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2196,(R Z6808 u28 28),Z2196,Z2196⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7629 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z455,Z4794,Z455,Z455⟩,⟨(R u87 Z1607 87),Z5694,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),(R Z6968 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩,⟨⟨Z724,Z4944,Z724,Z724⟩,⟨Z1849,Z5782,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),Z5270,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2061,Z6430,Z2061,Z2061⟩,⟨Z2821,(R Z7459 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4540 u29 29) u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1324 26),(R (R Z5456 u29 29) u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2225 43),(R Z6851 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3076 u28 28),(R (R Z7737 u28 28) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u43 Z519 43),Z4845,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u88 Z1660 88),(R (R Z5720 u29 29) u93 93),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7012 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3388⟩,⟨⟨Z808,Z4996,Z808,Z808⟩,⟨Z1877,Z5819,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R (R Z7310 u16 16) u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4242 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,(R (R Z5316 u29 29) u93 93),Z1115,Z1115⟩,⟨Z2082,Z6630,Z2082,Z2082⟩,⟨(R Z2861 u64 64),(R Z7492 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z333,Z4576,Z333,Z333⟩,⟨Z1394,Z5484,Z1394,Z1394⟩,⟨Z2242,(R Z6883 u64 64),Z2242,Z2242⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7777 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4864,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R (R Z5739 u29 29) u93 93),Z1754,Z1754⟩,⟨Z2486,(R Z7086 u94 94),Z2486,Z2486⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5018 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1930 109),Z5978,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R (R (R Z7361 u16 16) u28 28) u64 64),Z2673,Z2673⟩,Z3760⟩⟩,⟨⟨⟨Z174,Z4344,Z174,Z174⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5376,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2098,(R (R Z6769 u16 16) u28 28),Z2098,Z2098⟩,⟨(R u88 Z2884 88),(R Z7598 u94 94),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z366,(R Z4748 u124 124),Z366,Z366⟩,⟨(R Z1460 u90 90),(R (R Z5657 u29 29) u93 93),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2277 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3292 126),(R (R Z7796 u64 64) u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z615,Z4885,Z615,Z615⟩,⟨Z1784,Z5761,Z1784,Z1784⟩,⟨(R u113 Z2519 113),Z7191,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3525⟩,⟨⟨(R Z958 u23 23),(R Z5044 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z6100 u64 64) u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2720 113),(R Z7402 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30894 ok30894)
