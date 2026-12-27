import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s21771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008873016803344) (lf 90117) (lf 90117)) (node (lf 16308920467) (lf 9298023804341949300790) (lf 16308920467) (lf 16308920467)) (lf 1024093) (lf 3350935)) (node (node (lf 10403045515) (lf 927825091356999704) (lf 10403045515) (lf 10403045515)) (node (lf 17114325167) (lf 9298077853035035983936) (lf 17114325167) (lf 17114325167)) (lf 132506789159081) (lf 3473749)) (node (node (lf 3691192343) (lf 954855486422417448) (lf 3691192343) (lf 3691192343)) (node (lf 59928820162629) (lf 1144052852273938528) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946281) (lf 918841536031588368)) (node (node (lf 31339370061861) (lf 138550008840288) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327403610133) (lf 765703199876530214) (lf 64327403610133) (lf 64327403610133)) (lf 13872496542763149099064) (lf 136352529055802))) (node (node (node (lf 10000343173) (lf 7527136352371890192400) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 1116992771199860790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925315) (lf 3506473)) (node (node (lf 774698310208405636) (lf 7822338305145354944536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97926681079912863791333380) (lf 9298239982621621616704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772246187) (lf 3162467)) (node (node (lf 172045) (lf 864791195556511798) (lf 172045) (lf 172045)) (node (lf 100949364644900102929432590) (lf 127557509644336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1085498367919587536) (lf 83569326448664)) (node (node (lf 32438747488267) (lf 954858784151781422) (lf 32438747488267) (lf 32438747488267)) (node (lf 974919) (lf 7674728331454972461094) (lf 974919) (lf 974919)) (lf 16980599019) (lf 927851487487967304))) (node (node (node (lf 13356032135) (lf 1116971880478933008) (lf 13356032135) (lf 13356032135)) (node (lf 66524279021593) (lf 954873077803057210) (lf 66524279021593) (lf 66524279021593)) (lf 108203214782563847118569510) (lf 3359035)) (node (node (lf 11745222791) (lf 94569275064360) (lf 11745222791) (lf 11745222791)) (node (lf 15503794375) (lf 1144024264971386952) (lf 15503794375) (lf 15503794375)) (lf 9298240007367613317292) (lf 3309941)) (node (node (lf 319523) (lf 900825490133680192) (lf 319523) (lf 319523)) (node (lf 44535523123217) (lf 882782497342423052) (lf 44535523123217) (lf 44535523123217)) (lf 16980549875) (lf 109964250415176)) (node (node (lf 61027123601455) (lf 8855337970971087274030) (lf 61027123601455) (lf 61027123601455)) (node (lf 5973286937) (lf 17180327984) (lf 5973286937) (lf 5973286937)) (lf 14093884496544365527102) (lf 1144030862041055267))) (node (node (node (lf 92919001325701) (lf 954857689203769368) (lf 92919001325701) (lf 92919001325701)) (node (lf 35738356211759) (lf 138546787385402) (lf 35738356211759) (lf 35738356211759)) (lf 66528037642341) (lf 3457353)) (node (node (lf 3422724115) (lf 92365419659304) (lf 3422724115) (lf 3422724115)) (node (lf 8560262142083443769480) (lf 1135020364117311566) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192058031) (lf 3506557)) (node (node (lf 127005875314855) (lf 927853684967718988) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178595529) (lf 140747420860436) (lf 132505178595529) (lf 132505178595529)) (lf 16712130803) (lf 1135014320159031342)) (node (node (lf 35737416622121) (lf 1144009971320225838) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810587) (lf 9003083069142965534782) (lf 1810587) (lf 1810587)) (lf 141304358969585) (lf 756683906128085008)))) (node (node (node (node (lf 1138821) (lf 783705506442493968) (lf 1138821) (lf 1138821)) (node (lf 2007219) (lf 8855337975369133785142) (lf 2007219) (lf 2007219)) (lf 138553297895628) (lf 3293461)) (node (node (lf 7453250302387237781643) (lf 1116976278525132824) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1441187619047669808) (lf 9150512907644345892928) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8855486620552901755048) (lf 3490135)) (node (node (lf 3825410069) (lf 1134999473396383784) (lf 3825410069) (lf 3825410069)) (node (lf 100344827939109294114897932) (lf 855758701561626632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488510795824) (lf 1080971122617221136)) (node (node (lf 57728185999397) (lf 1144050656337707128) (lf 57728185999397) (lf 57728185999397)) (node (lf 102762974726248130400632852) (lf 936839987327270950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812360920) (lf 918841539252813888))) (node (node (node (lf 11074117765) (lf 8855301925681393827856) (lf 11074117765) (lf 11074117765)) (node (lf 135252682399922) (lf 9298239977124063477814) (lf 135252682399922) (lf 135252682399922)) (lf 7852630117) (lf 3326251)) (node (node (lf 43433863553039) (lf 1080947480969609240) (lf 43433863553039) (lf 43433863553039)) (node (lf 125908377247941) (lf 9372081002112122585152) (lf 125908377247941) (lf 125908377247941)) (lf 68727060930661) (lf 3424615)) (node (node (lf 12751945870) (lf 100067101638710) (lf 12751945870) (lf 12751945870)) (node (lf 1071971074416656582) (lf 6125057697579801018376) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7852679219) (lf 1135014318682636312)) (node (node (lf 129204227498123) (lf 7379562416274619760686) (lf 129204227498123) (lf 129204227498123)) (node (lf 1777863) (lf 1098971775351783466) (lf 1777863) (lf 1777863)) (lf 2072701) (lf 1135017070347386952))) (node (node (node (lf 40134925950983) (lf 9372026932528314974224) (lf 40134925950983) (lf 40134925950983)) (node (lf 11585104751532957843482) (lf 954875276826345530) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638257831) (lf 3522875)) (node (node (lf 1187857) (lf 1144008874627416104) (lf 1187857) (lf 1187857)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (lf 62129856897071) (lf 3408249)) (node (node (lf 10773348921001831055364) (lf 105564659777600) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750395977) (lf 747675607227482126) (lf 53331750395977) (lf 53331750395977)) (lf 16980582645) (lf 131954482970736)) (node (node (lf 34637770743823) (lf 918829987938271278) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564368537) (lf 140750642249776) (lf 14564368537) (lf 14564368537)) (lf 141304358953151) (lf 136352529055840))) (node (node (node (lf 110512261177481) (lf 1135001674298916888) (lf 110512261177481) (lf 110512261177481)) (node (lf 69823216705591) (lf 1144050653250650170) (lf 69823216705591) (lf 69823216705591)) (lf 66527500509225) (lf 3375437)) (node (node (lf 5704425491) (lf 7822284270745919422504) (lf 5704425491) (lf 5704425491)) (node (lf 5167996939) (lf 1135023662652194900) (lf 5167996939) (lf 5167996939)) (lf 140203773485263) (lf 3408255)) (node (node (lf 1035927981531660455) (lf 1117004869317623884) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132505178579089) (lf 8560036937906308562980) (lf 132505178579089) (lf 132505178579089)) (lf 17114783987) (lf 900827140072210486)) (node (node (lf 62125695688721) (lf 900819985864540214) (lf 62125695688721) (lf 62125695688721)) (node (lf 1663131) (lf 8781695128555888640080) (lf 1663131) (lf 1663131)) (lf 141304224751809) (lf 9150341744470226436112)))) (node (node (node (node (lf 1597575) (lf 8855256889685120040976) (lf 1597575) (lf 1597575)) (node (lf 2007189) (lf 7822347328837284118582) (lf 2007189) (lf 2007189)) (lf 12986944728738600517712) (lf 3440925)) (node (node (lf 9887797105876965343236) (lf 7600923333064909127704) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 565315) (lf 9150539929242110165056) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3490139)) (node (node (lf 118757524668552) (lf 9372062974519473537064) (lf 118757524668552) (lf 118757524668552)) (node (lf 8707854109071898132620) (lf 81369430884372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192107217) (lf 94568201084952)) (node (node (lf 89464347826477860678582280) (lf 7822239238048180518958) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9002984002601856041108) (lf 855775192826708006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315186392) (lf 105559559266368))) (node (node (node (lf 13221798021) (lf 7527172381168909221904) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558553) (lf 927847081589604410) (lf 35737953558553) (lf 35737953558553)) (lf 16443580645) (lf 3211569)) (node (node (lf 9731956871) (lf 9372026936926361485336) (lf 9731956871) (lf 9731956871)) (node (lf 8412634141899923931268) (lf 954873078608461896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057873069) (lf 3375473)) (node (node (lf 532505) (lf 1144014372453990454) (lf 532505) (lf 532505)) (node (lf 1071970524325265550) (lf 140746615619592) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 66528306159701) (lf 107213658783784)) (node (node (lf 15906218125) (lf 8855301942174068244526) (lf 15906218125) (lf 15906218125)) (node (lf 1777753) (lf 8781695107665167712298) (lf 1777753) (lf 1777753)) (lf 1711436586065690716) (lf 112163273048140))) (node (node (node (lf 40134926016521) (lf 9150341748868272947224) (lf 40134926016521) (lf 40134926016521)) (node (lf 2072769) (lf 1080977167783411770) (lf 2072769) (lf 2072769)) (lf 15503777959) (lf 3473729)) (node (node (lf 114908697059469) (lf 9150368779262130241576) (lf 114908697059469) (lf 114908697059469)) (node (lf 99135754527527676485877768) (lf 1135019264605683788) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826438291535) (lf 3506553)) (node (node (lf 11611185285) (lf 1144019870012129344) (lf 11611185285) (lf 11611185285)) (node (lf 62127843418129) (lf 140747018207246) (lf 62127843418129) (lf 62127843418129)) (lf 16980549861) (lf 878301994572759086)) (node (node (lf 91276186993368266130636814) (lf 9371873826633658515502) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1007709) (lf 140753058463792) (lf 1007709) (lf 1007709)) (lf 1153061709118619886) (lf 1144046259834699888))) (node (node (node (lf 7379454317793767399558) (lf 783709904489005080) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953575607) (lf 900825485033406528) (lf 12953575607) (lf 12953575607)) (lf 136904835915945) (lf 3359055)) (node (node (lf 10268876947) (lf 9298023796645367906344) (lf 10268876947) (lf 10268876947)) (node (lf 13893214411) (lf 9372026969911710318676) (lf 13893214411) (lf 13893214411)) (lf 140203773255855) (lf 3539327)) (node (node (lf 1384489) (lf 1117005968829251662) (lf 1384489) (lf 1384489)) (node (lf 1080978823360086160) (lf 1044925280483147812) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16577781943) (lf 1080971125167358006)) (node (node (lf 11216124826914795094032) (lf 1116992771199549494) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6510321741) (lf 1157564759124410560) (lf 864785696119324688)))) (node (node (node (node (lf 1089541) (lf 1080943082922786832) (lf 1089541) (lf 1089541)) (node (lf 31339772796951) (lf 8855392018564662329398) (lf 31339772796951) (lf 31339772796951)) (lf 1876163) (lf 3195173)) (node (node (lf 95117487743109) (lf 9150449835259330035736) (lf 95117487743109) (lf 95117487743109)) (node (lf 1663171) (lf 1116998268757999680) (lf 1663171) (lf 1663171)) (lf 7181262891) (lf 3440993)) (node (node (lf 1269787) (lf 95669055127598) (lf 1269787) (lf 1269787)) (node (lf 61028197556239) (lf 5570494512) (lf 61028197556239) (lf 61028197556239)) (lf 141303419347177) (lf 864774695835664408)) (node (node (lf 127554691580068) (lf 9371765740242601426990) (lf 127554691580068) (lf 127554691580068)) (node (lf 974937) (lf 140748628885542) (lf 974937) (lf 974937)) (lf 8389615675) (lf 1116999922857476160))) (node (node (node (lf 11208302727) (lf 8855355968876922372112) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 1116998268757737530) (lf 66524279136281) (lf 66524279136281)) (lf 15369543845) (lf 3408183)) (node (node (lf 13892722831) (lf 900814494748966952) (lf 13892722831) (lf 13892722831)) (node (lf 6912811079) (lf 9371900862525073948744) (lf 6912811079) (lf 6912811079)) (lf 132507057627309) (lf 3506545)) (node (node (lf 794689) (lf 131952938975290) (lf 794689) (lf 794689)) (node (lf 62127843434573) (lf 882782497342357516) (lf 62127843434573) (lf 62127843434573)) (lf 68727329300565) (lf 107214062059566)) (node (node (lf 34637904994347) (lf 7527172397661583638574) (lf 34637904994347) (lf 34637904994347)) (node (lf 5973385241) (lf 114354578456624) (lf 5973385241) (lf 5973385241)) (lf 9445872513900345131228) (lf 113262784675918))) (node (node (node (lf 92919001325703) (lf 864785696656195608) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564735) (lf 1135023662652096570) (lf 1564735) (lf 1564735)) (lf 62129454243881) (lf 3227973)) (node (node (lf 936828446616682632) (lf 8855256902879259574312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 128107132035209) (lf 9150539936938691559502) (lf 128107132035209) (lf 128107132035209)) (lf 132507192090831) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 109962706288712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 1153035863346249742) (lf 62128917192721) (lf 62128917192721)) (lf 8121147507) (lf 927848737299611694)) (node (node (lf 131404458746023) (lf 9371900848231422787630) (lf 131404458746023) (lf 131404458746023)) (node (lf 104576584825608356753915930) (lf 1071971067906097208) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555360443678910) (lf 7084234350616960499728))) (node (node (node (lf 5033517067) (lf 819738701508034584) (lf 5033517067) (lf 5033517067)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (lf 136904835899593) (lf 3490127)) (node (node (lf 117108257235077) (lf 7822338313941447966760) (lf 117108257235077) (lf 117108257235077)) (node (lf 1679437) (lf 1135039055815114848) (lf 1679437) (lf 1679437)) (lf 9372026984762365821102) (lf 878297594512916496)) (node (node (lf 31339370061863) (lf 1117009267364134996) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728707) (lf 1098968476816965668) (lf 1728707) (lf 1728707)) (lf 13872496543863466164280) (lf 112163272884282)) (node (node (lf 32439284424723) (lf 7822284278442500816950) (lf 32439284424723) (lf 32439284424723)) (lf 8389369941) (lf 3227907) (lf 94567664451600))))) (node (node (node (node (node (lf 90119) (lf 6715398548333900709904) (lf 90119) (lf 90119)) (node (lf 133053122240658) (lf 9371810780636921724982) (lf 133053122240658) (lf 133053122240658)) (lf 14832804045) (lf 3514795)) (node (node (lf 11476787339) (lf 954846689523875864) (lf 11476787339) (lf 11476787339)) (node (lf 1144019871287656622) (lf 9371864829330008408128) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 136904835670185) (lf 3490133)) (node (node (lf 3691175943) (lf 9371900844932887904296) (lf 3691175943) (lf 3691175943)) (node (lf 59928551661581) (lf 9372063014101892137072) (lf 59928551661581) (lf 59928551661581)) (lf 62129722695761) (lf 79171279937552)) (node (node (lf 26940786647049) (lf 139649520484448) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135043605) (lf 1153014974235623462) (lf 64327135043605) (lf 64327135043605)) (lf 141303956283625) (lf 138551552344122))) (node (node (node (lf 11074084997) (lf 7600923328666862616592) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407757334) (lf 1135007169977778230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990851) (lf 3162411)) (node (node (lf 918813498284261508) (lf 918817893310365720) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 117111747322053) (lf 9372026958916594040896) (lf 117111747322053) (lf 117111747322053)) (lf 9224444023324234301610) (lf 3228003)) (node (node (lf 1279072873453092876) (lf 900819992575541302) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 131405666967751) (lf 17181597744) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011731837136) (lf 83569326710808)) (node (node (lf 58827831894059) (lf 95663954542638) (lf 58827831894059) (lf 58827831894059)) (node (lf 974871) (lf 8781587019075087368230) (lf 974871) (lf 974871)) (lf 17114816755) (lf 954873085252239432))) (node (node (node (lf 891803995215036551) (lf 1134986279256850448) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11511308769138242289688) (lf 109957605818426) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16040927463) (lf 3391803)) (node (node (lf 13892706439) (lf 1080958479844114472) (lf 13892706439) (lf 13892706439)) (node (lf 13490512007) (lf 7822347340931912024140) (lf 13490512007) (lf 13490512007)) (lf 1957999) (lf 3342709)) (node (node (lf 352291) (lf 918839888643194944) (lf 352291) (lf 352291)) (node (lf 62128917192783) (lf 140746884055052) (lf 62128917192783) (lf 62128917192783)) (lf 16443662549) (lf 113262785298510)) (node (node (lf 61026184060943) (lf 9150485876150976970798) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120901657) (lf 1044939574134423600) (lf 8120901657) (lf 8120901657)) (lf 14093884494345342271550) (lf 1144030862041055299))) (node (node (node (lf 110511187370117) (lf 94568201322520) (lf 110511187370117) (lf 110511187370117)) (node (lf 69823350956087) (lf 139646433230906) (lf 69823350956087) (lf 69823350956087)) (lf 66528037642313) (lf 3490121)) (node (node (lf 10403094675) (lf 1080956277062320168) (lf 10403094675) (lf 10403094675)) (node (lf 8560262142083443753096) (lf 1144027563506270286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203907735759) (lf 3539325)) (node (node (lf 100617059360903) (lf 954875282731991116) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858284177) (lf 747687701318516772) (lf 114912858284177) (lf 114912858284177)) (lf 17114800375) (lf 1144021519413788718)) (node (node (lf 62125695688745) (lf 9372062977818008420398) (lf 62125695688745) (lf 62125695688745)) (node (lf 2056403) (lf 1153052359242137662) (lf 2056403) (lf 2056403)) (lf 141304358969537) (lf 7084306408210998558736)))) (node (node (node (node (lf 1597573) (lf 819734300911386640) (lf 1597573) (lf 1597573)) (node (lf 16443138197) (lf 7822338321638029361206) (lf 16443138197) (lf 16443138197)) (lf 794719) (lf 3408153)) (node (node (lf 1155085) (lf 1143997876692008984) (lf 1155085) (lf 1155085)) (node (lf 17248559295) (lf 9298086860234290741312) (lf 17248559295) (lf 17248559295)) (lf 9150634525732254580904) (lf 3359067)) (node (node (lf 3825410057) (lf 1144006672785342504) (lf 3825410057) (lf 3825410057)) (node (lf 8707854109071898132676) (lf 78070896001038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577312605488242360368) (lf 1135014318145765392)) (node (node (lf 31339370061833) (lf 1144052855360962684) (lf 31339370061833) (lf 31339370061833)) (node (lf 9003002018649834406084) (lf 1044926379994775590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410315284712) (lf 927848738507571264))) (node (node (node (lf 13221601413) (lf 9150449830861283524624) (lf 13221601413) (lf 13221601413)) (node (lf 135252212596902) (lf 9372026953419035902006) (lf 135252212596902) (lf 135252212596902)) (lf 7315693637) (lf 3359023)) (node (node (lf 43433863536647) (lf 1116976278525444120) (lf 43433863536647) (lf 43433863536647)) (node (lf 117111747289221) (lf 7822338331533634011208) (lf 117111747289221) (lf 117111747289221)) (lf 68727060930637) (lf 3457383)) (node (node (lf 1556622) (lf 1080963977670688822) (lf 1556622) (lf 1556622)) (node (lf 936862535504150670) (lf 1153011673687425032) (lf 936862535504150670) (lf 936862535504150670)) (lf 9224480056519836713138) (lf 1144021517937393688)) (node (node (lf 95669055742090) (lf 7527136368864564609070) (lf 95669055742090) (lf 95669055742090)) (node (lf 2023641) (lf 1044928579018096682) (lf 2023641) (lf 2023641)) (lf 14020088513050675347548) (lf 1144024269602144328))) (node (node (node (lf 22541666164741) (lf 774711505085333528) (lf 22541666164741) (lf 22541666164741)) (node (lf 11585104749883086422042) (lf 1144026463994478650) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 16040911047) (lf 3375425)) (node (node (lf 3288473613) (lf 7379481348182792060968) (lf 3288473613) (lf 3288473613)) (node (lf 57729796874309) (lf 9298113888429124780108) (lf 57729796874309) (lf 57729796874309)) (lf 69826572574799) (lf 3424633)) (node (node (lf 11611218085) (lf 1080969475228827712) (lf 11611218085) (lf 11611218085)) (node (lf 62127843418185) (lf 8781397854696597929998) (lf 62127843418185) (lf 62127843418185)) (lf 136905641205973) (lf 136352529481848)) (node (node (lf 61027123585067) (lf 927837187193028654) (lf 61027123585067) (lf 61027123585067)) (node (lf 16711885001) (lf 1071971067906097200) (lf 16711885001) (lf 16711885001)) (lf 141304358887615) (lf 138551552344160))) (node (node (node (lf 110512261243017) (lf 1144008873553674264) (lf 110512261243017) (lf 110512261243017)) (node (lf 69823216705583) (lf 7527172407557188288576) (lf 69823216705583) (lf 69823216705583)) (lf 136905372803303) (lf 3391821)) (node (node (lf 5704458261) (lf 864783493874843688) (lf 5704458261) (lf 5704458261)) (node (lf 7181295691) (lf 1144030862041153620) (lf 7181295691) (lf 7181295691)) (lf 140203773485231) (lf 3441023)) (node (node (lf 1035923583082487942) (lf 954876382243618894) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132505178546321) (lf 1153012775078117412) (lf 132505178546321) (lf 132505178546321)) (lf 16577880247) (lf 918841538581725238)) (node (node (lf 62126769446953) (lf 954863182198292534) (lf 62126769446953) (lf 62126769446953)) (node (lf 2056347) (lf 1153051260938453072) (lf 2056347) (lf 2056347)) (lf 141304224686273) (lf 783720902826508304)))) (node (node (node (node (lf 1597579) (lf 9371765723749927010320) (lf 1597579) (lf 1597579)) (node (lf 134152365310100) (lf 927841585239539766) (lf 134152365310100) (lf 134152365310100)) (lf 106994141370981130044981282) (lf 3473693)) (node (node (lf 95117487743115) (lf 7822284261949826400280) (lf 95117487743115) (lf 95117487743115)) (node (lf 614467) (lf 9298113881832055013440) (lf 614467) (lf 614467)) (lf 7315742763) (lf 3318163)) (node (node (lf 14496768148) (lf 864786797510000686) (lf 14496768148) (lf 14496768148)) (node (lf 8707854107422429315212) (lf 90165523972132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419363561) (lf 107213927677976)) (node (node (lf 128104447402121) (lf 819750796135940142) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 936839987327336486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410180968664) (lf 107215269396544))) (node (node (node (lf 7231862348606289805445) (lf 900799096754339856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 66524816023607) (lf 954868679756480570) (lf 66524816023607) (lf 66524816023607)) (lf 15638241477) (lf 3244337)) (node (node (lf 96216999387271) (lf 819749701456150568) (lf 96216999387271) (lf 96216999387271)) (node (lf 8412670170696942895236) (lf 8855392028460266979400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307900154029) (lf 3408241)) (node (node (lf 794649) (lf 105564659515450) (lf 794649) (lf 794649)) (node (lf 1712209) (lf 666609713886167052) (lf 1712209) (lf 1712209)) (lf 68727329415253) (lf 1080971124227833896)) (node (node (lf 1062944631225090188) (lf 9150449847353957941294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288981) (lf 1153049059365027882) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675347548) (lf 1080976073842098252))) (node (node (node (lf 40134926082057) (lf 783720903363379224) (lf 40134926082057) (lf 40134926082057)) (node (lf 16980123821) (lf 116554675683386) (lf 16980123821) (lf 16980123821)) (lf 9076870068535266164902) (lf 3506497)) (node (node (lf 114908697059465) (lf 9371729708147047514152) (lf 114908697059465) (lf 114908697059465)) (node (lf 128107132035271) (lf 1144026463994642508) (lf 128107132035271) (lf 128107132035271)) (lf 61029808201775) (lf 3187075)) (node (node (lf 1026915284316102788) (lf 918844286689706056) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 62128917192777) (lf 8781451897892126474254) (lf 62128917192777) (lf 62128917192777)) (lf 16980549845) (lf 107214061125678)) (node (node (lf 91277957943850287122137102) (lf 954858784957300782) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 680011) (lf 1099009158747635760) (lf 680011) (lf 680011)) (lf 1153061709118619838) (lf 1144052856904466556))) (node (node (node (lf 7379454317793767399556) (lf 8855220865286147522584) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 140200686117047) (lf 8855337980866691924032) (lf 140200686117047) (lf 140200686117047)) (lf 136905372803301) (lf 3408207)) (node (node (lf 117108257235091) (lf 9371810772940340330536) (lf 117108257235091) (lf 117108257235091)) (node (lf 15772262603) (lf 9372062998708729348180) (lf 15772262603) (lf 15772262603)) (lf 9372026984762366017742) (lf 13087014947)) (node (node (lf 26940786663461) (lf 1135020367338766414) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080978823225868432) (lf 140748494602276) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9372063017957968363702) (lf 1144021519950659638)) (node (node (lf 11216124835161333678096) (lf 1144014369366425654) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 8389402717) (lf 1157564759124345024) (lf 900814493138354192)))) (node (node (node (node (lf 4630618117) (lf 1116971880478621712) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508531) (lf 9150539923744552026166) (lf 65424767508531) (lf 65424767508531)) (lf 1925351) (lf 3227941)) (node (node (lf 112709673787525) (lf 9298023787849274884120) (lf 112709673787525) (lf 112709673787525)) (node (lf 1613893) (lf 1135012667535917120) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3473761)) (node (node (lf 483355) (lf 1080959579624177710) (lf 483355) (lf 483355)) (node (lf 100949364644900102929465414) (lf 6375800880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303419347153) (lf 878307490654584856)) (node (node (lf 1044928033423917192) (lf 864786790262194222) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 729111) (lf 7674701309857208188966) (lf 729111) (lf 729111)) (lf 8523833403) (lf 1135014321366990912))) (node (node (node (lf 13355786375) (lf 927820694518611984) (lf 13355786375) (lf 13355786375)) (node (lf 35737953443865) (lf 1135012667535654970) (lf 35737953443865) (lf 35737953443865)) (lf 9003074085041038983332) (lf 3424567)) (node (node (lf 113811198713999) (lf 918828893258481704) (lf 113811198713999) (lf 113811198713999)) (node (lf 5302181895) (lf 1080973869248675912) (lf 5302181895) (lf 5302181895)) (lf 130307497500845) (lf 3178869)) (node (node (lf 6509764625) (lf 136350985551930) (lf 6509764625) (lf 6509764625)) (node (lf 44535523155985) (lf 1071933684510490636) (lf 44535523155985) (lf 44535523155985)) (lf 13724918087124272316500) (lf 107214598930486)) (node (node (lf 26941189349391) (lf 7600959373956556062766) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510288969) (lf 127550328602672) (lf 6510288969) (lf 6510288969)) (lf 2089087) (lf 116561319559252))) (node (node (node (lf 84122371432581) (lf 900814493675225112) (lf 84122371432581) (lf 84122371432581)) (node (lf 35738356244535) (lf 1144030862041055290) (lf 35738356244535) (lf 35738356244535)) (lf 66527500755017) (lf 3375433)) (node (node (lf 114358941237388) (lf 9150404808059149271080) (lf 114358941237388) (lf 114358941237388)) (node (lf 7969930299079227113608) (lf 9298113889528636407886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192090799) (lf 3416479)) (node (node (lf 100617059377319) (lf 1080973873275338824) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858317001) (lf 1153049057485979662) (lf 114912858317001) (lf 114912858317001)) (lf 8523817079) (lf 954870335063883822)) (node (node (lf 131403384938639) (lf 1080959575597514798) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 1071984262045827128) (lf 1810643) (lf 1810643)) (lf 141304359002361) (lf 684626314640162832))) (node (node (node (lf 9597722763) (lf 8855256894083166552088) (lf 9597722763) (lf 9597722763)) (node (lf 12819292335) (lf 7822338327135587500096) (lf 12819292335) (lf 12819292335)) (lf 136904835899561) (lf 3375445)) (node (node (lf 14295441557) (lf 918826689403387944) (lf 14295441557) (lf 14295441557)) (node (lf 59928820162635) (lf 1144046255204073568) (lf 59928820162635) (lf 59928820162635)) (lf 9372026984762097385646) (lf 107212047859728)) (node (node (lf 26940786663433) (lf 1144030865128407124) (lf 26940786663433) (lf 26940786663433)) (node (lf 1990867) (lf 140748494667812) (lf 1990867) (lf 1990867)) (lf 13872496543863466033208) (lf 116561319460922)) (node (node (lf 63225878470707) (lf 864791190456238134) (lf 63225878470707) (lf 63225878470707)) (lf 761941) (lf 3252619) (lf 1080958478233501712))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783705503892357136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466533) (lf 7822320307239519846454) (lf 1466533) (lf 1466533)) (lf 16980353237) (lf 3358983)) (node (node (lf 11476885643) (lf 83569326637080) (lf 11476885643) (lf 11476885643)) (node (lf 1581121) (lf 7822347334334842257472) (lf 1581121) (lf 1581121)) (lf 9150666052579048063176) (lf 3359063)) (node (node (lf 1253401) (lf 1080956277062631464) (lf 1253401) (lf 1253401)) (node (lf 100344237589254090412032012) (lf 738665111249780744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722499121) (lf 79171280199696)) (node (node (lf 57727649128485) (lf 1117024660526923888) (lf 57727649128485) (lf 57727649128485)) (node (lf 102762974726248130400632900) (lf 91263223595046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641238745) (lf 139651063988282))) (node (node (node (lf 13221568645) (lf 7822284257551779889168) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841255) (lf 1144014369366736950) (lf 105015642841255) (lf 105015642841255)) (lf 1089999768121016514) (lf 3195179)) (node (node (lf 918828891447050372) (lf 927825092565123096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 112713432342661) (lf 9298276011418640646208) (lf 112713432342661) (lf 112713432342661)) (lf 1941613) (lf 3309923)) (node (node (lf 1261710) (lf 918834391085056054) (lf 1261710) (lf 1261710)) (node (lf 131405666967695) (lf 107757710114872) (lf 131405666967695) (lf 131405666967695)) (lf 1153054011731804368) (lf 107212585041944)) (node (node (lf 10994736874783047434250) (lf 1080959575597203502) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 103367511432038938879508502) (lf 8781695105466144456742) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747) (lf 109964249792584))) (node (node (node (lf 1122313) (lf 1143993478645809168) (lf 1122313) (lf 1122313)) (node (lf 67623924949035) (lf 1080973869248479290) (lf 67623924949035) (lf 67623924949035)) (lf 16577798375) (lf 3440955)) (node (node (lf 13892968591) (lf 1116987276863143976) (lf 13892968591) (lf 13892968591)) (node (lf 13893165191) (lf 954875277631717452) (lf 13893165191) (lf 13893165191)) (lf 62129856929871) (lf 3252619)) (node (node (lf 417827) (lf 927847087897952320) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 1153035863212032012) (lf 53331750412305) (lf 53331750412305)) (lf 139104933028069) (lf 116561320181844)) (node (node (lf 34637770743847) (lf 9371846805035894243374) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564368585) (lf 1098982770468175920) (lf 14564368585) (lf 14564368585)) (lf 115457101795695841518534718) (lf 1144030866671910996))) (node (node (node (lf 92919001391241) (lf 1080958478770372632) (lf 92919001391241) (lf 92919001391241)) (node (lf 69823350956079) (lf 1117024657037197370) (lf 69823350956079) (lf 69823350956079)) (lf 66528037642281) (lf 3244363)) (node (node (lf 945853788618653843) (lf 1116985074618155048) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1663051) (lf 1080980466318442580) (lf 1663051) (lf 1663051)) (lf 140203907735727) (lf 3359103)) (node (node (lf 127005875364007) (lf 112161729544268) (lf 127005875364007) (lf 127005875364007)) (node (lf 132505178595473) (lf 747687701855387684) (lf 132505178595473) (lf 132505178595473)) (lf 16712130791) (lf 107214597996598)) (node (node (lf 35737416622097) (lf 9372080992216517935150) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728667) (lf 1153035866970128452) (lf 1728667) (lf 1728667)) (lf 141304358904001) (lf 756683908678221840)))) (node (node (node (node (lf 1138823) (lf 7084369458605781860368) (lf 1138823) (lf 1138823)) (node (lf 1351829) (lf 918834385984782390) (lf 1351829) (lf 1351829)) (lf 778319) (lf 3490073)) (node (node (lf 5167489035) (lf 7379562404179991855128) (lf 5167489035) (lf 5167489035)) (node (lf 17181450430) (lf 954868680561950784) (lf 17181450430) (lf 17181450430)) (lf 9150666052579047833768) (lf 3391835)) (node (node (lf 84628054252196339615170568) (lf 9372026945722454507560) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8117504253868195217548) (lf 1071934784022405134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13577312604388730732592) (lf 1144021517400522768)) (node (node (lf 57728186064937) (lf 819750793585803310) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117540287063797563540) (lf 1071947978161651750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153058410315284696) (lf 954870336271843392))) (node (node (node (lf 11074183301) (lf 9298023783451228373008) (lf 11074183301) (lf 11074183301)) (node (lf 135252682399910) (lf 900825483422728250) (lf 135252682399910) (lf 135252682399910)) (lf 7852564549) (lf 3457327)) (node (node (lf 9731956875) (lf 1134990677303361560) (lf 9731956875) (lf 9731956875)) (node (lf 125907840311429) (lf 8855355999663247949896) (lf 125907840311429) (lf 125907840311429)) (lf 13429734148749317144652) (lf 3178861)) (node (node (lf 12751945870) (lf 1116992774689718326) (lf 12751945870) (lf 12751945870)) (node (lf 1071971074416656526) (lf 1153012773199069192) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2007157) (lf 107213927809064)) (node (node (lf 128654538793098) (lf 7822284274044454305838) (lf 128654538793098) (lf 128654538793098)) (node (lf 2023623) (lf 9002866885365735079978) (lf 2023623) (lf 2023623)) (lf 1711436586065756268) (lf 927853686511222860))) (node (node (node (lf 22541666230281) (lf 7084306412609045069848) (lf 22541666230281) (lf 22541666230281)) (node (lf 94905178124557991190806554) (lf 954876376337989690) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040911015) (lf 3408193)) (node (node (lf 5435957261) (lf 7600842277067709333544) (lf 5435957261) (lf 5435957261)) (node (lf 99135754527527676485877828) (lf 9371900864724097204300) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 69826572574767) (lf 3449251)) (node (node (lf 95119098552453) (lf 1116998272247857216) (lf 95119098552453) (lf 95119098552453)) (node (lf 62128917192781) (lf 1153012773601722382) (lf 62128917192781) (lf 62128917192781)) (lf 16712114405) (lf 138551552737404)) (node (node (lf 61026049810447) (lf 8855364992568851546158) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564270233) (lf 140751447654448) (lf 14564270233) (lf 14564270233)) (lf 140204578824383) (lf 139651063988320))) (node (node (node (lf 7379454313395251101828) (lf 783709901938868248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 69823216672815) (lf 7600959383852160712768) (lf 69823216672815) (lf 69823216672815)) (lf 132506789404841) (lf 3457357)) (node (node (lf 5704425477) (lf 8855301938875533361192) (lf 5704425477) (lf 5704425477)) (node (lf 5302214667) (lf 9150666041026793046100) (lf 5302214667) (lf 5302214667)) (lf 140203773452495) (lf 3473791)) (node (node (lf 1035927981128999046) (lf 113261241172046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1080978823360118984) (lf 90163711967268) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114783975) (lf 954870335600754742)) (node (node (lf 62125695639569) (lf 100062001053750) (lf 62125695639569) (lf 62125695639569)) (node (lf 1126020867216195738) (lf 1153052362060709992) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 141303956250817) (lf 819749699845537808)))) (node (node (node (node (lf 1597587) (lf 864770297587777552) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 8855364996966898057270) (lf 1499191) (lf 1499191)) (lf 1892581) (lf 3490077)) (node (node (lf 112709673787531) (lf 864774697781821464) (lf 112709673787531) (lf 112709673787531)) (node (lf 1614019) (lf 9371900858127027437632) (lf 1614019) (lf 1614019)) (lf 7449960523) (lf 3375457)) (node (node (lf 118757524668552) (lf 900815594529030190) (lf 118757524668552) (lf 118757524668552)) (node (lf 8707854109071898083468) (lf 116009617195046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192074449) (lf 107212584730648)) (node (node (lf 128104447385737) (lf 8855256906177794457646) (lf 128104447385737) (lf 128104447385737)) (node (lf 729171) (lf 1044926379994841126) (lf 729171) (lf 729171)) (lf 2056315) (lf 1080971125838446656))) (node (node (node (lf 79187223900077411688054791) (lf 8855337954478412857360) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31339772715033) (lf 105559559241786) (lf 31339772715033) (lf 31339772715033)) (lf 15638241445) (lf 3260721)) (node (node (lf 113809185431687) (lf 94569274753064) (lf 113809185431687) (lf 113809185431687)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (lf 132507057823917) (lf 3457393)) (node (node (lf 532497) (lf 109962706092090) (lf 532497) (lf 532497)) (node (lf 44535523156041) (lf 747674507715854348) (lf 44535523156041) (lf 44535523156041)) (lf 68727597867109) (lf 1116999921246863400)) (node (node (lf 1433647) (lf 9298023799943902789678) (lf 1433647) (lf 1433647)) (node (lf 5973385289) (lf 9003083058147849257002) (lf 5973385289) (lf 5973385289)) (lf 1711436585663037532) (lf 1135019269370642508))) (node (node (node (lf 84122371432583) (lf 819749700382408728) (lf 84122371432583) (lf 84122371432583)) (node (lf 2072749) (lf 1080980466318344250) (lf 2072749) (lf 2072749)) (lf 1908841) (lf 3522881)) (node (node (lf 79724123619464) (lf 819747495050919976) (lf 79724123619464) (lf 79724123619464)) (node (lf 128106595147913) (lf 954876377143345230) (lf 128106595147913) (lf 128106595147913)) (lf 69826438094895) (lf 3219847)) (node (node (lf 1368103) (lf 927851485944463432) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 1044913185855307790) (lf 53331750363153) (lf 53331750363153)) (lf 9298276040563618513108) (lf 878307492130979886)) (node (node (lf 131403384971407) (lf 9150539919346505515054) (lf 131403384971407) (lf 131403384971407)) (node (lf 1007691) (lf 140753863868464) (lf 1007691) (lf 1007691)) (lf 1153061709118554302) (lf 774702708455309328))) (node (node (node (lf 5033271307) (lf 819738698957897752) (lf 5033271307) (lf 5033271307)) (node (lf 12953575599) (lf 9150485886046581620800) (lf 12953575599) (lf 12953575599)) (lf 132506789388489) (lf 3440975)) (node (node (lf 14295408787) (lf 900812290893873192) (lf 14295408787) (lf 14295408787)) (node (lf 13758980235) (lf 9372081013107238862932) (lf 13758980235) (lf 13758980235)) (lf 9372026984762366017710) (lf 878285499884830736)) (node (node (lf 31338833174565) (lf 116559776055380) (lf 31338833174565) (lf 31338833174565)) (node (lf 696403) (lf 936838887815708708) (lf 696403) (lf 696403)) (lf 2039929) (lf 107215269134394)) (node (node (lf 11216124835161333628944) (lf 7379562420672666271798) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 794717) (lf 1157564758855909568) (lf 918828891647868944)))) (node (node (node (node (lf 4630814725) (lf 1143993478645497872) (lf 4630814725) (lf 4630814725)) (node (lf 93694038668630720082395158) (lf 9371900852629469298742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990887) (lf 3326247)) (node (node (lf 112711552868493) (lf 9371810764144247308312) (lf 112711552868493) (lf 112711552868493)) (node (lf 46734412161093) (lf 1144019866924875840) (lf 46734412161093) (lf 46734412161093)) (lf 15906726091) (lf 3490145)) (node (node (lf 1269907) (lf 1116988376643207214) (lf 1269907) (lf 1269907)) (node (lf 100948774286038799349235726) (lf 104459175182384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419314385) (lf 918841536568459288)) (node (node (lf 127554691563656) (lf 900815587818029102) (lf 127554691563656) (lf 127554691563656)) (node (lf 680007) (lf 8781505954281794551846) (lf 680007) (lf 680007)) (lf 8255266875) (lf 1144021520621748288))) (node (node (node (lf 11208351879) (lf 954842292282884112) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023593) (lf 1144019866924613690) (lf 66524816023593) (lf 66524816023593)) (lf 1892455) (lf 3506487)) (node (node (lf 11745222795) (lf 927836092513239080) (lf 11745222795) (lf 11745222795)) (node (lf 6912794631) (lf 1117002666804510792) (lf 6912794631) (lf 6912794631)) (lf 139104127393965) (lf 3228021)) (node (node (lf 6510092313) (lf 138550008840250) (lf 6510092313) (lf 6510092313)) (node (lf 53331750412361) (lf 1098955282677366796) (lf 53331750412361) (lf 53331750412361)) (lf 139104933028083) (lf 13087637562)) (node (node (lf 61026184060971) (lf 7822320302841473335342) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120967257) (lf 130849266139184) (lf 8120967257) (lf 8120967257)) (lf 14093884496544902529118) (lf 1080980471888609364))) (node (node (node (lf 92918464454789) (lf 918828892184739864) (lf 92918464454789) (lf 92918464454789)) (node (lf 35738356244527) (lf 131948912312378) (lf 35738356244527) (lf 35738356244527)) (lf 66527500754985) (lf 3408201)) (node (node (lf 114358941237384) (lf 864783491727310888) (lf 114358941237384) (lf 114358941237384)) (node (lf 8560226109437932765320) (lf 9371900865823608832078) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735783) (lf 3441021)) (node (node (lf 96218610196615) (lf 1117002670294368328) (lf 96218610196615) (lf 96218610196615)) (node (lf 132505178595533) (lf 747678905762365460) (lf 132505178595533) (lf 132505178595533)) (lf 8121147447) (lf 107214061436974)) (node (node (lf 1071961176664260774) (lf 1116988373153349678) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810635) (lf 1099005860212703288) (lf 1810635) (lf 1810635)) (lf 141304359002353) (lf 8855121781696298680336))) (node (node (node (lf 10403029131) (lf 9371765728147973521432) (lf 10403029131) (lf 10403029131)) (node (lf 140200551833775) (lf 918839883542921280) (lf 140200551833775) (lf 140200551833775)) (lf 136905372803273) (lf 3391829)) (node (node (lf 14295408773) (lf 927833888658145320) (lf 14295408773) (lf 14295408773)) (node (lf 59928551710789) (lf 1135043453861691488) (lf 59928551710789) (lf 59928551710789)) (lf 9372022478413690945710) (lf 878307490117713936)) (node (node (lf 57727649128487) (lf 131952938975328) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728659) (lf 9003056033251550101540) (lf 1728659) (lf 1728659)) (lf 113643491687329514818043960) (lf 13087014970)) (node (node (lf 12282388627) (lf 8855301946572114755638) (lf 12282388627) (lf 12282388627)) (lf 8389369933) (lf 3293443) (lf 1116987275252531216))))) (node (node (node (node (node (lf 1106053) (lf 7084333429808762830864) (lf 1106053) (lf 1106053)) (node (lf 1466517) (lf 900819987475267638) (lf 1466517) (lf 1466517)) (lf 16980353229) (lf 3244301)) (node (node (lf 13624500363) (lf 1080947480969297944) (lf 13624500363) (lf 13624500363)) (node (lf 4362543153) (lf 927847082797678656) (lf 4362543153) (lf 4362543153)) (lf 9150666052579048063144) (lf 3424599)) (node (node (lf 1677893641) (lf 1116985074618466344) (lf 1677893641) (lf 1677893641)) (node (lf 100344827939109294114947084) (lf 74772361117704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992464) (lf 107212048171024)) (node (node (lf 31338833158153) (lf 1135043457082949752) (lf 31338833158153) (lf 31338833158153)) (node (lf 102762089264516544363790356) (lf 855775192826642470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303956185305) (lf 900827140743299136))) (node (node (node (lf 10000375941) (lf 864770299735310352) (lf 10000375941) (lf 10000375941)) (node (lf 104465887019174) (lf 9150666024534118629430) (lf 104465887019174) (lf 104465887019174)) (lf 7852597349) (lf 3244331)) (node (node (lf 1171471) (lf 954846690329395224) (lf 1171471) (lf 1171471)) (node (lf 117111478853765) (lf 9372062987713613070400) (lf 117111478853765) (lf 117111478853765)) (lf 68727060930667) (lf 3342691)) (node (node (lf 1556634) (lf 954863188104085558) (lf 1556634) (lf 1556634)) (node (lf 131405532684431) (lf 17180549176) (lf 131405532684431) (lf 131405532684431)) (lf 1153054011597586640) (lf 1080971123154092056)) (node (node (lf 129204361732267) (lf 1135002771930955822) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777875) (lf 1153049059096592422) (lf 1777875) (lf 1777875)) (lf 1144052860663513322) (lf 1080973874818842696))) (node (node (node (lf 22541666164743) (lf 9150666003643397701648) (lf 22541666164743) (lf 22541666164743)) (node (lf 11585104751532957909018) (lf 1144024264971190330) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638257863) (lf 3506491)) (node (node (lf 7600842263877932630150) (lf 1135001675372658728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8486430125394151096454) (lf 8855392030659290234956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856897103) (lf 3375481)) (node (node (lf 1315106069458231330) (lf 954868685662224448) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 62127843434513) (lf 1153049057351761932) (lf 62127843434513) (lf 62127843434513)) (lf 139104933028053) (lf 13087637600)) (node (node (lf 25841409253391) (lf 7600977388355065577518) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711885013) (lf 140750239547440) (lf 16711885013) (lf 16711885013)) (lf 141304358985919) (lf 131954482479200))) (node (node (node (lf 110511187435657) (lf 1116987275789402136) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638576148527) (lf 1144046255204073530) (lf 34638576148527) (lf 34638576148527)) (lf 62129453998121) (lf 3293515)) (node (node (lf 1220629) (lf 7379562412976084877352) (lf 1220629) (lf 1220629)) (node (lf 5302231115) (lf 1117009263874277460) (lf 5302231115) (lf 5302231115)) (lf 132507191861423) (lf 3383707)) (node (node (lf 819750800968704134) (lf 1080976072298594380) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912724066449) (lf 7674593222366639472676) (lf 114912724066449) (lf 114912724066449)) (lf 16712130743) (lf 878307492667850806)) (node (node (lf 62126769446959) (lf 864791188308705334) (lf 62126769446959) (lf 62126769446959)) (node (lf 2056395) (lf 1153049061109858372) (lf 2056395) (lf 2056395)) (lf 141304224751857) (lf 8855193839290336739344)))) (node (node (node (node (lf 1204359) (lf 819734303461523472) (lf 1204359) (lf 1204359)) (node (lf 2007205) (lf 8855355989767643299894) (lf 2007205) (lf 2007205)) (lf 1040479) (lf 3391773)) (node (node (lf 5167521805) (lf 7527136356769936703512) (lf 5167521805) (lf 5167521805)) (node (lf 1597507) (lf 8855392024062220468288) (lf 1597507) (lf 1597507)) (lf 9150666052578913616040) (lf 3440987)) (node (node (lf 10268868744) (lf 9298275998224501112872) (lf 10268868744) (lf 10268868744)) (node (lf 8707800064226900869260) (lf 738671708319547412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419363565) (lf 94568200822808)) (node (node (lf 57727649128457) (lf 7600878309163263246382) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002018649834406036) (lf 140748628820006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933528) (lf 105559559241763))) (node (node (node (lf 13221666949) (lf 9371810759746200797200) (lf 13221666949) (lf 13221666949)) (node (lf 35737953558569) (lf 918839882200645690) (lf 35737953558569) (lf 35737953558569)) (lf 15906709733) (lf 3178801)) (node (node (lf 96216999387275) (lf 1143997876692320280) (lf 96216999387275) (lf 96216999387275)) (node (lf 7822338331541218279556) (lf 7822347338732888768584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139104396091627) (lf 3285391)) (node (node (lf 204817) (lf 1135007173199233078) (lf 204817) (lf 204817)) (node (lf 1071971074416623758) (lf 140746615554056) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 68727597867123) (lf 878307491728326696)) (node (node (lf 11611185293) (lf 864786792409727022) (lf 11611185293) (lf 11611185293)) (node (lf 135254427451590) (lf 1153025969620500522) (lf 135254427451590) (lf 135254427451590)) (lf 1711436586065756252) (lf 954875284275494988))) (node (node (node (lf 40133852274697) (lf 756688306724732952) (lf 40133852274697) (lf 40133852274697)) (node (lf 1581229) (lf 113256140750906) (lf 1581229) (lf 1581229)) (lf 16577781927) (lf 3440961)) (node (node (lf 79724190736521) (lf 783718700582027304) (lf 79724190736521) (lf 79724190736521)) (node (lf 99135754527523827993837576) (lf 1117004865827766348) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 62129856700463) (lf 3473785)) (node (node (lf 11342749829) (lf 1135012670757371968) (lf 11342749829) (lf 11342749829)) (node (lf 53331750395921) (lf 78069084061710) (lf 53331750395921) (lf 53331750395921)) (lf 16712114389) (lf 139651064365182)) (node (node (lf 61026049777679) (lf 9150512897748741242926) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711884953) (lf 1099005860212703280) (lf 16711884953) (lf 16711884953)) (lf 140204310388927) (lf 1135039060579942512))) (node (node (node (lf 7379454317793297612932) (lf 7084333434206809341976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106115691372719) (lf 7822320312737077985344) (lf 106115691372719) (lf 106115691372719)) (lf 136904835915977) (lf 3490125)) (node (node (lf 10182981044251920580612) (lf 9150449844055423057960) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99740291179273090748661770) (lf 9298239993616737894484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452463) (lf 3506559)) (node (node (lf 1035927981531652230) (lf 1080977171810222158) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 941365585509941392) (lf 936838887815643172) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783927) (lf 107214598307894)) (node (node (lf 62126769446929) (lf 1080963973643714614) (lf 62126769446929) (lf 62126769446929)) (lf 6510321749) (lf 1157564759124410608) (lf 94567664140304)))) (node (node (node (node (lf 873778601320824964) (lf 79171280125968) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339772796967) (lf 954863183003811894) (lf 31339772796967) (lf 31339772796967)) (lf 1925349) (lf 3522845)) (node (node (lf 112711552835723) (lf 8855301930079440338968) (lf 112711552835723) (lf 112711552835723)) (node (lf 1630403) (lf 1080969471202164800) (lf 1630403) (lf 1630403)) (lf 7449960491) (lf 3408225)) (node (node (lf 14496768136) (lf 927837192293302318) (lf 14496768136) (lf 14496768136)) (node (lf 61028331806795) (lf 855775194236043302) (lf 61028331806795) (lf 61028331806795)) (lf 141303419363537) (lf 864774695634100248)) (node (node (lf 92919873962120) (lf 9150404811357684154414) (lf 92919873962120) (lf 92919873962120)) (node (lf 729159) (lf 1071947978161717286) (lf 729159) (lf 729159)) (lf 8523849851) (lf 1116998268757737507))) (node (node (node (lf 9597689991) (lf 918813495263854608) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136297) (lf 1080969471201902650) (lf 66524279136297) (lf 66524279136297)) (lf 16443547845) (lf 3359031)) (node (node (lf 11745239183) (lf 864785697729937448) (lf 11745239183) (lf 11745239183)) (node (lf 5302198343) (lf 9298113886230101524552) (lf 5302198343) (lf 5302198343)) (lf 139104396091597) (lf 3482023)) (node (node (lf 794641) (lf 11543511098) (lf 794641) (lf 794641)) (node (lf 53331750412365) (lf 855760899175481356) (lf 53331750412365) (lf 53331750412365)) (lf 68727597867093) (lf 1144021519011135528)) (node (node (lf 26941189349415) (lf 9371810776238875213870) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120901717) (lf 104457765847088) (lf 8120901717) (lf 8120901717)) (lf 17249050861) (lf 1144026468625399884))) (node (node (node (lf 92918464454791) (lf 94568201011224) (lf 92918464454791) (lf 92918464454791)) (node (lf 16913006764) (lf 1117009263874179130) (lf 16913006764) (lf 16913006764)) (lf 66528037642343) (lf 3547567)) (node (node (lf 936828446616682632) (lf 819747497601056808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 128106595131529) (lf 8855392031758801862734) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735787) (lf 3375485)) (node (node (lf 30239724216359) (lf 954873083708735560) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843385361) (lf 1071934784022183950) (lf 62127843385361) (lf 62127843385361)) (lf 2023543) (lf 900827139535339566)) (node (node (lf 105015105872015) (lf 9298113871936450363438) (lf 105015105872015) (lf 105015105872015)) (node (lf 614427) (lf 1153049059901898802) (lf 614427) (lf 614427)) (lf 1153061708850118846) (lf 684626312090026000))) (node (node (node (lf 2885804043) (lf 7084369463003828371480) (lf 2885804043) (lf 2885804043)) (node (lf 140200686117039) (lf 9298059838636526469184) (lf 140200686117039) (lf 140200686117039)) (lf 132506789388457) (lf 3457359)) (node (node (lf 10268876933) (lf 9150485872852442087464) (lf 10268876933) (lf 10268876933)) (node (lf 15772278987) (lf 1117024657037197408) (lf 15772278987) (lf 15772278987)) (lf 8855513644349823500462) (lf 107213927612432)) (node (node (lf 57727112241189) (lf 1080980470345105492) (lf 57727112241189) (lf 57727112241189)) (node (lf 1745107) (lf 1044925280483213348) (lf 1745107) (lf 1745107)) (lf 13872496543863466164312) (lf 109964249595962)) (node (node (lf 1466419) (lf 7527136373262611120182) (lf 1466419) (lf 1466419)) (lf 6241820749) (lf 1157563659344281792) (lf 954857688666898448)))) (node (node (node (node (lf 9463472261) (lf 7379562399781945344016) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855654) (lf 1080963973644025910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892547) (lf 3375401)) (node (node (lf 112711552835717) (lf 900803494800850968) (lf 112711552835717) (lf 112711552835717)) (node (lf 55531042054213) (lf 9150666030031676768320) (lf 55531042054213) (lf 55531042054213)) (lf 16040943787) (lf 3514795)) (node (node (lf 1269899) (lf 1135002775152721966) (lf 1269899) (lf 1269899)) (node (lf 100949364644900102929465358) (lf 116012436029488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153054011731837160) (lf 954870333587488792)) (node (node (lf 1400875) (lf 927837185984905262) (lf 1400875) (lf 1400875)) (node (lf 679959) (lf 1153025969352065062) (lf 679959) (lf 679959)) (lf 17114833147) (lf 918844288233209928))) (node (node (node (lf 13355835527) (lf 1080943082923098128) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023577) (lf 927851479636181050) (lf 66524816023577) (lf 66524816023577)) (lf 7047274535) (lf 3326265)) (node (node (lf 13892706443) (lf 954857690277511208) (lf 13892706443) (lf 13892706443)) (node (lf 13893181639) (lf 1135017065582428232) (lf 13893181639) (lf 13893181639)) (lf 9298240007368015970476) (lf 3277173)) (node (node (lf 303139) (lf 139649520484410) (lf 303139) (lf 303139)) (node (lf 62127843434569) (lf 140746883989516) (lf 62127843434569) (lf 62127843434569)) (lf 16712114419) (lf 107215270019136)) (node (node (lf 34637904994343) (lf 900815589428756526) (lf 34637904994343) (lf 34637904994343)) (node (lf 8120901705) (lf 134148203675696) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902398014) (lf 1135023667417153620))) (node (node (node (lf 110510650499205) (lf 927836091439497240) (lf 110510650499205) (lf 110510650499205)) (node (lf 69823350956091) (lf 136347495694394) (lf 69823350956091) (lf 69823350956091)) (lf 57731273269289) (lf 3424585)) (node (node (lf 114358941221000) (lf 954855485616898088) (lf 114358941221000) (lf 114358941221000)) (node (lf 8560262138234951729288) (lf 1117005965339394126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192058063) (lf 3473789)) (node (node (lf 100616656707719) (lf 1135017068803883080) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858316945) (lf 1071938082557001748) (lf 114912858316945) (lf 114912858316945)) (lf 8523800631) (lf 1080971124630487086)) (node (node (lf 1071952929991475342) (lf 1135002771931267118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056413) (lf 140753058463800) (lf 2056413) (lf 2056413)) (lf 141304359002305) (lf 774711504548462608))) (node (node (node (lf 13624254603) (lf 864774695634288664) (lf 13624254603) (lf 13624254603)) (node (lf 17114325175) (lf 9150503900445091135552) (lf 17114325175) (lf 17114325175)) (lf 136905372803241) (lf 3424597)) (node (node (lf 954846693886673028) (lf 9150512894450206359592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 59928551710733) (lf 1144050653250650208) (lf 59928551710733) (lf 59928551710733)) (lf 1974385) (lf 900827137522073616)) (node (node (lf 57728185999399) (lf 136350985551968) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 765703199339659302) (lf 1744981) (lf 1744981)) (lf 13872496543862660726840) (lf 131954482479162)) (node (node (lf 16308953267) (lf 9150449851752004452406) (lf 16308953267) (lf 16308953267)) (lf 761933) (lf 3318163) (lf 1135001673762045968))))))
set_option maxRecDepth 524288 in
private def p21771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d45b94cc78b36103c66085bf0dca1b9c34a8c89198b19f44a04cc38b36103c66186c689bf25342ad893307ea0ef465f8ca3129a0ef42ad859b081e33042df86e50dce1a54208833309bd330e37386e50b7e330465144df99860f344a084df067a0fac4a280b90249330e199873f022e327403383eb09bd330612c826b025602dc4894cbf8b360f84203894307ea103c09b8127024a1fc412c80b90b7e251437283370dce1a54208495b88ca11a44ad4cbd856e0b4265dc5db1973158c2c6435b869a0d4c1a1894312820d6c4a245fd800a1a4c2fe438f8aa60e3a65bc06706d6037226fc941067a0d244a28943096e0bc418585b9086e149c29184df091532d634f868299671b9c3384cb1809a014442d4caf8fe6014c3ea4cad881e156c6564c9b84da326a656c4cd0a16170c62d86b099570e6c1cc822285470ddc151445186ee11421a0c469077e014415b834105a132a609c8c9e994f1774272c4e50ba91ad635b86b4994b15942358588994704dc3f84ca18bb6158c2e94b8783c2055c5c34c9f8262218a1c7c377080a0e3a64ec125022e044c05680f10fbd326e0ab82229933074c376862d8d6e18b264bc13310b132561bb838e992715ec625cc4b0db13246425857a991f03f407a8016991b13942fb4c5582d608aa280c3f90a01312e36d86c88a03165c2ad8375076e14dc2804c478792044a460c3750a6e0e22459c3e1024d19f60338c088a030e2433e86830db61a7c36486e90dc215dc2de85010b55212e60286c88fbf016c02a80168e5b312c46088b304e204ac3968133026e212c3ef80b1187a232602d88c781ee043a462c55b1889088611088c3848e18e4321c6db0c8518de3738636917f13ac45d48bd98b61b1a342c6e70d0a0e9245dc5690ada109232ac6570ca922e637686778d6e19da45bc401116b14dc2d748b3916632344608c47116e22d408d83b107560ea445d88c508160fd4099813710961f7c1e483cd117e22e41ba88bd119231fc2ef85e5118e230c2cc853718aa322245ec40b117623142ae859b04d216fc37286e90dce1b6c34a868d08220f64199833d05ca31d445e4c8d91821cb4099813710961f7c631c113022e00840788c62871f03ec1c74c8b877e118c2bf4c8987760d4c2084c8381720d6a61dc365065d16862b3858c895f11cc21284af0b4216e245dc8bb187531de1388c3d006e04aa45dcc831192312c45d85e9118e165c46083f50bda230c1e7840f0e5a04dc3ef8113022e008402a806711720eec1a984110d2a1b9c3728c3d1166157c2df8269116930f61388c65184e047400b48bb9906232461e83cf0b1a159c45988b504d2166c08b8557075a103c46083f5026e1f7c03388b9077616fc37286e70d2a10441998349067a22ec63b88bc990f105c244463b8d9a18ea642c6db0db216c2619cc330dc91af636286bc9907158c62388b70bc631fa640c4e3065131fe13c85d318fb0fac0934c7b8b4a168c2124c7986f6168c2954c7785e231d605c832a98e70ddc201838e87170ddc1c742a385460e2a638c2e5062531be04580d498db0ddc1c54c698d3e1a72039c28109ca175a038c071000e01ca61bc473186d13be27584ef0849151629f854d084914f62f085630a7a15142cf8c6898d716642d74c698ba2319e26b84dd08493196138812698c7015400b8c61823e02b40924c5f879611f42c84c41988219f262ec69518b71b9c3724c59881e157c13185be98af157c1318c4498ab30042d74c538db61b6233fc67f0b5e1b3436e4c518cfa1b6c32e4c4f8422044a626c6cd0cfd312e62388b69893152412b4c4782722302622c40f0b2e30bc2df8c438db2310636d86e88c1719f436d860a987f09e42e94c3d842230e461dc84b0266230261cc3cf0225300660086d8986f158c23584250b4a135c2e8460f8db6183a61ac69d0d3e1b42619c6e70c9530c62b78228985f165c2d74c2d8ac630ae2a78c29878e1632613c11f024d114620182a30719113e228844f075d30962b785d28c0311443004c23807205aa610c02701491ab60d384248c1b1a7c30646198d5a186260ec4491839307e1e78114983b00f40b74c1b8fb204dc44a4c1980ee071c0d24c178796120c2c74c158586005a361c3c5075d10c621884888c0301040b645938c021b0a2c5c58b0756164a5fac44d007a2fd235fc041075d1abe35786be8dab00f40b546ad8daa18c2041c08309f512b635684ac8d4f18a4351c4130c021a9a193c297007e0c9c22582c68c4b1b543124609852a00c421c82b28bff17fc30446238da6188a18ac3c9022d0c3e18a83dd061d196636286588c3700c421c81528bf71b1430d44c18bf61a8c20944bf895a188c36986ac836306c425f84170981304e2198484982308dc1208876981f2314233895c981b1b2c366864e8cc31b3c247c6b70cc1123624784150919127e24f84f697ef2fdc09682e3823e005a160c2c1058605ba16ec2e307520b72605c3cd022930261e68116980f1a5c602c6db0cf9022608f8088980719fc366861098031b6c34b4bff85ce0c1233cc6ef0636180e301867886b70afc178835b06552ff6178830a89f7127c0d644f989f6106c27c4bfb879e045a5fcc11b048d2fde08e812c97eb076c0b74bf3886212125f8c3c3047215ea5f7c40b081a2b7a03fc07d00fe0fb20a4c13f0291) (ReplayFast.packedGroup 6 0x4842d883090dc21a7c3374913996a1b82191c3b508021cfc09b87f10646244c499859912a22f462f08c5492a324cc205873f12a22f446608945067a13542088c5d0b8131562b1858d0b2214fc61b4c4f98a20b32624c84b0af9311e0568bc38162005a590c3bd16412c8e11b855d0af51b6629b84690db215da590cc930b5d2c7e36485769243156c2cb83b70a6e15ec36cc6c90db61b6445b469d807e095a169c0fb188d00fe169803f1951015619e8cbc807f0b4c3968055007e1a741e783cd027225f40f5897f047a24dc09a87f912422c7c2a0cc0d0511015634e80550bb6158c2a0405585a61cb409c8055047a25fa02ac2d300aa00fc34e81390e5a04d43fc897d03d62484144864f0d9a1b2c33e8b1f92fe1cb44be8465091a25641df8671125209fc5e1492184b2097409580b712311a761698ca905a61cb44908b1f079e0f3434e4b1f92420b4c58f8747026a2fec61c8b210ff12c7e169872d163e08f43a581350226045c3fe8b2181e21f7c08f8c9c963f0b4c02a8921007e1cb44c1859b04be103c4bf897d0ab607ac2df865f98660a2202ac921126d00fe169803f00aa0f3c654453d8d9a197a02ac2d3007e01544908c9f0e8e14f22a0cc490b1901561698ca905a604e4169803f126e179c09a87f913061d1c2cd825f06461d1c5e8896d13061cb448c81e109aa15042b38bfb0b22163461c805508d6082c62a45419232260c2078283125204ac2af8157014e32642e2403f85a600fc590872d05a600fc58f8139195217742cf83ab0ba2138c26183b1079225644bf874712ea25b4234840d056e15044b2833505ce0a7418d8b23059915062ee859f080e150258fcb1f16430f3465446178cae185a58fc1390d3b1a744ac403f85a632a4169803f124204d433e87f8924304e416946e580ce044201fc2d3027200fc4ac45b9866a25922a8c59f0502329a01fc6e50bba167c39682d3027204d43fc897f0e8e309465f823d08d225b42dc896518ea0cd448c81e1007e15b449085508b7317742cf8407096e313c2dc492192521d1c396836918ea24640b481571709154649487470e5a31c46618918807f17744b6859f184a24a43a3872d0ba201cc26e891902d2055c01f8921163e0cd44b28541896e16e42a0855118cd248628a8b8a807f0f6c1f083af024a00fc16346e585a604e44ac872d05a61a7649b897f130611a41df823d0cb7156c2cd825f09bf15fc363844b8dce103c37285be864731c41b48c7485a7252464b89490d3a167c1698ca10bb6137c2b185d1184a0a0465183cf0cb61cb4490891302ae252c0f1894106a6119c58f8b21075e112c191860109ee321c5c54b2187ca2c8458a8c1d02492c7e58f8b89198f18041d7469d92a2252449984df12960b4c396869d194533162cd840f04d2157c2df469d87ea166c1e78cc10d3a196c4a0469d881e0eec1a9846719121a5434c86e70d9a1b9432f85bf07420b440228bfa89bf0b4c39f853d09be252229ec5e7079e158c29e858c89bf0b4c09b84df0fe119e62b3859089bf137c0338bfa89bf1cfc5e889450bce1a7420583cf1282137c15b86791737159c2a4858c8cf324cc4a88cc10b361cfc490855f17360da44a182e718ea244c26a86790b8931d605b8125023a047c3ef8111184203525cdc92112662544660873f0e5a31c4489828302ae04ac5cd80b102cd31c605b82e381ba049402a805b023a0b8a5e8c0b9024a047408f87df17f51a761e783db07c2049409380b1017202dc141856717f616441d7806708d60b1a169c2d30aa7325c4a4435b8a0e0c6c2528c7085a7252416989510b3e25341fa835b0bba328c396894b0e7e154c08e811f0fbe1a7460489408da30afc1b18c748d3b11941de840b19120d4c34e869f0da21ae4338892104fe15bc2ec812b098602dc28581e3122519c611b86698aba15fa2a9c94b0e5a049c092827f0502172c05880b91242244c0b3894503c6133c0ab8b8c86b725341de83f508160b4c4a8859f0e5a309449082370aba154c232857f0d961b3434c8411026e0d6c1a187f1017225122a9c2d312a20fd44a58ca30cfa154a32dc067022d154e2cf8cbf128a2f444a6872d077a102c39f894108d2137c15b855306d2250c173865b0dce19c418e831b014e130c09285d1023a047c1d587df022d196e32d82cd053a251c1c7c3c9071d154e2cf8cbf128a253461289210aba1cb411b85530cd1309613f8c248cd3167c65f894512820adc4a6872d08d23314261831b0ce21b9c363865b0cd215f4168852d008a16e425284b71286037c04583068aa71cfc17282e7128612dc188830b0b72026c2a9855105653316396859f0ba217542b7856d050224844898cc382d2055c5c94cbf89c602e42e883ad18752f464a6872d07c2101c2028127024a250c4a3827f0502029c05880b91242059c4898945046e055c19b8bd112820dac5c94bd185ce0cdc1de840b08d20a7415b82cd063a2c8e659865a85a724cc169894d0ab616ec4a485f507ea0ef465f8ca30b36103c66085bf0dca1b9c34a8411198a137e199873f06920cf44a18945096e02e4178812506560c4408e811f058a026c00b42d986ea0e1a169c94d0ab624cc396894907ea0ef426f894b08ca330c2bf82371242331c3f8835903da2c8c5e88bcd091a0b4c1e682d9075e2cbc2b88187090e)) (q (ReplayFast.packedGroup 6 0xb4018838c9aa3107c21084f69a9f05bc2b6844d0bb135361ea831a9a970dac24082e099a30fa40964451878a1142015c02700560e32623c4d5056e0b9c66885c491773514623812a816722ec2eb40af815e02cc00b4d4980ba015c00b4d4798f622fe2e988bf0ba9332e03480dc8cbb0a741f78bff0cd6332a162c2b7189e0b3432e866b02422ffa05ac2c5016a0caa16ec06905b9351608e81269a870dac06f40e5823a03926a0c57b189616d269fc11d07d934f6173831e86130d2c1844d3b84ea34e605b812a9a6f0eac63f4d3587c234ce13c81269a6309d40954c49876e31241c44d2f8b3212ac2d84d2d8d0e1b82656c2e70d0d0b76240836b05b931762318cac888f31742084445888e11141d74d2b87de0e22694c3b307720ed444f4d278abe112e22584109a4b0a7416c4d23922630ba649c597192616fa690c57b1a3f30d42084d1d8ab615745124bf197e218c645e8cc48c4b18943184d1b80d63022225c44b0d290c2e20384b70615346667a83209a2f14dc2bd4c998ac6174c64c85d69a2b11240b74d13899a170a688c1e9099a142a344c4c10bf113260628330892b125426486889a1f166c13585be9a1b1a345f84d0b869e0d544a94ccd85360c32651c5ed18bd326e1358ce297fb156c2bd494f82b606624a6c045032d252e2f18cb89293076c27b4947890616420c1c183178119865e4838316c113b627684e9084915f6330857c928b047c05f812492870b1c1d7484b909615da4a0c29b0625192612386490dc5154e03d80a0870f3184079430787aa0c1a04ac9490aa602541e4869d070e045a3f8c2e70ccd0e1e0328ca286470adc4a8409592960e1c4a0894917fa0c8c04a894e8e7f01940ce4095928e039c1ae89430aa603c407b80950d390d761f783b306920a7466640958aa61cfc1ae833306aa0cf43f8894500ca037c06e8095016a005a1aec407096e0fbc1d9855308221a5434b8cb3180a0b6414d835d128a0adc651806506d2037464d830a926711fc2c5432381ce251c1f783b30646253429b8389189a1b7462a8932864725042a983cf0646251a257c5e7095d341609680bd817a030400b4d0388d219c25fec9490aa6043c6518d030aa50d761ae8bfc895b104c256494b92961fc409b8948929725244a383871282252c1f78c890d2e183c2a9873f1a0a039c34e80f101ee019463080170162049408c8d0981aa341e04581229a0b154c0878d0380ca1a72680c065021d33fe2b185d099fb01140874cfb80ca045a660c55f198133e6053832099ef11ec2124cf58cee1a6a679c33712a133c614d82de99df09fc093430585360c12676c02b0561181620781010abe181437785bc91730c6c45c85bc99d715bc13f822899d30f9c1894ce78ade09fc2ec4ce58b2e33862ad8ce099c713342e04ce1899616f226cc56b03fe14aa194c3d50b790bde21282f709b20ca266fc6e918a6315266ec59719b7156c2de441d883a1552628cc510709180e30186e099b3156c2df4669847219a266bc2b70639335601282ae980f301c1c24cd380d20f2c2418c9699a322e418d4ccf864222e42e04ccd85b23014665c6970821313e1fb829d189e0b62664c31b0a0e1ae630186b89987156c660c5970b7d32fe1f483308d170ae434545b38a5a12942d94ca7856e0c8230cc4cf064105260a4861903e9329615b8ca185ce0c7264fc3ef0a6e1044603838899370b94053831c8bfb17f43444c55880231aa61bc15b045930660af822c982315dc1d082cc9643167c2e8495185ce0c6a373c45503391b6e2c7829b08aa0b32369c3d50b611b36636802f05611b2e178832a8d8b133413685c28d6f056c11346ab8ace163a354c06f004200941c846a5804200941c6403b80760eba154c2a918d91a862d4895086b710341ad40f3879203ca34fc3cf18a91a4e1f98b208d23157c64d468f8bc230da32bc401185d05060a08c18854308f46084159828205620d2c1430349051e14882a0827f04fc0a3431d881a0c721c4c37507110e161ba83848823102c20845bf881e16fa2e0c40f0b8116f620785bc8b8b103c2e24321881a0c8218dc40d06350c7e206831e8c93195c32446878d3e1a1a302c69f0c09185634f86148cc71a7c33140058d8a0012220c6b7088119b635b866c8d171b3434543a58d9a0e92346c6cd0d95199636d86648cd71b6c33546678dce199a01ac6e70069190637386408c571b9c31542ef8d260bba209c6d30825110635584408d171aa422044138d42104a344c6a508250f6634783d88d0f1a441ec46678d160f62332c68d07b10e9634383a48c0b1a241d242ef8cce0bba2fcc66505dd00d63028034800b17e40024c8988163222151c3c508060a8a2e1c40f0b852fc62ae8bf08cf30f3c33c46e5879a1b92159c295056514ae1bd852a81cb0df4072439386ee0e4a1c6c37707190e461bb8390855f0a5415742b1852a0ac2163c297058d31e62cf8ca08ac315a463c44af8b1a162c6528561095d32761e5847d0b1d32662d285a309ba30dc2a2858a992f0afc1b182e0992722f42bd4c8784fe22ca63ac101044525462dd85970be616bc23e88598a5a163a079c113022e03cc3ef4683853612941874387870e2522337c1ed0a150e1e099813710b219f43f84309876a0dd420084ab053a0c241c386830d3e1b842d843098802) (q (ReplayFast.packedGroup 6 0xeac2408dec8d970d7c365430585ce0c12522c13310fd28fe51f8353067a294251fca3f06862912557caaf06a60cf456b4aaf95660d0c5574e1b8d1a15da70cc06501bd33366348cb508220e141998ccc9c2f0d245374c41998631044604619856e186270ac2ab0619384e3708c691911345e1db8d168d0314dc3404e1180b6043a681c3bf1a05383e1b480de918f01844634de586d20c3a341c1f71bc909f62b7827d1919150e2a1852a8cdb0da406d46178d0e191a2d6c6830b59184e178835f062100b615386a5005600b401943078c26185c33686e3060d0c8e19a832291830fe44604e0d867e142a705c5410af1382604e80de9a430fcc1de8d209c0f142c35c83209c0b0dac293468186961a02650c3371941380e232846311cd37fe14e8dfe9c0327d411b88e691db27f411b88ec8d030fdc14e84630d0137fe1db83f7070937f611e823311ad1a061df86809a8315746a04c118fbe043a605c06b18151a061c28681180a123c3648c109bf7118c3344c15852e30526fcc56f04fa17626fbc39d0cc915ee2ae82330af537d61738dbe9be725f40f389189be337c44ed81eb119d37c60f081e7120915662ac85fc991b174c64685d89bdf118c1a5850a9bdb01a41704c1398260e4a6f5c2e71966199c1ce8950882f105c25a81ad036519263248c6a9b4706cc28d80de8ae7107c21185731b81169e21184210532169a242c419083e12126a1c197183a06721ecc41f052e108414c8da2849b019c6a14145874a0f620a1c143028a09326f4c1e317091b0e2278168810f021c0d642c385861b0a5f9c19d032e11245f9450d83da11942864db39b661b7a460c3b71181379e1d582289ba70eac6e9822a9bcb190412345ab8b2e16aa6e5c55d1b95378e2b785d68b5716ac6614de1876e0efc5584ddf85ce0cdc26a8d7b0b85377619b8d529bb717941464d0d9a1a1b726ecc365065902ee27380bb0659375e23488e09bab0afc3614dd382be005a6e8c1090cfd373e32082489b9b09ac22544b1896210924a7c14b129d372e2ad8a2a980f0d2414e8c07082137261a488349b8f1a940884dc5989615e269ec1e704ba133c144850b0d6a19421e8c4cf1a790c1e2d883d1060d370e236847718f5370614b8379075d2cf60498099002d2cce59e838316652f9e1d58112890f0a742348be685bf019c24382de9b7f0dd41fb866498a30efc1fe829d0a6e3144166458181f634022bcc579073216026dec27d0ade30da6ddc27b025536e61b58cca9b6f0fa40924d2587ee3492697c3fd1a5d313e1da8c4e8d3f178434f46c58abe1b12334c3c30cd10bbe14982ee8bf30a4c2fc4c9f87de327a62cc59718b11406207850099b3166c12f8cd89b6b32241a9869b1b671ad428645d58ada15a463d8c670ba91b0e1bb86c2992314dc648838486370cf415b831a9b63045c63087de9b5f0b9c6c24dad86f20a5c1e78563075d36ae2cd8cf4890f107c20c848b1b3a121a33fc3b307f214dc33f83888b571ba462985aa9b5309641464da786ce0b6a1c6c295079203ec1c645a78b4e0fb26d2c59b0b2e1e0a3d3c2db0f4d368e27a83309b43133c26587629acf359c3e34d9f87de112a6cec36b05b50b7e14a8297079a0b7a6cdc00b0026028405287ad86d20c2a3d0c56f075d1e7e3cf833706921e823cfc7ad067a1e7a185c29505320c2a16dc295052e019c1e682da9b330d946cc44b7852a0a6420384b70625366614c82971901365e1e78d9586f20a5c2b383ae9b2704cc38d4d9184e630c24a3c3cb128d363e2a483cf197533de2f08cfe993f0ecc20845b588e233da2d6c5ad07a216d2318c3bd193d13861e186310cd1136e27084db08491d863b084248fff1ffc09b89809b1b1c4c099874682bb05740214029886a00a40a94d8b889205a26c4c7310fbd2f8623f85f28cbb0efc32e4195886a0654011815297a7064c5e94bdd844a084a5e9c449007205b25e2c49303492efe099889a976b11340b44bad807a059a036c02100d92ea601c816696f300e4224816a92930eec537492b811618960cf81b2896712cc21242cb8596207a1d1c44d0da9072e1e78590838307045e28ba903962f4a10fcb7917ba06145df41c183822f840de8bac838306e40e08bb4843b087c1d1821c8a2324ac11b8984864b126c2268511064a252224bc497037a07c431281a49b0f13542e04d85856e0cf418e4031803e033c0184869826621a26c1c3c7080a151c63642d785ae10cc01282b281c70eec19e84108103038c04080169b030eec1f984109aff2234151888e9937166c64d4d4f807a353a4cfc98f198a267a6bec271025533d61a184cb1af616f41cc83a1082233d418d4d7b8dda1bbc33b8c6906360e5c2084d798792016c07c81109aef0eec1a9844a9aeb11ec2c74d738b1e04546b8c02508660b5c1584d6f88ca118c47a4d6d846e055c5ca4d6b88d21cb2594c6b50d3519761a4865c831f06140be818f1651303e494813310a9256e396895b181e2612007c007001e03fa6b4c13310ad359e3e484630f4935963e387a5067e1ee2401c1371005358e09b88109a3f347c2bf4d6182ae2e626afc06100b2005a6aecc27002d356e48c8d598266214a6abc1370fd9177e2ef828c9aab017406f4d5387e21042061c279117502fe1f8834d082101ee06180bf002d00c603d80a2805b) (ReplayFast.packedGroup 6 0x2e545fa8b5492871afc4a14d0b82ae08bc5c24bb9826e1fda4cacd0b0fea0d243f9437d932a0df469f4b89827202525bcc19316f12dd6105822a84df045c1378c2296df067c6e74b6796ce2ee45c9817316e92d9e5c48b6f02f22d9a5c4c17503022e2273bc137100139d613a828c9ce709c41464405880a0f1c2a384ae976f2edc0db8b909ce309cc1164185972a06145c24e61976a1b0c1f18cfe83b307645da42af805e0aba63ec1370ff9139613c8c7d09c9230e461821c964305a45da856d164136ee5d6812a9ac704cc4c14cb1825e1fe2305c60b021932be6588cae999f0ccc2924c93826621aa4a9c13310cd16e64a9833d0b71254e4ac833712a52fde0328bfa97b302f45fb4ba3918e005a5d0c61b07212b4e09c8ad2941f0adc507406d807601b2515c5ed051928a62d882490c4b12943124a2799de0fac6734a1f816e36ea218c567079e19e4218858c943315bc1164a1580ca0352507c4d5199d28262cd8d268c070ef4301487b853a2e82301c5370ab6324a194c4a50642180c2d8431b81c6135434a8cb318b60ca418d477181d60b62352c771141221ea015c0b7117600ac35280d4941304cc50f40a587f602924fec54f1c790b8624182e093df158c60b48d9991e0e2a408c3cf18c51dc650f89fd14561dc41fa88d9026e2044092812b13de047412c859b132a289c1de8dcb08960ccc171406180c204524cac3cf1b6123666b183f513fa282446c8a27077a372c208869518b627f451580b713de343c4ca48d9941227f45158771079e02dc05c8e61022e265450a84f900ca2ea426a8ba311b22f2c0bc8bd8941319f4504833d017228524fec7711cea27f413c85df18fe049c09589ef1452287c51383e108020ef473886e118d232d420881371022030c05c80f9142a28640718337118228247398a0e9ceb04e450f4e5f98c2397c3ef4e7198aa14b429b8c95143124461f8833712210a961f483e106ce0a947384e7381ce1b94228887b01d62862738c09b061939be13584d50b361712170c3cb05c10b561d782d5022d39b62ad85c29cd70a0406288510bb130a61fc853711892f866148be10b1d399e0788c388cdf36b43ce40a388ca19ba03ec07d014500e601c806c95af02a456b496f899a13544b74e53817235f2489c53718aa244c4604e519966316c4a883a10b7939362ad8c349aa7159c114483d988634ba412c279024e394409547f7907a209412787f6980330046a94e2b9c9a04aa137c26f0519338e234833d1a3d2fe62cc8bf898bb2f041458bb69867165c671491189aa0b9c6bd8d86921f30941f58cee91ff07dc296821291ef079c62e48e5841a06ca0b5ce5302550106020816a907b04e441e46498b32192246dcc33198923461358e2a8c530cdc6a98e1b0d29187623785d882b312e418740ef814201f409240e181c203ba001c61d0c52056400181a490a30fac09647358e6a241a3f4c02f061919ee33d8d248e6b1cd409988508e6b241c39a81370fd11cd64838e67121e0fcc39a813911de34ec47288d10b3239a446d826711ee318c70f88ff07520ec413c80b9122204942af83e908960ccc19548f79a76234447287351cd2236c133859907e6318c33e83b111ee0cf470f82791a4e244270fcc611a8a387a734cc611cd1399e4838e67027223ba734cc6504e2047470fce1f1175399e129872c8bbf09e42ef4e6581720d941714e638d2a316c64d4e61822e36c472fc0d3094139760588124805306bc0144e5b9cb61f6c09a88949cb704dc09c87d89cb329bc09c8ab09a3f0ef468f4e57833a066401c816e9cab09e46ed4e539b8e049a61ac3bd08c6322461a857698ff178c2b18c7e9ca331fc727c3ab1b8d39361e78dc7822e044c01b80210101146e6808065041a065a192c30d06260c9428d85d90bdd03e61e480f91b8d392e2cf85dd184932561e48c94805b0f140164c099966316c6044b77980231525b6c3cf0b1905f65b68b7702fa2d924a1c44f128539262af82229c3710341f887f09a2709946894c778ade1762604c321063e0e841944b9d84da055c5ce4357819229cc5388357152d16ae604806318ed140e1f983bd0ab6330c22585ab0dd6140c70d446f88f211bc63d42a98a960f1c15443d186720f42272c27709c934ae1d98d2a9c6b0ecc71a4a5186d629426f0c3bd1bc134961da8d248943047409240878942021a6c4c0651b11311e19a8c46892b0a4c24a4c998bc23262179c2f30945391e239858e886f0b5c01282b3086e163a28cc58f0a3a14641874e4585320a541894e438b2e16c2720c52d185d32e62f08cb88d2308d434844e58bca1392350cc5f07961a8271ec3c718e529ce71e881f06b229ca71fc059022938f61aa8353105138ee1f98c2e9c730d7c178832c9c6f02d400b4e3587de0e12719c5370aed32061b28c80815f02bc06a4e3184aa0252425c84b0711077e26181de9c5f12345ef4ddf87e2377a716c56118cd38ae2cd84de9c53119433840a581d60e2203fc07f014937b60348dec8bab17542e94e2785560e4a535c353069a29aa712c349135108fe119823f10f1388e2a08c8a994b32cc6524e218756045a21cc4390565387e07b8c1089bf156c26f4e1d880e027425e86129c17035406f80a706660c72703c1eb08ca382a6f6c3671c112b5e2678e0695670cfc65e4a51875a)))) (q (q (ReplayFast.packedGroup 6 0x1e7a305c3e3075d01561dd805480bf026c02f80de8c0704dc42445b3826e20ba258c4b5096107165db81c503722e1215cc2b705721a22289c3b508c638ca159c3b50c163492079ccc30a6e337a013c02701e5086607d8c38804f09d40138137049e1faa0a9c58b0b66147a013c02701e709d41278918804f009c13a824f1ab1009e138827504f2096407980270432054c4c68999132e166c2ad83b71b3e264a0a9c02701e609d412c815307de0ecc159855f1412112c2cb8251134d0ace12c827904ea19f4013821902a603cc1f783b30566278c64f86990d1a340c4698d0101ce18c412889e485672714504899c82a719f413a827913c2268c4df80f304ea08644ee8cc50dd61a3468188cf02a6340210cc0270cfa03cc138827504f2096440887510ea61d8c3ab855f0b360ed41fd844b0eb903ce10c8c6104e209d413c8259004e03cc1dd82d3132227644d0855f0b360fd422540f38cfa1d5c07989bc8433318413a875d01e6274a0a9c2750eba20444ee827913c209640738c4104a2277a013c67d04ea1a440138513137e272c19a89c9013a2462013cc6104ea19f4348851104f21a14199827105c602c401382b301be019410c8739067a204430181528e7309d448a40278cfa1444067810f004e03c400b4691866602e409283e9023a0cac1d482971b61144e19982750a2602e43ae82e28a270ccc33e8c6104e209d413c82590d0a264c3ae89a3137e03cc2cd80df13a60194467851310222772289c3b50a250ace1998c6104ea036c05c82b30eba09d4630833301b602e415980df00ca19f4138827904b2318c1d883cf13ba1a144c989a3137e166c4678513846e10e623484de85670ccc06f805b0cfa144421c89bb01e60d4c1a489cd138e12e4159830e88730ccc06f805b0cfa144c19e8343138203cc159c439082e0aca342c9c513a20cf44f04603931e267c4dd88bd1a05144e1998337067a0d0c4dc8159138114463ab833d0eb10866465833d119906ae032898682a7270c19e89ce80df01bc0a98d3b1ab501be0a9872d042a06d40ab806f1b7608645c881ab04ce04cc49b41ab8e5a054c0378215036a36ec0ab81ab0e5a054c0378215036a36ec10c81570a2209b443585e51bd22192288c06f02a61cb410a81b51b76086427ac157172108660ab81b5046a08dc43381ab0bda17a42f1886310ca0df443583f3099a165c2af826d1aee2e7442d84f90172334436841ab973e099c42b406f8e5a054c12c8279043206ac11a886b198a1ba46298643046e219c0ab821504a20df4145827910d6166c12c81b50e5a046c62a82490a5a162c6c58b8f0376078c0c58181169a21945968b6b016211f4011806e8433215c49f81010d2218ec3758cc112e506ae13c81530356358c43541ab84b21cb40ab81b502a608542af8cc50dd61bbc31d8c691956088c080821910ce06ac3008bad176a04941f283e90d860cc443183cb10be0fd4208833d10b508660da872d02ae157c12c8cc50dd618ec111815302021a3413c82151a06216c43189730c0621841bb83c50d8606ae1458d6082a7085469d84f503560f3c2f6811700b62ea410c88110e5a106439c815302ae2dac10dc181171d08663968b9902ae1ce440841bd8c862fe20d5c4f5130234ec63081ab0e5a085433e851102ae08640de821b0aba11a44ac8741126a03cc2cc86930a6e255a10dc67d18c21d2c49d895d0236318c0798e650b320ec44bc897112fe0dd419e862912d20da45c98bad05c5086633e8c61046e1d2c49d895d0802046c63180f31cca166413383b112f22fbc4b8897f06ea0adc07186950c82091c10d82190d0906f62898bab17762d540de8bda8a27362c5c08b99170a144c0de8b968a23246439c891d122a0fcc732855d046e11a468f833d122d13d64c085a91a7631840d5872d09ea19f4246895b0a22246c48c891d122a0fcc1a9855d046e347a288c72d042a14446dd8bad176a09e42f78bb317da07345ad451182ae08545ca851103c62e2a27ac3cf09ea107c63144f5879e19f427a84890832318a27acd3b042a0f3c08b8ba90e5a19f463f83cf1a762f2463184210e921ce43a084f5099a055c2338ba497931d3c631498b97ae2f7c10b8ba6930f065c68a819c930309441be497386fa094410a837d007e2e243a3897310c6318403288c71a0222ec0788c63002e0ea4058815d050525ce098809492bf133c07182b71a3124f61368dde925f118c26f491f856e0cfc2658d4d19b523de0ba8bba90d30a745e447ff84ca23da1bec98106fa21a2156c2ad08750df61be87fe8e9b03ec1c8437d9cf637bc04a837d131609e409580b912e626041fa874d0186029c09383eb067a0adc071869519660c8426185d901ee2f9a1becdef012a24f463089810e9a0fd448f8e53017224bc0928cc507c20fa41f5811d0dd61bbc368837d0d1a31a44af89870776340c208872d118e0ccc71b491f93020fd46f78095127a34ec48f826b0b3625cc6c386ef18d2038c73dc67d12bd37be09c898092a30a0469c46b9856e0cd40f384cf1bde1ae44a84e7981f627f2170c3ad05c137de0358bfa9b9f165c2ad833905ce33942658dcf117134b66968d2e9bc71b5c6974dcf9bee1ba26a0c3b70a6e3502280c0eb0a0134fe2af826d188d335613f8de2855f0abc66a810e96ab2eac5dd81b70376) (ReplayFast.packedGroup 6 0xfde2f585e50f720dfc17c840907ee0edc1ba82e7081a0de42d381190d0e18a437088b70f9515460b681050aa1164e0b681050bbe15cc13882428aa315441c683c907c234d4247455197721eea247cc650ae5121e3e285370fa50d163de85370f9d0c561a283430e11073e29b85e882db05b409c81ce85bf0f3467d82de839f05b40e78315026219f43924315890e0c5216ec1350fed073e0b681cf05ba041424286310272359c6b287c7091e04d438385510ede08cc69e89510eb9123e210841f0f8e18c43e684f30bea132c5f642dd820a0b72243c13902d90f5e2cc840d05ce34b218ec0b70249073e0b681cf02721e920e7c16d02720a540e787b1062a1d1c0acc369013a056218ac75902d90b36201838c839f0414318816d0eb21f241df841f0832073c2458731047a11a4166832309860c5432d87cc862b1f243988469066a0efc15b831d144e1eec3b78d030d9e123c65e804500a60c5439242cd8f9211a419a83bf056e19d433b868d0a7a1bb43388cbd059a33643b78053053a1f346438725071a1eea18ec469052a121c62885dd0f95073e3e4833505ce0adc2108013083e004408d81310e4a01942c983d70ce61ba4191831d19b2130c05387cd144e04ac14081ad0eba05bc0e743d78c1e19ac1eb459382621c9403282e7056e022c0908e0b0ce6301469283150f750f5e1ff833502462ffc073829d02220f243dd41cf866a0b9c15b8323039e0c7216ec1390f9105b60b683d684df14dc68b8c4b18a905b63c9826f020a18c40b682dd07ea164a16ec33d05b9164e3cc879d0ab6166c1de844b04d209ac3c4416d820a1e641de826f0e5e18c40b6879506860fd420886990d1a38a43b385518842107c50f84f7144d05b60b682dd8f0e0b7c6c9416d8e5e1e6419e846902da1e6c6c086970d32314c29e805500a61c6c1698c550a6e1e320b6c419083e0b24245872f0f3211a40088e4b0aa21d9c0b68d6d0ea909be08287990c6209bc37e85930e361e4c16e8742839f073c0e181cd16fd0b7614a82dd0f0e0cf41de876b0d2a1d2462d879d198a18fc3c4c767143e1d523b5c3f508211d2614a82dd0f0e1d24032841f00221a5434b8cb318a61dac3cd85510eaa05bc15b87ad0bba1e246798daf039e070c5c7476b98aa14dc18a878c8e930de414b87a11c9634041e4879b01ce244c3c64743820a09bc37e85930e36019404a8d1b029612140ce466f81d6244a31fc59b0ab613542de45e98b5e314c58f45bf84fe214461244598766301a220c0c90c621084009841f0022009c13a80a909aa13f4063816f08b1041608285bf0882364c3c9459382661e4a244c5ed1ce9110608284318862093c389443182661d22082c1050862110412786f688b32d4c5ab82171695110621881370e9110c62df810507af1bf4137c1370f25090e00980111cea082e063812a820b0f3c2df86310cde04140a0826f07ae2fdc10582431b2a1a92121c259083e36741218769067a36743b483bb079e36b43b9859b1b82155c225420b94560f3c20f84190d4a159c61c82290cfa082c244858e87af18c42df866f17ee0e5e127806e85d7072c2c5821117cd09be31885bf0e9219ba121c5ed079e159c61c826f16ea16820a0c3f508020fec3a14105820a0fd40a04105820a17a43e64141820a10c434a86310b7e19bc644867d18fe1eaa082c4310dae1a5431885bf0cde0f3c3a483f5191236ac08282e71b2a1da46d3876a820b331437686770686327c2658411191235ec1cd839707ae0bac19081050aea0a3c0a0867d052a1e8c6c187a882833314374864304d2166c0a186eb0c761bb42af8c5517f216c412481fb095214ec35d85930c46104c31f81411c92110422c82428e93093c3a34431879e316c21885e90f9a33146ca876e8bd318c42df8c7f0cdd10c631885bf0cde0d0c2f483f5086117a662d859b198a1d242658c9b04b230242de80a70aae17a461c874f840e08a22f4cd310ea110c631885bf0cde0f3c14a87b71b4e31fc3d580e30d2e314c21885e90fa61ee42d8874f094a02741878e4507c21e2a218c4ff079e107c3f58cfb08611fae3d584ff0846005420f84190022080c3b98bf702da1cdc244846713151ede31885bf0cde094463f879f86861edc3e987b90236386c6978395180119be14a87930f3e1e6c6c1878d07de1fac3c38da71b3a1e243ca82e71b5619ba3f5c2950f3e1e6c6c187eb18b60f3c6ca8767198a19ba3f5c793067a1e3434a8c9e8f3f1e4c3f587891b4e1e1c1dd833d0f3d1fae3c9811b0fd616643c983950776386c3c386d71b3a34bc3ca47eb866e1e7e1f98599079e36543b3866f04d2349a3c5c0130022049c08b8275024a034c06345bf827204c4318879f0f161c946d687cd0b36365c3b787c7079e37042ab840d02361fac3d882e705a61eec6df86e90b7d1fae08d859b052a0b4c61c87bb01ce0fec3f587cb18b21ba43078c53024616c409a808b094a379438347eb84aa366c25b47b98b3616643e9479f84be1f346d687248f1704e40988725027236b46cb87cd0ede331437886550e9a1cc45fb8759826a1c1a3a6c22f03d60a223a4c59b099617023a1c2950f96360c3dd40738ac617840394739878e3652348c3c70a9e0e42318c6310f711a262a786848c6318c409c878a8d0b0f243a64631849e1d0a16dc33305b6)) (q (ReplayFast.packedGroup 6 0x2842ba800b01d2041405181c10eee0b7c0a040a38142002c2ab855d0ab637043b287851a6e179405141c1801604140e08753014218c419e83bd07ea104418d86950d2e1e146598c5304f2177c093812b0f060f84053838d1b0a1dec1ea88b68383002c69d8140820b002c08240e9801603a209ec4d504ca170a050c0a100161df2054c1310de9028605080a900161e1409e8c7f0ee904f66d6813d0e2902a605080a9040604e4318800b066e1dd410581c104a23692105c4cb09aa1dfc24487528407002c3bc41c187e20b9c6bd8e510b7a1a541cc841082db0fc4173859719e902a605080a90016050609b86fa8153002c054810582661c52054c00b015203a609c877481530f3c6ca800b0282369c3b2863100161ddc0548dad0f0902a62af831b1a761d4a050c00b0f01004e69783d70dc20e5463480be80170414005816d049e1d2a005c63102da02841de83f501520d0c208869518b603a400580130266177c3954013801602841fa8631077a02a41a184110d2e314c00981c118aa14dc099871e802718c405080a900160fd41de834308221a5c6298013038234bc099871c80270d0c00981c182661ca2009c40307ea0ef4208869718a6166409981370b621c4c37a84a5013a3912005c631014202a41fa83bd0686104434a8c5b01d21a5c629800b00261f4c3cf8c55059a121a009c00b014218c40b680a90026080c1fa83bd0686104434b8c530d2a32cc2108423083e106469d8279024e04ac1f080a7071a07043da83d10ec1080e1fa83bd0686104434b8c530d2a32cc2108423083e10641668da703821ea415b8d3b04f21d8409584cf19f107062cc88b7049e1d12009c00b014218c4054834307ea0ef4208869718a6004c16681370e161fdc0d5c599116d004e09b870b1a5e1c02005c16d0bbe18c405080a907ea0ef41a184110d2a316c074800b026e1c32005c67d0c6205b405080a907ea0ef41a184110d2a316c07485df0f56028431883f502da002c1de80a90686104423182b7020a121434a8c5b01d21a6c35a8cb30842107c2798d3b0842004c0d68da10ec6142c19081bb176103a62cd8ce0815302841fa863102da002c1de80a901d206ac3778c690822038c19987a7062906ae2ef87d10ab639bc3af8d3b026e1c22074c00b01d20282054c00b0c6205b405087cf03561ecc05487d101d21f3c16687bd01e604dc13587091a761d7a0d5c59902360ef414a8ddd0c521a5c1ba8c530f7a3154099852d0d0a1c9a054c00b014202a4074c1330e4d02a600587cf0b3205b405080a3059a1a943de83450aba19fc349813701ce08dc3848d010e65028e13c8a19144e04ac0ed8d508143002c0b681050c6210343e3811b014202a43e58599080206ac3e680a3098e1314267875d04ee07043dd8375076e14dc4898c5501ce03a407686d70dc21b743338663196a1a341768317070a080c3b7855d164617a43988c0b1acd080e1db86f3051e0de414b87a11b7a0f343988d670f4a32f42bb829f009215620e0c8b30719028e05487cb08021664050811b00161f1c318840d01461eec16687b1067237ac6f140a381521f2c20080a10236002c3e381050c620dd41db853712260f5c62a80e70f621b8436f86630d6a028c6b38d650f4a33f465e41ab8f9610346728dcf0dd21ec462982cd0b5e14dc3dd40a9814205b42ef80a9071e1eea054c3fb06ea028408d842100161f1c0828631081a0a5420f84f30f9a166c2658ce10dd21bb433286770d6a0b9c3d88407014612146b38d650f4a2fa415b837101520d6a051cda70e0e0d1c0518d1b0e6102a604e87468017002c050c43102d900562ad80a08023115426f400b8c6204140b6800b002a39541fa8d9d0842108c009841f083234ec0d684fd002209c4459828d0bd60e342aa824f0152156c0d585110eae1d6c3b08d810a6e2dda0d5c31b0e8102a63b1848703810046005816d1a76041472a8573079200442ae855b0ee500463188105001636740b6801507ea395400887690f561d5c3d18267014203cc19982db06161ea2008c011083e05bc6ce833d040602a4680820d035502a620f8419091602a2101c3bd0ec61d442cd8269089502a605087730e6e055c11b8469172902861de859b1b9900560b6800b020a18c469d875d002a09c4459828d1bb617ac3e687cb071a09ac07987ba802b34ec3ae8e550ede099c2ae8d9d0f4a0a543e685730b36311c1e487b10f761eb40ac80f306f9002e0b6810508460054192870704161f3400582030ede15cc13483c90f7603cc3e585eb08820dba005c0a9064a1ec40b68105052a002c14c801304e23194459824302560fac2f582cd0f961eec489824f01ce0282192c137067502865f3822d01420c921b7c24302d90cee054816d0e02082c386833b096e094c6cd433b87ea0ef4005829900260b3438587f701e614dc12c8c55024e1b8412783e101423332105c0130022082a054c0a9079a05b4082863107ee1c1c08d836f077a0cec38583e10b320e3431483750fed0fde05483cd0c620b9c0b68105081a0dbc19d83e102320e3409b87cb0f760ffc2cc853706ea1a1c3708c5486df05b42f58592867734cc24740a98c6205b417c836f0aa20fdc2048013002202a473a80c681530cec095802701522d62105c27909ca082a204c2950e0e1bfc19b829d17c9) (q (ReplayFast.packedGroup 6 0x157c6bb867d156909365dc807d0e160da412682e384e231942f588b307d2384404d87e8849b10c4128871500fa0da438584ff0daa046c1fa8d3b049a1f143e187c115ea28744ec82e31cca099c0538add0cfa2ae4071833d056e1a5434b86411966314c5fc8249064216c42d781fb0346134c256424d9a760fd4126876d14362644732855b1422249c18d868514090936128836902360fd41348cc50dd2183c3218c530e56039c39985b10492048c252819f0116093470c8de500de1cde30481b28e6731843df82e301ee03c45e1472b9a020e5a36acbb9079e1b545fd805b1b2a181236acbf7049e1b52394c7c5002d1b5603786d48e4f0da425c815905ae149a38fcc9b1a1e156c576471d95de326c57a47158b36166457a470b8c7e196a06cc0d903651c0609c89f88c7f093c0998860886318fc21846ff943e2ee231fc6750c7d1bee1b48c708ceb34ec5dc4431886201f433a863e8df311dc6e18c6718ed1b166138ba28ceb26843bd83f50df229543678a57077a1bec20886950d321a6c6598c5b0d1a1ad436289eb0b562904231870114b6289c33a86fe8e03118c48f8d11149a394c3fb46c5877a1dec3628e2914b6237c13c8d331a3604ac1f58a411b8e118c1d588c70bb2030c37fc4c30fee07a428546fb86b20d4c1a187f71482320c52646cf8ef60fd42bb8c7f04e2296c4f586c50dde31a464486cf14811be63bd86f50df209c46328d45184e04ac6e383ab045a00f461e86fb018e1f7c04d8e0e8df7394c5dc46f994ae26843bd89eb0df2296c2f2c5e510491be62ae877b07ea04dc3fb867d1cca290418d8a4c8deb2ee43bd88108de705cc0bb46d58eda2042367c67d17711afe04e84bb03651a8624d81b28d0b04dc3fb836700ce382233ac27f0ef633bc513812b1176130c05380b9054a29345208a3f194d135626a8cdc8cb704cc09c88928c7f04e4519407d8c7e196c4508ac50f5e01f45058c6504e204ac6e383ab045a00f461e80f71c222ee203ec07d159a19d4564855b158a0ef41fa865b114229242cd87af04d204dc22587f7066619f4555833d05c602e456146758cb6228456287af0cc30f3c6318bb88c7f198453d407d958a01f409c8a7a80fb2b1431f8a490bbe2b2c562867515921a14505855d0b320fcc13c87af1a6620941f5811d023e04ac2f28dc7158e0eac1e685d91556020c23183531912347c34b823718a623e42d88511118e258c25288e5018601f2342c56f04f22b143d7822903fa319408f81330b8604ac4508c190a22231c04046758cc231fc53d466182722b1232dc133158915ce03385728c7f04cc45041d783ae1b52302c27111750f4e45c83d30c090cb65da86011875008e01181b28657138c10dc0b906ca36dc19641dd82e61cb20dfcbad175203520dcc00b0172062e14c832a8307060c5cf81b91705060e0db81bf175d05e626d81dc82e705e40c18bd303162f040b98b98831705d410d417996f62dcc0c5817916562f4c5b5418783062dec5b9818b1655060e0c18b3103022cba0c1c187030516e629184430a4d139e2dc896d12c20d244aa432b852e0cac00544db89ce002c26d4631881a37d206cc0d90106148a195c3650655185e05e812a8bd7394c00588ba8b6f02e46ec40ef803e082c0774085810a04921b6c28d0bd616dc06f831306d916861e785a0883b105420e45c38ade08b42deca27028204aa2d3c11b0c91168e20183c718d912b621484ac8b2720f466245779c56049a2b9c3cd192d156600385588aa315444d14559829e261a186c3e907c2026c1af80b9061a009406b4555817204aa2a9c0b901b5154609c899b026621b41b78137100a009c70f45119abe043a281c027024d13f609888aa89e7078414444e598063492215ce5b02660f620a3c42b0036051a263c4070621131600584f71a8e13ca0d8cbeb03622d12059c5a30b4a13bc05944b780de303a247c5a30b4a319c059448984ce055c46144879b8a3152242c34d180234ba22cc4ab152d05860b0822c888f04cc44344458bc60a32220c7df022110c6099888288431114163441f895636cc69744098b32046c30b82488327064c611415d82ba005a1fbcad315050fc61aa8359155907be1f881e503de276a1f8c80903ce20fa1ecc399112a0e8e0978826873304c472d439596662ce21c6c3f3077a111c66e43798a6e37fa1b7c75d06de04e43aa436f86de002c05c802702550dbe3ae81370df10d6e1ad87950eaa07a437e435b86b61d7c0f2870886b7079c0f786f8868f165c281429f87f20a7a1a2c4011c85017e1b3805e82bb01640ae433b87721dc2192c3f108b102961dc80a4862f0f6400542a988060aa218acd9900150c2e65186a085db0ecc66642df876e212a16dc23d1c0d0b362068dea853f0edc648428f80d2352a13bc50b1652327a0b7c6bf02dd072e2b284490395090e6bc88ba8417007c2a94203841e2e820c2c3cf0bed05060ed83a2827704ec41f812f115104ee09d81370fb904ee09d814082ff04cc3fc417d8cc22f520bbc18502ee05f40bc817f16e106161018185030206245c5420396ca2d8c0c68b6882ef05cc0bb88f683ab218c0e0c1370fa90506099883e80c70f34031811081070754041410584ca30ca074c4f11cd5028e2788281018a39ac09683ad197d028629685370d0a1fda005c00b0efa) (ReplayFast.packedGroup 6 0xd62cc825b02360fec1ba8d2f07ae1b8c45283090caa227c3a68cd3109d003e43c888504b62544438886303ce166408d87230e4203241fd88a3013a0534007884f045e055c244874d03f2192c32686370c82183c6028c531956092409182d90b62068414d801b094a0244187860706be0d9c00288a5113e040c15d80ab009200d2007c09d10e20dfc6f6889f0296003c45280b90ba9003e267833f02ce003c4c3805d01fe047409280d3179a172c5e5416796c2172c5af414d90e221e4442825b0e4a22ec003814d109e059c5c3414d800e053402e898685f302e436542a5827204c413f87250ac60be41838c61143e289c09588bb09f602e404d82a510c613dc24d830d82a206ca183c13911450be609c813104fe31e41fd8375115a22a4442811b07ae155445242a5889a08b20d3c4b508ee149a0bcc15b129e1adc236847703fe10940d38178817f0e7c111405b80b6009c547813915c9016e013805b152204e4573405b817e04e405f82dd017e016c17c89d30362285c0f3826104661574144864f0d1a322c33e8ab0844b055c6558e2880b702fc16e82f9017e06c409c89d300b601f433e8ab10d0a1ae43ff8ad515d602e413f812a80b7294c12e81e70f76009c1128901047a0a243258c5b19362bac02d82a512e908963dd804399f60ea4680806518c2231c07888bb1ba6005c11280b100850be605f81b105ba009c50f8139142e157411989511a722bac12c8a5319b21bac378868d0caa322c3a68e591a362402129c59f0bed02fe05f80271c6106e619c8d2f099e06e205fc02715262a3401783bd017e1a5c6298d2f146506f628486b10d6632cc62986d3063d06e616686d68363009c32d8027151a04c445340d1856e10c2047c47f0296395a013c0270c32294c37a802705f201f430c808f14a61dec52b80d113d615740d88a5b0cea268449e8137149a39943fb41b18ef61792068c02701a2294a013c251098e18640478e5505f201f40dc81370fee0a2c69d88c9004e31846a2812b0162093c394826b0361009e013836f117506e609b87f7051a0964013824f03631c544bd891112d61d14732416d9b2e15da068c619011e2ee41388c65025606e445d8dc71c22081c6f340bb837a1ba205ac3650175023e047824f12ed023e12882f900fa023c30c8a5914a60d3405a8a5b02da2934068802709a62682068c4cd0d9e0e3452b40b594a631fc13c8a5702560ef405f869519662ee40538d3b017215441e88a4c811f094417c807d016a1fdc30c80d105f2186403e87f706a2023c0d88c3901ce094c09b8ae884a7046c1ff84ab060e048a0d8c5bb00fa1fdc1a8808f0bde04dc57487bb0956164c0d88a170b560dca068c13706a2023c08d83ff15d62ba43dd8c7f1a6612ac6978ae7023a047c18386df02461ad407385110a1a240205ac251016a186417c807d0e0216ec69d830d0f7e275c38e86ef18d2318c1d880bf15d102d605a85df04a625ea05ac61905f201f41ff80b518fe19f436a8af4816b186417c807d0e3e02d413c8af50dfe2bca05ac34d1a760ffc09580a7017219f405a83bd017e1a5434b8cb318a634bc068471f8c322bac3dd870b9192030a380c271119217aa37fc3bd09091b565758ab91c2634ba342c34d06962ac2186c5931a5e310c186463f83fa352230cc63f098d17561af80da8a43039c683448f891e1752269c0c502550be617c802f098f093c4ba443183d22b5a186ca1d1936264216bc4a51255035e0a0812c805f10c403e870b005e035c16b830c897b02e4005440784f6159c2d0820904510c6e6cb8810861b04e418642a5897a167c673827f080e027463089511c8a33bc27d88bb07d20a92186c31b061a025218dc78d0636016c5dc436d879e163c08a8b790459016e13f88bb19de016c1f58bfb0bee309218dca93151e0fd454a85f317720c6c50f89ad099a326c1c686e91522314c2b38e4116d90c36186827f06da1e342cf8ce704fe12f4203813719de309c3fb83e909f6027445d82a586260a9439b430d951e2a54186869518b6326c37f89ac86db34e45dc430d87ea322409b8a6f061a1fda126cd450c2d035e0178b8905ae10c4017870b00fa04e45478bb90e02035c08d83f5013a0954549859912a226b4133824d15220ef418d84110d2a1a5c34c864118a61a3412485b11c52067c25288e911ca340218dc353068629bc6418a84849b1e3440840d78f1a0fd41268a950b36157c6bb8a6f026e1fdc04e8c610dca019c1b380f701e22f0c06b430d897a027470e8367098e2a141728daa85af00bc5c4807d0e1612e409b82d70fed0b8e25c82d786d2056404e867d0e6e037c06d82d701061482126c26904b62a52017c70b005e09e4126856f1ce216f45dc88c70bd5093609b87f7049e09e409580b90016249c03788c70185034657789d715b6186455b40b5955e2bb44ea8ad912be2ad2017c07d08621c2c36a824d17720fd469d8c61005e0c345788a1d15e60ef405a84110d321a34714890300ca34042ac80f10e5202c450a809d12f502d65788333068602d456e402f84e2319433e82e31afa394c45985eb07d2034c0688e11005e0a341b685ee861b34ec1fa831b077a134c3778c6908220ccc05a867d155d02d663082f1017202d418b8125023a0c3400b44d3998a1c7c4c8431b8b360fd450d8aed04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x31e09c8135006a031c3e588111085031e14380350862166c08d82ff02ce0f3c04b800f07f60dfc7338c39022e039c07b80370ace0c6c6cb880900f620ec6c386e90c1e314c31881230cae0c2c41b808b0a5a10dc1c0407b928a01ec1528016806f30e407b83cf022e399c14282830256309c01b80c701721c1c00b40c781da031a17fc287006a025c09c82ff0f96204424a42ff870604d42cb81b5081e13fc1fd83750862046c12f8e671872039c1ca880f198a315c37485390c1e190c6298665024609241a2849100f22f1417f84be872b0f3c08b80b718c2062c3ef438388da03dc61c43818ace0f3c28c85a0850f04e400780350f9a2044259408f8aca023a076c00b102100d601a80ec82070bfc09140ed812e003c14280ed020604c41cc813910f222144568a1f0b32097c43882bd0dd2183c14342bd8b82361c261821b11490a1e12f85990236159c09c8285073204c41fd837f0c8630146298247185e0d1418581f7195214b42528d29113e08a411582bd01ce04841c18bdd035e18241ca828716810af61fd82d91a4a048c14d88a3011637920b3c26504be268a081c131017903b61fd8375050a085409883990272059c44288af0e4a165c62b8c590236097c207855f0dd21bac332860f0c86314c5fc8249068a07e40768283117632a40a8809907ad03b603c849302ce14e4299888502361c8439183fb06ea06d405b82bb024603b41c080050c4e0692002c0050982040c15e83a48577022c17f80db06d2228a05ec139115d025e09c844f017a025c0078135057609543fc42bb850a0c6c141812b097a2042020c041045502f609a80bd089e04e415d883e893704c409c88a8817b04d405e446d8ace365c22944318862205a05ec44f079e003c09c8e67093611b440b8707022e097c61c80f7049a02f413d8125101e047c215801700b21f92236ca1f1cce0f3c69c811718c209646c48431085611b224dc8450f9a36c2229c27b045208b40fe816317b1113e01a80968113035404484a11a91101e1f080bd02490a96152803a87af097c08d85970c86314c1248625068904161b882f280830ebc2278040813f027c682409787ae003c229849b092a04e404b8139050a17cc2d0852d0966195c36b8c5b020a04d42038808896704d4422449b88a6003c1eb849502720fec09a8845102e203c2cb811b04be331461c86e901ce183c3218c53024609241a2808b033e129447287f8892b04d409c884288a70a141eb83988857236c3a643d787ae10ac09c87cb102110ae21583d7027210c418d82bb08a611b63b7881088a7097c5fb8c590de219543a68731102110c63be88108857003c1eb81390f9a2042210c1b30a42084a1f1cd870c621ba21ebc00f050a17cc0988139115a22a4457888507a221e42b38a1f10e204140f384cd0dd21bb462986b50cae34bc29688a30b16163422a83a90796142c17c889f067e22921e8c25f0236165c09c813118b2164c37486f11146190c629865504920d143a6819f094a32a4427809d029606ca170cc1700d20b821b9cd2307110c7e09a8840860f1204702400f826a003c1b9831f060e0e3613f8253025616f405c800b00850dce09c884086e312ec259431f801e04e418f8afd06a309544bf41d1814e074218fc00f060e04e409a884112a2079452f859902360c7c51087c9050a0dfc4bf83510e6a08bc144864d06e20b8c5678e650c622b7a1b8c7350b5217dc57b867d157a12342338bde86a30fec032814b1a02346c0ce819701ce2af460e80d50116027409184e5159d07960f2897e8673105423b8e5683cb0dfc3e489dd03ce07840f28af7120e21041718065029619f47328acf033a043c55e8adf08aa039c15b8335189d0c7e510825b14bd018607b8060860f003c04242ef845218fc0ce42538ade09fc11641ef8502028c6a2800b0c2d02a62b7827f0bae094c2ec4085827213f2007c00f037a02a2041c4fb010602120edcd970d3d06f66d6869e815304d400780a90bc209fc66a8c9909c6002a054c00f0152003c2a482550bc20a14499803e82a7213c1178878815302a40398563026204e4456887110f222145e8811b0b320ea40de854d0a7e16146338cf702a60fac63d8125175a114a0dec5e10b1624cc347884f0ac208bc0fb848882a733dc1f385950ac6178423f859107520fec1ba88850fb6046c640852502a622941b486d7081a1fc445140a9862a02a20b3c13111590536278800b09dd04b663d8cfe801f04e40b3800f012f04d441f400f82ce003c6c783cf0ac636b409681351872045c4078843102e03dc2cc814d03de20243fc80971752342c3f24097987203dc1e781171cce0fec1bf8d1b00b220cc21b80170612251408f883706e220ec0928097099e0cfc053830f094a06f20a6c281049904b6096827f186208242b18c31040e0db2096c27f186207fc2b1822d1b5a0f3c051816302ca04b4673814d0a9a31ea096c56309d6076c2778545025a163c1f28479128505362b185d90c160f8c2c7814d08410aee1e787c718c50a961f2812482cf003c1e78dad18c505362b183cb0c3a163a07fc2ef0929003e00780d3850a10aa055c323113d003e09c8131054a22a40078049915a00d612a8ca8801f21e4442825b12a221c40f38863006a228c007809d02422cdc59f85cb1676133c45280b91c71) (ReplayFast.packedGroup 6 0x221408d8599001e08fc43c825b0632157413781b1019e172c27188a5081a052c442859902361004392808318c2069c33980ab0a8608040fb8d4917f208840dd82c28157138c45284dd09861c9415c84b10d7e0c1c05588a2834f138c452859908021c94321866b18a62fe462a85b103ee14b42528e2d0366069c35f847701160ccc45183050875033e2e8800f047e21e412d88710802046c2cc83190296024c144855d04de06c463082a301ea100408d8599001e08fc43c825b063221c439280ce8587191c1cf8cad11450a8e630821b114a05c408d84010e4a35240aa86730376228c1738399167a0b0c44f82a306450e6620684011c16368c1ce819f081106ee04e8e0e82ab10342cc87250c86314c12485b1033e06840dd8497094a06cc04e8b3d114602c41738b0d0cc9033e0a5855d0b32033c3648639073207dc110821d073605542bf845503310e6610980e50a5a35243738578865b039c07a8c8f024635240588c6e819f05c42cc864318a609242d8819f034206ec24b84a503662d5c0678d428127166408d84010e4a192c32686411966183c6298bf9049216c40fb819f094a06cc045809d0126048c45180e701ca2cf46a480b101ba36e41b2889f114a098c0e68322863321c443c884f018e055c0f08653170a2c6c58c8bb5175a0cb43438bbd169e0c64452439583be0bbe63082ee871703f42018e2686ff0fec1ff807c86973364375868d076e156c2bf826517fa118422b85310d4e069216ecc0505360bb214bc29705b90d1611e84f2867738a4606874c81b312e4393809d01b10c0e11985410af509960f38d1304ca197a076c0ed18e10bde2a68d7485eb09fc2e142979242003a101c20d040503b614b80ec828f0c0c0a3420b819e082a176c3fb0675001e2ba80068573137426b84e300161092149c29305710b561e682d485af0fbc17642bd87f23502154c5630c390a8e0e1826282f309ec0bc428788a2084415141eb875a15ac17b404985020122059c56f01d1003e09c8135001d021613d824c806303940f5400f800e2104042800f000e02cc57340238062008a131c2e706fd07ae6308440810b001c04240578abe166c31b864118b6088c12480570b89079607e838a81db106421180ec83bf09fc37c41d384920b5c2d840b38f920e1a024c0b3117d001e0078007027204d402440af85061f34121405782aa067c0ef4007800e04e4098800f114e1c9402b80af026204e44388285023e22bc13283c706ee0e642d484010b2e0af4374864318a630bc29681d310f2159c0f2888502360a1c12341d3826204e44388285023e22bc132859707320af43788655042a031c20086e918a630bc29683c7011e32a2063c0c709e6213a0afc36906d60d94451889f1a7e229208fc3c70a9e32e202bc13902621c9400788a7000e015c057c4051159015e09c8131050a001c03988af110a166c08d8399143e0a6443c80b7036a1c84391800f0802316417a86e90dda183c3218c530cee09241238345092607ec214853b0d761b0431184130bfe015c06d808b024603840008bc480af0da41b583651146227c45284d10645001e0078139026a001c024c2190fee1eec4084007827204c4142849b0732229c3928377078e001c2b38a1f110a21c408d825d03ce0124457859b1936133437486ed0c8618b4123824903ee067c65480410456057c0aa81d3014e04941f4811d167a0222024cc6104fe321c09580b1047500de131842a800f126c09c8131000e22bc43c8885027204c4024802b850a0f441cc4007826204e443c82850732126c01580c7109e02bc392800710e209840ab854f03d622b43a6864b0c9a194431b8c530d6a08740fb8561006e1c9415482a3113e119c1a888a5017213b471c4007816e0a040f78129000e00241f0823a805700ac24d4037914634bc442402b826204e414283990e4a0f1c015887103ce158c2a78c2b0bb6163c4f788ad08aa227c01b88a30696107c4424037827204c4392854f0ac60f1c6ba858f08e231ec142839900560ddc4fe80f502de32a40a5819700ae352408f8036805702dc140812907c200aa0afc15f04550e4620085a68707128c17983dd0d9a0e2a1c0c3c70a96391a1bfc33519ad054e2a783c713fa33b41c8403b86ee00ec35440c7818e054a1a8c4cf1c190c7e2838cc90d660f5464242ff829a37e2068c45501a10bd62008c5684770f1c2a788d88463153c07d86891cf2307c6b8858a845f0f1c2a780fb0d1239e46b941e58ace0f1c5f0408f88fe023c2c740c7846208ec46b40af878e151c65d40978ace30aa01bc40306ee0fb417a8c8e806b10343f8400f827200d418f80350f92025c01b800f050a021450f804303ca0d4433e8abd0f92318c1d48a5f0b360dfc2f88afd015e25fc1718acf055e21a2057cabd0e6a277457b848d099a119c1848bed159e0be427c4097827200d409a8841010a00dc51082630f92003c1fd828514be046c2cd8cc50dd21bc43078655012e1cd4215822f15ee0a240f28e650df62b7c3188ace812f01944638d011176039c07882830246022c0574037806a003c09c8afe806b025c0078035018e04d401b42a584ca098c4c9429984c6097c4f6428783ee0102076c4db0532132400540378bce0f3c5cd80ed027200da076c3cf0a9204e47338c3901ee0e543838407095d)) (q (ReplayFast.packedGroup 6 0x46c2cd8cd90dd21bac37886430d1a19541238249051207dc0fd8025092a0e3c3fb8375076e0fec33284df17fa126403c8427069606943138623098218bc22e81f0804b003c66c86e918a60a5c62a83c901f614b4050811101ca3254012840680fb003c00b85bb004603c405e816700fa19f41698de1019e010c05f89a3137e233c2cd8469047a137a067c00b0172062c18b40bf850a1a7400780cf047a240461480be819f003c33e8c610ab6099406786e90de2301432a83451b12240447a8905021e06ec0738d2511f501f600b8023026a059c00787f905a61fdc614807c81e304d400785bb050a0a9414180f106de24644c989a31012090c119859b19b231844e986f10256351445d87df076e1954463815109be0a244678bad031d03c614285bb05060a9409a80f118c204ac6a280b10172002c5d1869d050a16ec141800f1bfa0a9409580b90016049c08c8d4518c2156c13280cf0dd21bc432a834511c2362447e89050486166c0dd89010c6223ea078c00f0e0e203c40b82330236166c66c86e90de2190c32a812b1a8a09241a287e50d8a00f40e240cf8ab63364736813d14ba130c10d8a4e817b03c40fe80e480ff0eac03f40af84b234e2055c31d023a02dc6308cfb118e0ea40ae407f80c2019e71f8bd8806303dc04240178272005c01880671b7a0bd2033c0230146002c1408951026a1fe440b880f00ce01f612a884280cf003c119855d04de1fdc126812707c203e2018c0170062287c25940318046298c3e68983001e34745128233026a21141c380aa802f008c09c8135002e00c4033827f0ade351460c838d0e0e1b12033c7cd00862112018c01705ea04d409c800f000e0a144c18845121608f40188afb0bea119433e8e2e806304e44858135108a1f340078e6515c60b4c171867d15d62b4c1bf81551581005e09a8139001e001c05780bd0236033c018858100ca33ec6808d1b0762039c00b805b00ce2464494897d1be6256412e855d0466388a033c3fb001e052c6a1825501aa022c04e81230c22313416c88c1157e0a7456840179a0203c467d83a700ca38844638c61062a005c72e80b107c20fac06a80dd06d201fc0a5819d0a3a14542e84031819e02f414280310d3a04e40078c61000e0b4c02d83fb00ce264c46b86a504ba0b6c29b82551445019e6f88dfd04b615741db82890c9a193c602868d0afe115403e890500ce35ba03ec3b70676340c55d8067879a1b9403380e701ee03c416c8c1519e100c609c800f019e0cac018892911ae284c1698a1705c60fec50681550cfa281a018c0cf062a04e40078dfd017a046c142855d00fa246401f837d0e5a1664137848912ea07dc1e480fb006101f6007832b027237f408d82d305c60dfc03e88cf13a627244e581550cfa26fa0aac3b708d20a7419a82c480fb1574195807d03c2240413780bf84aa242203ec25b0512192c326864f0d1a095431b862b04b601f44848ae915a22b840ab8d030c62087455f824503a232da03ec63704b615742cc826f120201f456a8157017e00d2067c0bd026a04e4007880f0ff2157411982d30fee09bc12a8494817b04d409c800f126e27b440b855d046602f42c0814b00ca3404529819d01ce0fec22a8c490a6e031e12a8a60817b04e44d189ed04c2003c47080bd14ba0b4c52983b7067502f609c82d314a6268c4f688e102ae078413080bd0bba2c845c740bd801e0edc5308537060502be00782851a3a260c5128a63108a08cc05780ab95d609bc12a8b008127100c64a402b8b3a068c1244023995204e405e80230156003c2ad802b143e22144388cd904ca1ba411e8c53109e052c12a88ad1a5e0f5c04e88a28057008c0558879110a00ac04940bd850a0f62055c139012604e40078023110a097c66c86f10caa0a141ec80ab143e21c41a2884f18c2166c08d86e90c86091c0fb8c530c1e1c942ad8401188a06ac29681b102960cb410940ab84aa0a1409c83d90046003c24d888519b21bc432a80ab016e06d412f859b02361ba4321824710f207ec11f828904921bac3468c530dde04d42ad85bb081e001c2f888ad080231147218535092602f4390872302e236e40f8889f0c660efc260845b0afd02f62528879109e2c9c6818687113e0aec7028b43035e05ca055c879110a097c2cd87250b760a144388283018e057c45d80991aa9008e14280bd02720f644a88285017a008c27f80070156243c12a85f6815704e4442887104ba008c0f3828507b2003c11f887905121574325864d0c9e18dc629868d044a322c427889f1bda228c697809384aa22b2011c255050a04e41ec813509361c944578093121e321c50f827f144e33bc45d80830256145c28783e901320c4401180de812722b44a8800f047e221443c855d04de06c412d8599023610043928871063205c40a58093051202ac6a288bb0012026407e805d0066037c06a841703760a9c1b280a7091e228c44f88a504c6145c0aa86728157003c11f888510f2096c43884010236166418c814b01260a2439280ab07ce171c2e68dc30b6e147c29288a5094a12e4199836b0b62228c44f86d705ce32cc16681c319ad02ae200888502361664007823f10f2096c18c855d04de06c439280ab075615b42b485c90b9e2944258851f113e115423b83bf090e15fc212852d0d8e2dbc1c140ab8802) (q (ReplayFast.packedGroup 6 0x352406f80d500660ccc05380b905560a9c2088891111e22346528694839b0854437884d1b760a8427a417b826e16641f9817b05a607341c689f90a6e19fc45a80e70dc21b946348cb513ea38d41bc8c89053627dc0ac86a4839b203437e827f04a602f409582f5007a1b120bdc137023616641f983bd0aea15740bd825905a601ac63081cd0a6e19fc137864901ce08dc0fb8d01021e1cbc07287de839b046c017805b135a0cac5428ddd066e18a434a839d0c8232cc1668249039a3282035c55d0b320fcc1de87f70a6e19fc13788b50bd2039c11b86e1021e1f8c6348cb500d6327c1658e3482f708542cc83bd1a8a049c0958c2707d6353c16981d50172002c0bd867f01ce30420bdc12b0172002c0588c271a8a046c01789ad150a1f7c36282670c522c7458488e902f62c5a0eacd450aba16643fb86fd0cfe09bc0738237021e07543f140a3800e2a6a031c007050215d4061830315360b6c0518d39150e209c09381ef07d603dc463806305a609f464688eb14e2378454689fb0aae08dc23483410a6e15f2181c57501860a0418280a300160c0c09383eb1c9e3232142c13705090c162ba80c303a30c0c05b81cf839e0742181c28102550b6e06182c5850234e41ec42bb9a1a315213cc137101906061ba83f90cc903761db85370b5a0e12061c24f029e030c1be40938a5a14dc04940c3849e030c4bf874b026e1c2c3fe40c39caa093c15d80dd1192060413c82c3043e1cf406142c39a0201ba13cc73b0185037612780dd080204dc3fd86f70fda09e4699812b0aba0f846e3800f079a30d43f940dd849e09cc6c8856f0e9e07f409b86f701b90aee49b8747043e09e46998c271a8a04ac06e83e11b8e1444494800f079a1cb411b895b090d087e07380fb1226009a0c0c24f04e636442b7874f0cfa0b4c10482051a02009c396848d12b614dc10f8b7d03022f3a06ec273184e144417a400d849e3404032820d1a86261c06e80d5001a0da461042b981ce03ec33f80268127024c01341d580b21b120bfc52d0a6e0e2c013414f849e05fc1be814f1caa093c4318867077a1c4c42b8865090a217406182b9004e0a1c20180fd05560e4c0ea820f00ba2fca15cc599077a102c2008375116e1b5c37082a318d20b94644841110b60d0c368885e829f3954099817f049e0df469d897f126e1d1c33780c3004e03f40ea805d029e15640ce8ceb144e321c2218209005a304a0eac2f5096d05fe12781d5025e05fa152c6a513ea118c4ff42a38b32046c333429d800e2a920d1c0071541036612b81590c12036204fc09f0345098e003856704c6163214cccc3198227fa14bc59b04910a26169805a850b001c40a42658ace1d3c08942638a5a082432b82290dae09ec62d8c9b10dd098643f8cc510ed003e2ba800e8047008c44d425f90fe09a443b425d945e1a04516425b911e0a1c44642558aba31d2126c1ff045104f6255813c848b02dc06a4243876e14dc1fc837282bb0574416423f913a226c6148892847b29bc53c8a75124229da119c9b3136e26d44d683f9044b0edc098421d8fc620ac416882f0fee207c2ad8597076a1b620f3c1e706920cdc536421b935638944d74201800e2a7a0f8c133113107ae44a823913f5079e5388335150d0786099887283a704dc41541d182661f620e7c13707b1071600389b08377001c41441ab826e20a20d3c1371059068e1ef8ce88337001c4d78137100d06660038a96831f001c4d7418b888610d4245416d8332113472b416795362a945498a7715161974540416182c20d3c1f8416182c20d346e4416190720d4c418415f93f626bc0ab88ea82bb30a43fb41559be223ac54b81e3135d04f61fe8e42809b01343ec4135826a0df209cc45914f904d64be84ab12c904c62ad8597039d013e07583fb0c1e341c02740298c3600a418741118236100466282690dd2183c32180f998a6074c09140f18b2e0ed449d89390ab6118c0e740bb998a09a405d40c7946628e429b8a3a817f0b9c54440a1813a19b2027c3fb06ea301433282ed05ca2502026c04d0fc6014c40f404d809e013447340858bda24ca040c0e701d638f4013407f867e0f042af84cb056e0f4a03ec36103d63752010c1b51872140c6988bfb018a0304010800b0101019e13d88b301f2021201fc27102d900de136803188022312011c4ab111d001e0988006802f15c40b040118296066a007c52d0a6e325402d40078272003c00b802300fa001c50f8031047a00443ac802584f630dc1d58061017a0092018c00704f602f450f8759006200dc03f8c36806f003c0038a1f006204d4089808500c6205c3f283b11066166c12f8438804b00c40334011826a1f92003c025001e004400382331bfa1dbc05540119a72096400782850e8e02ac1c3803f12ea30a41be4007863a047408c8d3904b202dc630800f000e1dbc4f680ab0fbe0e1c2cd8cd911ae035450b86e9013a0edc50684df0c6211542348a130ae6281a003c31d07c234e412c80b7001e02842cd801104aa001a008cd3904b233ec0a583b100221cfa003c00f19b21bac3468007121200dc6818af9196e2afa003c00f0ab6001c2008921188a14b464a805b120232dc6818ab0814334e412c877d070e294c61480c6804b003c0128233026a203a012c299036a003c20781350e061c1c382880f102e) (ReplayFast.packedGroup 6 0x11e052801119d6082400e81ff13de07dc13f80171b7a04cc44d871b112e2234437804707e6166463d84250236322467384e90d2a130c448864119660adc1908bf90392092a052c00903e22a62047c53f09b1021e04380091532120c23d84710f2631ec008856f04fe094c6738c25049a13b42c3808e810f00442b7827f19d636f43a78017041207fc0438cd5184a16fc2d280a51266025c23d85b5098a0a543c680b906b605f2052c00903e1021e0088ceb03fe094c13f80170ade0024043848308f6161c6e08c7b0b6a339c274808f92860f9467740878f32077c2fb404b8116027409184e514f900460088087049e053c1be804b0a5a178c616802707f2158c4a38d29049e30fc2ca85af0dc232d41c485e3185a009c07588628097012c4a5408780222a6c200800915322254043852d0a9e2a340528c4d0dba31ac51a40878022023c54680091532007444a8a9b04ae052c16283d9010e105423d8e56810f2a5c2b18c1714e228d42cc830914fa02742008793010e0ea405682f90b1611c4096849f0d4213da043c9fb146a26bc133811b0b32158c60b8a7108021e4c2c7845508e231ec04384a506e216c429586830dad021e04e89fb146a26bc133811b078206cc0cf80870492191429e8c4d05da0a6c187831306660d7c1ed8a8702de253465e40ad813a26bc51a85990f260ea42c382f918c2067472b8a871a92106c267833f056e04740d681250366029c194408f8022002454c8a9b080200742b18c1714e20f1c17b858f08aa1e4c2388c7b011e26bc1bb89fb146a095c2cc811b0296099c1ec80b10dae1b84320861517f209240fb819f0ac2084c2da80e701ea048c045816f0366065c24e8d49015a0222058c14b146a1664200801d0ac6305c53883c705ee163c22a879308e231ec0478377152e34bc2d88a7d094a31cc04e820701ea06cc0b78561032e16d40d48d48811f2a5c2b1828101d2176454384c3029a0cfc15b852b063e081c4fe813880230044031cc7f029d012e2f18d368023004412b40478ac6305c00e888d06a6225a019c3c70db6168a008c011049e074200ec5e1126500461278009177e093c52280110266224c1d9801d10de21dc133811b0b320fd40a580b10d2a1a5c320860f18a6091c1248c550b6207dc0cf852d094a1082008c24f148a07c400881ce803b04dc3ec40118a9e0f1c0478563182e046c2cc83f5049e04cc4378877111a225c13383bb1912121434a888f0c8209240cf824f0ac6153c60b8133111a0eec1e3858f08e20bdc38d8c7b1856070c07e8207117615842e581050b69002600380090aea030c008801d05ea1e4c2b7827f017a3064362401d802215bc2ba80c3012a00243c983d904fe03e41294011801215d40618a351536004400e89fb11d608dc2ae826f05a62a3200ec0110012018c2ba80c3012a052c4d78a3513f6099c2ae8a9b0b3210042ba82d31a362a346f0853712260e442f480e703ee1154109841d1cad00462ba80c3001227ec04a8a350aba018c4d78267153616640f5811b112a040411081fb03f207dc1e183d90f1e1e4415d852d0a6a00440af88eb04aa00cc31c863d0c6e039c321860d0d8e043401582490cd2012c02381a102f500462ba80c300122a6c04a8a3513f6225415d85350cde2a341e181eb07b2018c4d782670aba046c2cc84010296004454b85f7003a29f404e8ded14e237ec36386c90c82314c514401d84ce046c2cc8d2f00d21b5c54386370c8202e412a8249038e06dc5a84011812a052c1958a8700220da404e84b9080606cc0438310802302540088a71056e103427f814b02e226bc51a89fb04ce046c080822103ee04bc3c98a7d05ce051407280fd06722c4c58c82b10292007459240e582e204bc072810718c23522083c16703ea18cc2fd813f161e041c58241679622041c5834011878a004206cc36901b101a608d8599080206e2008c069051e120416080108013001c0048575018604cc44d8137105a19f453b838d14021574169837d1476046c1fa806302ce2a84644835308c61a5c68f860f046e23c40a58d0100ca039c6a18d0882cf29dc5498137105a04cc44d832b05c6059c540812106b905ee22e85fc8013001c2ba80c3001229142ba80c3012a0fcc09b8815071a0b4c4f380c71466157406e88dd00ca052c680819d01ce115416f40dd8aba0fcc1de823716460af414f8d210d920ccc1808c0518a628bc04e80dc801315d4061809500c604cc09b817b0e361f64004887704fe094c2b780f9921e22ec2de85f702a209341ca4009826e04cc2ba80c30fb2166404a83f3077a018c10a855d001206c445a826f0dc208dc634884d029602c2004c5750186018c099886f04ce085409b87d90236166404a83f3077a00240a581c301ce02c434a86970c82183c07c41c3829621bc133821507e602c434a86970c82314c5fc88ff18a902c620883330162332c06d888d013a0d2444740b18172350c448806901c62232004c5750186018c04a8133026e1f6443782670012157410a811b0b322134150848902ae1a4c0fb852d006621bc4268157042a0a841bb855d0e360fcc6308c8f016204941f481c303b21b0c30083c506622234671889083872e645a485cb172e070c5c24033842606bc0df8b3502422d72004c71b07e60ef46a288bb001202640a880fd039a)))) (q (q (ReplayFast.packedGroup 6 0x9bc0134047808e3314375868d0e5a01bc63e83bd1c51011e0378e76808b0fcc0228047198a1ba4629824f0b32261445a802705a62192023c59911622c0c15c8d010c050116127859907e60114134855f198a35dc3748c53185e34bc0238c7d077a112c1ac87d501261fd2023c24f008e22d401382d310ba0a1c42d404792ba19f443340459cee16644c4886b05720b0a01ac133001200d402282011546225c47689210511011601a81330b3200241f9804504d2157c6628d770dd21bbc6298c691a5e014402380530cfa29d470082d30479014e004889904b608fa022caa711e622742ae823704de0a2201ac133001200d41008aa3112e09a40798288806b095c0998599001217bc1f9803504d2331437486ef18a631a42d88d2f00a21414023804505062f1a028c3f30822327c1de8a9105a62262023c35914e620ac410828702b9011605b804507620ef467d8898808b157c1f9844b0666332c06d809d14d500d60a58aa70f3a22741de8485150616cc011c0650156014a009c137102500461278c0e8013001c0048c7f0185002600880090026008c54c87930d3d008e00880130046076c004838d03a5008e0098011037a008c04a8009154a004c0088035008a046c2cc81d301f62a441ba80e7065619f41718a8914ea29fc70d867a808b01140e989ff136623bc0ab8799065619f4169810f151229d454882e31cbe2ea419e8a7f055e21ea022cd0103a500d6004805080670ecc4a44023801228e2009c011006615bc13f825319d61d3c1048045004600d40c2836d1b2e1aac059816302ca004c16389430c160f9406b8ce6808b00440198ceb041209fc2b7874f071a00246de836d03a62a62019c045146a00440198dad008a20441424045802200cc6d68563079e01a40228a97135e204441381e9008e23ac0af80591b162c5416a8c3900da045a02cc3cf0b1e08441078c1f175205da023c0111b5a20444138a970ac60f3c0308e671872045c6fb821100f629c41ab858f01a22a1a022c069002200cc6d68563045e018c1e78e671872045c07b82110b1e11540228811033604dc0dd87e303c601ec0238822808b00441e78563187208442c78455022e01140738dad045e018c1f783b306ea2fdc6fb819b14e6327c34a86970d32183c6028c530a7a34ac16c842d00b2096409b882d0b3214cc2d885990c82102c08d8137054600ac0918143103e01d417e829305a101661e7811700b2399c6d686c480d300cc2b18011079e0a0461c8127025608441f283eb0b1e0ebc2ec82d5064d018e3308a8c806700440048a990f2e2a944ff8a9f012a28e402889b304ce0b4c54883750766121453f806311de078c09b882b0cfa29d4233803280c7052c09b882b00ca014e04e8d4301a901464a881d28023018c008401388f211bc00940499c2e00ba011c25300463352009c08f05fd0046009801105e900d62fb80a9004705042df4013802628d40098895002202942b180230bc2047c62f83a311d629c402985e113f608d40808a71151a036407582b314f9008e00980111536029412b83d900460f2c54b89fb112a23ac11a895102be055401a8e61170900d601a8a87057e0d8c36880b9065e0fa42e58128806b26bc0af879300d2133c53e809d00be06fc45d85cb1719008e44a8a71058a2a5c475846700a60f044fd8235020226bc0af815504ce064430f86210c6e18343318223021a0e8407380eb059e2a3414d86908027004c522401786a60d0c028888c8027004c0528563002204cc44d87190e2e21dc42683f30b32046c00b88970bc201cc62f804910de2234449815706ea008c0568695010e00d404f40ad81c6027e09b889106561f62043c2670236166434a86970c82314c5fc802b18d616c40fd84ac804710f422f8169174d005e099889b07e6004443b8257002602942b1801711260ecc242888f00460f2c02a869718a621646354055826e10443ec834300a3320c448402387661214447837507e6213438b888d1912119c34c853d004621bc133804d83c600ca011c0e900462242024c54f078e162200bc54f078e163a009ca45014a158c00881330e36213400985e108e611ac5e8868f02e631ec2c282050a55004e099811b0022213443b87171136095c22a80a5112e004c449837507661214447801710de099c0f18033111a011c44882f10da2306a023c343099e09da019c11b0b320fcc2058353191236d434a86970d3612a425386410546314c35a8bf9049231ac1a8850b0a52068407f401787661214447884d0e3611542b180e90502351400b88910b06161c1a18c9f0d321a6c29e86b5004611e423782a9029a130c1bd852b0a16331c10281ed16ce0d9c3ec4023909a223402a804500a2013404e82448027225c008884d113611542b1854f00262244074886f03c600cc16482871afe008c697834d1b6500ce1e3854f06ee225c44d83f308aa22341dd8353191236d434c80230a7a00cc15a83ae80270fcc02380131afd011e1a183f30776322415b84850d32223c29e8032802f0a0402485d3085e10cc1f5809e8023004400b8273088a053a00bc0170022021c2b7827f19d608143c982ef07b100762a783c70d55005e52280110ade095c052808719d6082435583b1003a07fc10281fd04fe306400b804708323574099889b112e121444783710559) (q (ReplayFast.packedGroup 6 0x24bc543810b1565013e0038597143e02dc4fd859314fa027406d835f06ce2a1c03f8a70808b046c00387930802165c20789af193609ac374864318a6091c14b813d18aa390c0fb819f14fa14b4252809d008a0a0c18688ba808b001c3c98567012e162c114858d04562a341d48449009e0be41ef83e109f2023c17981250b6a075a00bc017000a0066127897c802f005c1278005126d005e12780050012005c2f7897f10c61d1c280812f0802009c3fc8e751232326c13586e90dd600c4629868d1c8604d40bf82870c0a25646fd8c0e802f093c0028017003239d448c401990c604bc3fc811b08021d1c2cb8c9b04d61ba4307864318a60a5c62a8e43033e14b409a858b0102048c045828d04e2303c25b848312b201fc4b680b905e2022200bc863025e1fe400b8d3b1231005e3a387f9051622ec00c811b080215d42cb840f193609ac374860f0c86314c14b824718aa390c69781a10a5214b425281350952020409180910c0e1af429d88b3009d00160048017000a0114028c0071551011600b80050346001c00b80051476005c002800707ea011402881a7154a156c2cd800905a619f453b835308c635dc00a80af0465014602280070f3620440d34045800e2efa00bc0050027093c1be400580a2011400b8013000a04dc01e81bb04020b4c50f81c500aa001c51b4055800e09ac0798a8e80a3011400b8013000a00f41388c270e0202f4169802707660fcc09b8819108e1c2410f81310b56144441a84690fcd011600b80450266001c44b4045802e111c00480170276001450f8e5309f2093c0f08271002609ac022896f17c50116002801704e2004c00485ef0276093c2cb8c65143e394c6a9811903c207dc13582470c861ba44b785c0806b318406787de802f001400b803d006a010c0038a448087093c6b44035800a005c01a803d879e002461c82650422168414585f2806b001c00280170ace004c021824f04e222cc0958c27045a00f401a8027076612142cb8044809b09c404d85ea808b04dc09982710256029c6c6885d0faa30f450f8e5300be214c42f885b04d60d0c5074043800a005c00980090be60fcc099813704c61f641e58a1f111a21bc7318c88806b1ce411d4017800e001400480130bde005c01a82d30086009c0228047826e1c0440d404385a60fcc51c80c7026e393440a867d145900d60038e731489005e0038013000a005c01a824f0085011629b8da9068d010e16980270766165c1f9827118ca22cc09583e90e02010c15c8537116a043c08986e104160f3463482d702c21042021c1370e9639a43fe4035802e004c0028035077a0b4c1f9805b122614dc09880f301ce3934232825904d6044c5f383cd045a26a40ad88e6806b0b4c3cc8797152204dc1ba83b31056121433e8a1f008629d44d988ef08ce09ac0264017801217bc0028e73002d008e2cb8dd11241005e009800507e604cc44c83bd090a223c09b87d9143e005c00a886e80270024009800715461f440028137109204cc73488b08027001c00280090046004c51e8785026e39a440e4023800a0114011803f001200d2011c009004600460048010808b001400485ef008a39cc12b4045808a093c3ce8aa7077a121454185b3013a19f402182d3091a380c02d8b470242244a022c0110047093c649401182662272002c00700460014008824f1ad20f3c39e8c63026e1fba009c133111500460118005148a1dd440881371029001601180450026093c1f980050d4a331437486ef0c1e30146298c691c86004461c821901ce009c1d98c9f05b20ccc14d8301094a046c091808b061e259a008c24f02662192002c24f002230e410c80e7004e001409b801b8e7620443f64005876612142cc83f30816157c662826908961ba41a18c531c86129c66286e9180a0b6414886430c1e1bac134855f06e614e429983750b32046c05d81810246050c14b81f900f2006c00285f88023093c008859907e6157c66282691aee1ba46298c2f1a5e14b4099813710ba216c3ea836705c201ba009c009008e1dcc0098133102221f2023c009008e30e4106821117f6093c09b80510516162c5e988010a360772028c3cf00a21c342bb405199f601ba023c24f0012324a022c0090be6008c02287950266225c40881aa808b00d40228767026621dc4088278808b046c2cc83f30abe331413481330b261ba43778d770c8631a414b8045076600bc118825a808b0fcc6298e43092630143078d770816112c1a18045046200bc61c818101ce01e42fc812305b219640a34045911e015444640358f3a04dc099882f10222272011c009006a008c0228a6714ca1a943bf8133110e0b4c0138537124200c411b813704da238c40c80ab134901161278133008a24ec2cb83f310ae0ae41698113004e0f340788934808b0fcc4f98a691116157409b881d05a619f40138a470a6e30d2011c035146e279c12b8035026621fc51c8137102a0b4c011805b018e037446e40238eea28e401182d30cfa097402d40358266002401a86a5008a093c4988d57049e24b41de8485049e0fcc42a89250cfa024c7268922808b0fcc43b8a0313fe0ef413c867d05a60a94098805a8047052c01140358266166400483f3006a093c022804700a233143748c53130a22d4013839705a604ea028c8b1121a2c0c6e5823705a6) (ReplayFast.packedGroup 6 0x19f4380800d0052157c1d98597006a09641458cc10896008437483331752314c72188b7094a1cd4291852703161bca01acd3b0012033c70f402993e227a401488d4805f2224436802f0a6e394c018826d10e900be2cb888910da220445b8c4309a9003e002800f005e00ac0008284805f003c0008019826e04cc3eb400f8002003c00c87751021006673383cf022e002469d8034801f00140008a45004e17b469d828d076639cc12c859707e60182000c007003200240078095005e000400282d3154e1e742cc8a95116e19fc09b86e101ce20bc63486e505c6399464f81e707ed00be0038001079e003c00c80090f3a318c2d9400f800e000400c8095000a04dc01c800f005e203441582d300d500be00780050032000404a803907e619f40178d39063a02dc12c83e901420a6416980b50dde00cc63484110092079c0798a7e805f000433e80050032025400780390b32002416980cf05060b8c019812b007602e44fc8e59005e26b469f8a84801f001400c8001012a00e409b859900120b4c02287f71056017c33f825904d6039c007819b0226056c1e6821c808b000416980050032025401c83f300120b8c33e8a1f0066033c01d89ad00920054548403b8b320fcc20583750076104434a86970546314c45b8a7f1cca02fa01dc21b04d603cc53f8e6503cd00e609b8599079e086461c811701ce0844103820d002200e4088880c80731664171867d022227dc4fa835d13f100461e7831b0ace1aac64e822b08fe00e2000c0070002006400840018002034c00c81cf0003001c0998005008a002400c80010be216641f988990ab60ef401d825f10ee098422586e90dd61bbc1998c530d1a31a4721804d094a2234293848108aa19c4426403b8002006444c83bd0ab61c6c0028045001217c41f98a1f10de09ac00a8d0f047e0ccc37486ef18a631a472184a50a4e16e40268053111a377423a807d1121000600080d3000200640e74001800e00ec2ba80450032001400481330b320fcc38d825f10ee098408d80bb0dd21bbc0fd860f0c86314c63482971c76390c0cf8493094a10a402088bb050606d405b80a1111e017429d86bb0d82188c2ff81a500020234070812280bb102c0c082fb193d01060a88099036500ee00280450032159c50f801d000e04cc437805d112500762b38377003a025c1e3854f070211fc23e851d008200ec103815301bd01761f9837500c61a5436b805d06162232031c26b0b320fcc2058c5b054617046c382e5098616dc448405d993e013607183491122223c05c80a0808b006412b403f849e025c03240198032093c0028009007e39dc1278005001234ec3808931001a01ba01fc24f07e6006c015803f18fa0b4c0138599057222dc08986d70dc20f3462d8c69198a327c3f68355124500fe015824f0b3209c4632803d11660fa40778c7d005b0b4c01382b90a6e22dc08986e1079a31a416b8995193d00ae12785ed007e0bac022847f03b9006e1698027049e032433e8d3b0e020034037872d0036248c496802988d2089200cc24f0012324c12780190266070200cc005001234ec067824f003213fc0148953077a156c69d859907e6303c25b8d5904d2331400a86e90dd60ccc3218c531c76390c29784a5005a22ec14583070a4e148c22a84c309be1384387871110b6046c05d83490056085c34584ac805b01742ac4029849e0fcc1388a1f0bd622cc014802701fa00b44a9804d002a3562026cc6507d209c445985eb1ca60ccc273804d1c2900a64a980230a6e214c13580308033093c2f68e731cea018c00c802706ee153c1e380850b16080c361872d08fa32bc0388069165900661d985ed049e16641f98019181e157c662844b0dd20ccc6298e3b1c8614b425280850b161cb423e8d8b195e26540388b2d005201a659581751661018e2f6824f14560964031802700cb153c1e380850b16080c0ee40638b320fcc1d980618bda093c60784b70abe021423f844b041e05b4667405f82ba20aa022c20f041a162c0ca8c1e807b38843a7810e8043043c15c820d030e1cd200cc26904d6200a007c227045a081c5f34005800a003c0518013001f0024002800f0032001c54e4019801e00240028017849e260a007c005001e06640028019001f0014010804f007a01140108017000a001c2cb8a990ab6003c012c9fb04d20b4c02a400f88021e4c012806704f622cc4758a8d001e11941db85e8807b0084002804f0042095c00b8005007a016e61c80e7041a001c2cb811113f501160108017000a01140278059831e09ac169800700ab2a340798a98808b00140108045009f001c51a4045802e002401085f3008a00140c784cd04d60a0c5f180450256020c5fa8183178d01162d086790ace08441048c1f0456072c0c94021802e0014004824f05a6009c01085ef1cea24dc1fc8597008a22d44bf40458dae1b7462d868d193601144ee836f0b56156c28989be8043005c1278005126e008461c821101ce00fc1e782d3004e0fe412780450dd21bb430786b50e8e246408d8c630aee133409187f90516162c22a80cb019a142a022cc9b198a264a00bc005002e001c51a8005002e00242f98257000e225420081990b2e0f6402789af008a326c1358a990dd21bac07983c318a614f4546813d1c8629f4252809d050e100c538861308c6))) (q (ReplayFast.packedGroup 5 0xe000800d009e003412b80010032002400585f1000a001c54c800300b20094200800702f223ac00780671519003e4908537044a06240c68b73041e2f52001c00d00020f64000800d0016001c54c80090be2001400d800305a634e412c8054800702dc0da855b000e1e3c3c8811b0802165c44a8a1f001e07ac5f884e1020209a4662852f0a6a115402b86e90dd61b5c321863b0b620a5c11184a5092610fc70286a314e211a4001401b800a003412b80010016001c54c855b0236100400485f10b2e063c1358d0f00aa00c437482d30a5a183c3218c53112a2fe414b85b103ee067c252801f11d6052c0d9808b0035007e1e1824111a211542348e0514e1006e08d84010246039c0848213035e2d0a006c00d049e002c000801b05a6009c1fc801f0e8e25fc10f822501e6044c12c83cd1a8a309c4ac85111ad5007e1fc877d14be090c29b822501ce00c40898259079a35146138a430a22375a00dc24f1962218a006c005001a0b4c01383f900350036127800b0002002469d80cf10c624dc48c897f023609ac3378cc30062009c37486eb0a5a190c31d8bf9052e07dc0068929047231740db8254801b09c43028de711660792005c001001a013c00280010016003401082570032016c1e7856704f608a43a7822d08a6082410281ff022a059400f86ab096206cc23986ac8043003400583cf00020014004801900220076141816a802330e45fd8211040e004200cc0070f25003e00389fa801b002c015800480170004002800b07b20014003800100160254064804f023622543c984010aea165c20784ff001200344fd8269198a02ec37486ef03f6190c62982970cae390c0cf8493094a10a402088bb050606d405b80a114fa003c29d86bb0d5e188c31a81a503e60ba403b8b0b0d0d003e30784010b2e103c07581030301003600080050ace046c44a84010b2e287c0c7801d04d62a341dc80eb06e614b464e8a710096003454383e31b0e29f437482dd02b100361b285528017093c4318cb10bda093c200803f1ce625d449483b901d601bc1b9852d0109000600580090002003409b881c801b002c00480010f0a0014099888b0cfa20441698a4714d2296c29b832514960b8c49f400b800e002c1698001148a002c16980010085002e006800f00020a140138001003200840118d3104ea0314060800b026e3514405881b12421b1411b87e0804704dc405881b100a14dc01b40218002093c00c859704e2319401e804711660fa4077802c801b003c2cb8001000a00343ba8a3304ae28e41d98023116e21fc3708e6505c631a45188ddd145d00361f98001004e001469d8133005e) (q (ReplayFast.packedGroup 2 0x34e433e82d301da280412c80330666349a006c00d00060004002800b136a095c51d829d07ea005409b82d3105a19f41718a7706922a02006c00d00060f3c000800906fa093c3cd801c801b000c00880048007001c001400b8002004a001c00106fa093c5df4001800e000c0048001153a000c0048001002d) (ReplayFast.packedGroup 1 0x1c00082511c61000600080030016028a001c0090006000400580508007001c006800100160fd40d380011476166c0018005143e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21771 : (runProg 6 (evenMask 217) (s21771,get4 s21771 0) p21771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 17] [40] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 54] [40] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h64 h75 h78 h79 h81 h88 h90 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4812 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1290 90),Z5670,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u45 (R u14 Z2339 14) 45),Z3328⟩,⟨⟨(R u65 Z231 65),(R Z5005 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u79 Z1618 79),Z5766,(R u79 Z1618 79),(R u79 Z1618 79)⟩,Z2673,Z3712⟩,⟨⟨(R u43 Z522 43),(R Z5403 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1955,(R Z5868 u112 112),Z1955,Z1955⟩,Z2841,Z4020⟩,⟨⟨Z1000,(R (R Z5501 u22 22) u112 112),Z1000,Z1000⟩,⟨Z2171,(R Z7491 u92 92),Z2171,Z2171⟩,(R Z3078 u64 64),(R Z4544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,(R Z5699 u112 112),Z1383,Z1383⟩,(R u113 Z2516 113),Z3514⟩,⟨⟨(R Z294 u78 78),Z5030,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1754,Z5784,Z1754,Z1754⟩,(R u113 Z2726 113),Z3765⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5444 u22 22),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z2021,(R Z6474 u88 88),Z2021,Z2021⟩,(R Z2889 u88 88),(R Z4101 u112 112)⟩,⟨⟨Z1056,(R Z5536 u93 93),Z1056,Z1056⟩,⟨(R u43 Z2222 43),Z7546,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3139 109),Z4596⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4895 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1433,(R Z5719 u93 93),Z1433,Z1433⟩,Z2600,Z3589⟩,⟨⟨(R u79 Z343 79),(R (R Z5322 u22 22) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u107 Z1818 107),(R Z5810 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2786,Z3848⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5464 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2056,(R Z6994 u92 92),Z2056,Z2056⟩,(R u90 Z2979 90),(R Z4336 u22 22)⟩,⟨⟨Z1157,Z5555,Z1157,Z1157⟩,⟨(R u43 Z2251 43),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3235 u64 64),Z4689⟩⟩,⟨⟨⟨Z181,(R Z4960 u22 22),Z181,Z181⟩,⟨Z1577,(R (R Z5745 u93 93) u112 112),Z1577,Z1577⟩,Z2639,Z3656⟩,⟨⟨(R u1 Z414 1),(R (R Z5368 u93 93) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1888,(R Z5845 u112 112),Z1888,Z1888⟩,Z2820,Z3878⟩,⟨⟨Z971,(R Z5481 u22 22),Z971,Z971⟩,⟨Z2081,(R (R Z7237 u64 64) u88 88),Z2081,Z2081⟩,(R u107 Z3028 107),Z4416⟩,⟨⟨Z1206,(R Z5580 u112 112),Z1206,Z1206⟩,⟨(R u109 Z2317 109),Z7815,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3295,(R Z4788 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4821 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z5676,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R (R Z2381 u78 78) u112 112),Z3418⟩,⟨⟨Z244,(R Z5009 u93 93),Z244,Z244⟩,⟨(R (R Z1647 u30 30) u64 64),Z5771,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2677,Z3722⟩,⟨⟨(R u16 Z577 16),(R Z5410 u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1969,Z5997,Z1969,Z1969⟩,(R Z2864 u64 64),Z4036⟩,⟨⟨Z1004,(R Z5507 u22 22),Z1004,Z1004⟩,⟨Z2178,(R Z7506 u88 88),Z2178,Z2178⟩,Z3099,Z4560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5703,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,(R u49 Z2527 49),Z3525⟩,⟨⟨Z310,(R Z5047 u112 112),Z310,Z310⟩,⟨Z1774,Z5788,Z1774,Z1774⟩,Z2745,Z3787⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R (R Z5449 u22 22) u112 112),(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R Z2043 u111 111),Z6779,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u49 Z2902 49),Z4116⟩,⟨⟨Z1078,Z5542,Z1078,Z1078⟩,⟨(R u107 Z2228 107),(R Z7576 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3158,Z4616⟩⟩,⟨⟨⟨Z151,Z4900,Z151,Z151⟩,⟨(R Z1490 u30 30),(R Z5726 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2605 113),Z3596⟩,⟨⟨Z353,(R Z5326 u22 22),Z353,Z353⟩,⟨Z1837,Z5825,Z1837,Z1837⟩,Z2794,Z3859⟩,⟨⟨(R Z906 u22 22),(R (R Z5468 u22 22) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2060,(R Z7085 u92 92),Z2060,Z2060⟩,(R u90 Z2985 90),(R Z4356 u22 22)⟩,⟨⟨Z1162,(R Z5561 u112 112),Z1162,Z1162⟩,⟨(R u107 Z2272 107),(R (R Z7672 u64 64) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3244,(R Z4700 u112 112)⟩⟩,⟨⟨⟨Z186,(R Z4964 u22 22),Z186,Z186⟩,⟨Z1585,(R Z5751 u93 93),Z1585,Z1585⟩,Z2648,Z3671⟩,⟨⟨(R u14 Z466 14),Z5376,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u45 Z1899 45),(R Z5855 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2827,Z3882⟩,⟨⟨(R Z984 u81 81),(R Z5485 u22 22),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2091,Z7406,Z2091,Z2091⟩,(R u107 Z3037 107),Z4480⟩,⟨⟨Z1211,(R Z5654 u93 93),Z1211,Z1211⟩,⟨(R u109 Z2326 109),Z7834,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3303,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5687,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R Z2456 u64 64),Z3454⟩,⟨⟨(R Z270 u22 22),Z5014,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5776,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2687 49),Z3739⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z5416,(R (R Z613 u75 75) u80 80),(R (R Z613 u75 75) u80 80)⟩,⟨Z1993,(R Z6185 u88 88),Z1993,Z1993⟩,Z2869,(R Z4063 u22 22)⟩,⟨⟨Z1014,Z5526,Z1014,Z1014⟩,⟨Z2205,(R Z7523 u92 92),Z2205,Z2205⟩,(R Z3103 u92 92),(R Z4571 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1419,(R Z5710 u93 93),Z1419,Z1419⟩,(R u113 Z2550 113),Z3546⟩,⟨⟨(R u79 Z331 79),Z5053,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1780,(R Z5802 u112 112),Z1780,Z1780⟩,Z2764,Z3826⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z5453 u22 22),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z2048 u111 111),(R (R Z6847 u64 64) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2949,(R Z4296 u112 112)⟩,⟨⟨(R u94 Z1141 94),Z5547,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2242,Z7624,Z2242,Z2242⟩,(R (R Z3182 u30 30) u64 64),(R Z4632 u112 112)⟩⟩,⟨⟨⟨Z160,Z4949,Z160,Z160⟩,⟨(R u94 (R u90 Z1558 90) 94),(R Z5734 u93 93),(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,(R u113 Z2617 113),Z3617⟩,⟨⟨Z383,Z5337,Z383,Z383⟩,⟨Z1862,(R Z5830 u112 112),Z1862,Z1862⟩,Z2804,Z3863⟩,⟨⟨(R u90 Z926 90),(R Z5472 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2065,(R (R Z7117 u64 64) u88 88),Z2065,Z2065⟩,(R u90 Z2990 90),Z4376⟩,⟨⟨Z1169,Z5571,Z1169,Z1169⟩,⟨(R u45 Z2300 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3258 u111 111),Z4720⟩⟩,⟨⟨⟨Z192,(R Z4974 u112 112),Z192,Z192⟩,⟨(R u79 Z1604 79),(R Z5756 u112 112),(R u79 Z1604 79),(R u79 Z1604 79)⟩,Z2663,Z3680⟩,⟨⟨(R u90 Z488 90),Z5380,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u109 Z1918 109),Z5859,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2833,Z3886⟩,⟨⟨Z989,(R Z5491 u22 22),Z989,Z989⟩,⟨(R Z2100 u112 112),(R Z7429 u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u107 Z3045 107),Z4500⟩,⟨⟨(R Z1224 u22 22),(R Z5660 u93 93),(R Z1224 u22 22),(R Z1224 u22 22)⟩,(R u45 Z2331 45),(R Z3313 u112 112),(R Z4803 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4855 u93 93),Z35,Z35⟩,⟨Z1363,Z5694,Z1363,Z1363⟩,(R u113 Z2509 113),Z3489⟩,⟨⟨Z285,Z5018,Z285,Z285⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5780 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2700 49),Z3760⟩,⟨⟨Z618,(R (R Z5426 u22 22) u112 112),Z618,Z618⟩,⟨Z2012,(R (R Z6453 u88 88) u92 92),Z2012,Z2012⟩,Z2877,Z4083⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5531,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u43 Z2213 43),(R (R Z7530 u64 64) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45),Z4580⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1423,(R Z5714 u93 93),Z1423,Z1423⟩,(R u113 Z2558 113),Z3574⟩,⟨⟨(R u79 Z335 79),(R Z5318 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u43 Z1792 43),Z5806,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2776,Z3831⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z5460 u22 22) u93 93),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z2052,(R Z6975 u88 88),Z2052,Z2052⟩,Z2963,(R Z4316 u22 22)⟩,⟨⟨Z1150,Z5551,Z1150,Z1150⟩,⟨(R u43 Z2246 43),(R (R Z7646 u88 88) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3205,(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z175,(R Z4956 u22 22),Z175,Z175⟩,⟨Z1572,(R Z5741 u93 93),Z1572,Z1572⟩,Z2635,Z3635⟩,⟨⟨(R Z402 u88 88),Z5359,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1882,Z5840,Z1882,Z1882⟩,Z2816,Z3874⟩,⟨⟨Z959,(R (R Z5476 u22 22) u112 112),Z959,Z959⟩,⟨Z2069,(R Z7162 u64 64),Z2069,Z2069⟩,(R u43 Z3002 43),Z4396⟩,⟨⟨Z1192,Z5576,Z1192,Z1192⟩,⟨(R u45 Z2312 45),(R Z7756 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3263 u111 111),Z4741⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4997 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u79 Z1608 79),Z5760,(R u79 Z1608 79),(R u79 Z1608 79)⟩,Z2668,Z3686⟩,⟨⟨Z500,Z5391,Z500,Z500⟩,⟨Z1943,(R Z5864 u112 112),Z1943,Z1943⟩,Z2837,Z3996⟩,⟨⟨Z994,(R Z5496 u22 22),Z994,Z994⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7451 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3074 u64 64),(R Z4524 u93 93)⟩,⟨⟨Z1266,Z5666,Z1266,Z1266⟩,(R u45 Z2335 45),Z3321,(R (R Z4808 u22 22) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4814,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5671,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u109 Z2360 109),Z3337⟩,⟨⟨(R u65 Z232 65),(R Z5006 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1620 u93 93),Z5767,(R Z1620 u93 93),(R Z1620 u93 93)⟩,Z2674,Z3713⟩,⟨⟨(R u43 Z532 43),Z5407,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1962,Z5870,Z1962,Z1962⟩,Z2852,(R Z4029 u112 112)⟩,⟨⟨Z1001,(R (R Z5502 u22 22) u112 112),Z1001,Z1001⟩,⟨Z2175,(R Z7500 u64 64),Z2175,Z2175⟩,Z3089,(R Z4548 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1385,(R Z5700 u112 112),Z1385,Z1385⟩,(R u113 Z2518 113),Z3517⟩,⟨⟨(R Z295 u78 78),(R Z5031 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1768,Z5785,Z1768,Z1768⟩,Z2731,Z3769⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z5445 u22 22),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z2028,(R (R Z6490 u64 64) u88 88),Z2028,Z2028⟩,(R Z2890 u88 88),(R Z4103 u112 112)⟩,⟨⟨Z1057,(R (R Z5537 u93 93) u112 112),Z1057,Z1057⟩,⟨(R u43 Z2224 43),Z7554,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109),Z4600⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4896 u112 112),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1439 u26 26),(R (R Z5720 u93 93) u112 112),(R Z1439 u26 26),(R Z1439 u26 26)⟩,(R u113 Z2602 113),Z3591⟩,⟨⟨(R u79 Z344 79),(R Z5323 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u107 Z1819 107),Z5817,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2787,Z3849⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5465 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2057,(R (R Z7000 u64 64) u92 92),Z2057,Z2057⟩,(R u90 Z2982 90),(R Z4344 u22 22)⟩,⟨⟨Z1158,Z5556,Z1158,Z1158⟩,⟨(R u43 Z2252 43),(R Z7662 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3236 u64 64),Z4691⟩⟩,⟨⟨⟨Z182,(R (R Z4961 u22 22) u112 112),Z182,Z182⟩,⟨Z1579,(R (R Z5746 u93 93) u112 112),Z1579,Z1579⟩,Z2645,Z3658⟩,⟨⟨(R u65 Z437 65),(R Z5369 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1889,(R Z5846 u112 112),Z1889,Z1889⟩,Z2821,Z3879⟩,⟨⟨Z979,(R Z5482 u22 22),Z979,Z979⟩,⟨Z2082,(R Z7399 u88 88),Z2082,Z2082⟩,(R u107 Z3031 107),Z4420⟩,⟨⟨Z1208,Z5585,Z1208,Z1208⟩,⟨(R u109 Z2323 109),(R Z7816 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3297,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4838 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1343 90),Z5681,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3433⟩,⟨⟨Z247,(R Z5011 u93 93),Z247,Z247⟩,⟨(R u94 Z1655 94),Z5772,(R u94 Z1655 94),(R u94 Z1655 94)⟩,Z2678,Z3733⟩,⟨⟨(R u16 Z582 16),(R Z5411 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1990,(R Z6121 u88 88),Z1990,Z1990⟩,(R Z2865 u64 64),Z4044⟩,⟨⟨Z1006,(R Z5508 u22 22),Z1006,Z1006⟩,⟨Z2202,(R Z7507 u88 88),Z2202,Z2202⟩,(R Z3100 u92 92),Z4564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4865,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5704,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,(R u49 Z2528 49),Z3536⟩,⟨⟨Z319,(R Z5048 u112 112),Z319,Z319⟩,⟨Z1775,Z5790,Z1775,Z1775⟩,Z2748,Z3789⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R Z5450 u22 22),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨(R Z2044 u111 111),(R Z6792 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2942,Z4120⟩,⟨⟨(R (R Z1089 u81 81) u93 93),Z5543,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u107 Z2229 107),(R Z7592 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3179 u64 64),Z4620⟩⟩,⟨⟨⟨Z155,(R Z4937 u22 22),Z155,Z155⟩,⟨(R Z1491 u30 30),(R Z5731 u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2613 113),Z3614⟩,⟨⟨(R u16 Z367 16),Z5331,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1849,Z5826,Z1849,Z1849⟩,Z2795,Z3860⟩,⟨⟨(R u90 Z920 90),(R Z5469 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z2061,Z7092,Z2061,Z2061⟩,Z2986,(R Z4360 u22 22)⟩,⟨⟨Z1163,(R Z5567 u112 112),Z1163,Z1163⟩,⟨(R u107 Z2276 107),(R Z7675 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3246,(R Z4704 u112 112)⟩⟩,⟨⟨⟨Z187,(R Z4965 u22 22),Z187,Z187⟩,⟨Z1587,Z5753,Z1587,Z1587⟩,Z2659,Z3672⟩,⟨⟨(R u14 Z472 14),(R Z5377 u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u45 Z1904 45),(R Z5856 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2828,Z3883⟩,⟨⟨(R Z985 u81 81),(R Z5488 u22 22),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2094,(R Z7410 u64 64),Z2094,Z2094⟩,(R u107 Z3041 107),Z4484⟩,⟨⟨Z1219,(R Z5657 u93 93),Z1219,Z1219⟩,⟨(R u109 Z2327 109),(R Z7839 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3305,(R Z4799 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4848,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5688 u112 112),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R u49 Z2505 49),Z3455⟩,⟨⟨Z276,Z5015,Z276,Z276⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5777,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2688 49),Z3756⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R Z5421 u22 22),(R (R (R Z614 u75 75) u80 80) u92 92),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨Z1994,(R Z6309 u92 92),Z1994,Z1994⟩,Z2871,(R Z4064 u22 22)⟩,⟨⟨Z1025,(R Z5527 u112 112),Z1025,Z1025⟩,⟨Z2206,(R Z7525 u92 92),Z2206,Z2206⟩,(R Z3104 u92 92),(R Z4572 u112 112)⟩⟩,⟨⟨⟨Z87,(R Z4871 u112 112),Z87,Z87⟩,⟨Z1420,(R Z5711 u93 93),Z1420,Z1420⟩,(R u113 Z2551 113),Z3547⟩,⟨⟨Z332,(R Z5315 u22 22),Z332,Z332⟩,⟨Z1781,Z5803,Z1781,Z1781⟩,Z2770,Z3827⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z5454 u22 22) u93 93),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z2049,(R Z6905 u88 88),Z2049,Z2049⟩,Z2952,Z4300⟩,⟨⟨(R Z1144 u88 88),Z5548,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2243 43),(R Z7626 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3183 u30 30),Z4636⟩⟩,⟨⟨⟨Z161,(R Z4952 u22 22),Z161,Z161⟩,⟨(R u94 Z1560 94),(R (R Z5738 u93 93) u112 112),(R u94 Z1560 94),(R u94 Z1560 94)⟩,Z2626,Z3618⟩,⟨⟨Z386,Z5339,Z386,Z386⟩,⟨Z1869,(R Z5831 u112 112),Z1869,Z1869⟩,Z2806,Z3866⟩,⟨⟨(R Z932 u81 81),(R Z5473 u22 22),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2066,Z7125,Z2066,Z2066⟩,(R u90 Z2991 90),(R Z4380 u93 93)⟩,⟨⟨Z1173,(R Z5572 u112 112),Z1173,Z1173⟩,⟨(R u45 Z2306 45),(R Z7685 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3260 u111 111),Z4732⟩⟩,⟨⟨⟨Z193,Z4975,Z193,Z193⟩,⟨Z1605,Z5757,Z1605,Z1605⟩,Z2665,Z3682⟩,⟨⟨Z489,Z5381,Z489,Z489⟩,⟨(R u109 Z1924 109),Z5861,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2834,(R Z3954 u112 112)⟩,⟨⟨Z990,(R Z5492 u22 22),Z990,Z990⟩,⟨(R Z2101 u112 112),(R (R Z7433 u64 64) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z3047,Z4512⟩,⟨⟨(R Z1225 u22 22),(R Z5662 u93 93),(R Z1225 u22 22),(R Z1225 u22 22)⟩,(R u45 Z2332 45),(R Z3314 u112 112),(R Z4804 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4856 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1364,Z5695,Z1364,Z1364⟩,(R u113 Z2511 113),Z3491⟩,⟨⟨Z286,Z5019,Z286,Z286⟩,⟨Z1731,(R Z5781 u112 112),Z1731,Z1731⟩,(R u113 Z2708 113),Z3761⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z5427 u22 22),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z2017,(R (R Z6455 u88 88) u92 92),Z2017,Z2017⟩,Z2880,Z4084⟩,⟨⟨(R Z1038 u88 88),(R Z5532 u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z2214 43),Z7540,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3121 45),Z4584⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4884 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1430,(R Z5715 u93 93),Z1430,Z1430⟩,Z2574,Z3575⟩,⟨⟨Z336,(R Z5319 u22 22),Z336,Z336⟩,⟨(R u43 Z1802 43),(R Z5807 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2779,Z3842⟩,⟨⟨(R u16 Z795 16),(R (R Z5461 u22 22) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z2053,(R Z6979 u88 88),Z2053,Z2053⟩,(R Z2970 u26 26),(R Z4324 u22 22)⟩,⟨⟨Z1151,Z5552,Z1151,Z1151⟩,⟨(R u43 Z2247 43),(R (R Z7647 u88 88) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3211,(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z178,(R Z4957 u22 22),Z178,Z178⟩,⟨Z1573,(R Z5742 u93 93),Z1573,Z1573⟩,Z2636,Z3652⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5360,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1885,Z5841,Z1885,Z1885⟩,Z2817,Z3875⟩,⟨⟨Z967,(R Z5477 u22 22),Z967,Z967⟩,⟨Z2076,(R Z7166 u64 64),Z2076,Z2076⟩,(R u43 Z3005 43),Z4400⟩,⟨⟨Z1193,(R Z5577 u112 112),Z1193,Z1193⟩,⟨(R u109 Z2314 109),(R Z7760 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3291,(R Z4746 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u79 Z1615 79),Z5762,(R u79 Z1615 79),(R u79 Z1615 79)⟩,Z2669,Z3707⟩,⟨⟨(R u90 Z501 90),(R Z5392 u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1946,(R Z5865 u112 112),Z1946,Z1946⟩,Z2838,(R Z4008 u93 93)⟩,⟨⟨Z995,(R Z5498 u22 22),Z995,Z995⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7452 u64 64) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3075 u64 64),(R Z4532 u93 93)⟩,⟨⟨Z1267,(R Z5667 u112 112),Z1267,Z1267⟩,(R u45 (R u14 Z2336 14) 45),Z3322,(R Z4809 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4815 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z5674,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u109 Z2361 109),Z3340⟩,⟨⟨(R u65 Z237 65),(R (R Z5007 u93 93) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1625,Z5768,Z1625,Z1625⟩,Z2675,Z3716⟩,⟨⟨Z565,(R Z5408 u112 112),Z565,Z565⟩,⟨Z1965,Z5969,Z1965,Z1965⟩,Z2856,(R Z4031 u112 112)⟩,⟨⟨Z1002,(R Z5503 u22 22),Z1002,Z1002⟩,⟨Z2176,(R (R Z7502 u88 88) u92 92),Z2176,Z2176⟩,Z3092,(R Z4552 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1397,(R Z5701 u112 112),Z1397,Z1397⟩,(R u113 (R Z2521 u81 81) 113),Z3519⟩,⟨⟨(R Z298 u78 78),(R Z5037 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1770,Z5786,Z1770,Z1770⟩,Z2734,Z3773⟩,⟨⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R Z5446 u22 22),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨Z2032,(R Z6541 u92 92),Z2032,Z2032⟩,(R Z2891 u88 88),(R Z4104 u112 112)⟩,⟨⟨(R Z1065 u22 22),(R Z5538 u93 93),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u43 Z2225 43),Z7558,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109),(R Z4604 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4897 u112 112),Z141,Z141⟩,⟨Z1484,(R Z5721 u93 93),Z1484,Z1484⟩,(R u113 Z2603 113),Z3593⟩,⟨⟨(R u79 Z346 79),(R Z5324 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u107 Z1828 107),(R Z5823 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2790,Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5466 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2058,(R Z7026 u64 64),Z2058,Z2058⟩,Z2983,(R Z4348 u22 22)⟩,⟨⟨Z1159,Z5558,Z1159,Z1159⟩,⟨(R u107 Z2270 107),(R Z7665 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3237,Z4692⟩⟩,⟨⟨⟨Z184,(R Z4962 u22 22),Z184,Z184⟩,⟨Z1581,(R Z5747 u93 93),Z1581,Z1581⟩,Z2646,Z3665⟩,⟨⟨(R Z455 u75 75),(R Z5370 u93 93),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1890,(R Z5853 u112 112),Z1890,Z1890⟩,Z2822,Z3880⟩,⟨⟨Z980,(R (R Z5483 u22 22) u112 112),Z980,Z980⟩,⟨Z2085,(R Z7401 u92 92),Z2085,Z2085⟩,(R u107 Z3033 107),(R Z4472 u93 93)⟩,⟨⟨Z1209,Z5586,Z1209,Z1209⟩,⟨(R u109 Z2324 109),(R Z7822 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3299,(R Z4794 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4839,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5682 u112 112),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3437⟩,⟨⟨(R u14 Z256 14),Z5012,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5774 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,Z2679,Z3735⟩,⟨⟨Z589,Z5414,Z589,Z589⟩,⟨Z1991,Z6157,Z1991,Z1991⟩,(R Z2866 u64 64),Z4048⟩,⟨⟨Z1007,(R Z5521 u93 93),Z1007,Z1007⟩,⟨Z2203,(R Z7509 u88 88),Z2203,Z2203⟩,(R Z3101 u92 92),Z4568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5708 u93 93),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,(R u49 Z2530 49),Z3540⟩,⟨⟨(R u79 Z328 79),(R Z5049 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1776,Z5792,Z1776,Z1776⟩,(R Z2757 u22 22),Z3810⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(R Z5451 u22 22),(R (R u79 (R Z776 u75 75) 79) u111 111),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨(R Z2046 u111 111),(R Z6805 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2946,(R Z4256 u22 22)⟩,⟨⟨(R (R Z1094 u81 81) u93 93),Z5545,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u107 Z2238 107),Z7610,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3180 u30 30) u64 64),Z4624⟩⟩,⟨⟨⟨Z158,Z4942,Z158,Z158⟩,⟨Z1492,(R Z5732 u93 93),Z1492,Z1492⟩,(R u113 Z2614 113),Z3615⟩,⟨⟨(R u16 Z368 16),Z5333,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1858,Z5827,Z1858,Z1858⟩,Z2796,Z3861⟩,⟨⟨Z921,(R Z5470 u22 22),Z921,Z921⟩,⟨Z2063,(R Z7094 u64 64),Z2063,Z2063⟩,(R u90 Z2987 90),(R Z4364 u22 22)⟩,⟨⟨Z1164,Z5568,Z1164,Z1164⟩,⟨(R u107 Z2277 107),(R (R Z7677 u64 64) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3252,(R Z4708 u112 112)⟩⟩,⟨⟨⟨Z190,(R Z4968 u93 93),Z190,Z190⟩,⟨Z1590,Z5754,Z1590,Z1590⟩,Z2661,Z3675⟩,⟨⟨(R u14 Z477 14),Z5378,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u45 Z1905 45),Z5857,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2830,Z3884⟩,⟨⟨(R Z986 u81 81),(R (R Z5489 u22 22) u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z2096 u112 112),(R (R Z7424 u88 88) u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u107 Z3042 107),Z4492⟩,⟨⟨Z1220,(R (R Z5658 u93 93) u112 112),Z1220,Z1220⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7847 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3308,(R Z4801 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4849 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z5689,Z1360,Z1360⟩,(R u113 Z2506 113),Z3456⟩,⟨⟨Z277,(R Z5016 u112 112),Z277,Z277⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5778,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2693 49),Z3758⟩,⟨⟨(R (R Z615 u75 75) u92 92),(R Z5422 u22 22),(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨Z1995,(R Z6354 u88 88),Z1995,Z1995⟩,Z2872,(R Z4080 u93 93)⟩,⟨⟨Z1031,Z5528,Z1031,Z1031⟩,⟨(R u43 Z2210 43),(R Z7526 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3105,Z4576⟩⟩,⟨⟨⟨Z113,Z4872,Z113,Z113⟩,⟨Z1421,(R (R Z5712 u93 93) u112 112),Z1421,Z1421⟩,(R u113 Z2552 113),Z3548⟩,⟨⟨Z333,(R (R Z5316 u22 22) u93 93),Z333,Z333⟩,⟨Z1784,Z5804,Z1784,Z1784⟩,Z2773,Z3829⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z5455 u22 22) u93 93),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z2050,(R Z6949 u92 92),Z2050,Z2050⟩,Z2957,Z4304⟩,⟨⟨Z1148,Z5549,Z1148,Z1148⟩,⟨(R u43 Z2244 43),Z7630,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3184 u30 30) u64 64),Z4644⟩⟩,⟨⟨⟨Z172,(R Z4954 u22 22),Z172,Z172⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z5739 u93 93),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,Z2628,Z3619⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5352 u93 93),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1873,(R Z5838 u112 112),Z1873,Z1873⟩,Z2807,Z3868⟩,⟨⟨Z936,(R Z5474 u22 22),Z936,Z936⟩,⟨Z2067,(R Z7132 u92 92),Z2067,Z2067⟩,Z2993,Z4384⟩,⟨⟨Z1190,Z5574,Z1190,Z1190⟩,⟨(R u45 Z2309 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3261 u111 111),(R Z4736 u22 22)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4991 u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u79 Z1606 79),Z5758,(R u79 Z1606 79),(R u79 Z1606 79)⟩,Z2666,Z3683⟩,⟨⟨(R u90 Z495 90),(R Z5385 u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u109 Z1925 109),Z5862,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2835,Z3976⟩,⟨⟨Z991,(R (R Z5494 u22 22) u112 112),Z991,Z991⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7447 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3052,(R Z4516 u93 93)⟩,⟨⟨(R Z1227 u22 22),Z5663,(R Z1227 u22 22),(R Z1227 u22 22)⟩,(R u45 (R u14 Z2333 14) 45),(R Z3315 u112 112),(R Z4805 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4858 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1381,Z5697,Z1381,Z1381⟩,(R u113 Z2512 113),Z3506⟩,⟨⟨Z289,Z5020,Z289,Z289⟩,⟨Z1742,(R Z5782 u112 112),Z1742,Z1742⟩,(R u113 Z2713 113),Z3762⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z5428 u22 22),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z2018,(R Z6461 u88 88),Z2018,Z2018⟩,Z2883,Z4092⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5533 u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z2216 43),Z7543,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3125 45),Z4588⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4889 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1431,(R Z5716 u93 93),Z1431,Z1431⟩,Z2575,Z3578⟩,⟨⟨(R u79 Z340 79),(R Z5320 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u43 Z1804 43),(R Z5808 u112 112),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2780,Z3845⟩,⟨⟨(R u16 Z796 16),(R (R Z5462 u22 22) u93 93),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z2054,(R Z6980 u88 88),Z2054,Z2054⟩,Z2973,(R (R Z4328 u22 22) u93 93)⟩,⟨⟨Z1152,Z5553,Z1152,Z1152⟩,⟨(R u43 Z2248 43),(R (R Z7649 u88 88) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3232 u64 64),Z4680⟩⟩,⟨⟨⟨Z179,(R Z4958 u22 22),Z179,Z179⟩,⟨Z1574,(R (R Z5743 u93 93) u112 112),Z1574,Z1574⟩,Z2637,Z3653⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z5363 u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1886,Z5842,Z1886,Z1886⟩,Z2818,Z3876⟩,⟨⟨Z968,(R Z5478 u22 22),Z968,Z968⟩,⟨Z2078,(R Z7205 u92 92),Z2078,Z2078⟩,(R u43 Z3009 43),(R Z4404 u112 112)⟩,⟨⟨(R Z1196 u88 88),(R Z5578 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2315 109),(R Z7761 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3292,Z4747⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5001,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1616,(R Z5763 u112 112),Z1616,Z1616⟩,Z2671,Z3708⟩,⟨⟨(R u90 Z505 90),(R Z5398 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1949,(R Z5866 u112 112),Z1949,Z1949⟩,Z2839,Z4012⟩,⟨⟨Z996,(R (R Z5499 u22 22) u112 112),Z996,Z996⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7481,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3076,(R (R Z4536 u93 93) u112 112)⟩,⟨⟨(R u90 Z1283 90),Z5668,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u45 Z2337 45),Z3325,(R Z4810 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5675 u112 112),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u109 Z2363 109),Z3375⟩,⟨⟨(R u65 Z239 65),(R Z5008 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u16 Z1642 16),(R Z5769 u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z2676,Z3719⟩,⟨⟨(R u16 Z576 16),(R Z5409 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1967,(R Z5981 u88 88),Z1967,Z1967⟩,(R Z2861 u64 64),(R Z4032 u112 112)⟩,⟨⟨Z1003,(R Z5506 u22 22),Z1003,Z1003⟩,⟨Z2177,(R Z7504 u88 88),Z2177,Z2177⟩,Z3095,Z4556⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4863 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5702,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u49 Z2524 49),Z3521⟩,⟨⟨Z300,(R Z5042 u112 112),Z300,Z300⟩,⟨Z1772,Z5787,Z1772,Z1772⟩,Z2736,Z3774⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R Z5448 u22 22),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨Z2041,(R (R Z6565 u64 64) u92 92),Z2041,Z2041⟩,(R Z2892 u88 88),Z4108⟩,⟨⟨Z1072,(R Z5540 u93 93),Z1072,Z1072⟩,⟨(R u107 Z2226 107),(R Z7560 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3153 u93 93),Z4608⟩⟩,⟨⟨⟨Z149,Z4898,Z149,Z149⟩,⟨(R Z1489 u30 30),(R Z5724 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2604 113),Z3595⟩,⟨⟨Z349,(R Z5325 u22 22),Z349,Z349⟩,⟨Z1833,Z5824,Z1833,Z1833⟩,Z2793,Z3858⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5467 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z2059,(R Z7030 u64 64),Z2059,Z2059⟩,Z2984,(R (R Z4352 u22 22) u112 112)⟩,⟨⟨Z1160,Z5559,Z1160,Z1160⟩,⟨(R u107 Z2271 107),(R (R Z7666 u64 64) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3241,(R Z4696 u112 112)⟩⟩,⟨⟨⟨Z185,(R Z4963 u22 22),Z185,Z185⟩,⟨Z1583,(R Z5749 u93 93),Z1583,Z1583⟩,Z2647,Z3668⟩,⟨⟨Z459,Z5373,Z459,Z459⟩,⟨(R u45 Z1892 45),(R Z5854 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2823,Z3881⟩,⟨⟨(R Z983 u81 81),(R Z5484 u22 22),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2088,Z7405,Z2088,Z2088⟩,(R u107 Z3035 107),Z4476⟩,⟨⟨Z1210,(R Z5653 u93 93),Z1210,Z1210⟩,⟨(R u109 Z2325 109),(R Z7826 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3301,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4844 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5683,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3452⟩,⟨⟨(R u14 Z262 14),Z5013,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1678,Z5775,Z1678,Z1678⟩,Z2680,Z3737⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z5415,(R (R (R Z612 u75 75) u80 80) u92 92),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨Z1992,Z6173,Z1992,Z1992⟩,Z2868,(R Z4061 u22 22)⟩,⟨⟨Z1008,Z5525,Z1008,Z1008⟩,⟨Z2204,(R (R Z7511 u64 64) u88 88),Z2204,Z2204⟩,(R Z3102 u92 92),(R Z4569 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4867,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1418,(R Z5709 u93 93),Z1418,Z1418⟩,(R u113 Z2549 113),Z3545⟩,⟨⟨Z329,(R Z5050 u112 112),Z329,Z329⟩,⟨Z1779,Z5796,Z1779,Z1779⟩,Z2762,Z3823⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z5452 u22 22),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z2047 u111 111),(R (R Z6828 u64 64) u88 88),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2947,Z4276⟩,⟨⟨(R u94 Z1138 94),(R Z5546 u112 112),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R Z7611 u64 64),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,(R (R Z3181 u30 30) u64 64),Z4628⟩⟩,⟨⟨⟨Z159,(R Z4947 u112 112),Z159,Z159⟩,⟨(R u94 (R u90 Z1556 90) 94),(R (R Z5733 u93 93) u112 112),(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,(R u113 Z2616 113),Z3616⟩,⟨⟨Z380,(R Z5335 u112 112),Z380,Z380⟩,⟨Z1861,(R Z5829 u112 112),Z1861,Z1861⟩,Z2797,Z3862⟩,⟨⟨(R u90 Z923 90),(R Z5471 u22 22),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2064,(R (R Z7108 u88 88) u92 92),Z2064,Z2064⟩,(R u90 Z2988 90),(R Z4368 u22 22)⟩,⟨⟨Z1167,Z5569,Z1167,Z1167⟩,⟨(R u107 Z2278 107),(R Z7680 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3255,Z4716⟩⟩,⟨⟨⟨Z191,Z4969,Z191,Z191⟩,⟨Z1603,Z5755,Z1603,Z1603⟩,Z2662,Z3677⟩,⟨⟨(R Z483 u26 26),Z5379,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1913,Z5858,Z1913,Z1913⟩,Z2831,Z3885⟩,⟨⟨(R Z988 u81 81),(R Z5490 u22 22),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2097 u112 112),(R Z7428 u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u107 Z3044 107),(R Z4496 u112 112)⟩,⟨⟨Z1221,(R Z5659 u93 93),Z1221,Z1221⟩,(R u45 Z2330 45),(R Z3311 u112 112),(R (R Z4802 u22 22) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4854 u93 93) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1362,(R Z5693 u112 112),Z1362,Z1362⟩,(R u113 Z2507 113),Z3458⟩,⟨⟨Z283,Z5017,Z283,Z283⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5779 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2694 49),Z3759⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R Z5424 u22 22),(R (R (R Z616 u75 75) u80 80) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨Z1999,Z6369,Z1999,Z1999⟩,Z2874,Z4081⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5529,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u43 Z2212 43),(R Z7528 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3108 45),Z4577⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4878 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1422,(R Z5713 u93 93),Z1422,Z1422⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨(R u79 Z334 79),(R Z5317 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u43 Z1789 43),Z5805,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2774,Z3830⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R (R Z5459 u22 22) u93 93) u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z2051,(R Z6974 u88 88),Z2051,Z2051⟩,Z2958,Z4312⟩,⟨⟨Z1149,Z5550,Z1149,Z1149⟩,⟨(R u43 Z2245 43),(R (R Z7644 u88 88) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u94 Z3199 94),Z4648⟩⟩,⟨⟨⟨Z173,(R (R Z4955 u22 22) u93 93),Z173,Z173⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R Z5740 u93 93),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,Z2633,Z3620⟩,⟨⟨(R Z401 u80 80),(R Z5358 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1879,Z5839,Z1879,Z1879⟩,Z2815,Z3873⟩,⟨⟨Z941,(R Z5475 u22 22),Z941,Z941⟩,⟨Z2068,(R Z7134 u92 92),Z2068,Z2068⟩,Z2999,Z4388⟩,⟨⟨Z1191,Z5575,Z1191,Z1191⟩,⟨(R u45 Z2310 45),(R Z7726 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3262 u111 111),(R Z4740 u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4992,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1607,Z5759,Z1607,Z1607⟩,Z2667,Z3684⟩,⟨⟨(R u90 Z499 90),Z5387,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u109 Z1930 109),(R Z5863 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2836,(R Z3992 u22 22)⟩,⟨⟨Z993,(R Z5495 u22 22),Z993,Z993⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7448 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3073 u64 64),(R Z4520 u93 93)⟩,⟨⟨Z1254,Z5664,Z1254,Z1254⟩,(R u45 Z2334 45),(R Z3316 u112 112),(R Z4807 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1382,(R Z5698 u112 112),Z1382,Z1382⟩,(R u113 Z2513 113),Z3508⟩,⟨⟨Z292,(R Z5024 u112 112),Z292,Z292⟩,⟨Z1745,Z5783,Z1745,Z1745⟩,(R u113 Z2720 113),Z3763⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z5429 u22 22),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z2020,(R Z6470 u88 88),Z2020,Z2020⟩,(R Z2888 u88 88),Z4100⟩,⟨⟨Z1042,(R Z5535 u93 93),Z1042,Z1042⟩,⟨(R u43 Z2218 43),(R Z7545 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3134 109),Z4592⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4894 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1432,(R Z5718 u93 93),Z1432,Z1432⟩,(R u49 Z2579 49),Z3587⟩,⟨⟨(R u79 Z341 79),(R Z5321 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u107 Z1815 107),(R Z5809 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2784,Z3847⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5463 u22 22) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2055,(R (R Z6981 u64 64) u88 88),Z2055,Z2055⟩,(R u90 Z2976 90),(R Z4332 u22 22)⟩,⟨⟨Z1153,(R Z5554 u112 112),Z1153,Z1153⟩,⟨(R u43 Z2250 43),(R (R Z7650 u88 88) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3234 u64 64),Z4688⟩⟩,⟨⟨⟨Z180,(R Z4959 u22 22),Z180,Z180⟩,⟨Z1576,(R (R Z5744 u93 93) u112 112),Z1576,Z1576⟩,Z2638,Z3654⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5367 u93 93),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1887,(R Z5844 u112 112),Z1887,Z1887⟩,Z2819,Z3877⟩,⟨⟨Z970,(R Z5479 u22 22),Z970,Z970⟩,⟨Z2079,(R Z7235 u88 88),Z2079,Z2079⟩,(R u43 Z3018 43),Z4408⟩,⟨⟨(R Z1197 u88 88),(R Z5579 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2316 109),(R (R Z7762 u64 64) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3294,(R Z4784 u22 22)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5002 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u79 Z1617 79),Z5765,(R u79 Z1617 79),(R u79 Z1617 79)⟩,Z2672,Z3710⟩,⟨⟨(R Z507 u78 78),Z5400,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1953,(R Z5867 u112 112),Z1953,Z1953⟩,Z2840,Z4016⟩,⟨⟨Z998,(R (R Z5500 u22 22) u112 112),Z998,Z998⟩,⟨Z2155,(R Z7489 u88 88),Z2155,Z2155⟩,(R Z3077 u64 64),(R Z4540 u93 93)⟩,⟨⟨(R u90 Z1284 90),Z5669,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u45 (R u14 Z2338 14) 45),Z3326,(R Z4811 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21771 ok21771)
