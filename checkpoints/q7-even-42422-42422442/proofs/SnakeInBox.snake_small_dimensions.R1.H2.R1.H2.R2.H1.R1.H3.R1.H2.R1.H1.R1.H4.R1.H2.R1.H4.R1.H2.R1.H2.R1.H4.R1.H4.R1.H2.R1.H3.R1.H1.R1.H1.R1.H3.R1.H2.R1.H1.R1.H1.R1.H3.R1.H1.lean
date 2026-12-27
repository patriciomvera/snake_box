import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s18276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298023796645367906344) (lf 57349) (lf 57349)) (node (lf 4228210727) (lf 15973449838) (lf 4228210727) (lf 4228210727)) (lf 761931) (lf 2089087)) (node (node (lf 13624500363) (lf 1728672) (lf 13624500363) (lf 13624500363)) (lf 105015777091751) (lf 16443613413) (lf 3359035)) (node (node (lf 10671546515) (lf 127552476479496) (lf 10671546515) (lf 10671546515)) (lf 105565935550622) (lf 139104396091621) (lf 3383707)) (node (node (lf 31339370061861) (lf 8560036937906308562980) (lf 31339370061861) (lf 31339370061861)) (lf 62128917192783) (lf 16980582645) (lf 113261912113206))) (node (node (node (lf 4630683653) (lf 8855446056262632734764) (lf 4630683653) (lf 4630683653)) (lf 4362477585) (lf 8389402717) (lf 3318163)) (node (node (lf 2080497671) (lf 1062972118746890278) (lf 2080497671) (lf 2080497671)) (lf 66524816023593) (lf 15503777959) (lf 3457359)) (node (node (lf 8191075032088930599054) (lf 12617613324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 869299194305118368) (lf 140203907735787) (lf 136349106503696)) (node (node (lf 128104447385737) (lf 101166076067876) (lf 128104447385737) (lf 128104447385737)) (lf 1080978823360086160) (lf 17114800375) (lf 116561655005256))) (node (node (node (lf 13355786375) (lf 1004396184519131144) (lf 13355786375) (lf 13355786375)) (lf 12282388627) (lf 1843297) (lf 3375389)) (node (node (lf 44531361882121) (lf 116011228954686) (lf 44531361882121) (lf 44531361882121)) (lf 172631513350186) (lf 136905372803301) (lf 3162467)) (node (node (lf 10773348923201055662084) (lf 11007164452) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1646665) (lf 62129722695729) (lf 100066161770526)) (node (node (lf 26941055131685) (lf 801734195516145706) (lf 26941055131685) (lf 26941055131685)) (lf 974937) (lf 13872496542763149099064) (lf 138552290541646))) (node (node (node (lf 900799099506311300) (lf 122606285078542) (lf 900799099506311300) (lf 900799099506311300)) (lf 16443220133) (lf 1990885) (lf 3326245)) (node (node (lf 936836693155233928) (lf 6125057697579801018376) (lf 936836693155233928) (lf 936836693155233928)) (lf 8523358271) (lf 7315742763) (lf 3342709)) (node (node (lf 100066833784966) (lf 11409817642) (lf 100066833784966) (lf 100066833784966)) (lf 15772278987) (lf 132506990739664) (lf 123156577386536)) (node (node (lf 130303739076749) (lf 104466221613104) (lf 130303739076749) (lf 130303739076749)) (lf 2023575) (lf 1007723) (lf 7600815249972386922526)))) (node (node (node (node (lf 1138821) (lf 113260972589096) (lf 1138821) (lf 1138821)) (node (lf 7449600039) (lf 129757942218856) (lf 7449600039) (lf 7449600039)) (lf 1810643) (lf 140204578824383)) (node (node (lf 3020038157) (lf 122606552743972) (lf 3020038157) (lf 3020038157)) (lf 105015642742935) (lf 16443547813) (lf 3350935)) (node (node (lf 10671579275) (lf 10738565132) (lf 10671579275) (lf 10671579275)) (lf 139650796011678) (lf 1135039063399416036) (lf 3506559)) (node (node (lf 57728185999397) (lf 6789167521225479897124) (lf 57728185999397) (lf 57728185999397)) (lf 62127843385361) (lf 139104664461525) (lf 138550679928886))) (node (node (node (lf 11074084997) (lf 8265069186607118663734) (lf 11074084997) (lf 11074084997)) (lf 26941055115281) (lf 1024093) (lf 3211529)) (node (node (lf 113810124955787) (lf 1071979318270083114) (lf 113810124955787) (lf 113810124955787)) (lf 12953526455) (lf 66527500738633) (lf 3424599)) (node (node (lf 8191210140077751713934) (lf 87970460073998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11953940565910847266820) (lf 140203773485263) (lf 100065222246416)) (node (node (lf 1044936279962468488) (lf 8781695104366632828964) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1745107) (lf 16577880247) (lf 138551887888456))) (node (node (node (lf 13356032135) (lf 1004407179635572744) (lf 13356032135) (lf 13356032135)) (lf 12416606373) (lf 1585320401457315920) (lf 3522845)) (node (node (lf 79724190736521) (lf 1062972120357503038) (lf 79724190736521) (lf 79724190736521)) (lf 139101174472877) (lf 136905372803273) (lf 3228009)) (node (node (lf 11342749829) (lf 1071947981517602854) (lf 11342749829) (lf 11342749829)) (lf 99135754527527676485877828) (lf 13577312605488510992432) (lf 113260301500446)) (node (node (lf 59926403964965) (lf 1062942977795948586) (lf 59926403964965) (lf 59926403964965)) (lf 974871) (lf 1121531563521933528) (lf 131956428636256))) (node (node (node (lf 900812294115631236) (lf 122608164126734) (lf 900812294115631236) (lf 900812294115631236)) (lf 1098981675520901284) (lf 133056612319460) (lf 3211569)) (node (node (lf 1220629) (lf 90169080578056) (lf 1220629) (lf 1220629)) (lf 8523341879) (lf 15906726091) (lf 3424633)) (node (node (lf 126456052375686) (lf 130852622024752) (lf 126456052375686) (lf 126456052375686)) (lf 100949364644900102929432590) (lf 2007157) (lf 139649252048936)) (node (node (lf 1062952877763674252) (lf 12751192112) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973385289) (lf 17114816755) (lf 9371765731446508404766)))) (node (node (node (node (lf 1204363) (lf 8265069178910537269288) (lf 1204363) (lf 1204363)) (lf 11142328850567661961230) (lf 1827019) (lf 1148553160883421374)) (node (node (lf 79174300680324) (lf 1071979317867429924) (lf 79174300680324) (lf 79174300680324)) (lf 9076653869361651925142) (lf 7047274535) (lf 3473729)) (node (node (lf 1302559) (lf 8707601870102859120652) (lf 1302559) (lf 1302559)) (lf 175926223028272) (lf 1135037413930598572) (lf 94567664025616)) (node (node (lf 57727649128457) (lf 801730896981262372) (lf 57727649128457) (lf 57727649128457)) (lf 114912858284177) (lf 9298276040563618513108) (lf 116561118134336))) (node (node (node (lf 13221601413) (lf 131954818023496) (lf 13221601413) (lf 13221601413)) (lf 35737416572945) (lf 794719) (lf 3244301)) (node (node (lf 927828394321764490) (lf 122608297689136) (lf 927828394321764490) (lf 927828394321764490)) (lf 136902151184567) (lf 66527500509225) (lf 3318163)) (node (node (lf 123708011454609) (lf 846767998940528654) (lf 123708011454609) (lf 123708011454609)) (lf 125357748953220) (lf 1144046262788374734) (lf 113259361976336)) (node (node (lf 352267) (lf 855775192826642470) (lf 352267) (lf 352267)) (lf 64327135043605) (lf 2039929) (lf 1835104))) (node (node (node (lf 79791760605864921497911300) (lf 122606285062156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16443220147) (lf 1013431976714764448) (lf 3473695)) (node (node (lf 114909770817679) (lf 1071986468652433516) (lf 114909770817679) (lf 114909770817679)) (lf 4362592311) (lf 9150666052579048063176) (lf 3244397)) (node (node (lf 1026915284316102788) (lf 828755800662409258) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 114912455598217) (lf 13577312604388730732592) (lf 138549069316126)) (node (node (lf 59926672416781) (lf 12617859114) (lf 59926672416781) (lf 59926672416781)) (lf 1777863) (lf 1121531562716496056) (lf 136355548954736))) (node (node (node (lf 5033271307) (lf 1071979316391034894) (lf 5033271307) (lf 5033271307)) (lf 1098981675520786580) (lf 7315693637) (lf 3309875)) (node (node (lf 14295408787) (lf 103363220209672) (lf 14295408787) (lf 14295408787)) (lf 4228309023) (lf 16846250155) (lf 3187075)) (node (node (lf 22542605918217) (lf 129754989854828) (lf 22542605918217) (lf 22542605918217)) (lf 131405532684431) (lf 68727597867093) (lf 123156845821996)) (node (node (lf 3288686607) (lf 16375513136) (lf 3288686607) (lf 3288686607)) (lf 8120901705) (lf 1711436586065690716) (lf 9150666011339979096094)))) (node (node (node (node (lf 2483101701) (lf 9150593959243499175976) (lf 2483101701) (lf 2483101701)) (lf 7583703085) (lf 1663131) (lf 3252619)) (node (node (lf 1171471) (lf 1004403883113906214) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 15638257831) (lf 3260741)) (node (node (lf 105014166282395) (lf 103363488645132) (lf 105014166282395) (lf 105014166282395)) (lf 106115691389089) (lf 8523751535) (lf 113259361976336)) (node (node (lf 128104447402149) (lf 1044925280483147812) (lf 128104447402149) (lf 128104447402149)) (lf 132506252353737) (lf 8523800691) (lf 138551351017536))) (node (node (node (lf 1006706695) (lf 1004379691844468744) (lf 1006706695) (lf 1006706695)) (lf 91882494649641645356941328) (lf 1843423) (lf 3227925)) (node (node (lf 9346855575561) (lf 1826864) (lf 9346855575561) (lf 9346855575561)) (lf 16711622825) (lf 136905372803303) (lf 3473761)) (node (node (lf 1008911880453079184) (lf 765699907515662356) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 6912811079) (lf 62129856946281) (lf 9298239956233342550032)) (node (node (lf 128654404575370) (lf 1071960076548161574) (lf 128654404575370) (lf 128654404575370)) (lf 9003002018649834406036) (lf 13872496543863466164280) (lf 2080894))) (node (node (node (lf 92918464454791) (lf 950363984375562252) (lf 92918464454791) (lf 92918464454791)) (lf 16443220153) (lf 942183) (lf 3195173)) (node (node (lf 114909770817673) (lf 87970057420808) (lf 114909770817673) (lf 114909770817673)) (lf 4362592311) (lf 9150666052579047833768) (lf 3482023)) (node (node (lf 6912663591) (lf 936842191719497770) (lf 6912663591) (lf 6912663591)) (lf 128107132035209) (lf 132507057856721) (lf 105564391079976)) (node (node (lf 103915460059277) (lf 129753781469226) (lf 103915460059277) (lf 103915460059277)) (lf 2023647) (lf 8389615723) (lf 139654620758136))) (node (node (node (lf 10403029131) (lf 122606956314666) (lf 10403029131) (lf 10403029131)) (lf 93694038668630720082395158) (lf 15906709733) (lf 3424567)) (node (node (lf 2080563219) (lf 855787292420718600) (lf 2080563219) (lf 2080563219)) (lf 106115691372703) (lf 68727060930605) (lf 3416479)) (node (node (lf 57727649128487) (lf 15570567272) (lf 57727649128487) (lf 57727649128487)) (lf 8781650092566125265038) (lf 16712114419) (lf 139649520484396)) (node (node (lf 7449485351) (lf 13154877508) (lf 7449485351) (lf 7449485351)) (lf 15101272265) (lf 1139548161054572732) (lf 9371765736944066543656))))) (node (node (node (node (node (lf 155655) (lf 9371810772940340330536) (lf 155655) (lf 155655)) (node (lf 2886000655) (lf 127556100358206) (lf 2886000655) (lf 2886000655)) (lf 1007709) (lf 14093884496544902398014)) (node (node (lf 1155085) (lf 747687703667327012) (lf 1155085) (lf 1155085)) (lf 105015642841255) (lf 15906676933) (lf 3391803)) (node (node (lf 12282224791) (lf 765699906978791436) (lf 12282224791) (lf 12282224791)) (lf 1144019871287656606) (lf 132507057823917) (lf 3408255)) (node (node (lf 26940786647049) (lf 8781397866791225835556) (lf 26940786647049) (lf 26940786647049)) (lf 53331750412305) (lf 136905641205973) (lf 123157516910646))) (node (node (node (lf 4630814725) (lf 9150666019036560490540) (lf 4630814725) (lf 4630814725)) (lf 7583834161) (lf 794717) (lf 3326211)) (node (node (lf 5301854223) (lf 14966636582) (lf 5301854223) (lf 5301854223)) (lf 1405158271937331240) (lf 9076870068535266164902) (lf 3539279)) (node (node (lf 8191210140627843104918) (lf 129751768203276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115624304800) (lf 132507192090831) (lf 138548129792016)) (node (node (lf 828755251310133384) (lf 1062952877159186468) (lf 828755251310133384) (lf 828755251310133384)) (lf 1080987069898670224) (lf 16712130791) (lf 123158724870216))) (node (node (node (lf 11208351879) (lf 122604673695752) (lf 11208351879) (lf 11208351879)) (lf 16308953267) (lf 12986944728738600517712) (lf 3391773)) (node (node (lf 44533509398541) (lf 130856850522222) (lf 44533509398541) (lf 44533509398541)) (lf 172631513251882) (lf 132506789388457) (lf 3228003)) (node (node (lf 1315106069726666756) (lf 765703206855852070) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 57729796874309) (lf 62129722499121) (lf 105563719991326)) (node (node (lf 26941055131661) (lf 828755793683021866) (lf 26941055131661) (lf 26941055131661)) (lf 729111) (lf 136905641238713) (lf 139651802185806))) (node (node (node (lf 7379454313395251101828) (lf 1004393985898496014) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16443220117) (lf 1925351) (lf 3162407)) (node (node (lf 936836693155217544) (lf 738665108900970504) (lf 936836693155217544) (lf 936836693155217544)) (lf 69823350956063) (lf 7181262891) (lf 3252619)) (node (node (lf 126456052383911) (lf 12617777200) (lf 126456052383911) (lf 126456052383911)) (lf 128656686538890) (lf 7852679219) (lf 131952670539816)) (node (node (lf 846771849111306380) (lf 129754989428784) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076798002143725928598) (lf 17114833147) (lf 8264898036627138740254)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (node (lf 7449403407) (lf 134156257230956) (lf 7449403407) (lf 7449403407)) (lf 1810635) (lf 1148555360443678942)) (node (node (lf 3020005381) (lf 1004403882979688484) (lf 3020005381) (lf 3020005381)) (lf 135802505322663) (lf 15369543845) (lf 3375425)) (node (node (lf 156136825323532) (lf 6272631652368769122316) (lf 156136825323532) (lf 156136825323532)) (lf 1581121) (lf 9298240007368016167084) (lf 3539327)) (node (node (lf 57727112224777) (lf 846770199440212004) (lf 57727112224777) (lf 57727112224777)) (lf 62128917192721) (lf 16980549861) (lf 139650191573046))) (node (node (node (lf 13221568645) (lf 9298167919530025418806) (lf 13221568645) (lf 13221568645)) (lf 35737416605713) (lf 15101305045) (lf 3227913)) (node (node (lf 711647915559436422) (lf 14966669354) (lf 711647915559436422) (lf 711647915559436422)) (lf 12416639145) (lf 66528037642313) (lf 3539287)) (node (node (lf 106113677910161) (lf 103364831592462) (lf 106113677910161) (lf 106113677910161)) (lf 1459221260487139332) (lf 140203773452495) (lf 105562780467216)) (node (node (lf 1044936279962452104) (lf 129753378816036) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1990867) (lf 17114783975) (lf 139651399532616))) (node (node (node (lf 1122313) (lf 1044957718224109576) (lf 1122313) (lf 1122313)) (lf 12416606357) (lf 123709622460577) (lf 3359007)) (node (node (lf 88520417992845) (lf 1071979319612260414) (lf 88520417992845) (lf 88520417992845)) (lf 16980091053) (lf 136905372803241) (lf 3309929)) (node (node (lf 15369314469) (lf 11141382182) (lf 15369314469) (lf 15369314469)) (lf 99135754527523827993837576) (lf 111225344864161882050265136) (lf 123155906297886)) (node (node (lf 59926403964941) (lf 11408900138) (lf 59926403964941) (lf 59926403964941)) (lf 103367511432038938879508502) (lf 1121531563521933496) (lf 136354475212896))) (node (node (node (lf 1138699) (lf 1004407180038225934) (lf 1138699) (lf 1138699)) (lf 1098981675520901268) (lf 7315726437) (lf 3244337)) (node (node (lf 5704425491) (lf 747672308155727880) (lf 5704425491) (lf 5704425491)) (lf 516127) (lf 15906726059) (lf 3449251)) (node (node (lf 1384489) (lf 1310768) (lf 1384489) (lf 1384489)) (lf 131405666967755) (lf 68727597867123) (lf 100067101294636)) (node (node (lf 1062952877763625100) (lf 13153894448) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8120901717) (lf 17114816747) (lf 9371810767442782191646)))) (node (node (node (node (lf 80273610948740) (lf 8855364989270316662824) (lf 80273610948740) (lf 80273610948740)) (lf 3288703017) (lf 2056415) (lf 9408965512754617893054)) (node (node (lf 774698310208405636) (lf 14966620196) (lf 774698310208405636) (lf 774698310208405636)) (lf 9076626847213796245654) (lf 16040927463) (lf 3506497)) (node (node (lf 1288081174635470870) (lf 765688905688498188) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1441187619047669808) (lf 1135039063399366828) (lf 100065222246416)) (node (node (lf 57728185999369) (lf 828752495148138532) (lf 57728185999369) (lf 57728185999369)) (lf 132506252353743) (lf 2023543) (lf 123158187999296))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 62126769446953) (lf 778319) (lf 3293453)) (node (node (lf 927828394321764486) (lf 127558314950704) (lf 927828394321764486) (lf 927828394321764486)) (lf 136901614297257) (lf 108807456308923179341512744) (lf 3375457)) (node (node (lf 105563922088080) (lf 103363622862862) (lf 105563922088080) (lf 105563922088080)) (lf 1026937276696404100) (lf 1144046262788341966) (lf 131951059927056)) (node (node (lf 876587) (lf 1044926379994775590) (lf 876587) (lf 876587)) (lf 102762974726248130400632852) (lf 66528440295481) (lf 1966192))) (node (node (node (lf 9740205152082650513412) (lf 1004393985764278284) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12013838485) (lf 1013431976714698912) (lf 3490079)) (node (node (lf 88520417976457) (lf 15839518828) (lf 88520417976457) (lf 88520417976457)) (lf 532543) (lf 9150666052579048063144) (lf 3342701)) (node (node (lf 1368103) (lf 103365502828586) (lf 1368103) (lf 1368103)) (lf 128107668906181) (lf 132507192107241) (lf 139648580960286)) (node (node (lf 59926403915789) (lf 8707718980185845383210) (lf 59926403915789) (lf 59926403915789)) (lf 2023641) (lf 1121530463204868280) (lf 138554572243056))) (node (node (node (lf 5033287691) (lf 14966439950) (lf 5033287691) (lf 5033287691)) (lf 1499191) (lf 7315693605) (lf 3326259)) (node (node (lf 14295408773) (lf 1044909887320358920) (lf 14295408773) (lf 14295408773)) (lf 8523341879) (lf 15772246187) (lf 3219847)) (node (node (lf 57727112241189) (lf 1540256) (lf 57727112241189) (lf 57727112241189)) (lf 8781650092566125297862) (lf 68727329300565) (lf 131952938975276)) (node (node (lf 7449485355) (lf 12617973816) (lf 7449485355) (lf 7449485355)) (lf 15101272277) (lf 139104664527069) (lf 9298239963929923944478)))) (node (node (node (node (lf 1409392645) (lf 9298275998224501112872) (lf 1409392645) (lf 1409392645)) (lf 4362477609) (lf 2056347) (lf 3260675)) (node (node (lf 2080514063) (lf 122608164323366) (lf 2080514063) (lf 2080514063)) (lf 35737953558569) (lf 16040911047) (lf 3424585)) (node (node (lf 105014166282391) (lf 855760899175481356) (lf 105014166282391) (lf 105014166282391)) (lf 106115557171361) (lf 7584211023) (lf 116557896908816)) (node (node (lf 101716168335497) (lf 11006246948) (lf 101716168335497) (lf 101716168335497)) (lf 123709085524113) (lf 8523800679) (lf 139650862661696))) (node (node (node (lf 2617319431) (lf 1004380791356112904) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 1827023) (lf 3277077)) (node (node (lf 26939175854093) (lf 1004407182454145074) (lf 26939175854093) (lf 26939175854093)) (lf 136902151184553) (lf 132506789404841) (lf 3490145)) (node (node (lf 123158188531856) (lf 10738630676) (lf 123158188531856) (lf 123158188531856)) (lf 6912794631) (lf 62129856946225) (lf 9372026932528314974224)) (node (node (lf 128654404575370) (lf 12617826342) (lf 128654404575370) (lf 128654404575370)) (lf 9002984002601856041108) (lf 13872496543863466033208) (lf 123159127523406))) (node (node (node (lf 92918464454789) (lf 1004407179904008204) (lf 92918464454789) (lf 92918464454789)) (lf 16443187365) (lf 1594336947366314084) (lf 3227941)) (node (node (lf 720655664502898824) (lf 103364831543304) (lf 720655664502898824) (lf 720655664502898824)) (lf 35738356211743) (lf 9150666052578913616040) (lf 3506545)) (node (node (lf 10847144912192706764806) (lf 1044928582776586282) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 7969930299079227113608) (lf 132507124990184) (lf 109962437656616)) (node (node (lf 130304812884139) (lf 1062947375842476080) (lf 130304812884139) (lf 130304812884139)) (lf 1826967) (lf 1024123) (lf 139654889193596))) (node (node (node (lf 11476770955) (lf 14966587440) (lf 11476770955) (lf 11476770955)) (lf 93696104730989123407855654) (lf 16443580645) (lf 3178809)) (node (node (lf 2080563207) (lf 12617580552) (lf 2080563207) (lf 2080563207)) (lf 140200686117047) (lf 13429734148749317144620) (lf 3506557)) (node (node (lf 31338833174537) (lf 15839002732) (lf 31338833174537) (lf 31338833174537)) (lf 8781650092016033906830) (lf 16980549875) (lf 105565330604086)) (node (node (lf 4228259855) (lf 13960183888) (lf 4228259855) (lf 4228259855)) (lf 16711950553) (lf 1139548160517701820) (lf 105564391079976))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109962437656616) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4228210703) (lf 130855037943876) (lf 4228210703) (lf 4228210703)) (lf 12765696389844770111562) (lf 14093884496544365527102)) (node (node (lf 1140957195) (lf 1004393987374891044) (lf 1140957195) (lf 1140957195)) (lf 105015642841239) (lf 15906676901) (lf 3506491)) (node (node (lf 12282159239) (lf 87970325856268) (lf 12282159239) (lf 12282159239)) (lf 139650863194270) (lf 139104396091565) (lf 3441023)) (node (node (lf 57727649128485) (lf 765702099828031524) (lf 57727649128485) (lf 57727649128485)) (lf 62128917192777) (lf 16712114405) (lf 131953610063926))) (node (node (node (lf 9463472261) (lf 9372026947921477763116) (lf 9463472261) (lf 9463472261)) (lf 7583703057) (lf 8389369941) (lf 3350935)) (node (node (lf 87420906365067) (lf 122606955397162) (lf 87420906365067) (lf 87420906365067)) (lf 1405189058262908968) (lf 1908841) (lf 3424597)) (node (node (lf 8191210140627843104910) (lf 747685508603494414) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115624272032) (lf 140203907735783) (lf 139647641436176)) (node (node (lf 1044936279962468516) (lf 12617809956) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1080987069898621072) (lf 16712130743) (lf 131954818023496))) (node (node (node (lf 13355835527) (lf 1004403881100640264) (lf 13355835527) (lf 13355835527)) (lf 133053122240658) (lf 1585320401457348696) (lf 3440925)) (node (node (lf 44533509398537) (lf 1728700) (lf 44533509398537) (lf 44533509398537)) (lf 12953559213) (lf 136904835899593) (lf 3309923)) (node (node (lf 11611218085) (lf 91270202916902) (lf 11611218085) (lf 11611218085)) (lf 57729259970569) (lf 62129454063665) (lf 109961766567966)) (node (node (lf 59926672416811) (lf 103365501911082) (lf 59926672416811) (lf 59926672416811)) (lf 778263) (lf 136905641107641) (lf 123159530176596))) (node (node (node (lf 900812293645844612) (lf 1004396184921784334) (lf 900812293645844612) (lf 900812293645844612)) (lf 16443023509) (lf 1990887) (lf 3359023)) (node (node (lf 3422724115) (lf 8560027915313891016712) (lf 3422724115) (lf 3422724115)) (lf 516151) (lf 16040960235) (lf 3375481)) (node (node (lf 126455112851590) (lf 104464342564912) (lf 126455112851590) (lf 126455112851590)) (lf 100948774286038799349235726) (lf 16443662515) (lf 136350717116456)) (node (node (lf 1062952877763674276) (lf 1540144) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1777753) (lf 16980599027) (lf 9371702681051725103134)))) (node (node (node (node (lf 1138823) (lf 131952670539816) (lf 1138823) (lf 1138823)) (node (lf 7449600015) (lf 134156391448686) (lf 7449600015) (lf 7449600015)) (lf 2056413) (lf 1148555360443547838)) (node (node (lf 9887652990688889487364) (lf 1004407181514620964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 7010591510958326464662) (lf 1892455) (lf 3408193)) (node (node (lf 19059671060) (lf 738667307924226060) (lf 19059671060) (lf 19059671060)) (lf 1441187619047669808) (lf 1080994218402152620) (lf 86871082516496)) (node (node (lf 31339370061833) (lf 7010528450110397169700) (lf 31339370061833) (lf 31339370061833)) (lf 123709085573321) (lf 16980549845) (lf 109964048269376))) (node (node (node (lf 10000375941) (lf 131954281152576) (lf 10000375941) (lf 10000375941)) (lf 62126769446957) (lf 16980386013) (lf 3293449)) (node (node (lf 7600770206283894702214) (lf 122607894986800) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 16711622839) (lf 66528037642281) (lf 3359067)) (node (node (lf 123705863954577) (lf 1071944681774759950) (lf 123705863954577) (lf 123705863954577)) (lf 125358554284229) (lf 1144046262788374758) (lf 8855301925681393827856)) (node (node (lf 1400875) (lf 765703199339659302) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 17114783927) (lf 1687630))) (node (node (node (lf 40134926016521) (lf 1071979315988381704) (lf 40134926016521) (lf 40134926016521)) (lf 16443187379) (lf 1013431976714764496) (lf 3408159)) (node (node (lf 114908697059469) (lf 1099000917376532542) (lf 114908697059469) (lf 114908697059469)) (lf 138551351550124) (lf 132506789159081) (lf 3342697)) (node (node (lf 11611185285) (lf 93469226172458) (lf 11611185285) (lf 11611185285)) (lf 128106595147973) (lf 13577312605488510795824) (lf 131951999451166)) (node (node (lf 26941055082509) (lf 8707664936990316838954) (lf 26941055082509) (lf 26941055082509)) (lf 1777875) (lf 1121531563521802424) (lf 138553498501216))) (node (node (node (lf 1006739467) (lf 1004417075643023374) (lf 1006739467) (lf 1006739467)) (lf 1098979476094877844) (lf 7047258149) (lf 3309873)) (node (node (lf 5704425477) (lf 8560036922513145774088) (lf 5704425477) (lf 5704425477)) (lf 1040447) (lf 16040943819) (lf 3506553)) (node (node (lf 26940786663461) (lf 103366039699506) (lf 26940786663461) (lf 26940786663461)) (lf 114912858267791) (lf 68727329415253) (lf 105564659515436)) (node (node (lf 3288686631) (lf 15570108464) (lf 3288686631) (lf 3288686631)) (lf 6510288969) (lf 2072701) (lf 9150593953745941037086)))) (node (node (node (node (lf 872488965) (lf 9150512894450206359592) (lf 872488965) (lf 872488965)) (lf 4362477613) (lf 2056403) (lf 3162371)) (node (node (lf 94567664820362) (lf 1004396186532397094) (lf 94567664820362) (lf 94567664820362)) (lf 9076653869361651826838) (lf 16577798375) (lf 3522881)) (node (node (lf 1288081174635470862) (lf 846770197829599244) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 175926222979120) (lf 1957999) (lf 109960827043856)) (node (node (lf 101716168335525) (lf 103365099257892) (lf 101716168335525) (lf 101716168335525)) (lf 123709085573265) (lf 8523817079) (lf 131954281152576))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 1040479) (lf 3457297)) (node (node (lf 927828394254614662) (lf 130856849883184) (lf 927828394254614662) (lf 927828394254614662)) (lf 12953526441) (lf 108807751488355205487591464) (lf 3408225)) (node (node (lf 123156108132496) (lf 12617629710) (lf 123156108132496) (lf 123156108132496)) (lf 125358554259588) (lf 1144045712696983758) (lf 8855446040869469945872)) (node (node (lf 11544125578) (lf 11140464678) (lf 11544125578) (lf 11544125578)) (lf 9003002018649834406084) (lf 66528306077753) (lf 2031736))) (node (node (node (lf 9740205152083120300038) (lf 1004396184787566604) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12685090981) (lf 1013431976446263456) (lf 3522847)) (node (node (lf 114908697043081) (lf 15973736558) (lf 114908697043081) (lf 114908697043081)) (lf 4362592287) (lf 8855486620552901755048) (lf 3285391)) (node (node (lf 3691323431) (lf 855777398426681386) (lf 3691323431) (lf 3691323431)) (lf 128106595131529) (lf 132507192107217) (lf 94569274638376)) (node (node (lf 95119232770189) (lf 104465013653546) (lf 95119232770189) (lf 95119232770189)) (lf 1777815) (lf 2056315) (lf 139654083887216))) (node (node (node (lf 5033517067) (lf 1004407180440879124) (lf 5033517067) (lf 5033517067)) (lf 34638441930803) (lf 7852564549) (lf 3359031)) (node (node (lf 116558232961156) (lf 9127198728) (lf 116558232961156) (lf 116558232961156)) (lf 69823216672799) (lf 9224444023324234301610) (lf 3375485)) (node (node (lf 31339370061863) (lf 12751994942) (lf 31339370061863) (lf 31339370061863)) (lf 8191291231262545068174) (lf 13724918087124272316500) (lf 136350985551916)) (node (node (lf 4228259879) (lf 104465953177656) (lf 4228259879) (lf 4228259879)) (lf 14564368585) (lf 1139548161054703836) (lf 7600878305864728363048)))) (node (node (node (node (lf 2483134469) (lf 9372080988917983051816) (lf 2483134469) (lf 2483134469)) (lf 3288670225) (lf 9224371956932425629850) (lf 3285391)) (node (node (lf 43432789811215) (lf 855775194236043302) (lf 43432789811215) (lf 43432789811215)) (lf 66524816023607) (lf 16040911015) (lf 3244363)) (node (node (lf 105014166282383) (lf 7010591487311040937996) (lf 105014166282383) (lf 105014166282383)) (lf 869299194305118368) (lf 8523735147) (lf 123154966773776)) (node (node (lf 128105521160359) (lf 8707664933691781955620) (lf 128105521160359) (lf 128105521160359)) (lf 132505178546321) (lf 8523800631) (lf 1638472))) (node (node (node (lf 9597689991) (lf 1004392885984198664) (lf 9597689991) (lf 9597689991)) (lf 3691405331) (lf 2089183) (lf 3293461)) (node (node (lf 26939175854089) (lf 1004407182856798264) (lf 26939175854089) (lf 26939175854089)) (lf 4228276267) (lf 136904835915977) (lf 3514795)) (node (node (lf 1351717) (lf 9932505108) (lf 1351717) (lf 1351717)) (lf 13893181639) (lf 62129856913457) (lf 92369580261406)) (node (node (lf 15704875146) (lf 114360350015526) (lf 15704875146) (lf 15704875146)) (lf 9003002017000365523092) (lf 113643491687329514818043960) (lf 131955220676686))) (node (node (node (lf 110512261177481) (lf 1071979316256817164) (lf 110512261177481) (lf 110512261177481)) (lf 16443187349) (lf 1892581) (lf 3260709)) (node (node (lf 936828446616682632) (lf 1044923083607834632) (lf 936828446616682632) (lf 936828446616682632)) (lf 69823350956087) (lf 7449976939) (lf 3539313)) (node (node (lf 100616656707719) (lf 1062942981286101034) (lf 100616656707719) (lf 100616656707719)) (lf 8560262142083443769480) (lf 132507124990160) (lf 1376296)) (node (node (lf 130303739125901) (lf 1062950674377408560) (lf 130303739125901) (lf 130303739125901)) (lf 2023623) (lf 1040507) (lf 7084306415907579953182))) (node (node (node (lf 11476787339) (lf 122608298491966) (lf 11476787339) (lf 11476787339)) (lf 93696104730989123407757334) (lf 15638241477) (lf 3227961)) (node (node (lf 3691241495) (lf 104462731952136) (lf 3691241495) (lf 3691241495)) (lf 140200686117023) (lf 139104396091627) (lf 3539325)) (node (node (lf 57728185999399) (lf 16375873652) (lf 57728185999399) (lf 57728185999399)) (lf 1712209) (lf 139104933028069) (lf 109963377180726)) (node (node (lf 7449600049) (lf 15570796648) (lf 7449600049) (lf 7449600049)) (lf 16711885001) (lf 9335178535360133824700) (lf 8265006128515753967656))))) (node (node (node (node (node (lf 1106053) (lf 7600959370658021179432) (lf 1106053) (lf 1106053)) (node (lf 7449436175) (lf 130855843250256) (lf 7449436175) (lf 7449436175)) (lf 1827037) (lf 14093884494345342271550)) (node (node (lf 3020005387) (lf 1004396186398179364) (lf 3020005387) (lf 3020005387)) (lf 135802505322675) (lf 16443547845) (lf 3522875)) (node (node (lf 10671579283) (lf 1062937482385784844) (lf 10671579283) (lf 10671579283)) (lf 1144019871287656606) (lf 139104127590573) (lf 3473791)) (node (node (lf 31338833158153) (lf 6567806592340562624548) (lf 31338833158153) (lf 31338833158153)) (lf 53331750363153) (lf 16712114389) (lf 136351656640566))) (node (node (node (lf 10000343173) (lf 9371810780636921724982) (lf 10000343173) (lf 10000343173)) (lf 35737416605737) (lf 761941) (lf 3178761)) (node (node (lf 113810124972175) (lf 1004407181917274154) (lf 113810124972175) (lf 113810124972175)) (lf 1405189058732695592) (lf 66527500755017) (lf 3359063)) (node (node (lf 8191210140627843072142) (lf 765699907113009166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115490054304) (lf 140203907735759) (lf 92368640737296)) (node (node (lf 1044928033423917192) (lf 8707718976887310499876) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 696403) (lf 17114783987) (lf 136352864600136))) (node (node (node (lf 11208417415) (lf 122608164077576) (lf 11208417415) (lf 11208417415)) (lf 12685090995) (lf 1585320401457348688) (lf 3490077)) (node (node (lf 10035389090457605734408) (lf 1827004) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16980123837) (lf 136904835899561) (lf 3178857)) (node (node (lf 125905692598437) (lf 103365234393126) (lf 125905692598437) (lf 125905692598437)) (lf 57729796874249) (lf 13577312605488510992464) (lf 1294366)) (node (node (lf 24741897609229) (lf 855777391849898026) (lf 24741897609229) (lf 24741897609229)) (lf 581655) (lf 136904835801273) (lf 136353669906516))) (node (node (node (lf 900812294115631238) (lf 122605076348942) (lf 900812294115631238) (lf 900812294115631238)) (lf 846777896962130068) (lf 1990891) (lf 3457327)) (node (node (lf 12013707411) (lf 8781388844198808289288) (lf 12013707411) (lf 12013707411)) (lf 4228309023) (lf 16846266603) (lf 3408249)) (node (node (lf 1035927981128999046) (lf 127554087092272) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 100949364644900102929465358) (lf 9224480056519836713138) (lf 138549740404776)) (node (node (lf 1062944631225090188) (lf 1062953972912341040) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288981) (lf 16980599019) (lf 8855211861385427648542)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 11142328850567661961254) (lf 1810587) (lf 1148555359906676926)) (node (node (lf 774698310208405636) (lf 1044957720103157796) (lf 774698310208405636) (lf 774698310208405636)) (lf 9076653869361651925158) (lf 7449944167) (lf 3440961)) (node (node (lf 19059671052) (lf 846766899294666764) (lf 19059671052) (lf 19059671052)) (lf 175926223028280) (lf 1135039063399415980) (lf 92368640737296)) (node (node (lf 57728186064937) (lf 8707628904894762926116) (lf 57728186064937) (lf 57728186064937)) (lf 132505178595529) (lf 16443547861) (lf 1572928))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 62125695672337) (lf 16980353237) (lf 3195149)) (node (node (lf 927820697673220230) (lf 14966816816) (lf 927820697673220230) (lf 927820697673220230)) (lf 106115288719529) (lf 62129453998121) (lf 3391835)) (node (node (lf 123708011454623) (lf 10738581518) (lf 123708011454623) (lf 123708011454623)) (lf 116561655931012) (lf 1080995317913796814) (lf 109960827043856)) (node (node (lf 368683) (lf 828753594659766310) (lf 368683) (lf 368683)) (lf 64327403610181) (lf 16577781943) (lf 1736788))) (node (node (node (lf 9740061023700435124228) (lf 1004380791624548364) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685041829) (lf 8302034753247350751392) (lf 3440927)) (node (node (lf 88520417992841) (lf 14966833214) (lf 88520417992841) (lf 88520417992841)) (lf 1564735) (lf 136904835670185) (lf 3178861)) (node (node (lf 15369347237) (lf 801734202898137130) (lf 15369347237) (lf 15369347237)) (lf 128107132035269) (lf 13577312605488242360368) (lf 136350046027806)) (node (node (lf 59926672416805) (lf 8707691958588081111082) (lf 59926672416805) (lf 59926672416805)) (lf 1827033) (lf 9187586568371679461560) (lf 139653010145376))) (node (node (node (lf 2885787659) (lf 1062972117136277518) (lf 2885787659) (lf 2885787659)) (lf 1098981675118133396) (lf 7852630117) (lf 3162419)) (node (node (lf 1243039678052057092) (lf 8781397851398063046664) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 8523341855) (lf 16040943787) (lf 3539321)) (node (node (lf 31338833174565) (lf 104466222415934) (lf 31338833174565) (lf 31338833174565)) (lf 131405666967695) (lf 68727597867109) (lf 1409068)) (node (node (lf 4228259883) (lf 15838576688) (lf 4228259883) (lf 4228259883)) (lf 8120967257) (lf 1711436586065756252) (lf 9371954882630858309662)))) (node (node (node (node (lf 1409359877) (lf 8855446054063609479208) (lf 1409359877) (lf 1409359877)) (lf 3288702993) (lf 2056395) (lf 3195139)) (node (node (lf 94567664820356) (lf 122606686961702) (lf 94567664820356) (lf 94567664820356)) (lf 9076653868811560468630) (lf 15638257863) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 8707628891700623392780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691421857) (lf 69826572574799) (lf 1179664)) (node (node (lf 92919941079177) (lf 855774093315014692) (lf 92919941079177) (lf 92919941079177)) (lf 132505178595473) (lf 8121147447) (lf 136352327729216))) (node (node (node (lf 1105927) (lf 8855446078252865290324) (lf 1105927) (lf 1105927)) (lf 62126769446929) (lf 778271) (lf 3178773)) (node (node (lf 1187857) (lf 1728560) (lf 1187857) (lf 1187857)) (lf 16711688377) (lf 108807751488355205353373736) (lf 3440993)) (node (node (lf 123158188531870) (lf 114358739402766) (lf 123158188531870) (lf 123158188531870)) (lf 5302198343) (lf 1974385) (lf 9150593946049359642640)) (node (node (lf 15704883371) (lf 855787294433984550) (lf 15704883371) (lf 15704883371)) (lf 8117540287063797563540) (lf 13872496543863466164312) (lf 2064508))) (node (node (node (lf 9740205152083120300036) (lf 122604942131212) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 12685090965) (lf 843877) (lf 3178789)) (node (node (lf 114909770817677) (lf 765699906710355976) (lf 114909770817677) (lf 114909770817677)) (lf 8523358271) (lf 9150634525732254580904) (lf 3457393)) (node (node (lf 30239321546759) (lf 882798996190953514) (lf 30239321546759) (lf 30239321546759)) (lf 128107668971721) (lf 132507192074449) (lf 100066832859176)) (node (node (lf 130303739125925) (lf 127554758180906) (lf 130303739125925) (lf 130303739125925)) (lf 1827015) (lf 8523849851) (lf 138555109113976))) (node (node (node (lf 9597722763) (lf 122606687879206) (lf 9597722763) (lf 9597722763)) (lf 31339772796967) (lf 7852564517) (lf 3408183)) (node (node (lf 1237015) (lf 101164197019656) (lf 1237015) (lf 1237015)) (lf 8523341855) (lf 1941613) (lf 3391869)) (node (node (lf 26940786663433) (lf 13154648132) (lf 26940786663433) (lf 26940786663433)) (lf 8781650092566125297806) (lf 139104933028083) (lf 138550008840236)) (node (node (lf 3288653839) (lf 12752224318) (lf 3288653839) (lf 3288653839)) (lf 16711885013) (lf 1139548161054703804) (lf 8264961092519480180776)))) (node (node (node (node (lf 2483200005) (lf 8265096202707324796972) (lf 2483200005) (lf 2483200005)) (lf 7583703081) (lf 6510321749) (lf 3293443)) (node (node (lf 2080497675) (lf 1004407181648838694) (lf 2080497675) (lf 2080497675)) (lf 66524279136297) (lf 16577781927) (lf 3342667)) (node (node (lf 105014032031887) (lf 1062952875548573708) (lf 105014032031887) (lf 105014032031887)) (lf 106115624304824) (lf 8523735119) (lf 131951059927056)) (node (node (lf 128104447402121) (lf 8707691955289546227748) (lf 128104447402121) (lf 128104447402121)) (lf 132506252353681) (lf 16712130803) (lf 113263120072776))) (node (node (node (lf 11208302727) (lf 1004393985495842824) (lf 11208302727) (lf 11208302727)) (lf 1378164161762451474) (lf 1826975) (lf 3326229)) (node (node (lf 26939175837705) (lf 1044957721445335096) (lf 26939175837705) (lf 26939175837705)) (lf 172631513350194) (lf 136904835915945) (lf 3539297)) (node (node (lf 1315075283132653572) (lf 765702107344224292) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 1035941177416278150) (lf 62129856716849) (lf 94568603549726)) (node (node (lf 1417261) (lf 8781695105466144456742) (lf 1417261) (lf 1417261)) (lf 729171) (lf 13872496543862660726840) (lf 136353267253326))) (node (node (node (lf 756683911430455428) (lf 14966423564) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684927125) (lf 1925349) (lf 3309861)) (node (node (lf 936836693155233932) (lf 10738532360) (lf 936836693155233932) (lf 936836693155233932)) (lf 4362592287) (lf 7315742795) (lf 3277173)) (node (node (lf 127005875314855) (lf 1098971778305130538) (lf 127005875314855) (lf 127005875314855)) (lf 1486246156383641610) (lf 132507124957392) (lf 113260972589096)) (node (node (lf 103915460010125) (lf 12348489776) (lf 103915460010125) (lf 103915460010125)) (lf 1630359) (lf 1007731) (lf 92369580261406))) (node (node (node (lf 11476885643) (lf 130856850292846) (lf 11476885643) (lf 11476885643)) (lf 101717107957927) (lf 15638241445) (lf 3277113)) (node (node (lf 3691175943) (lf 8781695088973470040072) (lf 3691175943) (lf 3691175943)) (lf 140200551833759) (lf 139104127639725) (lf 3359103)) (node (node (lf 57727112241161) (lf 747687701318516772) (lf 57727112241161) (lf 57727112241161)) (lf 53331750412361) (lf 139104933028053) (lf 1490998)) (node (node (lf 7449485327) (lf 15839232108) (lf 7449485327) (lf 7449485327)) (lf 1117015867454554312) (lf 1139544861982818492) (lf 8855301938875533361192))))))
set_option maxRecDepth 524288 in
private def p18276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17da508c43705ea2842085c083021523be21b8af091cf23fc473817311dd023e012808e964b0bcc58b4b238b922b1c53b4b21880604321dcc3a907712c7e1e183c104f92c7635f83158d2a0c5258dc21b05b20c3236bc6d90dad29c61ea8a709633168c25c85c8877315fc1dc4b1585422c5258bc15504f92c5610d83128ccf1b643334a6d886e29b2147c28f0ded2b0616a84370442026c560831096272a1c3464b1185de287e21a8a1e952710d45494b0f888a1acc38086ff161903c607980f100252c36176860284ff0b4c35d86bd0d262a2a137c27104fe09ba585c22313c12bae21884210bae2baa147c6f90dcd0a3614683e1051d2c2632386bd0df5287e50f8112960f16b457ac43d15e92c16074810c9607165416b8a92960329ac1884aa785a60c3a203c40f080e2a9a57fc571155d2bf621c8ae894fb165453e4a7988620fbc2108a788cef0afc33b86838df21a0a33ac7010ce92bee54c86e48d4f1c0435383ca95f3169c2d5846895ef10e41cc83f908991a5634b86948d431b643504af58bc61832579c58d085e17e254ac43705ea2a52578c2f114212bbe1f7842308892bb621885970bba0ba4575c60315361112574c39f08a52b9e14e843107de108c22286bb0d7a1a4c572c2d1061d2b8e1f884ab0b7d2b8621a82f7151d0de61cb837895bf130452f846895af10d42ce8ad694bf13f42f385f48d4b175c177810d14be1a9254ac5d7152a28421dcc42f07712ad634586930e021af432586bb156a044a56ec2e3086a146411183110d161c0432586ff02260f243034a458752291256dc2d7086a2b6a32ac6970ca92b6e35986bb0e021af434086ff0d260b043028ad983e60c4256bc2f30c052b56375867895a7168c2cf8468952b287454a4a6d94da044a568c5d715230b745488a9694d729ac37f4acf844225aa566c43d05fa048c20d860c95532aa43254acb86de14ba564c5eb0bd211a2563c3ab0bd2159a562c3a907712b0e21084310d161acc37a8311088e150c2f84ac18d26194c08a43b587520ed2527c6bd0d7501a62728553149d019e033800700d12afe21685f8957b08841884a77898229da55dc64b0e022ae634583108d93124c23c86c8956f10dc04d8116956b0f0c2224ab38af216142344aad8b4210f42bb857d0bc62ab21d9c3a707652a0e2108a8295631ad437c86f7155f176c2f74aad8c162aae290852508d12a9621a8aa495531c0435946a5886a1a92553c10302452a9622286b30e021a9632586ff0d49029608480a502412a8e5098aa1861e2a7e35d86bd0d252a761fe84c90ba12a6e3598a998e021bfa54bc4350b3a0b743014a95886a167417a86029527180c548c6ff0e021a2c1874a8f8a321812546c59d05ba29f2322c4390c892a2e1118310951328942f74a878df21bda542c43705aa044a541c5db150317bc53fca25142529f621a85d714ce180c37b86f90e051a9608983c90c0519161fd8a7287670ecc35286eb0c8a043253dc4930c1529e62f78445144b289437b4a778b4210f425c84690bd6148430546538d7a194a53ac6f90c8529ce216845094e30f842e646ed8d761af43764a6f85b62854536c30f0c9629ae380868a94d310f42d0860c94cf175c2f74a65844625aa531ca15021a29863258a5f8e02190252ec5a114b7161c52cc3f70b99144e0848122894301ec289449f8942127c1f14a5789de14b252ac5ad0c191896250862494a717fc32b4a5188f2134a527c4790a1906ee275807b03ba06ea51cca390cb1293624c862e812f01fc20e4095812a002404b4a4b87fa0f8a368c49d09de1b440b44a4989d606da225c3d107a6112a523c4930a59291621583b894870ff426785ce948301f40dc432987620ca251fc46308ce05a400782448dc30034008816908ca0912364c55309a9189602481668ba7189437045cb8b960f4c2e9466f8dc61b22317c04302d1185e379862e8c2b185400244758c2e0012195c47507620caa318c6390dc618c22ffc6f10cdd17de2fb840d0bfd28f602483e28dbf124c26a46998d321b5436f461d81ca1a6430e863b01dd28ee021816494731bcc33446d382c2058c006846303791b3e31286d28cc71bc433143718d9e13ea022c04506e2126c19f467b8a1213a627384e9083918f608282948c4319bc378867a891700d424583308667122c19944b581de188431e400382fa09dc25a8003047d1b4600681b88c671ac431946c3806a122c0a8465b8da21b8c32d46198c321b0c22d451389de06e2287c50f08be144a51bc7010c951aa624185f481670f2c32786eb0d5102c6058800d016528d62b2847b0b2128ce03e8a3189d606f2517c49d09ca14d2516c3130dd21bac347444b8872112c305841706e528ae21c83f90736113a26dc7450e9a12ac3a744d989b6117426c4a2988720ea41f983e291cb05e40b688e486a710e41fd8450869b0d4c1a683e2943713bc297485990b2216c1f144b7943604a40848012896b12440ad4457896e115c25a4a278c86289637c86b494470fe421c838d1446102c22643c587920f143014a23867a10e41c683748a6713bc0de45318a66118c2984a21886e177408a8a1f8c06287632986bd0e11286e08081070251286623d84d0942b10dc50a4a1789fe141c2344a1585b62842509c43107ce107c2224a1181fa044a507c02d0121) (ReplayFast.packedGroup 6 0x10fc21e830895f7175c57d8602983b16542cb878a98370e4c2294c1987f2114260bc34512ed3056214810e98270e2c2234c1188460432607c58b0bed303633986cf09f52ade07e8ab698170ac42d28a9c981312e42e546478c8e1a12603c5710b7530163598a9916192dd62d0860d16ea1842601c2b70b95300624c816897ff2a1c3264bfd85d627da5fdc59517f3026c3574bf787f62d122bbc42d07f615da5facb491425186630c835e97e7284c5f8c6b3146e1cfc477876a97df16042e54bed88f217da5f5c40b08992fa65c586b297cf0abc18f4be5883e110a5f1c52706e52f865548a1297bf1654357457d943a181a2bbc5e30b4229a43058319062e2ca42e885fb0afa15dc2498bce97bb131c2e54b698b3a2da25edc49315912f663068611165217442f585e9092611ec2344ab785e22ada5ebca1317ab0b9c3598a3716f52f4e175811497a316545864bcf89ca11a25e6c4cf0ba12f2e088813493d7060c4ef493d93d60ec449e4bc98a5614a423446a389060cc21b4c60b0c1a145416786a306d12f1e19f83e2943f03f450f4bc58bb61012351c6a30caa04525e1c09b02292f06243832c977f0afc5dec6870df92eee32a86ee9773293c5b04bb78d3a16ea5dac33d06e52ece527844696db14045b6432f80620cba5d8c09d02290dc622d837089bf137c2024b638b422d8a5d7c0cb06e92eb62f18bab8b42182a5d4c59d16492e9e2638468946b099c51a8270974b146c2a34ba389ca1432371c3f30dc52e8601f81a4973f0fe41cc8454973b0bfc0914b9b8996172a5ccc4930a5d024e03b8092972f0f840914b9589960ae42e54b93820616b417f82908947057c2d784a2972316b417f8612971f161c15c85cc971b0f242dd45a9885a11322b3c5a90486159a5c5ca3714212e260138060970f11ec50c8b8588ca16425c1c3b10b6d2e062ee8b7f8b2a180a5bec51f0c0d00ae015832e967b12042854b338ca6045a596c3fb08992c962eb860295df10b42294aed87f6115250fc5dd05ce287a51cc141147208e234fc49d02d1187e30f869e94a7294c11f4ab58a32181a540c5ad0c1928861fc844c91cb11f419844b7819e016c25b463d82ba18f2380c42b07e6113237cc5270de7178c305425384a6066414946f1876a2b1407983308dd700cc19846e98a320bcc30346e38856114236cc02700560eda020c10500820f8a36acb3316791b362108a808d4b10a435246c588622ad225bc43f096d1b061198b2c8d7b167459246b187de2bb2357c2ef14410de621d83788d5b10a4533469788622bba224c17711c9045621b8114886710c4224436588660d92223c431088d180e21a8602822f10dc08b4605886a18121b4c43306d10d9e21983668d0f1a5c34346478d7a191a31cc6e30c7118ae371862a8cfb1b8c33e44758de611d232cc6f30cb118d636c86348d3b1bac37446898df21a72202c70108091a0638086808ccb1c0433246238d12188a355c6890d9918b6358862c8cff1b5433f463b8daa18ea22dc6f108b51856378861488b71b0422d469f8d8a116a202c6ad08091a76357840487971aac1e5435f8d3a0d7a311c69f06bd001631180048c37186c0024b118b2a17745884b7b81fa044e21b8112888710c42214607886a181a53dc43d14f5144e21f851296f304c457e4a73887a29ca195c02106552dde24e8a1a8acf0eac2b344538872114a228c43908a1113e21c844e889b10e422643bd87520ef21dbc3a9076d0eee1d483ba86eb10ec1ba4455887211521bbc43b06ed0dce21d837286f710ec1bd4613887a184a305c43d0c15183e21e860e824f10fc0934121887e0482091c43f0245049621f81248c1b10f43064611887a1842534c5e314d12b7e17d8b06958f169c563459f8b9a172c58c859f15bd2dd62f585e90a4a29dc55985ca825310fc0944b738992172257dcafb0b752dc606c806694f716ac53d4b6f8bc629525b6c4fd15f12dae24a84d696d30bcc5754b678d061932052c43f0149190e2148aae888b10a421884450d6a1be43218b65885204325b1c5cd0ba215e453b4b61886211125afc57114f12d7614f85970b7529e62ed8a7896b70bb457546f78df21bdc2f7454b8b0217242fa84a509ee152a5acc4ad0c951aee35d86bd0d262d5e169831095b70f9c56d4b558bce1794234469b8dd61a6a578caf10b952d4e2c085cc969f14045a74b51962e0c32324c6970c912ba62168ae8969f13f42344b03885a2bda37fc4350bba2c0a2dfc5bf0dca1c0421a86ff0c052d3621c8a7296370a6c58d4b4b87de2b6e21184310bba2b6c22246ed8dda16fa5a4c6b3168f1c0437f8a8f8bba2a3a5a2c5a50b020ab42e64a8f85da10d45474ad78bba2b5a5a1c4231683177459fc2ef154b2a941e183c1143d2ba621c812d15d12cf621e85270c16183c2d6830096770fbc2ee82ef15492ce614f85970b7d2cde35a86f90c86043a52ac43f05fe295259ac5010b1617d2599c43f0a4e029c30583dd06f12c362ee843516192c3e1f784230b2a177421a8b0e966310e4228844d165f0e7c099464b886e0c4c345868f0e021bac32586e902260f242df4b1794ea1a3233cc64f0dd619e458b4b2d895a27b21dcc3f7077101a603485f68767109c1d94b2b853608cc1894b298b4217322fec40f0bf92c9e338861f800a1ac430f4af18aa6)) (q (ReplayFast.packedGroup 6 0x34e06982c5040b10e421f813710f5077605b813910f5034e05a813d058a020c0ec81db03ce034c468843d087e0c1420888c903ea2282069c43d087e07f406941db887a10fc0ed81dd115207f418288a683bb10ec21e843f060a28bc45381f51129076605a81d903de020c09e81ad03ce07cc21d843d119607b4517889e83b30b143ef40d3860a232205ac0b501a6215a05ac0d3016a0b1421d843f03b222943ef88b1040a080443387f7112d034e05a82c501a608340ee43078a6e223c29888d4841b10ec21e843f060a08340f781fb03ea2012106c43b087e229c0f881ed10d61fdc44f41dd87ae0f6421e83db087e0f3c42a81ef060a2162069c1d901a61f8442e40d3887a10fc208830510a607d442d40b59172077421d843f016a02dc05e8726816b06fc45c87f503ba104c00c813f0cae198c32c866901a602d4025843b087a10fc10684ef082214c429a83830a6e12340d382390616201c467830704e6228c0adc03b02b5201e21e843f0fcb0b8416f87e4841b1fd446a40b583ca078c21d843f100e01dc05a80b10086032c43b81ed10f107763fa88b901a610ec21f81dd03ca078c4038077041a02d4420804303da20fa403c43b087a201c517880910ca07b4431480983e221fa403c8a903e221c2106c43b087e08320eec7f5117220240ee885d107210ec21e843f145e214c0fb884f00fa201a404c7f51172034c0f5807b1011202e21d843f100d202621d843f1186211c208889b03ee21a4403c03d01691fd645c87f5100e07e40ff8869087610fc05880cb04f621da403c8b9100e1fd2247c48f0965201e21d843f03e607e40ff8805912a21943fbc04300ee02d23fac8b901a6078c3f0c1f903fe214c13d884e8fbf10f421f8304841b032405842098412225c13d820d10cd1c9e058887289eb10ec21e85530a61104e0698892882310ec21e84ef11a50e0e21d843d09de124c29a40d381a6075442f40d390be034c0ef88ae81a721440a28bb70706104420988ab17be05140f080d308762022069c72707ae0f3c06980d7019621bc436854306fe2014407880d09920d72209c43f0fbd10460a2843910150e0e5db81e1028a10ec209841108721f8445582ef0bba045432a870b0706204456b87f70d5e165440c82ad0c0a145428b84f5102e0f641e787f50ba10e0e17781150caa1c2c4038ad707051fd62e684b915650e0e1778115146e1acc21d87f507061aba403c2ef022a28dc359843b07b21abc1e0859507062054156843307160e1c4098a9d100d22ae21e87688fc70f9c5f2438387820e0c21947e1915610fc0a2843d0fca177421c87e308761f841c18423088e1acc0f781f3175d2ede0f888aa975f2a6430248d3893a14d243fc1f7112902b601e80ac90a3051442881d510f221ec0f9887f10f607c40f6886110ee22fe24e8a3a9167007409f488f8a76234c0ed81f3115509ee21d843f00fa010c05a4189831222fc45681851115062613d88b30312222213dc181031e223a13cc27b079209e20a0c01902812db632d84fa8cc3123c236866115412b2e272849d0aaa2b2a550c01d0281278e28f860487c30f84305860d093a0a240b4497f89ca1422475c3f7085e15fc1da48e388f212042e448e182060be40958126890f108c5508b60890b24644ca81d313c5093661581b683731b5c35c41798906121c2fb417382e606140bc819111c105ce471818b02e623aa054c5e3058e093422f860f15ea169c2d5831f090a0c8c1ee83e10b1617e42fb840b081e10b450b8b6d0a5e1dbc0548baf094206e44f248e392fe238a0dcc9a5039a2482054c135188a04a405481b8849b2bd42f1860f058e0c7c2428bb715f2139427785f703ca1dbc1268986890b096c2fb84e50909312e13880e70489311604a8914975f0c8c48a80d7175d0046004801101e9310e003800f01e92ede5db85e30c1e3114163899d188512162428af8989312140a84c47856a0c7a5dbc2c715ea16ac2d38bb7142e17dc12d831e976f178c3078af5176e13942838af8976f0b1c2f1860f03ca07ac2778bb6988b0b1c4fb4c43857a27424c8c29f1321276e21189908d532fb42694589885e162435483b4939b25ec0e58960938306bc4b0499d89de06da4bfc17f12fd26461f784ad0dda2d824c3c9871322276c0e0899c932307140e48990930f27344e081cf130d18be24e862e9847180460e8c2298831c5c1c587b2987f0fbc5b04c3d835e27421b3c367080310042214c3b80f6024261cc56106de156a61bc2e513ed2fa65f48b608afb1b5c2a642f585ea15f45084c35863225aa4a4c1f7129130ce0168031076d1aae57c86108027016c02c801281c30174070466189661aac3304be180fa14ca197c0e101b60e741974aeb97c22dea4c6c1cf1319041e2ce8aea8203041c0808122986300940484c2f842e2792616c1e5185707ac5dbc07b03792e5e21186b0959b14142fd464f976e193a3d0c3eb07e21e82228cb9708a20f4c1ea8acc972f103c20682fd172e30a617e860c984f0f4c30649d587f20e6c22a40b3866e02ca1e5c6870795271617281af13a9262e28281ea922b262c48a8c27138924560e081cd1229309e0e38918931726544c581c3121d30861f78c20984b14140f24c238b3a1e1a610c3eb0f89125e24b849507c50fa61f383e90f452fb623d8bec983f) (ReplayFast.packedGroup 6 0x43a45ac0fd0f111ce611082230e71228e451810e91670b54458c30512e922be11d82be915b22543db48a585aa121a318c6310119221e443830e903f204440f44b581ca12d244ac8a507de1bbc35986bf146e1a0434a8894914b22943d8467185322a4a25ac4b50ce122ae2128afe9153022408740ab808602aa453cc330121229637187af112715c416a85db0c861bd437e8a370d021a54449444b9576044a1b9c44b0a4e0e4c205840d06e60f7430548a38106037a450c2df113f028c11187e491370884111871e8fd30fbc37745ef8bb61fa42f746ef88422d8218ac3150ddd221e4438a6c91330b7c08a48979612043a443c68f0786221a44ac2d50bb6224e08a88918622223e0f882c08c9f28542cb829d0c9d22362f1888b860218322c5c58b0af611a21b4c0a306d122261fc838d089916e625685b88b7728b42dd48878d3a2e32442c3f3148921fe10a83128897149c1c98c1b0896113243ecbc90c1521ee555860a90f316b430548778ad20a6413548758b2e0a742dd44d188f213420aec2ab028a0572439c5710bdd21c6110896490df178c566435d80ba0d72436cbbf155d00f601e80aa90d70ad41934869809a2402433c5550c15219653d86a886b30d6426c4863828a09c2430cc4b04d1217e03b80aa82c305840b18047093d0cc61a886d9066121763728a990dd1020604081bc82bb01640ae81a290b708ec1614859828a07aa42bc34f11c91426275850890ab0f4c1ea829090a700f402f485185f62a022c8c45f08ce1642409c1a5102606aa422c84b1089213e112871c909b16b430843cf879e1072425c46108ce1422424c4371789211e27b81e8908b12042c84843863225ca420c5e30bf520fe10989e4907b07044a0483b85f60c7a41cc43b028a2e84030482785de2e0240cc2b506390dee04c837a902b0ddc1bd833d0749204e01f8168902306bc160480f851e16e213dc2230b2a1464170827a8fd32c4c18845c1800e002405544bb8976130c564435b855605140d1433588be118c26b405785aa1fa202ac35d06b611f419a400180aa000402b45b98b720f042e0456584e2099c2b2824481c30e74070444f872a113c1e883d506ea106409047e985a20b5c3f4480d8b2e264221dc2b50875202e1628c468dd3167437447c798421f1a404c3f7171d201e16387de900b175c54b43e1808e0f82401c07d036920061fd8b288ffb040c5ce43d987e60f62228c12f08a1126e2168b2c8733177416b8b7e86db28a4380836d008a126c1cc852e8fef08ec16181ad03d2093c0f347f5853a29ba2bbc5770c891fae15f86850d06194c38187dc8fcb2aec08a45518d721b5c2a845a78b56169c5648aab0c1d1f8613882670aca16423efc5810bed14d61f9842b07691126162832682e305c4473817f0316260a0b8c8ff137e05c44d4417382e614d42248981030623b23eec2ef0c060f24089472785920c9a32cc657139e073c4e14657838207244ee463385de2ec2303c505059617da29ac17311e626640b889b289cf107c59b87e288ef040c14a443b828a06aa209c219139110460a2826887b725fc28484e70c150f6621583b687af12fc5d3430787f616845ec40c78caa1c2c5be404b8096031a13dc31314d6181a106c02f1891082603d81b482a311fc0178150834312640b1418988fe06840148150803f067c00f416d8c5a197a031c35900c5007e24c803f02cd007600e843d087e231c1628305003e08241ec83db02da06241278290803f231c162801d037e095412b824704b210fc21e8305041a09cc104888d119a21d445d8477003e158c0728a530285083621f843d060a083417282ed05a6209a106c16b111a233443a88bb08ee007c2b180e50286195c2ff823f02aa227c10281610da6232c02188a7040e21aa104c43d087e0832102c49d02c5063e0218160831305ac45888bd02ea06340c78205113d05b60c4827b02da22b40b78187041109ee0c4816b1112222c0ba818d110a076c41e416d82d605b40c081831132076c422420982d6062444b81db108508160b18161093200fc42541dd807e05820edc03f03b312640b2413d856e2d4a069c59d143d007600e88c6816b108c1f68be880d7028c08a401d887a10fc16282cb003a051405a87e5087a10e421f8305026e21f200ec01d058a10f421f806b003a22240f781fd03ea221c4488411110902ee16a85dd08422a9205ac43d087210fc40087dd10061ff4056c4290bb62cfa035c3051119007616280b5010604f400e81e7040a07640ed401d803a06fc05a88b30cae198c162806b087610f421f830511620b9410488b509de14d4208848d02b6225a035c01d037e02d445986590cd20b1421d843d087e02fc182830704720b4c03588cb0a66104403e889f03ee21aa035c1ff03f221ac13d889e803b02d409e82c50106034c27b81dd03ce02b400e806b00da10f421f8305101614cc43581fd10e102b605687df109207f4299884c815b10f421f807d10760c140fd8848803b02d4041813d01a613dc162801d037e22cc32f863303ce0774056807d087210fc04680b7017604e443040ad9166197c319801d087610e421f808d016e02ec09c80ad10c1077605a82c5003a06fc459865f0c66210c1eb8439087e077404643d780d601b440588668707020c0d681e6841b0b4c17582ed0fd5))) (q (q (ReplayFast.packedGroup 6 0x22438b46258c4a25b2482c5b512b5240e0df89cd012a0c4e4828907038a240a118c23106252f661698abc97ab108c1294bc7861e2f0e459868c966f108c0448b37088d2b865aa8a1d15c12ed61fc838d17d62ed21e2c7030c9a17741e28a84977f193408a40af808602ba5c8c7fd08362e4255cc2e30fba2ae25dcc5dd0c092c8e2d08b22976f168452b85c897672b5458f4afb87d615c42ca8afa8bcb17942b34bb1980a30fa5d7c2ed10212e9e0988352974304c43714b9d82560c9a18ec12b06392e3e11d814504d92e361fb858717170adc5944b81804a01845bec00d01212d9e2d08a4296b704bc5a640f181e22b12301c64114ea2a6435a860307822d825aac09b11592d4e2ee8b0d167f0bb4381868310212c7634b82a11639125e24b84d496731ad459c811289db0b7c5e1436389da0d8a59cc3c30ddd2cce5b38abe90fb0adc1fe85a1165217442c28579098a21f24dec47d0b9124de1768b7c8a630dbc29848cd8b4223341a9420b937a082c49b4a7d884a15c453e4a4b922a078c3b648ff85a623fa4c2c581172901e603c80909193072c4c2460b89e2267430544d389aa134c2d28a4a892b0fdc2178494904f16544648826964305844dd48658bc62192310c501181d148e2918bb4854b0a943108276962f0ac42d2829096270a7c33c46a188521a82582c3930ab92bfe014805e95fb0fbc2ca8b5a95eb177417787ea95b30b2418f4abf8bb6204255dc5db057d1f7e28287de91ab23541884ab387822ee2558ca55083604ec3fe4aa58c8603a411d856904d92266447889895430b2c4374a8b853a2b92540ca8f0e1629b634a8a3e94cb01240b24a5794ee17a45d54a3f84462d5a436c5db10d912562fc85cb0b9a12545aa496f950e146a4b4c5a10c21252624c8a3a8d330ec419486990ae918964b782bd12a5059e3128167008e0f8a32dc65b028524b61aa8a3e924b24944b489491259249649281ff04162512492c92903f22492529c00d0012017a2e3c0e501dd0d5e2e3835709b109de2b1823e82b709dc0ad4a45883604a2520c12d13a928fe23e84d694430e6c510467d85fa02a2227c67d06bd077e1ca844e82a3077c0a8490f91f60d144fc4835885220d222cc12d1455056e33185ff02b6116411f40b98072005405c805080fb01f40de4485890a243a480c6b30d7e1a0434a82bf061e08ec48048b3885229d45438b6511662aba4d1c6410dea2d9432188b381d222ca48fc18515412466036808c890b246424281cd123d24660e981cf1231243e4d1890f090928be24f8bc69453178c55f44f189e206da3efc2cb0fbd28965808398943f10bc2f185f494330b4c24346138b5a184a4eec60515b20b02227c0a7089e04b4205840f06ea0f7e1ef8120939f259437449c985ba2c0440249bf873e2bb24d9c4eb148126a64778aa90fd126662118b60820b041414848e7860229a2262c4c5097a2b22279c42111cd113e096844e86bb0e741ae408189e60202370c2830dc228fc0de499188422ac437747dd953228dc2ee87dc9307127452b40ab80fa02aa4c0cb8b1301243e0e8890e93031acc223451b8bae17c2189c29b06250d9e4f1870901462cca08bc3810146146c1b3811692cb2ecc3844941856e0c7a480c299052123fe10a83108b730a842dc4433871610ca025c083009523b651285f091cf176c350c4f90be1199e11582310ea9194605187188803019c26c8172842306bc108417982f22d521b2c651146e1a84359840106c9084608a82110cce1942472c5ad05f618421b3c651146e1a84359836691bf026c5e948a5872e2f8a451c0d70ac1227e5ea844291230b2c0f44881958e2aaa431c5dd0b7d1e7e2568b38808b01143c743f58596218a1decac5077a0fd424545a78b4e183236aca93113e0c3a241c2df0895011602284830daa299416f879f11021f5236ac04505be1b543e788818b2a1ef61cc85dd0d5e1c0c38586830d2a224236ac04501c32d0c3dc404581c20d0424185b10bc61b5429b84ab008a10b44bc84d194f6134450c85f48dab120c022879f0f65192e14e8782808b011407bc4830f7a25aa022c0450d2e1acc51b8a150efd011634b86bf0d2a120c02282df01330c443af832e808b16b434b86b514ea1acc51b84230906178c21e864b01c20fc42d886d50c1a182c16785250226045407b8099114a228c2ab89790b6a01142c6897c87ff08b4188433f84760a4a197c223042a1dca129c6c5062106a61c2843280b306a412981a2808b22041a083ff07c60cfc0228059065e305c46f48d597721a4a2dfc5950b7d192e3ae80e107e212c415082df0436192a469cb051589227e3468a75164120f641e89608f3f10b457e40e181c2120c21682df1456114c1cf83950f4a227c3cf48d18b1a2212467ca7307a62bd2459c5691109038607087b08f7b08543b8875f859625ca070c79d022222cc1f784830d2e1acc35a86bf146e29d434a82d5022a229415080e11516026421180a3021e1ef4041839101bd038604c85e30daa0384051875e919b103430646f78bb6109437b48ad85ee0452241c8ad0f1d12062418481076919e607e82f10cf223ba465c02d01e90f76206888a86bb0f741e984cd06b92326382869d0b6d230e37d8a4f0fd122f6154832691770fac603428f87d610942b88875051e2aba45cc311162e) (ReplayFast.packedGroup 6 0x3610481b51006037c06d800d00120e7403241c5838a0edc4c941c18382117219ac55d0ab60e7419a4659800625720e6c109035e19620e3c1cd038d24360da8803024301fc09048c98b2a2d4a32cc2ed12a9195e2d28a710529074e2728553148d071e0e3865703a6232232bc90d0392244a22ec45d132d071632c8989038a267a22ec9e70392271a0e0c45d134e07044e9445d838a26321dbc65713850a3622e8b8484170b141904165876e2d32082c28d093a04120b1c20b140d04160b181650b5a0412566c5dd15c11fe617682e50ff12b1615a806686e311bc1b84a6384fe284a43bc68315751b3e1738b3311dd18fe50a8a370d1628fa27dc4fb0d9e18fa322c2e7142a19343418abb04762a1c2148a6301d229bc43b8aae8293001c15a81490d8d1766096864489bf176426f85f0957b0c44345869315672a6452783c0953f1a345ec4a9b96a222a207ac0f504d12a4e1fe85a116e51bae29a86eb110929f61c98aec8b1f163c56247c78f8e30841f387ca94c325ac18b89e4912f10a444b8642840308044dd46ab8bd217ac55586aa948b008c51c4a3593ca24d40fb89ba82b70b940aa815a945f0fdc1da85830b912896240855b076b11f423d83b4941f0e14195494d929a2af24a3c9b9096b05544db8b1b128e1a2c08e8681141e24c2072c0e5003612d413b4a1f8b420fec400847b0ba1191e5b286471575287631789ba941f081c160484d917e2132343c6870d7d26f6340868a931f0b542f7491f8bba0b5c1878a9315661a4a32dc4730cb613ea09cc11d01a204e2015c3510055245e0df899c922312740b2890b801a14ca418c2830d3d20be140818e879f047409b41e781aa079a1d5c493075611e45e74387879a0f3a0e6c387039a07440e1898e870f0e1c48881c1122d0e1e0e281cf121505b61c3838b106104fe397838b105d014e00c813f02da014a196c42d12fd030600a80c100a103d607380f4815f0cb45e089bc80ef01dc066836f015d240e214851a8c1716b43054835839a247a291c5a11205005e272801686c30d84291420d884620d20f0c1e1041927c611082170ed90166155805883530fb40d449d9885a2b324eacc1f02d2011c51e48df91be0bac599494d8d26293c6094213835e084c4a6493d927a27c20a0cc410f6104264018108824b11cc0a04109824a04240da436785ee0d9a4e6c1451469114e216813308a50ede1e986f284bb0f6412e853484cb0ed413283b6937f04c44df49ad82622752456c0a3115926ae154831e92cb06bc4b2496d855220ea4b2c155042626b22ddc597053a0b442dd492388522d9432486fd155d1bde37b86b4838f26ac49181c713b1257e16b8a7c80d70b5403549018bb60b4c480495b93a227940e289fe92b30bfc52a810314890aee1fe82bb17990d9619b837f06c9255e4b28ad682f706340bd89b4917710b41fd8b308dcf22ec2b886f70dcd254e16e810692a316545d8494f858a21624a1c2fd064124fe095893985f20c92493c12b10c5241606b809492070fec2e4461987162cda19cc33706721862470ca0f03c5235e2ee8b7f153630fa44fc68115750f0637783c11649218e16382b7064d21760c089b48d9721743cf46c7834630040d546c38446131234cc4ab10c519de1638326860710b433b8b3080af0c0c02b89748cef0f4c44644d18bc61342331ca21026517962bd85e48c4f28745aa461d8446158a2e9c5190ba517fe1fd85a509960acc2e845d385c216d62ee84c48b5704ac47088bf172115d65b083c31509158e16b8a24898b2c0430244b3825a26fa248c3450b9511c617f884c88af04740584415947a28ba1a2c701110a14d40198856868730445308112866704ac192432b8846227a194c58d143d0c4e2d083fd098a174213cc5a112d22f6c3064189887a08140b084151755056e33b827882a3058c10285ab0de5032610f896681270c64054403b8dc62cbc3804035861a2a7c3f1402f881a2eaa010caf304ae234200bc4790aa6142a001c1af12a625b449f800312ae11c401783410126097c0108938800700bc1a0896d127e06fc361816b006a254400b88d70312065c4ad894d128611ac2a084910966254c3638261049e198c2ff895f129e158c0014017806a25444b6893f002e257c1308952806b25b449f825512a5005e4b6893f006a06fc361816b005e0d0427b803b128606644e6894d12b60c4c2a085b512a6115c12f86cb127218b400b8bde807725b449f81bf0d8605ac01783410076032449c801700a6189c0a8894f049e254a0a8c0e502b503264b6893f04be254a049c25f04c224e44af832904c2257c1d8832a805f024c46b896d127e13dc0df89cd129a0c4c4a9802f02a21b0c4ad8957068a06443ad402f92da24fc4a9825f02d625b449f84f7139a0c4c017895304c2257c237809311ae24e400b80c912ae0ccc1d6824f04aa253c4a880e50ac603bc31b863f02b6174c4a1857503322412064c01712da24fc4a9826112be0ec4064832b8c3a093c4a740c992da24fc4a982610656257a049c96d127e13dc0df80290312256c23589cd129a0c4c4a98343032e250c0fb89270192024a1a1c1bf04c2257c4e683130312256c3618957049e097c12a894f127225442b180210b6a1a641a1895901aa240a5efc053000200e405b8093124d25b60e48960920f)) (q (ReplayFast.packedGroup 6 0x434074811b0ad217bc3db411b87f6168421e8801057222dc4b5893d023611f41a68496865b226c1fd85a10c22183428a840d089a0df413184a50a9e29b436e426387f6168429185d104b2279211bc71d15821d2a0f3c00503ce226c1f384270d762d820f3c7c90e3a08dc185813b12d501b61808396800b001403685d9025a077c52088cd05fe0fec1a9840d1756102446685a1075a02bc22a830b12ee098c1d8897d12e60b342c2825904c20cb42e88a7b09aa286c4ea81e70345098e49d897304c6095c400406d800a109c03687b107ce2d8435986b50d7e1a0453a8a870d2a298c3c282d1021a2b9418880e905320a6c3b1832f028a0da43e9858107e90da61688a1680db1684213810305fe29a403683e716c2298c04cc9010fa501b62d0810305fe29a43e687c9055a0a4411d82d3147e26f455d4005800a01b424d839507360df42f187470b421e743d6833706d101b6213806d061604dc2138a69059e1ec43628098800b00143a387b70f66192431f877e8c93109c16f8223154a17ba002c427000a19243a6874b0e820f9c5b086bf0d2a088c16c83108c9319243e4878505b62baa324c4fd054b18fc3c14005884e0014036c74d0e960f9c13f8b60800b09cc21380050fa61f241f389990d661ad43408a75150e304407582d50bb62a0c47485f0800b298c1398427074e1f3416a85db150a03ac07682a5021e22841118a3f0fca1a2c03680a10d02212400282c109c6188a152c64114ea1924340868d0dfa2aec1878311054a2aba542c2d5021a248c323864114ea28dc3468a85061e0c4407c82a584660a92552c56915491b262168bad0bc6160440085230bea0ae43644aad85322a9a447ca370d02223c08a4aa5855a200250bcabb154a2d923dec59505be1ef2201c40311511e7e0aa8b1f0f3d189e17b86268cc7198c60c45fd8ad20b2c514452b8bc60b2c053852b0a5204a450b858b0bf923de34188f6955305144a78c3b03c921de43b8702952f087c4f64a478d8e001c5be4a27871a11524f5c1310891238e2d088e307b5205615b8448874720541d149e785f21422205c40b082e17e2048c091000e00943634241826a25ca009c241002509be2b4826e917b0b1409588bc93a71a045d746278c4e2ad2484c0891211042e13581e901d2042a4d5c2f91355228e08480028d570b040f986048b4f1aac2d346a18bb6228c35049cf933a13c45d549c788521a8458488a89387177459f8a8e908f06b442349a789ee253a4d0c2ed13ed267e4de8810870713dc1c14997937a0afa3fec2d31299188631087fc93271fa451388a88c63176c5618681057e18c416040c385a21774061498d8846304a27dc089045622e2237c46f05820afc27084fb0b8d030e2118a9712ae180c385810f0d2a030a4c4c69705a6244a4bac8ef0bb62ffc3504631844628fc0d888b90d1a29d4086801b0c62171a4aec6bf0d2a23fa2bac64114ea28dc35a857492ab16745a947f7859225ca32cc1af0cb109b63fb826c915f22bc13549258252034409d491585d6244e35986b50d0229d447bca8701c923a623785db157e2aec160827703663032451cbbd0fdd217609d8ace90332afc4de88fe8fdf0b94408469385920c8a309cab7155210ca261c2c5063d12ee26184bb1556184a118c2d902aa0a6c118868b0d2619d45278b1f16c119de0dd8c3c8c43106c52a45fb8d6a2662284c2c7135513f616f822317a9023e4908a53011d122e095881888330e2c4e743df85a603921dbc2ad16e9030e0618310872f0b4c4ba40e59576190c5b280e518290de60f581e309021422145c2c518590a26144828b08290996245826486ef2d1c37a418b922a078c3aa40cd8eaa23ec4d2818b13f90196053839706ee0de420c83de801b0334164800d184a14140f485f700ca13f409580d7076e157412d8ad90b16148418444fd819a0b240068c250a0a17dc12d8726819b0b1c06644d793ca036e06d89d088bb07c44e8416f82de21720c3c1871342266c0c688e8830f061c47b818111e9061e0c389ea819b003461e876e801b0034098845d0f61003633b80cd00191176163844108ba10bc26b88070f8e0334032899d0aba0df427e8327001b0ad400644fd884604ac22186b3146e1d1c477877e88bb11742fd84d7819a13f40db4489856e2fba22ec0cd09e10e7615a85c309ad06d622e858a819b0b240da812b10d6033219ac5e7114503361ce8065059214140da812b0bee1b4c12d898b049a13bc2ae80cd124906d61ce8335036a019417682e50f150cd616485050bee2ab415a86210af6096c5558335185906d61ce82c90a0a17dc0da89130fde096c4c5807b0a6615741be839f0f8e1ec421184430d6628dc24449138a0a17dc2e1855b09de228e12d8c2c8fdf01943bf41b5859214140da439d80ca0e72244c8ef0e9e235c3a9439d85920c9c095831f0a0a17dc1848aad0fde12241ce8af90de614942c5439d859214142fb84890a4215742ad86f3028a0e745b547ef859214144c5824d01ae14842ae445d8aba124c2b043b781ae228c249855c836b16342fb40df85d60bb43f7406580ca037c09887b081bf037c40382c705520c7c1678adf0369037e03282c705520c7c16785e50c4204c456f84fd08d2037c3d881b58f6a108c46b87b881bf160460440db83862482032c2a90ced) (q (ReplayFast.packedGroup 6 0x2ac40ad8acf0e2508c621187850ffa1c4a0adc30b15620cfc0ad85a10b0e29744048a9305320b44211848707da08c43ad415b867e16841fb858714ba202414c815a867f1c5c21182d1129a1eca186c30d02460c2c42e430d8e3a048e0028123025a1b8c3d7429385ae22cc4d1868d0d020c3c55d8299067d048e09180050f5e0a4c1dc80e908fa0c343c182b385ae0aca186c47d077203a416e82270567108c2ee86030219089e1dc80e90afe10bc1fb85dd05ba167436a8ad70532089c381870b0b3e1a0c34a87c9057e0ffc11d83dd0ee10a4e3d783e305260f0404287888527161c1fb83a9087e1e0c2d28103055a0acc1cd8761061a0a4a1e0c5d708460b5c4898603078223dc38143e388aa108c1f1846f0ece0a6c48f446f88460b742eb89c9151a20143018703153204340878683150e2b0c00d82c11206070c23743e388aa108c16e858706160ae42ee8ad70c061c0c086868301d20f8c15f8b8f0599115616e82730f9a2b4422a8226881f103c469447d87ee2d12159c5a50566296222ac4290b0e0c2c15c88090b262c943818a7508f9048e09184550821128e2d282ad0b9d115609686e2876f0ea4240867a82471ee400281230f5e06262f183f7085e15fc1db83b88247001422a81230b421ebc1fb880903121d743bf8155043626d224bc78502aa205a22ac20d000a1ec405b87b30f6e0b4c40c8630882300143d743b79652095c2fc436988462d841f687aa810b16941568a5a800b00141b48085000a10441b44215826625ca002c369000a109c22a82e315ba17743ee8ab9078a034c3f5868b0c82086c10a83b704760c3c08687650eea1f5c14c80e9028a0b2c133445586d2125c00284550e9e1c8417081df15d21efc3eb851f0bae1314302821b042a1c0c38587650eea29d43418a870d2a05141878299142d021616b8084861b08ec10d830c893f28543268a870d0629d41858a6f0c8a285c14d82cd028a1d721bfc78b04a61da2002c455093e0014213830b06fe22ec25187b916821ec2251c30b117604dc3a982d7116108fe14d873c810b08842ee8435084e0e9c1f48bd9061a16d445c85990d161a3428e851f010a101453a8623021a19cc075823e88fb1a0c543847c893f1154002849709660dfc1fd842d084e1ee438b82d70b021f7c4c2859f0ede199c14c8a9a86ff115424b80050f720dfc1fd85a5055a17342b487b7084e175c35686f50d022a6416b86ab0bdd0dfe24f87b70efe1d742eb837e893f109c5ca85690f6e2a343bf4497800a1ee456d87b0876f0b5c2138a750d062a1c5b283b7155d11f61f18a17028a0b3223bc221157911563d980050446174c3dc44118b3a0fa65ec8a6b16190f8e2ee82d707c6043217ac59d05e90c362ee82d706190f8e07488ae87bb0b2c20843b7920603ac47443ad85aa1d4a1cdc3e3093e29921cbc4fb0edd0e5616985ee86ff0a6c5484369800a1ee21b2c68115321a344ee434d8e961d4c3a889530e810b7e28c82e10d85048616f8120861b265c1884263918a2c82129c29b14dd092e326811b94ea1a0c08d417f966a21ea0b8c12d0c41001600287b48243088c129401385560a4400981aa815f091c14b406d8b5a0bfc23b406b8de613fc57c4035928a259c0bf88d8805f14cc5f08120800b001401a824b055a0ae401785850af2096412d85c307f60c2c2d0806d0312169c555887b059e10342ea8353165a2bdc5b8875d02e212d43bf402f84960ab415c83fb0616168403684b305322a4c03586c902b6148c01783fb0b420eb454980af05722c8c5db82470492148461686671279056e38987230e1e176c0ad8b2284970fec5b1406d87ba2cc2017c5590aa600bc596406b84962c8a01ac06b158200d2035c005006a01b419685790b0a16042b485a1055a2a741f4842704c62a0c39187a916c62aac1e88bab082e22943e080a306ca01aa131c2ad065a16142bc82630b0215a43e687610436263a131c5a1099617441e88aab0946098a036c30b022204dc0364227872a1e0a01ac005006a089c19685690b020c32196c2ad0b9612e42608a771592159a186c34d0e961d4437b86ee844f0c2c18082d3065a2dd201ac005006a048e17f83b6806b001401a8a69175a1f7c167851502460a6415c876f0eba089c186868b0cca06bc10781550efd048e0028581175a1f7c4ce8af10b962e6c26085530ede220412781c50efe0a6c3ae4035806a0ae414c81230b0a15e412c85c503120da43c4876715560b4c0aa8bab1372175425a436986d22a8c16785a686d31e0c3b082d31556176c0aa894682471edc54983e90b420c2c21387b10dde2a8c35a82cf150e18342ea841b0bd217c427b8a770b9215841ea89250245056e11d815a806b00d42b485850af22aac3db8bab0baa168454e83e9084e1ec413cca890ddd00d62d08a9d0b962e6c26083e914ae09e44408527059e08ec1b487cd0f121d9c3e087a904360a6c1bf803486d30da4377889f0d650da63c18369072b0a6c3b043698ec2176c0ad432d85320cb21a6c3e70e950cb6551874a84c72b245d541e781d2020c27b826c82372a1c50b4005800a079c3d9830b023604cc46682cf11360c443458a370e8e13b438b411b9136046c24d837d175a145453482cf085a178c1fd85a106221a4436b854a8237226c19682cf06221a3453a842704c6) (ReplayFast.packedGroup 6 0xc2c229837d05aa02cc01d87af084e1dbc305822d07fe272c45c8691039615f20b2c02f0566059438940b3823205943dc85e3016616b443c871f005e044408c830b08a6178c21688670a4a14842c585f481671ccc017811102320c2c01d871b16060dcc44685930e6202d41f583a7086e1ca43978a1501fa02ca0b2cac1005d04ce1508b58825b193c05a402f805e047e54087b300761ebc2138119016a17741cc82d705c21c0c53a8683021e0b0404181ad03861dbc2828890805f04b408f8119085a04cc51080050442134401784db13fa0b2c3b7822d13d904b6110802f0e99047e3a9802f816a088408c842d026611640ef87b90bc6295409681650f66233c53983d5014a0d8c1c3811f005e0b3c00284d100761ebc1f5896112f224bc25582031296127429784e50bea25ec2b4854104621df2110c133023210b4185839f15d216a41e982210bc61bcc44685250a4217942c58b4f0be90886099811915d21d4a099c7b90e2e08cc0028119085a0c2c1108b6f0266198c26884db12f10886110803b0f5e1dfc21380b507d6046416885bb0bfa0e5a119c11900761ebc213842d15420b4c1cb417181ea0fd208cc7b7023202d401d895f0f5d04861f584ab170608fa08cc7b7023205c409041b7846606da0b8c8930169048608c81210f720a3c18681710e8d0c362d680b50ae21c3408182ff05a622ac01086fd04761a545568290851f02d4147877e84630a745168874824304843db40af815e01b2090c121023106de15083150b71048605a84270ae20c3208cc7af00770464194803b0b1a02d4090823105320a842ee839905ae1c0c34182bf04760f743ae41218ede08b4170411980760c2c08c81210f71046601d81b702321ee2194c7b3036f00ec1f9842b15ee2d34226858d04ca297c3788607036e14044828311838e1dba17acb1d01690b862b180b485bb1bfc05a42db95ce02d2159c7f501690a962368834806300c442b429b871e0d82149c697016900162d8800484f715fc24a4257856a20e2113ca8b016905e617783c482b710a4454403b80761b8a091c42b07e607ac0f2807b114d00ee091803b02b602d43de875082b700ec091812d016a16541f487228077048c01d87da824700ec09182dd0ea60eb42ed81791345048e01d812d016a048c0ad418984421c4a0adc1890e4900ee3db822703120c2c01d815b016a1c041cf8713053a0b645e34253926a07dc4f24179911e05e211fc4ab07e20d2a091c1230731089e3db8189047e089c3db423f8fa61c7c09685db13461d3451b868102f20b5444c423184f602d208cc58d0dc610ac1f983a90872178c1948a290b120b2c2868ba309d2046430741a984ae0964442417985aa2f0c188415b820616b417f8a5508e2106c2f5836d0251048e45987028243163429a88d101e610b419486630d45038e5a187d8819b267c43f40c3933e23fa05dc2ff097502d600287b480af10a42ed8c1505820e0c2f84021885221b2002c411000a00842c3888501e614d421583fb06161b8c38086630266035c06c885704ca1a8c2e582b904ae07ac24280cc800b0084002841107ee2d1418581370616239c02b4005800a02d404287ae816b008400280b501861d1c07180bb0f6d038e300829281871ebc3dc858707ee0c2c2d080e3163205e205ac0b5000a030c09088b50e72120a090c7af024604843d7815b0245030e05a80c3067e08c2071c3f70b0613042e440b588220214208802101c606a414d823f016a0a94159878904a61d9a159c0bb06fd0a961ae8808816b0a943ed8789016a1ea2152c0bb06d21acc51b8a150f1508fe3a882b303520a9411f8740856706a4404835d0e8a0fb41a642a58e822b443a9429b8042104407181a90e960a4e3e68783152a1f3a0d4c30b0b420fdc2c380850b922c6426081799592222a071c7b108461044010830b026e038c042874702421f6c3e9878905ea260429f896a8243021405d878b0c7e1f52071c0210f62108c3a380e302421f4a071c411000a00843d8817907ee161c25182730e8e0c2c09b842309fa0b542ba8913182a04344cc8447010603a41f6837d01c60eec1aa87a482f31d1c211858702f222d416a86c502261f4c3c48b2b15ca28dc3b382990d662d9c0d487a882f313f43c282db14de0a6424f415b8b0e13f43c28a1514de28dc14c829b0d661d8c4cc8b6707da1e92091c2a50f91030e010874a806730441a18a75078617ea010c0050186048c3d783b911d600cc2bf849b07f6215c2e485cb0b46008412b817882471edc06184110246056c0c4c8b3153d056e21583a907f610fc1598b2d15ee0e4c0c4815b0b4a040c20a82930e490ace0c482b305bb175c16b88b306ca268a159c73b044f2f0c51f41898b0e0d14291415b88562bdc39287130bae0b742c3842b07f61bac1da8a2f0b96164c33840c3824600140ad80c303121ebc1dc80e90565062638e8189044e11f43c1422785ae17745ec82df0d1620dc34087df103d062613982270f89030e0ad8123000a0b843d78371018602140c4878886e30dc41e0872286e311bc39142e18246056c38e82e10f9903c61fb858701e10b8616b842909f6177411083e917b20b7c2f785b50b361664346851d06e225ba0c4c2e108ed056e002815b0f5e06243dc430d84420e520adc4110f72048c186830b0276))))) (q (q (q (ReplayFast.packedGroup 6 0x10f40d186c707c228f20d9c5a5055a2a720d7c60b0da106960d2849d1025062e49580bd11b504962398b6d024906260628a3882ff0be418f405f83aa1282014c029007e065c02f4025807e067c0124179900624d20b8c1ed13a1018e03189d081f303e44f2406383da26ea012c02501aa018a0b2c539091d057e065897282bb07fc500413b81f2274209bc1fd13ed04ce485869e825b0fe45134121808a0b0208fc1f313a1025e5008935040e2742022c1ed03e207cc022408189d6020404b81bc823315c440740f983e6280207bc26104be0ef2077c46108ce142a067cad705d221da01dcad705d200ea066c2f90639031e17980b481870bdc06388ac81771ecc27c87b6816b27cc42189f6816700143c940af82621c9a053c22513c902960f88934814708744f2409995aa1af2045c083108d021e5f08a0080af040c17f85ad015d014e0a282cb02e1013e613840e808b280450e89348077046c381402f835e083a009c5e103660b02002c03b002602d4185802f026e02940228005009e1cfa01dc0b5007616545a98005005e02d45a58770807700ec052804f92ba0a4a01dc0050ef200ec5b78273000a00bc3b882930d6a2a1c53a86b30d0202d4045877680770014017877105b61daa009c0530026013c02b82930d7e1a5401d83ff0c320b54386403b80ae0a4c3598a37009e001401d871080af013c01782368027004c029c0b5169600bc00287710e3a08ac1704013809e004c14986bf0d2a001402988ff0e21014e14986b514ea1acc51b8423115200ee00284ed0e7d004e027803b005e00143e787c90ee21c743a585ad0456004c37c87bb0de6028c16a85150421013e01d802f061604ec002804f08460a4c35a8a7500a618843924053805e0c2c09d80050c4222a43bc404f861604ec3e787710e3a2dbc11582cd12c500ee05a803b005e001405a87710e3a192c3c182d910fe1a3453a84030199001602780b50c3a0012027c0b5000a2d2c05a8005005e1f242ee839905ae0b7438182a114ea1a0c5438761058205140d680570f9a0b2c6124005800a021c05a802f0616013c09b80f70e95013e027809916de0014043804f016a0014017864b0f0600bc05a8597044e1a3c34e8ae30f461a2c33a82b30e960b440df830b04461e7c3b082cb028a258c09d805d11e227844ca8053023a00e4499404f80261d1c017830b000a14dc04c80b5009e040c17f85ad14aa11c4310841b0bd604ec09480cb014e033c03e852f093a124c036829706b61b0412482470315013e02780a5805e1ec204cc005005e1f3c043c27f052500160028013022200bc1858098802702d4017830b022204dc44a87cd05261acc0228a3709da1c8a002c013005e0c2c0028087013304dc3af4087810e02643ea82930d6a29d4211810f010616b417f847102061afc34a80b507de286405d8b5705321d8c44d806d052205140af8243059614ac50d81e2813314145b782cb05261ad453a8423021e020c05d88590ed1021e04382db0f09021e14986b70d3a02d41f786070ad221d43bf4005802600bc3e787c90e9600bc5b787830bc602d400282270d1e1a74165860715e615a43e38874802702d404382730166029434b86b30d6a1a0453a8a870026022c3a84013816a1a5c2d682ff0206026417f85ad020602d434b86bf0d2a0fbc0618a1917b202ec14c872300261d9a061c0b512021a5a05dc21b05e902962d68273005e02d43e4874b0f9a0bfc08182d3018603bc5538b1505321d84009c291028a090c05d863d0206004c0d584b7014903be05a868b0d1a1a0453a8a8711560f7a061c30b027621c438e40b3810e09cc01780b50fb61f3c5af898881172d7c1ef4087810e013e169804e810f00bc05a87cd0c961e0c2ed8a8b0b2e0b44345868d0dce19d43408a75150e0b0415f8b65182a015c037823d0036051407787610c6e055430a80ff04f900ee21186970d7e1a5401d404f816a1a5c35f86950d6a2a1c53a86b30d020c3c14e878916be039201dc2d307de2354187829d031100be017803b15ba030a01dc0b5018614dc01d8005005e046421680b30f5e109c08f876f045a0acc510804f0bc613440438b0710f20b3c305851507fe22e434886d7011612ac3ce408b93ae072c2a4408782220c2c3be82d509560c04501404f823210b40598a210186047c3b7822d016a00ec01787af084e0fac05b8111075a1eac1ff8133089622e4346868f078e0f2407c80fb0116021c53a869d0d3611d40868629009e048208fc0b5018614dc01d8005005e046421680b30f5e0fac165811f0bc628a4510856909a204b43bf8b0710f20b3c05a8119005e030c01d80b30f5e0fac096877f059606dc1d9888701d20a643ae814502ba06944188266823f046416580c3005e04441d6830b060a2c2a061c03b005e1ebc21380c302ca047c3b740c38076001405a802f023210b405987af084e05943b782b302f21f543c282d514420cbc30587a509a206bc06187e5089622e44eb85e10bbe028404f80f90116129c254861e82f300bc1598119061610b40888b3107a605e42f287b9085a178c0bf417986061e2a0b2c11901661ecc165839f13b2141430385e70369047e17185dd02f20b8453a8683021e070c16040b3823e00bc0888119061602cc1658214816704643dc85e302ca21e428a802f0222) (ReplayFast.packedGroup 6 0x177416040478ad20ddc356403993861dd200cc11900310096012874e8063013446e402585de1f6200cc42510e50056390804d0f4d001e00389e5000223ec0028015003226ec45f8a01004a27f40c8853d0ffd009600a8007003225244dd40198002001400388fb13ca05dc3fd4015800e279400088fb000a24d451a801513fa06443ff853d1402244422e4015800e005423c8a35118a231c0f44007800e00644fd89e513fa15140008023800a20b2003c007002a00940cc8a3313ca000400289d1149607bc01189f6804b001c4f28001137607d44fb83cf12e50066003801500322b2c50089e5000207f409c4019800e279400a89bb0032069c0358170803326ec00a800700fe2792003c9e50002001400c89fd000e27ec2a2882c800f279449a815d146a00644fe89e511f624d40b5801503f2260c5bb81bb035e24840eb89a5035607ec15289f70cbe0a04316869f03ee02e400383910d46243a00cc93513ca05744f288fb126a02f40008005002a094c4dd8199033a00640fc81bb01ba1caa00cc01508f2279446281f913062ddc1b581fb13ee1b84030897f0be609a2000c8fb002a27940128001032206344fe8553140207f405a4001800200940468019126a01f445f8a0113ca25242af80d10062012409b4031823e279200cc001004a279447d815d017a00e429b8005002a15542a989fb13fa0d1c00c862d0cda08e40f881bf133a2742000c0011402018c0184001806205ac012853713ca023447d8005002a15542a9862f13f627f41578be7018a0d1c0d5832700d6029406d82390cd618ac0004031804a279447d893502ba24d44f280bd006227f40b58537000a00542aa89fb068e011c4e881bb124202e4316866d122e08e2023c93503e22792018c0150aa600c2012c9e5011a23ec01289fd0322014402388bf140214f43b1405193ca23ec01289fd0322023400a804700a2280429e805f13f60d1c0f989d1136601ac0dd81bf134a1984490405f811a011c4f288fb004a27f402f80bf124225cc21d890480bf279400a8051140214f40c8800503e627444d9806b037e017c4d240518c5e0abc03b831e808f279449a815d13ca24d4046801509ca12740fd81f10a5a01444fb4025811a011c500802500c7279400a8a33023d009650080251269011e4f288c7118a0054023819d063e074c17d8133008a2742028c9d105f604ca023c479008e018a00cc01501820144490801903c22692046ca351376279400a81ed1466274203fc1df09ca0dbc5cc407d864e20bc191407789ca127429682fb0c5d01ae0eb89b280c71264528847909aa0ff427283ab09ea2b4c0b34061887a182403f405f88da006451c403f8576018200fc50700d5005603189ff000a00fc00f89e500ee05ac0cc819713fa23ec2a0807d00be24840e880bf047219a430b8be1126a00544f280bf13fe074448c407d93fe007c0318077033227f4235803f13ca15040cb88fb032a05ac0028a0100fa0c9c18f81ff126a02940248921016e03440e8823913f619ac1a3866f02c901f600f806300ee06644fe89ff0ab627942a08031126a0514002876d13e20744396815f124101de031803f1222018c01f8a01004a24d451d846300f900c6500802583fe279200fc03f003e13bc126401f804a007c4f28063140200c40f581fd03fe27dc49a80a510d500c601f89e5140207fc0bc4025934a27fc4f281cf007e00143b681eb00f614cc00289a513fe27940e7876d03d6018c50081fd03fe27dc49a8023814a25ca00fc9a513fe27940e7803f00c624445008025003e1d540f581fd03fe27dc49a818f014a0a04193401f804a27fc4d289e5039e244450084dd0a7606040c1818513e623ec4fe801f09320ac449689f90046196a012c9a513fe27940e78911000a1db40f589ff13ca073c2398005140214ec03b87ff0ab615744a48031004a24d44fc88fb017a291203bc9e5030606140ed403f93fe231c4628063007e14dc03b89e50a8227f40cc820280ef00fc29b89d1000a27fc03189a5039227940f285430a8214ec3b689fb13fa280403b819d063e07e449a8a4d05f614c203bc0050eda1d540c0818313e623ec00f82b106b100fe4e8800500c601dc09d816b007e065c0ca89e512b623ec193831f03f224d4052892100de02fc00a82390cd2185c04640a5819602aa01fc13b00ee27fc4e88063134a07244f281e5014a208421181f3140203e4103803f03360c7c34f817f05f61f9c5a0882481f327440b589ff039213840cf812511f5029603189ff13a201dc09d89a50392279423980f903121584103819b064e0c7c06c81d50149081e0d581f9055e18bc49a418982d600140cf8557031223ea101c47f03d3011c0d0407793a20014031813b040606640cb89e512b623ec3b681f903d224d407c80770ac227ec062815f0e59080e4ff89d1000a26940e481e50ed904ee4e8806313ca04ec45f80a4827704ec4f241db93fa076c47d4097831e081404b41d989321aa2055c043023a217a024c11d0155011e24c81d90092011a031c9bb13ca021c03189e483f311744f2413993ee04e44b9407f883a01fc299418b8316258a0fbc0b906820e92043c1f703f2021c49a4189803206244fd41df83f228020eacc3908ad011e02384d2838711fc36f413f871204fa0dbc4f10c1d06d61f982648347)) (q (ReplayFast.packedGroup 6 0xb14009805118520bf42f5807d011a1dbc030825104c22cf44c381c1038a09d415e8785017220aa030c12b05fa25a459485cb07fa005c0e18095038d00be3c7805f056e29743d782c50026018417d803711ca214402784930a2a105c2f5807f0a5e0944594865707a2054c45f837506fa107c1f384430d661994340876f00ee1d443e9821905d600ba03bc05700ee1d32030c0610f1e017c15b8a5d0f5e0f9c16280bd0f121d443e982e5065603f408b83850f8221f43d440bd8f5e0f9c060876e80c31e3c02f82b714ba1ebc2d082c5002630a417e84f112d208143b780bd00ae01843c440bd8ec625943c2408d85fa0c9202bca7f09e5013e02b8471117e2562009c08d0b5a0aac009805f05f618342f485eb07ae00de17d85ad180617441288854802700dc009808d05560b340a287990e860bac08d864d1671004e0468013009e0aac5c982510556172a027c037017a004c267808d05560b340a287990e86013c17580a4817b02341558b93048629542f583d70027004c3cb40b989f2104a046c051011a02e402f87cd017a15a415a8a5d0f5e109416280510bb62abc37a86810ee21fbc3c140bd856a0b145ca85cb097e131c05e80510ee21e0c3e489750e9502e60288793011b02e415a805f14ba1ebc05f8569011a03143a88bd70f11031615a8a5d15061eba046c0b900be02fc2b482b514ba1ebc2d0808d18520bf42ea80c501961e2427889c48197175436640c58f5e107c1f382790eed02fe05c805f056a29743d783e70b420aec0468b950b9612fc26380bd017e03043d487510f12283c3e940c18182266435986b5146e2a1c47784f30f0903063a686a10e8102fe3d783e70eee2fc437740bd8b422b2461440b9859a023616280130f320514162808d0f2e0ae43bd879105ca02ae50980a582361ad2046c2c50f2e161c2d082b91486051416285db0846013c35986b50d0229d45438c1516ca079c2f8404f8dde0fb43c64013800a16c402f8013006f01443c94013800a004c2d8805f0f31004e00280130b62017c3f4803716be24543a1403793521d0a009c7e90d661ad453a8a870d022d7c0098037059e039201bc0130b622d7c3d784210fd21ad453a810f01062d9407486b30d02176c03184f714f215a402f808d0eda00dc0818057014a02ac0278128815722fc23840a5828a0aac13640378b62017c3bd4013886210843f486b30d6a29d45b2810f00361a0433a8a790ade15ac2ed806316be16c402f808d0eda0fbc139859700260b3c55d82c1047a138403785c70c6e18ec22d86150cba12340ac833b006e03fc052814302d21a9c3ac81451105004e2cb8b5f0fd21ad453a8b650842043c00d8a790ade15ac35983ef08621a042ed82e500262aec160823d0b8e06c431b845b0c2a12340ac833b006e03fc35381691139013e20d804e814b165c14f815704f902761d384250d1102360df805f059901c6038833880ef0bac55f405f858a017c3b7406192ca1d9a02fc06100be0b1403b875102560bf40848621138a1e2203bc06100a21f343eb83ef13321acc51b88ef0f1216b417d86810c1a1754175881080c3017c03b808d00c20bf43a3408d82561d1a03bc08d00ee1ed2046c0510f6101de3f48b5f13522452031c8ed0fd101864b582c5064a01f412a883c80bf0b143b7871700a208343d887b513261eda02ac8c309e5014603082c700c201dc1fd806300a2238c02f8b8b0af20adc50f805480bf01dc03083fb00a22e2c13082b7143e017c16285a100c604c44d68ba715da2334204840d05f62eac36f899d034603541884055811a0d4c5768055081a0e845e48baa811b01dc0308051056e0c5c183405580ee01440308353081a2eac162809507f62e2c130805f00c6015425e876f1436071a03bc061058e1ed403187b300c20b1403b8ba10f5e26b403187b70ae2143c3ce876f095613e45048b87141501de03082c700c60184162850f0f661c5c3b780bb0119015603082c5012a0144228812d062e0152031c06300c201ce162876e80c701cc03187b480e7029403987af074e0274028837307d602ac21b80b90bb61c5c5bc89ad081a1eb43ce8851066e1dfc2cb80fd00ed02e604e88df0157029402884510e8d01ce0528051013a17b40df87010dc60fcc21580f7120a0c5c03940a5813a17b40df82cc80c701441fd806300bd027603082c70f6d023611789ee80ff0414472407d933a06da02ac3f91112288c5da833d071a14a4206842b0b82200c02a860d0ede214c57c814b038d01ce039860f036e28942f58511038d01ce2aa899d038d018e5b18a7704b2091c56340518f720234028806100c626fc38b405180c2014405282c50f6e175c3d989c70edd0146030806300e629f405282c500fa1edc3d6876f013a0bbc028815a80fb01fc3a3407380c601cc03e87ae80e7018418b831b016e10d4052807f00c60c2c2d883a7084e1edc3a382c5012a1dbc177890702b6247448d8641045228dc3408bc5054e0454319804909c601cc22740a5858e018203fc7b900fe018c259808d80c20b14046407f80fe1c5a046c7b313861dba03fc061025e0b1404a89090edd01f60d48587092101de1e587ee80d700143cc40638f6a1ee403082c50b2a2d4c3b74061800a1e3a02fc5a107f6148c12c85d080a329d45df404d8b4a0ab402385cc8093) (ReplayFast.packedGroup 6 0x17c404189a6809b30542ed85f101160b0a003c0070036029a014c3ef14f211142b480e90155001e011804d000e110402b82fd015200a415a8145018a1c84391871305ca010e052869680531d7400d82fd0efe087c17289e0800f008c17e80a9009a22f4391844100ae1c841f782a900da006c0218029000d015e17e801b0b42036c15b880b0c1a04ac189805580ce0002026c02301ba015c17e80a90036108c02a812b018a0404084805f0c4a013412280ef12e1037602b82fd01520154154806d05fa03142d540558e421c8c02a871080af0bf4054801b0b420adc52d89430f5e04ac3b780570e45008e220802281b70adc10540d780362182068c01b0ac900ae198802a819f02dc09f40cb885606d2062c01b0915030600d896c817f006c4a040bd80a20c9a05dc05113b102e600d8af28167006c13540ab803609c204ec01b04d1025600d8266811b0144514407f80362aa203bc01b1399000e00187e080eb11ec1ce406f80a22792016c01b029a09c401681e280bf1dd43aa880d0ed5010e00d8445132203a413740238f66008c3dc8b490d2d008e02f802313ce010c3ec80770e4a1224403838b131a129427b85508087108c02185190b02122440384a503a613dc5068141140e151c1d2834f0db623ac5028a4f0f5e0ebc221405f8046249c3da8047961e1ee2021c4230e4210643c3402380461f4c011806f00ca1e1400d87d500be175c03f8ba8804701bc02180470eee008c211801b02560c9c1918815056a0b3c10f881b11ae2072023c06f0086011c03b842300ca01d410f82250e261c3c37482f3056a0216381807394ea1a0c543807280ff1c0c341812080ef08943924075844a1c42039c5d700362aec533851b058208ec2b484f7035a042a011c7db00461c8a038cafd0e4101be00d89e48097153c2a684a509ee06ac02581ea80cb006c4d54061842e1c7a021c0470085017e17987d48087108c02f87d30faa010c2ed82ed0c05017e30c89c30e49011e095803b92e6006e0028003058e1e3a009c5dd175d000e3db800300a2004c00d87ce8007000c00d804680070b1400d80510ee2000c00d805111921f2a01cc2a9127d000e002801b00a2000c01c8792800706fc166800308520bbc3ee86410dea305428d81d100c100e602882c50ee1000e00d800300a206fc16680390e96019415b805100762e542e5805f09920c5c033878305d227d44f488fd031a1d8201dc2b700a2098401d878280bf0adc0df8a7100bd019615b805102060be46058b1704a2093c5ca8067030e1d8201cc1bf059a006c001805100721d2a030ca6113d100e615b85d702560ccc01c82cf00a22ebc4aa86830e06278c30288290a2a019200dc0050f1e006c039405b80b6052202fc90d1381006e02f81bf00360b32026c1bf1145012637a8ab30df5006e00d804d015a10843a082e915ae1c0c53a8683150e0124030851a809b006c026804e80d71ac4390404f98462d4a026c01b00060adc2ed8421009a0bb402780638c0622a2027c9550e2501360958333059e2ebc4aa86830e062ee44f1851500ca1e0200dc01b0bb6018c04287af00d6284a00dc003003604ac08183170bb6108402682ed1192180c4548720809b0aa40428b170f5e093c026401b809e006c031c0ad00c501ae4e986b280c723243a7404f85f206fc0e6401b810a1ebc1f385db08420bb45d786850d061a0452787030dea110c302851b06fa145427b855c8007006c028801300061f3a023c0510165006e02880030166000c028801b0f9100e615b893880370b14001805113861dc2001c003003601aa011cb491319006e00187d30006004c3ed8003058a270c3bb40038072008c00d805f00720b14001804715fa208a023c01b00be00e416280030bae10843e880bb00c5000e2108b41010a1d343d78a130d6a29d421082f900061dbc095804391521c7a001c5a5055210840818407024e144c14a8803008603c43d78a130d6a2a1c28d80030ee500e6002801b0072017c2eb8047058a02143b7802f0f5d013617680aa808f006c01c805f010a0ab42eb84210862011c02687910b960f941fe83a7142612944c884450f1a1acc35a86b70ae615b41d88385080a2a1c34d834909ce137c038403980be175c16f805f009e0b1457e8038809f017c57e87968037001400d805f009e1e142108ad70e062a1c28d868314ea0ba416280490ee601860e58c14809f0b140278ad70e062a1c279876e80bf004c3dc401b80261e543cd877b08422b5c3818a870a360ba4341804909c21c245278a75019e176c218810712ae043c0868a13077e0e04037801b0b8e1a2431c835e809f013c1bb84f2809f0b143b54037857216145ee4013800a004a019c5db086200cc4cc89910d661ad44898a370d02027407680eb02260b0455d807504ee03ec593401785ce092c477401380261e3c02f82b7002e00dc19682fb04a201fa01bc78f00be005c01b82c5056e29743d78013009e017c3ae82b7058a273c5ba83170425013e5f98076806f0adc17e8b74805f107c27c88ed1425005e3c7805f056e0b14009802f05f600dc4728851009e005c24984170bd6182c03f852f04a2093c594865707a222fc1ba876f0cb2014409a80d7038d00be017878f00c20b1403b80510f9a1e0c367874a80ef01443b84061805e1e3c02f82b70b42))) (q (q (ReplayFast.packedGroup 6 0xc6400c845100a230dc3a040198bb6014414c82eb13c202443d7821d0031024602888c1087205ac1f9870104ba05844db817711f20d44562408f8bb6014437187af003208744b140198e3e1c842568018811730d44f440438552006c4218042811302144dd404382d6010a043c131064501ee391807b0e4101f610e821f0e6901ee38987250e360bcc57d407985e202d2020c04115fd01d63a5874d13b61cf2031c42b174212040914061914e0de202fc079076d016e3ec878b101a1f52024c055000e1d4402a805b00920fbc4cc86b3146e23bc3c4405b8846012459d805501821f6a024c0490fae015602a804900b61dfc4d487b480b7030405687b88093012402d405d82ea26ea02dc0e100ab001c3a3404d800e1d3a024cb8d002500ce14f80548027004c00d8441000e02dc120402f8f1219e43b34013805e004c2208007001a014a009c04900261ebc026803280a704d401d404d8f5e030450986b3146e23bc02e403385d600ca024c02f00920034030404980b6004e15b8013005e1ebc0038441009201345ba82cf07ce2bac029404d805e004c3d78441000e012405f82cf00670f9c5758b4300661f6a009c02f000e1ebc00982b7003611045ba82cf05f6017c024804c80bf284c35986810bb604844f24013800e11040098049801a04d44314013856e0f9c0038a130d661ad43408a75150e004c02487508027001c39f80130ea501360038750805f00bc026801b0f5e284c3598a3700be23bc4b6878480bb1e245af8786809b013403187ae809b013401780070e1a006c003805b00ba0ad4432874f0e7a01a62568a9680bb2b7c00d80070e9e1d04220800113e60a7c39e805d064e1d1406c838513f5016e3d780070ea2001c5af874e809b00bc15b801b0f5e0f9c0038441009a01a450986b3146e23bc18f8053859e0bec0198788809b0adc2d0801b175a12242c08adf027a124c5f6804d07fa1354435805300b604d2034c2b700361ebc00387510bb601a418f89e5059e04843438a1280d30adc00d883a80cb12b4064402f805e1ebc5a187d500c7284c35a8a750d6628dc0028c1101da03ac477801b17a60bac04f80a113ca02d430d821f0cfe0a8a017c0070ea600bc3d7800714261acc54c8a8f17a21fc2030c0070e19017e003874c805f00bc3d7800700be018450986b3146e006c2c0840b100e12243a988ef0f1614245a282cf07a2074c1bd811480c32d0c0038bf50e99017e40384f7091212943d7805f14261ae436b87c30faa0e045d2405f900e13dc24484a5000e2d0c3a4874d0702145c3f181b90a8d00be3d7802f00be1f6a017c2b707ce176c03187d5142600bc030877880c7001c5a1874680c31acc35a868114ea2a1c024405f94261acc54c800716862a3c3f940498036108c024844480af05140d2404f88ca0a3406b4007800a001c3c7404d975a01a42e540238bc602e2003c00700460ad400d804d028a015c006898b184a019403d8090809b006c0038023056a00e402b800d130a019418f82cf0846017c0268c2f0ef1013621188d70099008e003804f00c6008c33e80650a0a01843ef800d0ed21c943ec878b05ca08740aa829f128a01d418c89ae80eb181c00d8ad91362096c3698c248047018c003804f004601b43ed82fd0b4d01b600d845f029e01ae2818c2c80c7001c027805700ca018c16787df0846235c3da40638fbe1104303858d0f8e15a4282801b08462b6414c825b184a0a2c23184ef0aba156c1be84a500ea110c14d86b30d6e2a6434e8c230b7a24dc3df4061840a06842ad405780461eda02ac21d13bd013e3b78023000e006c22087b7001a013c41f870e809f02240478000809b18042ee80548093013432140458ad201b2021c00103ba26ec4fb81f513c9008e01182a9056a006c220800113ca077402289bb010e2742011c01b004600e617e831e8053006c0a281e5129e01ec2668c310875008e01c8023000e012402b802905ca029402787d9028a010a02bc5db00362e5405f89e50ad20b3c0908bbd0c85012601c8023084601841678049012e013c0a2804300ad013e211804f0d621ee2027c7d9009e1dd2024c423000e008c01c8061059e006c5ca8b9d0ad21c94024864280c3031405f805f8e2601ac39240398046006c13982f9019a02fc01c802980be051401480578bb6108c3ec82ed0092180c02b405f8bb6018402ac4230fb21dd417680628047006c220802305fa130c02f807d000227dc4e881dd0401008e003801b004601540458423012e0b9405a80a50ed20a7c3ec40a5972e1ed204bc78b12a21e1a045c0b7003611044f9800100ce077426489bb0b9627f42b4817d0c861fe40248768810b1b4c04b40718bb602145bf40558046006c21f8b9d0e4a1c3c3898b6902aa0f9413140238882001c011801b05f20c7401c827300aa1fa435986b50d0229d4543806107de006c2118a79088a0136026856901d201b611d80b280c31fa435a8a8714ea1acc340842316be22a407282ed0ef101564d087d8807301c43924023803606cc01c8054800f001c00d802305320aa43c282e50169008e030802305fa202c00d800700460bf461b805f0f0901860368007003602dc3b9806113c901b6003806d0552008c3c282fd003630da036c023000e006c38f812b1285017e17e806d109a256202bcc150bb6) (ReplayFast.packedGroup 6 0x18c375402780060b2400a800f003e002c0978adf004e00a42828b03008617dc03385690e8e00ac5fd8768805708743d089df11ea064c41387b8805300a439e8763008a1da2014c21d13be00a44f684ad0b661d345fc87d4805322dc21c86a903b213642d7816f02f60fe44cd804111e9009e216870d0e4a1c3c588859507861abc32888890e2a12c441385690c0e1c7c26c8068803f003c008c0190006005417c8ad8801f002c008800f003e04bc3a0401f801e00640038782801f007c0138003001604bc0074027801604d401380070f95009e00581350022009c00f8003002a00c401585050066001c3b08145129e00a403a4031801604d400182c9002a14dc00387cf109e0194547851900a61c1c31a86d7028a0504025402b800e1f22013c70d0043001c38e401f8022000c33e874680231dfc3da811100060b2400a8011003b0c2418f4019826a002a008c00b00060b2400a80a90bc60b3c5e5842d011a21042b4850709fe02e42bd87af08d20fac00f8a7b006a015c3ae400f802a0c2456c400b8fee000a004c16d019e20ca001c015007600840018009006201442ff880b05f60182004c0030076005401880bd025e202c1848145002a2e3400780d1188600fa001c01d00760054018800b1016002400183a907e610ac380805f15ee0e4c36c828906b5000e00d8019028a009c00185910021002601d800b0036202c0188145002a002402c8026801700c401d802b009e1c0402f80f3001500ae027802b00610186391806d0fb500c6010803080a30144097806a802300440de88e080b300ec0a28591108a0a2a016c145002a02ac037801101ea232c0168a31129d009e055809d01ea0a1c1428283004e016202fc701085605140288af70246156412b402b807600260a28008801710ac1f98145002a03441ec858f0016215c015843a807f00542d086c705762e22007c00b001e00542d0803f0d8d013e01d8145002a013c409807718861b1c5c48027099a00ec0a2801500fe212c42280d6801310ac1f9805100be0024030405f8856014421c812300be0de203acb81148d01c62ed8145003600544a781e5010606b444b8c150ad2190404e868110b5008601d8145002a202c167807101d20082038c647124608ec2b4809c8043025405585690476008201cc0150036112401c813480df02ac073809c80b7005441d403b80761d72029c0070ec100ee00d80a3007501162ca8626807700ec029812f002a016c392870d0e461a943ee80e90dea2bd4022864280b7016c01d8053025e0bec5fe870c80b7014c00a80a300b61c4a029c053000e279410e871c80cb1f24032878280db1f4c566875080d70be41904065853e055437482f30d962ecc382405b80a210e40aa89f31376231414f816107f61c8201ec7cf007a1f3202ac0490f95013600a8326807b10a4038403596ba2eec5bd402f8b2e2c4a00cc45f028e01aa00ac2b5056e1d7400a801917421ebc3da813100a20a6401a842d001a021c0178a2b059e0fac3dc87b30d321e7201ac2a905321edc3bf85970dcd00be0068131169a2bbc1ab83cd085a0aa402884390bc602340a8884104b602040b980d503c5006615b802f0ec200bc3e5802f002a006400682a9053200d43e484ad0bba1e0c1748ad70b7e1c141e18098806b00bc01a87ce805f00d400382b7005e00d401e80e3009900f600a8019006a003400382a9007a1d045a1878a807b108c358805a806b00d40098761056e00d400980190126005400682c910ca1f2403287ca806b008c00cc04900321d82018c0490f990066024801b05521e0c0aa8088802b0ad400a801905521d5a00cc2b50032005401880510532031c3b44031803211440288015053201e439e4019802a006401a8049059200c401ac761055e1e0a00cc015003200d415a8760806b0b2401a82730026001c217886f026a0c243494035802a0ad415482b70ec61c3c3b087570eca001c1f786130e7900c60038240805f1da45a1873c8033005415a876700aa1d8200ac019059200bc0368019005e00c401a842d056e05ac03787d1046a01d43a7812f16b62bbc60c8357158a1e9c00a803c80eb0adc15480d30f0d01be15480750f0a0bb40374075885a05ac174806f01a61d340978b5b15de30641ab8ac50f4a12c4434406f846a022a01ac031003200bc15b82a905321c7c3898721095a17741748ad70b7e1c241f2865316b628443864031803200bc0378035085a0adc0b587d90faa12b403a8753025e2d6c5778c1906ae2b1401887aa80eb0adc3ec82a9183a1e2c14c867880df00d4392406d8a0a02ec19a8606807b12bc4794035885a0adc154816b012605440468c1904b61002017c019005e181c2c680130f6100be01782b7055205ac14c8c230f62001c5a180750e9d00be00c82c9006a0adc15482990fb21f543e78725005e1e2a01ac2b7055205ac33e85e3012621940a880b9002601f44a2803512ce125c529803d095a24a43f6809b0e6d010e58185050196048a017c59707de12b4376843280330adc1548019008600bc10e806e805f0a6401783190dc601ea017c71300a20a6417289e1012201ea00cc2a900860064228875105321e240b587d70b2e00ba00cc04308a2014400c837300da02c42d38319173e2b140c5870d02d61c4c328808502aa24c200cc299011e)) (q (ReplayFast.packedGroup 4 0x2e0018015015d001e00580010026001c2118011001e2d043a740118026008c3ec800f802a0b24403850704f5002e02380010bc602e400940018036000c00a8b9d0092000c02681310f9a0124001804d02620004106801501be003c3e7400180060054005831f05f616840268131000200dc1ed8070800300543ae89f3000227940ee805c801f01cc3818a8f0f91002e3da80090016005418f82cf009200f2005c00900aa016c02480090e9601240048015001605143c180170f99002e02480090eba00bc3c14009800600544f540038006003c0048bf700160074004c0110006003c3ef800b0072000c00782c9002a0c7c184811d0032160440384890816141c27f81d304f62b4c1d1802d027a06841fe800902c50066001800f00322fdc0058019003b04bc001800f059200542bb801c8033008400c400f8016000c0078adf003e04bc013802b0e9e1f64012809b16aa1774357865515c20f2438587d106ce181428280290f7d00ae01387208053145458240278006002c0078adf003e04bc01387b917f61d1a013c003001e007c005812f085a2b7c38687250b2a030c38c88890e2a009c25284ab0e3e14141c98560804f000c00f842d001e2b7c392800b025e1c34164859501861c644448b1107861f7437280270b6e15a4016814507e6) (q (ReplayFast.packedGroup 1 0x400d84d70002006c33b400180021dba004c1bf0411001e0008a488007006c4ff4001800200243d840018006000400680488003000400580070f61) (ReplayFast.packedGroup 0 0x143c7801b000e00044ad800913ca002c0e880028017006c4904007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18276 : (runProg 6 (evenMask 217) (s18276,get4 s18276 0) p18276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h38 h64 h76 h78 h87 h88 h90 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u38 38) u76 76) u102 102)
  have u81 := (R (R (R (R Z4090 u12 12) u38 38) u76 76) u102 102)
  have u33 := (R (R (R (R Z4091 u12 12) u38 38) u76 76) u102 102)
  have u97 := (R (R (R (R Z4092 u12 12) u38 38) u76 76) u102 102)
  have u14 := (R (R (R (R (R Z4913 u12 12) u38 38) u76 76) u78 78) u102 102)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s18276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1159 23),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 Z2299 45),Z3211⟩,⟨⟨(R u65 Z239 65),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1391,(R u113 Z2553 113),Z3589⟩,⟨⟨(R u107 Z551 107),(R (R Z6877 u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1619 u87 87) u93 93),Z2771,Z3881⟩,⟨⟨Z1000,Z7406,Z1000,Z1000⟩,Z2057,(R u90 Z2985 90),(R (R Z4995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5499,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u23 Z1209 23),(R u45 Z2332 45),Z3326⟩,⟨⟨(R u23 Z317 23),Z6388,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1431,(R u113 Z2617 113),Z3684⟩,⟨⟨Z772,(R (R (R Z7008 u30 30) u64 64) u128 128),Z772,Z772⟩,(R Z1674 u128 128),Z2815,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z1031,(R (R Z7452 u64 64) u128 128),Z1031,Z1031⟩,(R Z2098 u102 102),(R u107 Z3031 107),(R (R Z5023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5980,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 Z1283 90),Z2435,Z3451⟩,⟨⟨Z366,(R Z6570 u30 30),Z366,Z366⟩,(R (R u29 (R Z1490 u13 13) 29) u30 30),Z2665,Z3765⟩,⟨⟨(R Z906 u17 17),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1837,Z2853,(R (R Z4925 u12 12) u76 76)⟩,⟨⟨Z1096,(R Z7567 u88 88),Z1096,Z1096⟩,(R u43 Z2213 43),(R Z3078 u64 64),(R (R Z5040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6108 u16 16),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u90 Z1351 90),(R u113 Z2508 113),Z3496⟩,⟨⟨(R Z404 u88 88),Z6779,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u23 Z1581 23),(R u49 Z2688 49),Z3849⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u109 Z1930 109),(R (R Z2892 u88 88) u128 128),(R (R Z4947 u12 12) u76 76)⟩,⟨⟨Z1140,(R (R Z7652 u30 30) u88 88),Z1140,Z1140⟩,(R u107 Z2240 107),(R u45 (R u29 Z3125 29) 45),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5390 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1166 23),(R (R Z7845 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 Z2314 109),Z3252⟩,⟨⟨(R u14 Z261 14),(R Z6304 u88 88),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1403,(R u113 Z2557 113),Z3613⟩,⟨⟨(R u109 Z659 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R Z1624 u87 87) u93 93),(R Z2781 u102 102),Z3885⟩,⟨⟨Z1004,Z7413,Z1004,Z1004⟩,Z2068,Z2989,(R (R Z5000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5688,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1213,(R u45 (R u14 Z2339 14) 45),Z3352⟩,⟨⟨Z341,Z6440,Z341,Z341⟩,(R u90 Z1440 90),Z2642,Z3719⟩,⟨⟨Z776,(R (R Z7056 u16 16) u88 88),Z776,Z776⟩,(R Z1755 u33 33),Z2827,(R (R Z4841 u38 38) u102 102)⟩,⟨⟨(R Z1040 u88 88),Z7480,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3041 107),(R (R Z5027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u90 Z1335 90),(R (R Z2460 u16 16) u64 64),Z3458⟩,⟨⟨Z380,Z6616,Z380,Z380⟩,Z1560,Z2671,Z3795⟩,⟨⟨(R u90 Z923 90),(R Z7317 u16 16),(R u90 Z923 90),(R u90 Z923 90)⟩,Z1858,(R Z2862 u64 64),(R (R Z4930 u12 12) u76 76)⟩,⟨⟨Z1102,(R Z7574 u88 88),Z1102,Z1102⟩,(R u43 Z2224 43),(R Z3099 u128 128),(R (R Z5047 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z6136 u30 30),(R Z193 u76 76),(R Z193 u76 76)⟩,(R u90 Z1355 90),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3546⟩,⟨⟨Z459,(R (R Z6792 u64 64) u128 128),Z459,Z459⟩,(R u29 Z1585 29),(R u113 Z2713 113),Z3860⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7340 u16 16) u88 88),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2021,Z2946,(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2244 43),(R u109 Z3143 109),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5398,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1172 23),(R u109 Z2319 109),(R Z3262 u128 128)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z6340,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1409,(R u49 Z2579 49),Z3617⟩,⟨⟨Z724,Z6942,Z724,Z724⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z2785 u102 102),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1008,(R Z7423 u88 88),Z1008,Z1008⟩,Z2082,Z2993,(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5792 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,(R u45 (R u43 Z2383 43) 45),Z3375⟩,⟨⟨(R Z350 u87 87),(R Z6464 u88 88),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1446,Z2648,Z3756⟩,⟨⟨Z823,(R Z7086 u30 30),Z823,Z823⟩,(R (R Z1780 u97 97) u102 102),(R Z2837 u87 87),(R (R Z4876 u38 38) u102 102)⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z7504 u88 88),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,Z2175,Z3052,(R (R (R (R Z5031 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z164,(R Z6040 u16 16),Z164,Z164⟩,(R u90 Z1340 90),(R Z2484 u128 128),Z3464⟩,⟨⟨Z388,Z6692,Z388,Z388⟩,(R u29 Z1573 29),Z2675,Z3813⟩,⟨⟨(R Z932 u81 81),(R Z7322 u16 16),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1876,(R Z2866 u64 64),(R (R Z4935 u12 12) u76 76)⟩,⟨⟨Z1111,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1111,Z1111⟩,(R u107 Z2228 107),(R Z3103 u128 128),(R (R Z5051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6160,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u90 Z1359 90),(R u49 Z2528 49),Z3560⟩,⟨⟨(R u90 Z495 90),(R (R Z6820 u30 30) u88 88),(R u90 Z495 90),(R u90 Z495 90)⟩,(R u23 Z1589 23),(R u113 Z2725 113),Z3866⟩,⟨⟨Z992,(R (R Z7366 u16 16) u30 30),Z992,Z992⟩,Z2041,Z2958,(R (R Z4961 u12 12) u76 76)⟩,⟨⟨(R u23 Z1151 23),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u43 Z2250 43),(R (R Z3182 u30 30) u64 64),Z5307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5409,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u23 Z1205 23),(R u109 Z2326 109),Z3322⟩,⟨⟨Z300,Z6364,Z300,Z300⟩,Z1413,(R u113 Z2605 113),Z3637⟩,⟨⟨Z753,(R (R Z6973 u30 30) u88 88),Z753,Z753⟩,Z1657,(R u23 Z2796 23),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1019,(R Z7429 u88 88),Z1019,Z1019⟩,Z2092,(R u43 Z3011 43),(R (R Z5019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5956,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1227,(R u109 (R u107 Z2409 107) 109),Z3415⟩,⟨⟨Z354,(R (R (R Z6492 u64 64) u88 88) u128 128),Z354,Z354⟩,(R u90 Z1454 90),Z2659,Z3761⟩,⟨⟨(R Z827 u78 78),(R Z7175 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,(R u43 Z1792 43),Z2841,Z4899⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7536 u30 30),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2204,(R Z3074 u64 64),(R (R (R (R Z5035 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z173,Z6070,Z173,Z173⟩,(R u90 Z1346 90),(R u49 Z2496 49),Z3489⟩,⟨⟨Z397,(R (R Z6767 u16 16) u88 88),Z397,Z397⟩,(R u23 Z1577 23),Z2679,Z3830⟩,⟨⟨(R u23 Z954 23),(R Z7326 u16 16),(R u23 Z954 23),(R u23 Z954 23)⟩,Z1882,Z2878,(R (R Z4942 u12 12) u76 76)⟩,⟨⟨Z1129,(R (R Z7629 u64 64) u128 128),Z1129,Z1129⟩,(R u107 Z2236 107),(R u45 Z3113 45),(R (R Z5055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6244 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1381,(R u113 Z2549 113),Z3575⟩,⟨⟨(R u43 Z525 43),(R Z6848 u30 30),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1604,Z2749,Z3875⟩,⟨⟨Z996,(R (R (R Z7391 u16 16) u64 64) u128 128),Z996,Z996⟩,Z2047,(R u90 Z2976 90),(R (R Z4965 u12 12) u76 76)⟩,⟨⟨(R u23 Z1155 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2273 107),(R Z3207 u128 128),Z5362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5381,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z1160 23),(R (R Z7811 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 Z2300 45),(R Z3234 u64 64)⟩,⟨⟨Z247,Z6293,Z247,Z247⟩,Z1397,(R u113 Z2554 113),Z3591⟩,⟨⟨(R u107 Z557 107),(R Z6919 u16 16),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1621 u93 93),Z2773,Z3882⟩,⟨⟨Z1001,Z7408,Z1001,Z1001⟩,Z2058,Z2986,(R (R Z4997 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5503,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u23 Z1210 23),(R u45 (R u14 Z2333 14) 45),Z3327⟩,⟨⟨(R u23 Z320 23),(R (R Z6400 u64 64) u128 128),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1434 u12 12) u26 26),Z2626,Z3688⟩,⟨⟨Z773,(R (R Z7033 u64 64) u128 128),Z773,Z773⟩,(R (R Z1675 u88 88) u128 128),Z2816,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z1036 u88 88),(R Z7457 u30 30),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2099 u102 102),(R u107 Z3033 107),(R (R Z5024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5984 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1284 90),(R Z2457 u16 16),Z3452⟩,⟨⟨Z369,(R Z6592 u30 30),Z369,Z369⟩,(R (R u29 (R Z1491 u13 13) 29) u30 30),Z2667,Z3769⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R Z7307 u16 16),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1849,Z2856,(R (R Z4927 u12 12) u76 76)⟩,⟨⟨Z1098,(R Z7568 u88 88),Z1098,Z1098⟩,(R u43 Z2214 43),Z3093,(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨Z190,Z6116,Z190,Z190⟩,(R u90 Z1352 90),(R u113 Z2511 113),Z3498⟩,⟨⟨(R Z405 u88 88),(R Z6781 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1582,(R u49 Z2700 49),Z3854⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (R Z7334 u16 16) u30 30) u88 88),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R (R Z1939 u97 97) u102 102),(R u49 Z2902 49),(R (R Z4948 u12 12) u76 76)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7656 u30 30) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2241 107),(R u109 Z3134 109),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5392 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1167 23),(R (R Z7851 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 Z2315 109),(R Z3258 u128 128)⟩,⟨⟨(R u14 Z264 14),Z6312,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1404,(R u113 Z2558 113),Z3614⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z6933,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1625,Z2782,Z3886⟩,⟨⟨Z1005,(R Z7414 u30 30),Z1005,Z1005⟩,Z2069,(R u90 Z2990 90),(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5700,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,(R u109 Z2356 109),Z3353⟩,⟨⟨(R Z347 u87 87),(R (R Z6448 u64 64) u128 128),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u90 Z1441 90),Z2645,Z3724⟩,⟨⟨Z811,(R (R Z7059 u16 16) u30 30),Z811,Z811⟩,(R (R Z1756 u33 33) u38 38),Z2830,(R (R Z4860 u38 38) u102 102)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7485 u64 64) u128 128),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3042 107),(R (R Z5028 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z6012,Z141,Z141⟩,(R u90 Z1336 90),Z2479,Z3460⟩,⟨⟨Z381,Z6620,Z381,Z381⟩,(R u90 Z1563 90),Z2672,Z3799⟩,⟨⟨(R u90 Z924 90),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u90 Z924 90),(R u90 Z924 90)⟩,Z1861,Z2863,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨Z1105,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1105,Z1105⟩,(R u43 Z2225 43),(R Z3100 u128 128),(R (R Z5048 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,Z6140,Z194,Z194⟩,(R u90 Z1356 90),(R u49 Z2523 49),Z3547⟩,⟨⟨(R u14 Z466 14),(R Z6794 u88 88),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u29 (R u23 Z1586 23) 29),(R u113 Z2714 113),Z3861⟩,⟨⟨Z989,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z989,Z989⟩,Z2025,Z2947,(R (R Z4954 u12 12) u76 76)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z7672 u64 64) u88 88) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2245 43),(R u109 Z3145 109),Z5276⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5399,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u23 Z1202 23),(R u109 Z2320 109),Z3263⟩,⟨⟨(R Z296 u102 102),(R (R Z6348 u64 64) u128 128),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1410,(R u113 Z2602 113),Z3618⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z6959 u88 88),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R (R Z1650 u16 16) u64 64),(R Z2786 u102 102),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1009,(R Z7424 u88 88),Z1009,Z1009⟩,Z2083,Z2999,(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5828 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1219,(R u45 (R u43 Z2393 43) 45),Z3378⟩,⟨⟨(R Z351 u87 87),(R Z6476 u88 88),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1448,Z2651,Z3758⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z7109 u30 30) u88 88),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,(R Z1781 u97 97),(R Z2838 u87 87),(R (R Z4879 u38 38) u102 102)⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z7507 u88 88),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,Z2178,Z3061,(R (R (R (R Z5032 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6048,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u90 Z1341 90),(R Z2485 u128 128),Z3465⟩,⟨⟨Z390,(R (R Z6700 u64 64) u128 128),Z390,Z390⟩,(R u29 (R u23 Z1574 23) 29),Z2676,Z3817⟩,⟨⟨Z936,(R (R Z7323 u16 16) u30 30),Z936,Z936⟩,Z1877,Z2867,(R (R Z4936 u12 12) u76 76)⟩,⟨⟨Z1114,Z7608,Z1114,Z1114⟩,(R u107 Z2229 107),(R Z3104 u128 128),(R (R Z5052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6168 u64 64) u128 128),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1360,(R u49 Z2529 49),Z3561⟩,⟨⟨(R u90 Z505 90),(R Z6824 u88 88),(R u90 Z505 90),(R u90 Z505 90)⟩,(R u23 Z1590 23),(R u113 Z2726 113),Z3868⟩,⟨⟨Z993,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z993,Z993⟩,Z2043,Z2963,(R (R Z4962 u12 12) u76 76)⟩,⟨⟨(R u23 Z1152 23),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u107 Z2269 107),Z3201,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5415,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u23 Z1206 23),(R u109 Z2327 109),Z3323⟩,⟨⟨(R u23 Z308 23),(R Z6368 u30 30),(R u23 Z308 23),(R u23 Z308 23)⟩,Z1418,(R u113 Z2613 113),Z3654⟩,⟨⟨Z756,(R Z6974 u88 88),Z756,Z756⟩,Z1663,(R u23 Z2797 23),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R (R Z7433 u64 64) u88 88) u128 128),Z1023,Z1023⟩,Z2093,(R u43 Z3016 43),(R (R Z5020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5960,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1254,(R u109 (R u107 Z2419 107) 109),Z3417⟩,⟨⟨Z356,Z6504,Z356,Z356⟩,Z1457,Z2661,Z3762⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,(R u43 Z1804 43),Z2844,Z4900⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,Z2205,(R Z3075 u64 64),(R (R Z5037 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,Z6072,Z179,Z179⟩,(R u90 Z1348 90),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3491⟩,⟨⟨(R Z400 u88 88),(R (R Z6770 u16 16) u30 30),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1578,Z2680,Z3831⟩,⟨⟨(R Z960 u17 17),(R Z7327 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1885,(R (R Z2888 u88 88) u128 128),(R (R Z4943 u12 12) u76 76)⟩,⟨⟨Z1130,(R Z7639 u88 88),Z1130,Z1130⟩,(R u107 Z2237 107),(R u45 (R u29 Z3115 29) 45),(R (R Z5056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6248 u16 16) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1382,(R u113 Z2550 113),Z3581⟩,⟨⟨(R u43 Z530 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1605,(R Z2757 u38 38),Z3878⟩,⟨⟨Z997,(R (R (R Z7394 u16 16) u64 64) u128 128),Z997,Z997⟩,Z2048,(R u90 Z2979 90),(R (R Z4992 u12 12) u76 76)⟩,⟨⟨(R u23 Z1156 23),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u107 Z2274 107),(R Z3208 u128 128),(R (R Z5374 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5382 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u23 Z1162 23),(R (R Z7831 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u45 (R Z2312 u13 13) 45),(R Z3235 u64 64)⟩,⟨⟨(R u14 Z249 14),Z6296,(R u14 Z249 14),(R u14 Z249 14)⟩,Z1398,(R u113 Z2555 113),Z3595⟩,⟨⟨(R u107 Z558 107),(R (R Z6920 u16 16) u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1622 u87 87) u93 93),Z2775,Z3883⟩,⟨⟨Z1002,(R Z7411 u88 88),Z1002,Z1002⟩,Z2066,(R u90 Z2987 90),(R (R Z4998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5505,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u23 Z1211 23),(R u45 Z2335 45),Z3328⟩,⟨⟨Z328,(R Z6404 u88 88),Z328,Z328⟩,(R (R Z1437 u12 12) u26 26),Z2628,Z3710⟩,⟨⟨Z774,(R Z7054 u16 16),Z774,Z774⟩,(R (R Z1676 u88 88) u128 128),Z2818,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z2101 u102 102),(R u107 Z3035 107),(R (R Z5025 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5992,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1306 u81 81) u93 93),(R (R Z2458 u16 16) u64 64),Z3454⟩,⟨⟨Z372,(R (R (R Z6598 u30 30) u64 64) u128 128),Z372,Z372⟩,(R u90 Z1556 90),Z2668,Z3773⟩,⟨⟨(R u90 Z920 90),(R (R Z7308 u16 16) u88 88),(R u90 Z920 90),(R u90 Z920 90)⟩,Z1853,Z2859,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨Z1099,(R (R Z7569 u30 30) u88 88),Z1099,Z1099⟩,(R u43 Z2221 43),Z3094,(R (R Z5042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6120,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u90 Z1353 90),(R u113 Z2512 113),Z3536⟩,⟨⟨(R u1 Z414 1),Z6788,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u29 (R u23 Z1583 23) 29),(R u113 Z2708 113),Z3858⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7335 u16 16) u88 88),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2018,(R u113 Z2928 113),(R (R Z4949 u12 12) u76 76)⟩,⟨⟨(R Z1143 u88 88),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2242,(R u109 Z3137 109),Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5393 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1168 23),(R (R Z7852 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 Z2316 109),(R Z3260 u128 128)⟩,⟨⟨(R Z270 u38 38),Z6320,(R Z270 u38 38),(R Z270 u38 38)⟩,Z1407,Z2575,Z3615⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z6934 u88 88),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,(R (R Z1646 u16 16) u30 30),(R Z2783 u102 102),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z1006,Z7415,Z1006,Z1006⟩,Z2080,(R u90 Z2991 90),(R (R Z5012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5764 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1216,(R u109 Z2358 109),Z3357⟩,⟨⟨Z348,(R Z6456 u88 88),Z348,Z348⟩,(R u90 Z1443 90),Z2646,Z3733⟩,⟨⟨Z812,(R Z7065 u16 16),Z812,Z812⟩,(R (R Z1778 u97 97) u102 102),(R Z2835 u87 87),Z4864⟩,⟨⟨Z1042,(R Z7489 u88 88),Z1042,Z1042⟩,Z2155,(R u107 Z3044 107),(R (R (R (R Z5029 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z160,Z6020,Z160,Z160⟩,(R u90 Z1337 90),(R Z2482 u128 128),Z3462⟩,⟨⟨Z383,Z6624,Z383,Z383⟩,(R (R Z1569 u78 78) u93 93),Z2673,Z3800⟩,⟨⟨(R u90 Z926 90),(R (R Z7320 u16 16) u88 88),(R u90 Z926 90),(R u90 Z926 90)⟩,Z1866,(R Z2864 u64 64),(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z1107,Z7584,Z1107,Z1107⟩,(R u107 Z2226 107),(R Z3101 u128 128),(R (R Z5049 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6148,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u90 Z1357 90),(R u49 Z2526 49),Z3550⟩,⟨⟨(R u14 Z477 14),Z6801,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u29 (R u23 Z1587 23) 29),(R u113 Z2719 113),Z3863⟩,⟨⟨Z990,(R (R Z7344 u16 16) u30 30),Z990,Z990⟩,Z2029,Z2952,(R (R Z4956 u12 12) u76 76)⟩,⟨⟨(R u23 Z1149 23),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u43 Z2247 43),Z3158,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5400,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u23 Z1203 23),(R u109 Z2323 109),Z3317⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z6352,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,Z1411,(R u113 Z2603 113),Z3619⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z6962 u30 30),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2787,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z1017,(R (R Z7425 u30 30) u88 88),Z1017,Z1017⟩,Z2084,(R u43 Z3005 43),(R (R Z5017 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5830 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,(R u45 (R u43 Z2394 43) 45),Z3395⟩,⟨⟨(R Z352 u87 87),(R Z6484 u88 88),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u90 Z1450 90),Z2653,Z3759⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,(R (R Z1782 u97 97) u102 102),(R Z2839 u87 87),Z4894⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,Z2202,Z3067,(R (R (R (R Z5033 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6052,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u90 Z1344 90),(R Z2486 u128 128),Z3467⟩,⟨⟨Z392,(R (R Z6708 u64 64) u128 128),Z392,Z392⟩,(R u29 Z1575 29),Z2677,Z3823⟩,⟨⟨(R u23 Z941 23),(R Z7324 u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1879,Z2869,(R (R Z4937 u12 12) u76 76)⟩,⟨⟨Z1127,(R (R Z7611 u64 64) u128 128),Z1127,Z1127⟩,(R u107 Z2230 107),Z3105,(R (R Z5053 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6204,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1361,(R u49 Z2530 49),Z3572⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z6828 u64 64) u88 88) u128 128),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1591,Z2731,Z3873⟩,⟨⟨Z994,(R (R (R Z7376 u16 16) u64 64) u128 128),Z994,Z994⟩,Z2044,(R Z2970 u26 26),(R (R Z4963 u12 12) u76 76)⟩,⟨⟨(R u23 Z1153 23),(R (R Z7747 u64 64) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u107 Z2270 107),(R Z3205 u128 128),Z5356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5417,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u23 Z1207 23),(R u109 Z2328 109),Z3324⟩,⟨⟨Z309,Z6369,Z309,Z309⟩,Z1420,(R u113 Z2614 113),Z3665⟩,⟨⟨Z758,Z6993,Z758,Z758⟩,(R Z1672 u88 88),(R u23 Z2802 23),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1024,Z7440,Z1024,Z1024⟩,Z2094,(R u43 Z3018 43),(R (R (R (R Z5021 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5972,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1266 29),(R u109 (R u107 Z2420 107) 109),Z3418⟩,⟨⟨Z359,Z6540,Z359,Z359⟩,(R u29 Z1477 29),Z2662,Z3763⟩,⟨⟨Z883,(R (R (R Z7237 u64 64) u88 88) u128 128),Z883,Z883⟩,(R u107 Z1815 107),Z2847,(R (R Z4921 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z7556 u64 64) u128 128),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,Z2206,Z3076,(R (R Z5038 u12 12) u76 76)⟩⟩,⟨⟨⟨Z186,Z6092,Z186,Z186⟩,(R u90 Z1349 90),(R u113 Z2506 113),Z3493⟩,⟨⟨(R Z402 u88 88),(R Z6774 u16 16),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1579,(R u49 Z2682 49),Z3832⟩,⟨⟨Z970,(R Z7328 u16 16),Z970,Z970⟩,Z1888,(R (R Z2890 u88 88) u128 128),(R (R (R (R Z4944 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z1131,(R Z7648 u88 88),Z1131,Z1131⟩,(R u107 Z2238 107),(R u45 (R u29 Z3121 29) 45),Z5198⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6264 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1385,(R u113 Z2551 113),Z3583⟩,⟨⟨(R u43 Z531 43),(R (R Z6862 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1608,Z2762,Z3879⟩,⟨⟨Z998,(R (R (R Z7397 u16 16) u64 64) u128 128),Z998,Z998⟩,Z2049,Z2983,(R (R Z4993 u12 12) u76 76)⟩,⟨⟨(R u23 Z1157 23),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u107 Z2276 107),Z3209,Z5377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5383,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1164 23),(R (R Z7841 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2313 109),(R Z3236 u64 64)⟩,⟨⟨(R u14 Z255 14),Z6300,(R u14 Z255 14),(R u14 Z255 14)⟩,Z1399,(R u113 Z2556 113),Z3596⟩,⟨⟨(R u109 Z657 109),(R Z6928 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1623 u87 87),Z2778,Z3884⟩,⟨⟨Z1003,Z7412,Z1003,Z1003⟩,Z2067,(R u90 Z2988 90),(R (R Z4999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5671,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1212,(R u45 (R u14 Z2336 14) 45),Z3351⟩,⟨⟨Z335,Z6420,Z335,Z335⟩,(R (R Z1439 u12 12) u26 26),Z2636,Z3716⟩,⟨⟨Z775,(R Z7055 u16 16),Z775,Z775⟩,(R (R Z1677 u88 88) u128 128),Z2821,(R (R Z4791 u38 38) u102 102)⟩,⟨⟨(R Z1038 u88 88),Z7464,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3037 107),(R (R Z5026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5996 u30 30),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u90 Z1334 90),(R (R Z2459 u16 16) u64 64),Z3456⟩,⟨⟨(R Z379 u16 16),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u90 Z1558 90),Z2669,Z3793⟩,⟨⟨Z922,(R (R Z7311 u16 16) u30 30),Z922,Z922⟩,Z1856,(R Z2861 u64 64),(R (R (R (R Z4929 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z1101,(R Z7570 u88 88),Z1101,Z1101⟩,(R u43 Z2223 43),Z3098,(R (R Z5044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z6124 u88 88),(R Z192 u76 76),(R Z192 u76 76)⟩,(R u90 Z1354 90),(R u113 Z2515 113),Z3540⟩,⟨⟨(R u65 Z440 65),Z6790,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1584 29),(R u113 Z2712 113),Z3859⟩,⟨⟨(R Z986 u81 81),(R (R Z7338 u16 16) u88 88),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2020,Z2942,(R (R Z4950 u12 12) u76 76)⟩,⟨⟨(R Z1144 u88 88),(R Z7663 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2243 43),(R u109 Z3139 109),Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5394 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1170 23),(R u109 Z2317 109),(R Z3261 u128 128)⟩,⟨⟨(R Z294 u78 78),Z6332,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1408,(R u49 Z2576 49),Z3616⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z6937 u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2784 u102 102),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z1007,Z7419,Z1007,Z1007⟩,Z2081,(R u90 Z2992 90),(R (R (R (R Z5013 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5791 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1217,(R u109 Z2361 109),Z3373⟩,⟨⟨(R Z349 u87 87),(R (R Z6460 u30 30) u88 88),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1444,Z2647,Z3735⟩,⟨⟨Z813,(R (R (R Z7067 u16 16) u64 64) u128 128),Z813,Z813⟩,(R (R Z1779 u97 97) u102 102),(R Z2836 u87 87),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z7502 u88 88),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,Z2169,(R u107 Z3045 107),(R (R (R (R Z5030 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6032,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u90 Z1338 90),Z2483,Z3463⟩,⟨⟨Z384,(R (R Z6628 u64 64) u128 128),Z384,Z384⟩,Z1572,Z2674,Z3810⟩,⟨⟨(R u90 Z927 90),(R Z7321 u16 16),(R u90 Z927 90),(R u90 Z927 90)⟩,Z1875,(R Z2865 u64 64),(R (R Z4934 u12 12) u76 76)⟩,⟨⟨Z1108,Z7593,Z1108,Z1108⟩,(R u107 Z2227 107),Z3102,(R (R Z5050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6156,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u90 Z1358 90),(R u49 Z2527 49),Z3553⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z6803,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,(R u29 Z1588 29),(R u113 Z2720 113),Z3864⟩,⟨⟨Z991,(R (R Z7362 u16 16) u30 30),Z991,Z991⟩,Z2032,Z2957,(R (R (R (R Z4958 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u23 Z1150 23),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u43 Z2248 43),(R (R Z3181 u30 30) u64 64),Z5306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5408,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u23 Z1204 23),(R u109 Z2325 109),Z3319⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z6356 u88 88),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,Z1412,(R u113 Z2604 113),Z3620⟩,⟨⟨(R Z749 u16 16),Z6967,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1654,Z2795,(R (R (R (R Z4743 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨Z1018,(R Z7426 u88 88),Z1018,Z1018⟩,Z2085,(R u43 Z3009 43),(R (R Z5018 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z5853,Z88,Z88⟩,Z1221,(R u45 (R u43 Z2395 43) 45),Z3412⟩,⟨⟨Z353,(R (R (R Z6490 u64 64) u88 88) u128 128),Z353,Z353⟩,(R u90 Z1452 90),Z2654,Z3760⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z7162 u64 64) u128 128),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,(R u43 Z1789 43),Z2840,Z4895⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R Z7531 u30 30),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,Z2203,(R Z3073 u64 64),(R (R (R (R Z5034 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z6056 u88 88),(R Z167 u12 12),(R Z167 u12 12)⟩,(R u90 Z1345 90),(R u49 Z2490 49),Z3488⟩,⟨⟨Z394,(R Z6766 u16 16),Z394,Z394⟩,(R u29 Z1576 29),Z2678,Z3829⟩,⟨⟨Z944,(R Z7325 u16 16),Z944,Z944⟩,Z1880,Z2872,(R (R Z4940 u12 12) u76 76)⟩,⟨⟨Z1128,(R (R Z7626 u64 64) u128 128),Z1128,Z1128⟩,(R u107 Z2235 107),(R u45 Z3108 45),(R (R Z5054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6240 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1362,(R u49 Z2531 49),Z3574⟩,⟨⟨Z512,(R (R Z6847 u64 64) u128 128),Z512,Z512⟩,(R u23 Z1592 23),Z2734,Z3874⟩,⟨⟨Z995,(R (R (R Z7382 u16 16) u64 64) u128 128),Z995,Z995⟩,Z2046,Z2973,(R (R Z4964 u12 12) u76 76)⟩,⟨⟨(R u23 Z1154 23),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2271 107),(R Z3206 u128 128),Z5358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5494,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u23 Z1208 23),(R u45 Z2330 45),Z3325⟩,⟨⟨(R u23 Z314 23),Z6372,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1422,(R u113 Z2616 113),Z3670⟩,⟨⟨Z764,(R Z7005 u30 30),Z764,Z764⟩,(R (R Z1673 u88 88) u128 128),(R u23 Z2807 23),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1025,Z7449,Z1025,Z1025⟩,Z2095,(R u107 Z3028 107),(R (R Z5022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5976,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1278 u17 17) u26 26),(R u109 (R u107 Z2421 107) 109),Z3420⟩,⟨⟨Z365,Z6552,Z365,Z365⟩,(R (R u29 (R Z1489 u13 13) 29) u30 30),Z2663,Z3764⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R Z7294 u16 16),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,(R Z1833 u97 97),Z2850,(R (R Z4922 u12 12) u76 76)⟩,⟨⟨Z1095,Z7558,Z1095,Z1095⟩,(R u43 Z2210 43),(R Z3077 u64 64),(R (R Z5039 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z6100 u64 64) u128 128),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u90 Z1350 90),(R u113 Z2507 113),Z3495⟩,⟨⟨(R Z403 u88 88),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z403 u88 88),(R Z403 u88 88)⟩,(R u23 Z1580 23),(R u49 Z2687 49),Z3847⟩,⟨⟨Z971,(R Z7330 u16 16),Z971,Z971⟩,(R (R Z1913 u33 33) u38 38),(R (R Z2891 u88 88) u128 128),(R (R Z4945 u12 12) u76 76)⟩,⟨⟨Z1138,(R (R (R Z7651 u64 64) u88 88) u128 128),Z1138,Z1138⟩,(R u107 Z2239 107),(R u45 (R u29 Z3124 29) 45),(R (R Z5200 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6284 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1388,(R u113 Z2552 113),Z3585⟩,⟨⟨(R u43 Z532 43),Z6875,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1617,Z2769,Z3880⟩,⟨⟨Z999,(R Z7399 u88 88),Z999,Z999⟩,Z2054,Z2984,(R (R (R (R Z4994 u12 12) u38 38) u76 76) u102 102)⟩,⟨⟨(R u23 Z1158 23),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R Z2294 u76 76),(R Z3210 u128 128),Z5378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18276 ok18276)
