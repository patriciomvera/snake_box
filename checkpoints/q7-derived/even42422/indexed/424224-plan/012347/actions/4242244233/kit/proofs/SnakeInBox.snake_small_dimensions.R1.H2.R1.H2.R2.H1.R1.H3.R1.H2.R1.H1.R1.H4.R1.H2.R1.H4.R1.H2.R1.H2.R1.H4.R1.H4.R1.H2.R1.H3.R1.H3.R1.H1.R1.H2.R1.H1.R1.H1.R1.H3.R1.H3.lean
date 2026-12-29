import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30452 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217375) (lf 3589) (lf 3589)) (node (lf 8141337) (lf 7190139271932952) (lf 8141337) (lf 8141337)) (node (lf 34007775925) (lf 28363481126) (lf 34007775925) (lf 34007775925)) (node (lf 48671) (lf 15965762908202) (lf 48671) (lf 48671))) (node (node (lf 27015844487) (lf 217429) (lf 27015844487) (lf 27015844487)) (node (lf 14105727525) (lf 14595394670620) (lf 14105727525) (lf 14105727525)) (node (lf 102985) (lf 17624990548084) (lf 102985) (lf 102985)) (node (lf 31333388969) (lf 8389848737566780) (lf 31333388969) (lf 31333388969))) (node (node (lf 27821153931) (lf 26219669532) (lf 27821153931) (lf 27821153931)) (node (lf 25681548943) (lf 8883526777761832) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485732934) (lf 12938067861516) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 16271067733)) (node (node (lf 4974933053048890372) (lf 12392629037072) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 16792832795812) (lf 17070915895380) (lf 16792832795812) (lf 16792832795812)) (node (lf 48729) (lf 8174203796737060) (lf 48729) (lf 48729)) (lf 17346914877))) (node (node (node (lf 99979) (lf 207147) (lf 99979) (lf 99979)) (node (lf 10280715587439138) (lf 7473126079240216) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 50163375) (lf 14526160865322) (lf 50163375) (lf 50163375)) (node (lf 117443) (lf 34393321520) (lf 117443) (lf 117443))) (node (node (lf 7048438653193348) (lf 197987) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31182899336) (lf 17340435068958) (lf 31182899336) (lf 31182899336)) (node (lf 31327621829) (lf 7329637663262728) (lf 31327621829) (lf 31327621829)) (lf 62772939)) (node (node (lf 7259957204161670) (lf 17068644167710) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 20897309675536) (lf 17350639286392) (lf 20897309675536) (lf 20897309675536)) (node (lf 10892384841) (lf 6626363338413070) (lf 10892384841) (lf 10892384841)) (lf 33484557013)) (node (node (lf 14430743) (lf 17343115753488) (lf 14430743) (lf 14430743)) (node (lf 25683644055) (lf 17620541702152) (lf 25683644055) (lf 25683644055)) (node (lf 16934037458070) (lf 6626916047021092) (lf 16934037458070) (lf 16934037458070)) (lf 67235054))) (node (node (node (lf 51712645) (lf 201017) (lf 51712645) (lf 51712645)) (node (lf 7394316839) (lf 11979749609500) (lf 7394316839) (lf 7394316839)) (node (lf 101059) (lf 14525089216562) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 13492926050354) (lf 61196997) (lf 61196997))) (node (node (lf 53302923) (lf 203659) (lf 53302923) (lf 53302923)) (node (lf 23264578189) (lf 17068241514526) (lf 23264578189) (lf 23264578189)) (node (lf 28088907) (lf 14311925768200) (lf 28088907) (lf 28088907)) (lf 122479)) (node (node (lf 10876099081) (lf 28505325652) (lf 10876099081) (lf 10876099081)) (node (lf 8202250803) (lf 14044590282804) (lf 8202250803) (lf 8202250803)) (node (lf 28105874065) (lf 8596276678510612) (lf 28105874065) (lf 28105874065)) (lf 65400551)) (node (node (lf 14955017) (lf 17062862796824) (lf 14955017) (lf 14955017)) (node (lf 16255308313) (lf 14523737596942) (lf 16255308313) (lf 16255308313)) (node (lf 65385113) (lf 9020140561659940) (lf 65385113) (lf 65385113)) (lf 201987))) (node (node (node (lf 39657095) (lf 209221) (lf 39657095) (lf 39657095)) (node (lf 15828877659782) (lf 14591904996380) (lf 15828877659782) (lf 15828877659782)) (node (lf 8036632798268098) (lf 14525360274492) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198023) (lf 16793889441848) (lf 61198023) (lf 61198023))) (node (node (lf 23257750149) (lf 13420736819216) (lf 23257750149) (lf 23257750149)) (node (lf 14911036967) (lf 6415535471877160) (lf 14911036967) (lf 14911036967)) (node (lf 11687544482990092) (lf 8388192490790920) (lf 11687544482990092) (lf 11687544482990092)) (lf 33870385)) (node (node (lf 13380115) (lf 23123212304) (lf 13380115) (lf 13380115)) (node (lf 8201194005) (lf 14595422988360) (lf 8201194005) (lf 8201194005)) (node (lf 15725791765) (lf 14313536385044) (lf 15725791765) (lf 15725791765)) (lf 6777925769845846072)) (node (node (lf 16005659) (lf 14591654406168) (lf 16005659) (lf 16005659)) (node (lf 25550738586) (lf 16383594257428) (lf 25550738586) (lf 25550738586)) (node (lf 25475669) (lf 15965226037286) (lf 25475669) (lf 25475669)) (lf 208141)))) (node (node (node (node (lf 34311) (lf 204069) (lf 34311) (lf 34311)) (node (lf 25443865) (lf 8878989144779800) (lf 25443865) (lf 25443865)) (node (lf 21861263498270) (lf 14525354507302) (lf 21861263498270) (lf 21861263498270)) (node (lf 54885) (lf 7331291494119466) (lf 54885) (lf 54885))) (node (node (lf 20573393541) (lf 213335) (lf 20573393541) (lf 20573393541)) (node (lf 7663276553) (lf 17070915889180) (lf 7663276553) (lf 7663276553)) (node (lf 14114132549) (lf 6694669693491208) (lf 14114132549) (lf 14114132549)) (node (lf 33481396905) (lf 9023992073611324) (lf 33481396905) (lf 33481396905))) (node (node (lf 23529857679) (lf 33337176092) (lf 23529857679) (lf 23529857679)) (node (lf 32128196263) (lf 17065829265454) (lf 32128196263) (lf 32128196263)) (node (lf 32132931275) (lf 8597237677450252) (lf 32132931275) (lf 32132931275)) (lf 6705586425683814452)) (node (node (lf 28635900563) (lf 23123247120) (lf 28635900563) (lf 28635900563)) (node (lf 16792832788628) (lf 55361072) (lf 16792832788628) (lf 16792832788628)) (node (lf 36375) (lf 6274522567693348) (lf 36375) (lf 36375)) (lf 13378874296023100))) (node (node (node (lf 3412485) (lf 198961) (lf 3412485) (lf 3412485)) (node (lf 24338846373) (lf 14588955371544) (lf 24338846373) (lf 24338846373)) (node (lf 97967) (lf 16795916888106) (lf 97967) (lf 97967)) (node (lf 124651) (lf 16380497262640) (lf 124651) (lf 124651))) (node (node (lf 71179) (lf 199017) (lf 71179) (lf 71179)) (node (lf 10492233332311050) (lf 7471477617092638) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31325522569) (lf 11425699351560) (lf 31325522569) (lf 31325522569)) (lf 66442925)) (node (node (lf 74257) (lf 26222877742) (lf 74257) (lf 74257)) (node (lf 5516420680164066322) (lf 14044588709934) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040393801) (lf 14312731074574) (lf 13040393801) (lf 13040393801)) (lf 34021427893)) (node (node (lf 40185479) (lf 14587881629712) (lf 40185479) (lf 40185479)) (node (lf 16930540709014) (lf 28356665356) (lf 16930540709014) (lf 16930540709014)) (node (lf 23374361) (lf 8597240898675748) (lf 23374361) (lf 23374361)) (lf 64609470))) (node (node (node (lf 43330181) (lf 205117) (lf 43330181) (lf 43330181)) (node (lf 5299825683971458054) (lf 14591099686940) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11428729413) (lf 15971285258290) (lf 11428729413) (lf 11428729413)) (node (lf 117413) (lf 17616110383154) (lf 117413) (lf 117413))) (node (node (lf 3896777221) (lf 215971) (lf 3896777221) (lf 3896777221)) (node (lf 25412586125) (lf 7473126884546590) (lf 25412586125) (lf 25412586125)) (node (lf 53843595) (lf 12937530994696) (lf 53843595) (lf 53843595)) (lf 62772911)) (node (node (lf 21242377) (lf 10464695169040) (lf 21242377) (lf 21242377)) (node (lf 8201201189) (lf 17343125190708) (lf 8201201189) (lf 8201201189)) (node (lf 28105611408) (lf 7329776712829972) (lf 28105611408) (lf 28105611408)) (lf 126695)) (node (node (lf 20574709896) (lf 7469964983286808) (lf 20574709896) (lf 20574709896)) (node (lf 10985778092986392) (lf 16383592684558) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 42571) (lf 8600951750447140) (lf 42571) (lf 42571)) (lf 209815))) (node (node (node (lf 52252295) (lf 211277) (lf 52252295) (lf 52252295)) (node (lf 6587436581) (lf 17066620905500) (lf 6587436581) (lf 6587436581)) (node (lf 8036632797480068) (lf 16383604743228) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62770855) (lf 16798721298488) (lf 62770855) (lf 62770855))) (node (node (lf 11839114384516) (lf 26212317208) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468059687) (lf 8738116363905064) (lf 8468059687) (lf 8468059687)) (node (lf 53843597) (lf 9023985094289416) (lf 53843597) (lf 53843597)) (lf 25305976184880)) (node (node (lf 39660179) (lf 14587878455312) (lf 39660179) (lf 39660179)) (node (lf 5552520258781471764) (lf 14595959859276) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6128982939130169364) (lf 8175713477752852) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 34559355625)) (node (node (lf 16005645) (lf 6345164579691544) (lf 16005645) (lf 16005645)) (node (lf 16793233949) (lf 14522669618212) (lf 16793233949) (lf 16793233949)) (node (lf 24422989) (lf 6909078489036838) (lf 24422989) (lf 24422989)) (lf 198933)))) (node (node (node (node (lf 69253) (lf 200999) (lf 69253) (lf 69253)) (node (lf 25442833) (lf 14594338760728) (lf 25442833) (lf 25442833)) (node (lf 50691759) (lf 16383598976038) (lf 50691759) (lf 50691759)) (node (lf 58983) (lf 9021515756511274) (lf 58983) (lf 58983))) (node (node (lf 27017941637) (lf 215387) (lf 27017941637) (lf 27017941637)) (node (lf 22726658697) (lf 13216729550878) (lf 22726658697) (lf 22726658697)) (node (lf 5912387943877872708) (lf 6694807132445704) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17073763356840) (lf 8389849811308612) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27824823947) (lf 13423693290526) (lf 27824823947) (lf 27824823947)) (node (lf 16380782793894) (lf 24472764470) (lf 16380782793894) (lf 16380782793894)) (node (lf 32132404879) (lf 7331287467587596) (lf 32132404879) (lf 32132404879)) (lf 33484564181)) (node (node (lf 28635900549) (lf 8878438315219984) (lf 28635900549) (lf 28635900549)) (node (lf 8470687271) (lf 28355616776) (lf 8470687271) (lf 8470687271)) (node (lf 126681) (lf 12254091698212) (lf 126681) (lf 126681)) (lf 67500765))) (node (node (node (lf 9705989) (lf 197939) (lf 9705989) (lf 9705989)) (node (lf 30783394469) (lf 8883524630278168) (lf 30783394469) (lf 30783394469)) (node (lf 50159263) (lf 28369254448) (lf 50159263) (lf 50159263)) (node (lf 30724709) (lf 17618526308400) (lf 30724709) (lf 30724709))) (node (node (lf 37558923) (lf 215409) (lf 37558923) (lf 37558923)) (node (lf 23533541003) (lf 13218608606238) (lf 23533541003) (lf 23533541003)) (node (lf 8177645701663940) (lf 8174200038640648) (lf 8177645701663940) (lf 8177645701663940)) (lf 60136109)) (node (node (lf 10876100109) (lf 27431632972) (lf 10876100109) (lf 10876100109)) (node (lf 47539859) (lf 17343123617838) (lf 47539859) (lf 47539859)) (node (lf 13040392777) (lf 8386818906552334) (lf 13040392777) (lf 13040392777)) (lf 8883537143515316)) (node (node (lf 41758343) (lf 10878086297624) (lf 41758343) (lf 41758343)) (node (lf 7664855577) (lf 15971275296780) (lf 7664855577) (lf 7664855577)) (node (lf 31765065) (lf 14315683868708) (lf 31765065) (lf 31765065)) (lf 33880673))) (node (node (node (lf 69127) (lf 201023) (lf 69127) (lf 69127)) (node (lf 24606232199) (lf 24472742940) (lf 24606232199) (lf 24606232199)) (node (lf 5840189336935760900) (lf 28369254456) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118375) (lf 8598479728314418) (lf 118375) (lf 118375))) (node (node (lf 4830534739116168196) (lf 199555) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 12942525941900) (lf 17063668138014) (lf 12942525941900) (lf 12942525941900)) (node (lf 105037) (lf 16785836371976) (lf 105037) (lf 105037)) (lf 16455422287022)) (node (node (lf 28089589389) (lf 6414020422152208) (lf 28089589389) (lf 28089589389)) (node (lf 15717393957) (lf 17341499883572) (lf 15717393957) (lf 15717393957)) (node (lf 43603) (lf 19878928404) (lf 43603) (lf 43603)) (lf 17345866345)) (node (node (lf 29031214216) (lf 11842338443288) (lf 29031214216) (lf 29031214216)) (node (lf 49637035) (lf 28358762516) (lf 49637035) (lf 49637035)) (node (lf 113363) (lf 22294847526) (lf 113363) (lf 113363)) (lf 200969))) (node (node (node (lf 9808654857) (lf 218445) (lf 9808654857) (lf 9808654857)) (node (lf 7663276583) (lf 26893914140) (lf 7663276583) (lf 7663276583)) (node (lf 19172871) (lf 15971288404030) (lf 19172871) (lf 19172871)) (node (lf 119401) (lf 17624968783928) (lf 119401) (lf 119401))) (node (node (lf 14041895736452) (lf 26222866456) (lf 14041895736452) (lf 14041895736452)) (node (lf 14910510607) (lf 14594342955048) (lf 14910510607) (lf 14910510607)) (node (lf 58041037) (lf 6694807669316620) (lf 58041037) (lf 58041037)) (lf 30729779)) (node (node (lf 7400970914441363) (lf 6414432739015696) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 24340417173) (lf 28504539220) (lf 24340417173) (lf 24340417173)) (node (lf 29718055573) (lf 8600949602963476) (lf 29718055573) (lf 29718055573)) (lf 9024343486091480)) (node (node (lf 5155429569463331854) (lf 7049264343574552) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 21732013664284) (lf 14525353983012) (lf 21732013664284) (lf 21732013664284)) (node (lf 24418845) (lf 8597928361883686) (lf 24418845) (lf 24418845)) (lf 208149)))) (node (node (node (node (lf 71303) (lf 197931) (lf 71303) (lf 71303)) (node (lf 22051) (lf 7261744967225368) (lf 22051) (lf 22051)) (node (lf 50691767) (lf 14523744937002) (lf 50691767) (lf 50691767)) (node (lf 6381115388755739682) (lf 25248690224) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27022140041) (lf 215393) (lf 27022140041) (lf 27022140041)) (node (lf 22726396040) (lf 25814973470) (lf 22726396040) (lf 22726396040)) (node (lf 28104298181) (lf 11288260397064) (lf 28104298181) (lf 28104298181)) (node (lf 28087851) (lf 9023582441102416) (lf 28087851) (lf 28087851))) (node (node (lf 27829018247) (lf 13770109259806) (lf 27829018247) (lf 27829018247)) (node (lf 6589010449) (lf 28499296340) (lf 6589010449) (lf 6589010449)) (node (lf 16383207117966) (lf 9023985631160332) (lf 16383207117966) (lf 16383207117966)) (lf 32947153589)) (node (node (lf 7471476828873860) (lf 14044580845584) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5588619561984085014) (lf 14525346642952) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108183) (lf 15964957597732) (lf 108183) (lf 108183)) (lf 17626207205564))) (node (node (node (lf 18106885) (lf 207155) (lf 18106885) (lf 18106885)) (node (lf 15691170269828) (lf 14589757504540) (lf 15691170269828) (lf 15691170269828)) (node (lf 34410429628) (lf 31999188016) (lf 34410429628) (lf 34410429628)) (node (lf 30722597) (lf 16386402865200) (lf 30722597) (lf 30722597))) (node (node (lf 40705675) (lf 199029) (lf 40705675) (lf 40705675)) (node (lf 45962891) (lf 14044584515614) (lf 45962891) (lf 45962891)) (node (lf 8177645701663880) (lf 7330049980126216) (lf 8177645701663880) (lf 8177645701663880)) (lf 31466821804)) (node (node (lf 12853775) (lf 51216480) (lf 12853775) (lf 12853775)) (node (lf 63794867) (lf 8883527583068206) (lf 63794867) (lf 63794867)) (node (lf 25469513) (lf 11289873106964) (lf 25469513) (lf 25469513)) (lf 8883537139837108)) (node (node (lf 78361) (lf 25809664024) (lf 78361) (lf 78361)) (node (lf 16255315481) (lf 14519711049742) (lf 16255315481) (lf 16255315481)) (node (lf 65385173) (lf 17614231334948) (lf 65385173) (lf 65385173)) (lf 67498689))) (node (node (node (lf 37556871) (lf 200005) (lf 37556871) (lf 37556871)) (node (lf 31050256007) (lf 45137948) (lf 31050256007) (lf 31050256007)) (node (lf 28641168005) (lf 31193878584) (lf 28641168005) (lf 28641168005)) (node (lf 29150791) (lf 15968178829368) (lf 29150791) (lf 29150791))) (node (node (lf 9434638162336260) (lf 213919) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 6589011471) (lf 14591658600488) (lf 6589011471) (lf 6589011471)) (node (lf 11687544482993220) (lf 9020136803563528) (lf 11687544482993220) (lf 11687544482993220)) (lf 33873489)) (node (node (lf 14313150027912) (lf 8736188997316624) (lf 14313150027912) (lf 14313150027912)) (node (lf 15719494197) (lf 14592981903414) (lf 15719494197) (lf 15719494197)) (node (lf 124627) (lf 7330601346556948) (lf 124627) (lf 124627)) (lf 6777925770117435448)) (node (node (lf 41760395) (lf 8737289582694424) (lf 41760395) (lf 41760395)) (node (lf 50157211) (lf 14525349788692) (lf 50157211) (lf 50157211)) (node (lf 108187) (lf 17614499766310) (lf 108187) (lf 108187)) (lf 199949))) (node (node (node (lf 4758337233298133510) (lf 218447) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14107824679) (lf 50380828) (lf 14107824679) (lf 14107824679)) (node (lf 60661447) (lf 16795926849616) (lf 60661447) (lf 60661447)) (node (lf 16267907625) (lf 9020693538703420) (lf 16267907625) (lf 16267907625))) (node (node (lf 4865508142411944966) (lf 17068642594840) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5444222897855679502) (lf 13766469128232) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 58038925) (lf 11288799365132) (lf 58038925) (lf 58038925)) (lf 16937804211378)) (node (node (lf 11422413333) (lf 8736601314180112) (lf 11422413333) (lf 11422413333)) (node (lf 32932981413) (lf 33873262688) (lf 32932981413) (lf 32932981413)) (node (lf 7755433910044820) (lf 6274247689784356) (lf 7755433910044820) (lf 7755433910044820)) (lf 17625670865112)) (node (node (lf 25543128214) (lf 12389932099608) (lf 25543128214) (lf 25543128214)) (node (lf 49638061) (lf 16383598451748) (lf 49638061) (lf 49638061)) (node (lf 66435789) (lf 12942094393386) (lf 66435789) (lf 66435789)) (lf 220445))))) (node (node (node (node (node (lf 5637) (lf 198949) (lf 5637) (lf 5637)) (node (lf 8141329) (lf 7260508016634904) (lf 8141329) (lf 8141329)) (node (lf 17343127578796) (lf 14523743888422) (lf 17343127578796) (lf 17343127578796)) (node (lf 33866321) (lf 16790399774762) (lf 33866321) (lf 33866321))) (node (node (lf 22722974343) (lf 218453) (lf 22722974343) (lf 22722974343)) (node (lf 7661177353) (lf 14595931543580) (lf 7661177353) (lf 7661177353)) (node (lf 14112034373) (lf 5005819820644360) (lf 14112034373) (lf 14112034373)) (node (lf 33481411273) (lf 8600954971672636) (lf 33481411273) (lf 33481411273))) (node (node (lf 21378702983) (lf 51216412) (lf 21378702983) (lf 21378702983)) (node (lf 32128196267) (lf 12392904812590) (lf 32128196267) (lf 32128196267)) (node (lf 6020121941324106766) (lf 13075507339276) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 16271059509)) (node (node (lf 4974933053049678340) (lf 12530067991568) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 16792832795796) (lf 17345794850900) (lf 16792832795796) (lf 16792832795796)) (node (lf 45639) (lf 8385310030842916) (lf 45639) (lf 45639)) (lf 16807934525))) (node (node (node (lf 99987) (lf 208171) (lf 99987) (lf 99987)) (node (lf 10280713976038404) (lf 8739763483875352) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 50163359) (lf 14527771484202) (lf 50163359) (lf 50163359)) (node (lf 120551) (lf 13494268229680) (lf 120551) (lf 120551))) (node (node (lf 7048439726935172) (lf 202083) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 87595) (lf 13217534860318) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 8174062599686152) (lf 28104297097) (lf 28104297097)) (lf 62772907)) (node (node (lf 7259959083474570) (lf 17343522076702) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 91699) (lf 13218344364078) (lf 91699) (lf 91699)) (node (lf 13040393805) (lf 19073622030) (lf 13040393805) (lf 13040393805)) (lf 33484556981)) (node (node (lf 14433815) (lf 7191375148781584) (lf 14433815) (lf 14433815)) (node (lf 33201942183) (lf 14519710525452) (lf 33201942183) (lf 33201942183)) (node (lf 25473621) (lf 6908391025828900) (lf 25473621) (lf 25473621)) (lf 67235006))) (node (node (node (lf 39131781) (lf 205113) (lf 39131781) (lf 39131781)) (node (lf 5298136284355380230) (lf 12392068042780) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 102083) (lf 14525357653042) (lf 102083) (lf 102083)) (node (lf 61196965) (lf 14317562916914) (lf 61196965) (lf 61196965))) (node (node (lf 7118946179815563) (lf 211321) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 45438629) (lf 17343119423518) (lf 45438629) (lf 45438629)) (node (lf 20223499) (lf 15961199501320) (lf 20223499) (lf 20223499)) (lf 29150767)) (node (node (lf 12853773) (lf 33337176160) (lf 12853773) (lf 12853773)) (node (lf 7664330277) (lf 14594346100788) (lf 7664330277) (lf 7664330277)) (node (lf 28105872017) (lf 9018489146722324) (lf 28105872017) (lf 28105872017)) (lf 65400503)) (node (node (lf 5047131659050690568) (lf 11840996260888) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 10981448363298840) (lf 28357193742) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 48733) (lf 8177090014781476) (lf 48733) (lf 48733)) (lf 203659))) (node (node (node (lf 43851399) (lf 213321) (lf 43851399) (lf 43851399)) (node (lf 15829951401606) (lf 12531118139420) (lf 15829951401606) (lf 15829951401606)) (node (lf 7473132551373956) (lf 14526165583932) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197991) (lf 15970863194168) (lf 61197991) (lf 61197991))) (node (node (lf 27552717445) (lf 26210220048) (lf 27552717445) (lf 27552717445)) (node (lf 8468585999) (lf 13217537481768) (lf 8468585999) (lf 8468585999)) (node (lf 28105348805) (lf 8599298724896776) (lf 28105348805) (lf 28105348805)) (lf 27566641)) (node (node (lf 13381139) (lf 25807566864) (lf 13381139) (lf 13381139)) (node (lf 15719492133) (lf 26893926472) (lf 15719492133) (lf 15719492133)) (node (lf 6128983214411523140) (lf 16787446984724) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34559356661)) (node (node (lf 8194897421) (lf 23125344280) (lf 8194897421) (lf 8194897421)) (node (lf 25279681690) (lf 16795911120916) (lf 25279681690) (lf 25279681690)) (node (lf 25475661) (lf 16377544470566) (lf 25475661) (lf 25475661)) (lf 197903)))) (node (node (node (node (lf 34315) (lf 207141) (lf 34315) (lf 34315)) (node (lf 25443857) (lf 13769705033752) (lf 25443857) (lf 25443857)) (node (lf 42697780270) (lf 14526159816742) (lf 42697780270) (lf 42697780270)) (node (lf 58981) (lf 8386822664648746) (lf 58981) (lf 58981))) (node (node (lf 22720877189) (lf 214359) (lf 22720877189) (lf 22720877189)) (node (lf 14107828777) (lf 17345794844700) (lf 14107828777) (lf 14107828777)) (node (lf 10890807817) (lf 7327988395808776) (lf 10890807817) (lf 10890807817)) (node (lf 17073763371208) (lf 9021518440865854) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27824824975) (lf 33874049052) (lf 27824824975) (lf 27824824975)) (node (lf 32123997839) (lf 12531149073460) (lf 32123997839) (lf 32123997839)) (node (lf 28105873039) (lf 14312462643212) (lf 28105873039) (lf 28105873039)) (lf 6705727163172169780)) (node (node (lf 24333593221) (lf 13217531190288) (lf 24333593221) (lf 24333593221)) (node (lf 93751) (lf 14519709476872) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 11704337454116) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 13378874294450236))) (node (node (node (lf 9703941) (lf 201009) (lf 9703941) (lf 9703941)) (node (lf 23264053893) (lf 8740313239693336) (lf 23264053893) (lf 23264053893)) (node (lf 97951) (lf 17620550615082) (lf 97951) (lf 97951)) (node (lf 120515) (lf 16792815695920) (lf 120515) (lf 120515))) (node (node (lf 3938827) (lf 205711) (lf 3938827) (lf 3938827)) (node (lf 20492642436106) (lf 12390737405982) (lf 20492642436106) (lf 20492642436106)) (node (lf 31329723081) (lf 11425701448712) (lf 31329723081) (lf 31329723081)) (lf 61708973)) (node (node (lf 2285640201) (lf 26218119214) (lf 2285640201) (lf 2285640201)) (node (lf 10774258872239122) (lf 14594344527918) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 21274185) (lf 14312731078670) (lf 21274185) (lf 21274185)) (lf 34021419701)) (node (node (lf 48050839) (lf 17061789089808) (lf 48050839) (lf 48050839)) (node (lf 16929599868054) (lf 28356669452) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473609) (lf 9019453366887460) (lf 25473609) (lf 25473609)) (lf 131713))) (node (node (node (lf 51718789) (lf 207165) (lf 51718789) (lf 51718789)) (node (lf 24607806119) (lf 17065010286620) (lf 24607806119) (lf 24607806119)) (node (lf 5839625836689654788) (lf 16383602121778) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 64342725) (lf 8597929972496434) (lf 64342725) (lf 64342725))) (node (node (lf 10342375949) (lf 217465) (lf 10342375949) (lf 10342375949)) (node (lf 49633957) (lf 14589760677918) (lf 49633957) (lf 49633957)) (node (lf 54367883) (lf 14311925772296) (lf 54367883) (lf 54367883)) (lf 62770895)) (node (node (lf 10884489737) (lf 5569595485728784) (lf 10884489737) (lf 10884489737)) (node (lf 8201201173) (lf 14592713467956) (lf 8201201173) (lf 8201201173)) (node (lf 28105609360) (lf 8596414117465108) (lf 28105609360) (lf 28105609360)) (lf 126647)) (node (node (lf 14863981684872) (lf 10878103600152) (lf 14863981684872) (lf 14863981684872)) (node (lf 50166451) (lf 14521860114452) (lf 50166451) (lf 50166451)) (node (lf 63051) (lf 8601364067310628) (lf 63051) (lf 63051)) (lf 220075))) (node (node (node (lf 6977933276680327) (lf 212301) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7661178405) (lf 25817541660) (lf 7661178405) (lf 7661178405)) (node (lf 101959) (lf 16795921606716) (lf 101959) (lf 101959)) (node (lf 64868007) (lf 17623358165048) (lf 64868007) (lf 64868007))) (node (node (lf 14038137640068) (lf 13421544225816) (lf 14038137640068) (lf 14038137640068)) (node (lf 6319525391) (lf 13218611227688) (lf 6319525391) (lf 6319525391)) (node (lf 29717011141) (lf 9776968768524) (lf 29717011141) (lf 29717011141)) (lf 12956659812966448)) (node (node (lf 40708755) (lf 19352533008) (lf 40708755) (lf 40708755)) (node (lf 25414690469) (lf 27430797388) (lf 25414690469) (lf 25414690469)) (node (lf 32940337861) (lf 8597925945964564) (lf 32940337861) (lf 32940337861)) (lf 34559355609)) (node (node (lf 8194894349) (lf 13217533287448) (lf 8194894349) (lf 8194894349)) (node (lf 42428819484) (lf 14523743364132) (lf 42428819484) (lf 42428819484)) (node (lf 32815701) (lf 7331290957248550) (lf 32815701) (lf 32815701)) (lf 199957)))) (node (node (node (node (lf 71301) (lf 202023) (lf 71301) (lf 71301)) (node (lf 25440785) (lf 25809698840) (lf 25440785) (lf 25440785)) (node (lf 50691743) (lf 16795915839526) (lf 50691743) (lf 50691743)) (node (lf 52803) (lf 9023577340828714) (lf 52803) (lf 52803))) (node (node (lf 27022135941) (lf 207763) (lf 27022135941) (lf 27022135941)) (node (lf 31317118629) (lf 8737290388000798) (lf 31317118629) (lf 31317118629)) (node (lf 5911824443228325896) (lf 7328125834763272) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 17073762832552) (lf 8600956045414468) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 27829018251) (lf 13424498599966) (lf 27829018251) (lf 27829018251)) (node (lf 16378768215182) (lf 17066903007286) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132402831) (lf 8175712404011020) (lf 32132402831) (lf 32132402831)) (lf 33484564149)) (node (node (lf 12389946041476) (lf 13218336499728) (lf 12389946041476) (lf 12389946041476)) (node (lf 8470160935) (lf 14523736024072) (lf 8470160935) (lf 8470160935)) (node (lf 111255) (lf 22026412068) (lf 111255) (lf 111255)) (lf 67500733))) (node (node (node (lf 18094597) (lf 199987) (lf 18094597) (lf 18094597)) (node (lf 24338844293) (lf 23126883356) (lf 24338844293) (lf 24338844293)) (node (lf 34544647869) (lf 28371355696) (lf 34544647869) (lf 34544647869)) (node (lf 27576901) (lf 15970863194160) (lf 27576901) (lf 27576901))) (node (node (lf 40704651) (lf 216433) (lf 40704651) (lf 40704651)) (node (lf 31587130027) (lf 7471615056047134) (lf 31587130027) (lf 31587130027)) (node (lf 7614145052117128) (lf 8385306272746504) (lf 7614145052117128) (lf 7614145052117128)) (lf 66427565)) (node (node (lf 4464137) (lf 27700068430) (lf 4464137) (lf 4464137)) (node (lf 63793843) (lf 14591908161582) (lf 63793843) (lf 63793843)) (node (lf 21273161) (lf 9020137608869902) (lf 21273161) (lf 21273161)) (lf 8883537143507124)) (node (node (lf 48053911) (lf 11565283686424) (lf 48053911) (lf 48053911)) (node (lf 16255315509) (lf 16383592160268) (lf 16255315509) (lf 16255315509)) (node (lf 23368217) (lf 15964957601828) (lf 23368217) (lf 23368217)) (lf 33878625))) (node (node (node (lf 3936775) (lf 209815) (lf 3936775) (lf 3936775)) (node (lf 31052354215) (lf 50419740) (lf 31052354215) (lf 31052354215)) (node (lf 28642218693) (lf 28369779768) (lf 28642218693) (lf 28642218693)) (node (lf 29151847) (lf 9023166097707058) (lf 29151847) (lf 29151847))) (node (node (lf 9434636550935556) (lf 201607) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 89647) (lf 8883525435584542) (lf 89647) (lf 89647)) (node (lf 10354461197) (lf 17610473238536) (lf 10354461197) (lf 10354461197)) (lf 33873513)) (node (node (lf 28089589385) (lf 13214578389008) (lf 28089589385) (lf 28089589385)) (node (lf 15717393941) (lf 25817563190) (lf 15717393941) (lf 15717393941)) (node (lf 42515) (lf 12939141603348) (lf 42515) (lf 42515)) (lf 17345866297)) (node (node (lf 29031213192) (lf 6344752262828056) (lf 29031213192) (lf 29031213192)) (node (lf 49637019) (lf 14523739169812) (lf 49637019) (lf 49637019)) (node (lf 113355) (lf 12941557522470) (lf 113355) (lf 113355)) (lf 201993))) (node (node (node (lf 4757210232804084740) (lf 210255) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6587436553) (lf 27430787100) (lf 6587436553) (lf 6587436553)) (node (lf 54366919) (lf 15971289976900) (lf 54366919) (lf 54366919)) (node (lf 31773257) (lf 8386962519522364) (lf 31773257) (lf 31773257))) (node (node (lf 14041896524420) (lf 14182424550424) (lf 14041896524420) (lf 14041896524420)) (node (lf 14914706983) (lf 25813893160) (lf 14914706983) (lf 14914706983)) (node (lf 54893197) (lf 7328126371634188) (lf 54893197) (lf 54893197)) (lf 64875251)) (node (node (lf 76309) (lf 13215383698448) (lf 76309) (lf 76309)) (node (lf 32930883237) (lf 17070934782036) (lf 32930883237) (lf 32930883237)) (node (lf 32941386389) (lf 9023162071175188) (lf 32941386389) (lf 32941386389)) (lf 17625670871272)) (node (node (lf 25677346447) (lf 7190001832978456) (lf 25677346447) (lf 25677346447)) (node (lf 50690741) (lf 14526159292452) (lf 50690741) (lf 50690741)) (node (lf 32815645) (lf 9020140830095398) (lf 32815645) (lf 32815645)) (lf 211225)))) (node (node (node (node (lf 75399) (lf 199979) (lf 75399) (lf 75399)) (node (lf 26147) (lf 8739488605966360) (lf 26147) (lf 26147)) (node (lf 25954180767) (lf 28364533802) (lf 25954180767) (lf 25954180767)) (node (lf 118501) (lf 27938287664) (lf 118501) (lf 118501))) (node (node (lf 27022144137) (lf 217441) (lf 27022144137) (lf 27022144137)) (node (lf 31182900388) (lf 14591655979038) (lf 31182900388) (lf 31182900388)) (node (lf 31325523653) (lf 6274106492733448) (lf 31325523653) (lf 31325523653)) (node (lf 122603) (lf 9023994757965904) (lf 122603) (lf 122603))) (node (node (lf 27829026447) (lf 14182426123294) (lf 27829026447) (lf 27829026447)) (node (lf 12869161) (lf 17070929539156) (lf 12869161) (lf 12869161)) (node (lf 16383207115918) (lf 6274107298039822) (lf 16383207115918) (lf 16383207115918)) (lf 34022484709)) (node (node (lf 14592727393412) (lf 14594336663568) (lf 14592727393412) (lf 14592727393412)) (node (lf 5588619561848556566) (lf 14527762571272) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 126663) (lf 16789594464292) (lf 126663) (lf 126663)) (lf 67497663))) (node (node (node (lf 37032581) (lf 212277) (lf 37032581) (lf 37032581)) (node (lf 15692244011652) (lf 21231582236) (lf 15692244011652) (lf 15692244011652)) (node (lf 67207870) (lf 32804497456) (lf 67207870) (lf 67207870)) (node (lf 26511909) (lf 17623358165040) (lf 26511909) (lf 26511909))) (node (node (lf 44899979) (lf 202101) (lf 44899979) (lf 44899979)) (node (lf 61693611) (lf 14182023470110) (lf 61693611) (lf 61693611)) (node (lf 8177645701662856) (lf 18268315656) (lf 8177645701662856) (lf 8177645701662856)) (lf 33884313772)) (node (node (lf 10884489743) (lf 33337213048) (lf 10884489743) (lf 10884489743)) (node (lf 63792787) (lf 13218614373428) (lf 63792787) (lf 63792787)) (node (lf 21271057) (lf 6625951826855956) (lf 21271057) (lf 21271057)) (lf 31780407)) (node (node (lf 6564361) (lf 13764315330584) (lf 6564361) (lf 6564361)) (node (lf 7664325145) (lf 14521858541582) (lf 7664325145) (lf 7664325145)) (node (lf 56994457) (lf 7331290688813092) (lf 56994457) (lf 56994457)) (lf 34560143552))) (node (node (node (lf 39654023) (lf 202053) (lf 39654023) (lf 39654023)) (node (lf 31052353159) (lf 33331146780) (lf 31052353159) (lf 31052353159)) (node (lf 30788651653) (lf 31999188024) (lf 30788651653) (lf 30788651653)) (node (lf 29150759) (lf 16792815695928) (lf 29150759) (lf 29150759))) (node (node (lf 23257750155) (lf 215421) (lf 23257750155) (lf 23257750155)) (node (lf 14911036971) (lf 23129538600) (lf 14911036971) (lf 14911036971)) (node (lf 5984022775292528652) (lf 7331424369671176) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 33873457)) (node (node (lf 27955371148) (lf 8876926486720528) (lf 27955371148) (lf 27955371148)) (node (lf 7664323093) (lf 17066889363510) (lf 7664323093) (lf 7664323093)) (node (lf 108179) (lf 8597238751192084) (lf 108179) (lf 108179)) (lf 6777925770117427256)) (node (node (lf 81563) (lf 12392631134232) (lf 81563) (lf 81563)) (node (lf 47011483) (lf 14526155098132) (lf 47011483) (lf 47011483)) (node (lf 104091) (lf 12254361707558) (lf 104091) (lf 104091)) (lf 203021))) (node (node (node (lf 4758337233298133508) (lf 211285) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14103629321) (lf 33336389660) (lf 14103629321) (lf 14103629321)) (node (lf 54365831) (lf 16386429344872) (lf 54365831) (lf 54365831)) (node (lf 6489412817325690920) (lf 8177093236006972) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 4866635141830415366) (lf 26213891100) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25681548967) (lf 8740315387177000) (lf 25681548967) (lf 25681548967)) (node (lf 7754883078391948) (lf 8596275604768780) (lf 7754883078391948) (lf 7754883078391948)) (lf 125557)) (node (node (lf 11422415381) (lf 8877338803584016) (lf 11422415381) (lf 11422415381)) (node (lf 32932981397) (lf 17350644529272) (lf 32932981397) (lf 32932981397)) (node (lf 8600134121530516) (lf 11429459545124) (lf 8600134121530516) (lf 8600134121530516)) (lf 17625670340824)) (node (node (lf 25543128206) (lf 8738114216421400) (lf 25543128206) (lf 25543128206)) (node (lf 66419381) (lf 16795915315236) (lf 66419381) (lf 66419381)) (node (lf 33880910028) (lf 17615036637226) (lf 33880910028) (lf 33880910028)) (lf 210207))))) (node (node (node (node (node (lf 5639) (lf 199973) (lf 5639) (lf 5639)) (node (lf 25443869) (lf 7471614250740760) (lf 25443869) (lf 25443869)) (node (lf 97855) (lf 28363485222) (lf 97855) (lf 97855)) (node (lf 6345578553394901072) (lf 6697972791801898) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 27017941639) (lf 221525) (lf 27017941639) (lf 27017941639)) (node (lf 14107824677) (lf 14596199980060) (lf 14107824677) (lf 14107824677)) (node (lf 9816541705) (lf 9638992943112) (lf 9816541705) (lf 9816541705)) (node (lf 33481411241) (lf 9023167439884348) (lf 33481411241) (lf 33481411241))) (node (node (lf 23526186631) (lf 27700010012) (lf 23526186631) (lf 23526186631)) (node (lf 32123999887) (lf 12530343767086) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732878) (lf 14312462639116) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 16807930421)) (node (node (lf 24333593235) (lf 25814966288) (lf 24333593235) (lf 24333593235)) (node (lf 16791892478100) (lf 8883532683341908) (lf 16791892478100) (lf 16791892478100)) (node (lf 61017) (lf 8596416264948772) (lf 61017) (lf 61017)) (lf 13378874296035388))) (node (node (node (lf 13351210519684) (lf 210223) (lf 13351210519684) (lf 13351210519684)) (node (lf 5263726380768838660) (lf 8739900922829848) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 97975) (lf 15971283161130) (lf 97975) (lf 97975)) (node (lf 124647) (lf 14318905096240) (lf 124647) (lf 124647))) (node (node (lf 7048439728771718) (lf 207203) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 20484589372426) (lf 6415946446563358) (lf 20484589372426) (lf 20484589372426)) (node (lf 31329718981) (lf 8385168833792008) (lf 31329718981) (lf 31329718981)) (lf 61707947)) (node (node (lf 7259959083474566) (lf 51216556) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 10770135703634962) (lf 13218612800558) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 21274189) (lf 12938336296974) (lf 21274189) (lf 21274189)) (lf 33484548789)) (node (node (lf 40185491) (lf 7261743893483536) (lf 40185491) (lf 40185491)) (node (lf 13081309170838) (lf 14522126453772) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374409) (lf 7330603494040612) (lf 23374409) (lf 23374409)) (lf 67230910))) (node (node (node (lf 43326085) (lf 198973) (lf 43326085) (lf 43326085)) (node (lf 5299825684777029154) (lf 12529507520540) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 104131) (lf 14526162962482) (lf 104131) (lf 104131)) (node (lf 125669) (lf 16379155083314) (lf 125669) (lf 125669))) (node (node (lf 72205) (lf 213369) (lf 72205) (lf 72205)) (node (lf 49633963) (lf 7472852006637598) (lf 49633963) (lf 49633963)) (node (lf 54368971) (lf 17610473234440) (lf 54368971) (lf 54368971)) (lf 29138479)) (node (node (lf 10884489741) (lf 33874049120) (lf 10884489741) (lf 10884489741)) (node (lf 7664330261) (lf 25817038900) (lf 7664330261) (lf 7664330261)) (node (lf 28105347729) (lf 11427312061460) (lf 28105347729) (lf 28105347729)) (lf 126707)) (node (node (lf 20574972553) (lf 6344065068055576) (lf 20574972553) (lf 20574972553)) (node (lf 10985778093516840) (lf 14525079779342) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 47691) (lf 8599302482993188) (lf 47691) (lf 47691)) (lf 205711))) (node (node (node (lf 52240007) (lf 214345) (lf 52240007) (lf 52240007)) (node (lf 15829952974470) (lf 25817016348) (lf 15829952974470) (lf 15829952974470)) (node (lf 8036082504795268) (lf 14527776202812) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64872167) (lf 17620136927288) (lf 64872167) (lf 64872167))) (node (node (lf 27560059533) (lf 13421542128656) (lf 27560059533) (lf 27560059533)) (node (lf 14914708015) (lf 13218342791208) (lf 14914708015) (lf 14914708015)) (node (lf 54893259) (lf 9021511193108488) (lf 54893259) (lf 54893259)) (lf 33858097)) (node (node (lf 13383187) (lf 13763241588752) (lf 13383187) (lf 13383187)) (node (lf 15719492117) (lf 17069324169288) (lf 15719492117) (lf 15719492117)) (node (lf 6128138514200037396) (lf 17612083851284) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33485089513)) (node (node (lf 7612941) (lf 17065555587096) (lf 7612941) (lf 7612941)) (node (lf 25548117146) (lf 17620544847892) (lf 25548117146) (lf 25548117146)) (node (lf 32817757) (lf 16789862903846) (lf 32817757) (lf 32817757)) (lf 206095)))) (node (node (node (node (lf 34323) (lf 208165) (lf 34323) (lf 34323)) (node (lf 7614993) (lf 14044582942744) (lf 7614993) (lf 7614993)) (node (lf 21861263498270) (lf 14527770435622) (lf 21861263498270) (lf 21861263498270)) (node (lf 51747) (lf 8597928898754602) (lf 51747) (lf 51747))) (node (node (lf 27015844485) (lf 217431) (lf 27015844485) (lf 27015844485)) (node (lf 14105727497) (lf 33317503004) (lf 14105727497) (lf 14105727497)) (node (lf 14112033289) (lf 9776431897608) (lf 14112033289) (lf 14112033289)) (node (lf 17073763371176) (lf 8388200543854660) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 27829019279) (lf 13422887981086) (lf 27829019279) (lf 27829019279)) (node (lf 32128196239) (lf 25817077812) (lf 32128196239) (lf 32128196239)) (node (lf 32132931215) (lf 15961736376332) (lf 32132931215) (lf 32132931215)) (lf 6705727369733253172)) (node (node (lf 28628560517) (lf 11976541494288) (lf 28628560517) (lf 28628560517)) (node (lf 8470687283) (lf 14522125405192) (lf 8470687283) (lf 8470687283)) (node (lf 111315) (lf 6626366291203108) (lf 111315) (lf 111315)) (lf 67500789))) (node (node (node (lf 18092549) (lf 203057) (lf 18092549) (lf 18092549)) (node (lf 30781297317) (lf 8881050729097240) (lf 30781297317) (lf 30781297317)) (node (lf 50163375) (lf 28366627888) (lf 50163375) (lf 50163375)) (node (lf 124611) (lf 17617452562480) (lf 124611) (lf 124611))) (node (node (lf 11278859) (lf 211313) (lf 11278859) (lf 11278859)) (node (lf 10492233332311050) (lf 8738115021727774) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31327621769) (lf 6626087655197704) (lf 31327621769) (lf 31327621769)) (lf 66439885)) (node (node (lf 4464141) (lf 26222880820) (lf 4464141) (lf 4464141)) (node (lf 48065203) (lf 25815466030) (lf 48065203) (lf 48065203)) (node (lf 25469519) (lf 6909075267811342) (lf 25469519) (lf 25469519)) (lf 32943483573)) (node (node (lf 41758355) (lf 17336668045328) (lf 41758355) (lf 41758355)) (node (lf 16930540702870) (lf 14525079255052) (lf 16930540702870) (lf 16930540702870)) (node (lf 31769177) (lf 12941289091108) (lf 31769177) (lf 31769177)) (lf 33880697))) (node (node (node (lf 51726981) (lf 208189) (lf 51726981) (lf 51726981)) (node (lf 23532490375) (lf 23398997020) (lf 23532490375) (lf 23532490375)) (node (lf 5840188786643076100) (lf 16795918985266) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64342693) (lf 9020142440708146) (lf 64342693) (lf 64342693))) (node (node (lf 10342373893) (lf 219513) (lf 10342373893) (lf 10342373893)) (node (lf 45435533) (lf 8740314044999710) (lf 45435533) (lf 45435533)) (node (lf 61707915) (lf 15961199505416) (lf 61707915) (lf 61707915)) (lf 62770863)) (node (node (lf 21258769) (lf 11840188854288) (lf 21258769) (lf 21258769)) (node (lf 15719492147) (lf 8740316997789748) (lf 15719492147) (lf 15719492147)) (node (lf 28105085072) (lf 6626364143719444) (lf 28105085072) (lf 28105085072)) (lf 64868023)) (node (node (lf 29031214228) (lf 8736602387921944) (lf 29031214228) (lf 29031214228)) (node (lf 50166443) (lf 14522128550932) (lf 50166443) (lf 50166443)) (node (lf 63003) (lf 9023988852385828) (lf 63003) (lf 63003)) (lf 222127))) (node (node (node (lf 70153) (lf 215373) (lf 70153) (lf 70153)) (node (lf 5513169417) (lf 14592978742300) (lf 5513169417) (lf 5513169417)) (node (lf 20746823) (lf 17620555333692) (lf 20746823) (lf 20746823)) (node (lf 60657319) (lf 16799526607928) (lf 60657319) (lf 60657319))) (node (node (lf 7189451020506244) (lf 13423691717656) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14910510631) (lf 8738253802859560) (lf 14910510631) (lf 14910510631)) (node (lf 54893253) (lf 9776970865676) (lf 54893253) (lf 54893253)) (lf 25305974612016)) (node (node (lf 47000211) (lf 11840994163728) (lf 47000211) (lf 47000211)) (node (lf 25414690453) (lf 17344738949196) (lf 25414690453) (lf 25414690453)) (node (lf 29181184661) (lf 9020138414176276) (lf 29181184661) (lf 29181184661)) (lf 33484559065)) (node (node (lf 5119330265992800268) (lf 6415945641256984) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 42445339188) (lf 28362960932) (lf 42445339188) (lf 42445339188)) (node (lf 24422941) (lf 8175715893671974) (lf 24422941) (lf 24422941)) (lf 202005)))) (node (node (node (node (lf 75397) (lf 204071) (lf 75397) (lf 75397)) (node (lf 18979) (lf 17068239941656) (lf 18979) (lf 18979)) (node (lf 99007) (lf 17620549566502) (lf 99007) (lf 99007)) (node (lf 58987) (lf 23905461296) (lf 58987) (lf 58987))) (node (node (lf 22722978441) (lf 211297) (lf 22722978441) (lf 22722978441)) (node (lf 31317118601) (lf 12392632707102) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872648) (lf 7328538151626760) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 120427) (lf 9023580830489668) (lf 120427) (lf 120427))) (node (node (lf 23529856647) (lf 13424767036446) (lf 23529856647) (lf 23529856647)) (node (lf 16380782793870) (lf 50419808) (lf 16380782793870) (lf 16380782793870)) (node (lf 16383207118022) (lf 8597924872222732) (lf 16383207118022) (lf 16383207118022)) (lf 34021435093)) (node (node (lf 14588969297028) (lf 8738250581634064) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984091158) (lf 28355620872) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 12941289087012) (lf 108231) (lf 108231)) (lf 66448093))) (node (node (node (lf 9710085) (lf 202035) (lf 9710085) (lf 9710085)) (node (lf 30783396517) (lf 11978407427100) (lf 30783396517) (lf 30783396517)) (node (lf 50691260) (lf 28374507568) (lf 50691260) (lf 50691260)) (node (lf 27576869) (lf 16383181627440) (lf 27576869) (lf 27576869))) (node (node (lf 44898955) (lf 218023) (lf 44898955) (lf 44898955)) (node (lf 45438603) (lf 8738252460682270) (lf 45438603) (lf 45438603)) (node (lf 8177095005538440) (lf 9018624975064072) (lf 8177095005538440) (lf 8177095005538440)) (lf 33884326092)) (node (node (lf 6581132809) (lf 50380835) (lf 6581132809) (lf 6581132809)) (node (lf 32662447763) (lf 17065815621678) (lf 32662447763) (lf 32662447763)) (node (lf 25469517) (lf 11289871009812) (lf 25469517) (lf 25469517)) (lf 8742593090398388)) (node (node (lf 48049799) (lf 23125309464) (lf 48049799) (lf 48049799)) (node (lf 7664849433) (lf 16795909023756) (lf 7664849433) (lf 7664849433)) (node (lf 31765017) (lf 16377276035108) (lf 31765017) (lf 31765017)) (lf 67500793))) (node (node (node (lf 10228231) (lf 222127) (lf 10228231) (lf 10228231)) (node (lf 24607805063) (lf 26888671260) (lf 24607805063) (lf 24607805063)) (node (lf 27567426181) (lf 28371355704) (lf 27567426181) (lf 27567426181)) (node (lf 27577895) (lf 8601365946358834) (lf 27577895) (lf 27577895))) (node (node (lf 9434638162336266) (lf 211325) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 6589011495) (lf 11980318465064) (lf 6589011495) (lf 6589011495)) (node (lf 10891856397) (lf 7331286930716680) (lf 10891856397) (lf 10891856397)) (lf 29151825)) (node (node (lf 28089588361) (lf 7469551592681488) (lf 28089588361) (lf 28089588361)) (node (lf 8202250789) (lf 17068247806006) (lf 8202250789) (lf 8202250789)) (node (lf 109267) (lf 12251945788436) (lf 109267) (lf 109267)) (lf 16271069753)) (node (node (lf 8141339) (lf 13216727978008) (lf 8141339) (lf 8141339)) (node (lf 50161323) (lf 28358766612) (lf 50161323) (lf 50161323)) (node (lf 113307) (lf 14315952300070) (lf 113307) (lf 113307)) (lf 206089))) (node (node (node (lf 4758336132710927364) (lf 215375) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14105727527) (lf 27699223580) (lf 14105727527) (lf 14105727527)) (node (lf 60658375) (lf 15970863195728) (lf 60658375) (lf 60658375)) (node (lf 31773225) (lf 9020281221839932) (lf 31773225) (lf 31773225))) (node (node (lf 73231) (lf 14594741413912) (lf 73231) (lf 73231)) (node (lf 14910508559) (lf 17068244135976) (lf 14910508559) (lf 14910508559)) (node (lf 58038981) (lf 9017388561344524) (lf 58038981) (lf 58038981)) (lf 64349875)) (node (node (lf 7121154581) (lf 7469963909544976) (lf 7121154581) (lf 7121154581)) (node (lf 32930883221) (lf 17345812691028) (lf 32930883221) (lf 32930883221)) (node (lf 32939281045) (lf 9023986704902164) (lf 32939281045) (lf 32939281045)) (lf 17625670871256)) (node (node (lf 25677344399) (lf 7260370577680408) (lf 25677344399) (lf 25677344399)) (node (lf 50690733) (lf 14527769911332) (lf 50690733) (lf 50690733)) (node (lf 58043085) (lf 8177090283216934) (lf 58043085) (lf 58043085)) (lf 213273)))) (node (node (node (node (lf 99975) (lf 203051) (lf 99975) (lf 99975)) (node (lf 84517) (lf 8880226095370264) (lf 84517) (lf 84517)) (node (lf 50691759) (lf 14525087119402) (lf 50691759) (lf 50691759)) (node (lf 120549) (lf 31165804592) (lf 120549) (lf 120549))) (node (node (lf 5921439234722948) (lf 218465) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15965644998792) (lf 23126917150) (lf 15965644998792) (lf 15965644998792)) (node (lf 27030030985) (lf 11288262494216) (lf 27030030985) (lf 27030030985)) (node (lf 120523) (lf 9023585662327912) (lf 120523) (lf 120523))) (node (node (lf 6132957785691270) (lf 14594742986782) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 12869137) (lf 33331146848) (lf 12869137) (lf 12869137)) (node (lf 16383071587470) (lf 6625951021549582) (lf 16383071587470) (lf 16383071587470)) (lf 34022484693)) (node (node (lf 14592728181380) (lf 25807601680) (lf 14592728181380) (lf 14592728181380)) (node (lf 25683650215) (lf 15971274248200) (lf 25683650215) (lf 25683650215)) (node (lf 102039) (lf 17614231330852) (lf 102039) (lf 102039)) (lf 67493567))) (node (node (node (lf 39129733) (lf 210231) (lf 39129733) (lf 39129733)) (node (lf 15692245060228) (lf 17063668104220) (lf 15692245060228) (lf 15692245060228)) (node (lf 67207868) (lf 34415116336) (lf 67207868) (lf 67207868)) (node (lf 119525) (lf 17624163474480) (lf 119525) (lf 119525))) (node (node (lf 53288587) (lf 205173) (lf 53288587) (lf 53288587)) (node (lf 16103756617354) (lf 14594340333598) (lf 16103756617354) (lf 16103756617354)) (node (lf 104011) (lf 12937530990600) (lf 104011) (lf 104011)) (lf 17348774959276)) (node (node (lf 4463113) (lf 26894712904) (lf 4463113) (lf 4463113)) (node (lf 16654588274322) (lf 12531129150516) (lf 16654588274322) (lf 16654588274322)) (node (lf 25469457) (lf 7329639273875476) (lf 25469457) (lf 25469457)) (lf 65400563)) (node (node (lf 14955029) (lf 14588952197144) (lf 14955029) (lf 14955029)) (node (lf 16255314473) (lf 14522126978062) (lf 16255314473) (lf 16255314473)) (node (lf 65385161) (lf 8175715625236516) (lf 65385161) (lf 65385161)) (lf 199555))) (node (node (node (lf 43848327) (lf 204101) (lf 43848327) (lf 43848327)) (node (lf 12530342776454) (lf 33868019740) (lf 12530342776454) (lf 12530342776454)) (node (lf 30791801541) (lf 32804497464) (lf 30791801541) (lf 30791801541)) (node (lf 62771943) (lf 17617452562488) (lf 62771943) (lf 62771943))) (node (node (lf 27552717451) (lf 219517) (lf 27552717451) (lf 27552717451)) (node (lf 8468586023) (lf 17065559781416) (lf 8468586023) (lf 8468586023)) (node (lf 11686719445829644) (lf 7331836686534664) (lf 11686719445829644) (lf 11686719445829644)) (lf 29139505)) (node (node (lf 27955371144) (lf 10877012555792) (lf 27955371144) (lf 27955371144)) (node (lf 15718443557) (lf 14045667170376) (lf 15718443557) (lf 15718443557)) (node (lf 109141) (lf 9019451219403796) (lf 109141) (lf 109141)) (lf 6777679273082794040)) (node (node (lf 79507) (lf 12530070088728) (lf 79507) (lf 79507)) (node (lf 25550742698) (lf 14527765717012) (lf 25550742698) (lf 25550742698)) (node (lf 29583053978) (lf 12941557526566) (lf 29583053978) (lf 29583053978)) (lf 204045))) (node (node (node (lf 20573393543) (lf 212309) (lf 20573393543) (lf 20573393543)) (node (lf 7663276581) (lf 33873262620) (lf 7663276581) (lf 7663276581)) (node (lf 60657287) (lf 16798746208360) (lf 60657287) (lf 60657287)) (node (lf 33481412297) (lf 8388199470112828) (lf 33481412297) (lf 33481412297))) (node (node (lf 21378702987) (lf 51206172) (lf 21378702987) (lf 21378702987)) (node (lf 23533014671) (lf 17065010315304) (lf 23533014671) (lf 23533014671)) (node (lf 106063) (lf 11426236222476) (lf 106063) (lf 106063)) (lf 16808995413)) (node (node (lf 4973805503337735172) (lf 13216725880848) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32930876053) (lf 7262026287585352) (lf 32930876053) (lf 32930876053)) (node (lf 8599858840176788) (lf 6626091413294116) (lf 8599858840176788) (lf 8599858840176788)) (lf 129661)) (node (node (lf 25543126158) (lf 8878851705825304) (lf 25543126158) (lf 25543126158)) (node (lf 66419373) (lf 17620549042212) (lf 66419373) (lf 66419373)) (node (lf 49759) (lf 12254898578474) (lf 49759) (lf 49759)) (lf 213279))))) (node (node (node (node (node (lf 9735) (lf 202021) (lf 9735) (lf 9735)) (node (lf 8139281) (lf 8738251655375896) (lf 8139281) (lf 8139281)) (node (lf 8470158879) (lf 14525086070822) (lf 8470158879) (lf 8470158879)) (node (lf 52837) (lf 6909079025907754) (lf 52837) (lf 52837))) (node (node (lf 27022135943) (lf 210263) (lf 27022135943) (lf 27022135943)) (node (lf 14103628297) (lf 28479367196) (lf 14103628297) (lf 14103628297)) (node (lf 14112034313) (lf 6624300948789256) (lf 14112034313) (lf 14112034313)) (node (lf 31332864681) (lf 9023579756747836) (lf 31332864681) (lf 31332864681))) (node (node (lf 27821153927) (lf 51167260) (lf 27821153927) (lf 27821153927)) (node (lf 25681546895) (lf 25815504942) (lf 25681546895) (lf 25681546895)) (node (lf 6020685853485730830) (lf 12250872046604) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 6705727369736931380)) (node (node (lf 28628560531) (lf 14179335445520) (lf 28628560531) (lf 28628560531)) (node (lf 8597930391455892) (lf 28355640840) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 60999) (lf 9018628733160484) (lf 60999) (lf 60999)) (lf 6849983639570135100))) (node (node (node (lf 68101) (lf 216367) (lf 68101) (lf 68101)) (node (lf 10280715586651140) (lf 8880638412233752) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 50159263) (lf 16383600024618) (lf 50159263) (lf 50159263)) (node (lf 118467) (lf 15968178829360) (lf 118467) (lf 118467))) (node (node (lf 7048439728771716) (lf 209251) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 20492643227170) (lf 13218340169758) (lf 20492643227170) (lf 20492643227170)) (node (lf 29178038921) (lf 9018487536109576) (lf 29178038921) (lf 29178038921)) (lf 66442957)) (node (node (lf 7259959083209862) (lf 51206240) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10774259140945442) (lf 13769710800942) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 10892384785) (lf 13075775774734) (lf 10892384785) (lf 10892384785)) (lf 34021427925)) (node (node (lf 41759383) (lf 7262018771392528) (lf 41759383) (lf 41759383)) (node (lf 16930540709030) (lf 14522663326732) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765077) (lf 8386134664569892) (lf 31765077) (lf 31765077)) (lf 34424347838))) (node (node (node (lf 51714693) (lf 203069) (lf 51714693) (lf 51714693)) (node (lf 5299825134215644166) (lf 25813864476) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 100933) (lf 14527773581362) (lf 100933) (lf 100933)) (node (lf 117445) (lf 16791473516594) (lf 117445) (lf 117445))) (node (node (lf 10342373899) (lf 214393) (lf 10342373899) (lf 10342373899)) (node (lf 45438605) (lf 8880226900676638) (lf 45438605) (lf 45438605)) (node (lf 61709003) (lf 7330599735944200) (lf 61709003) (lf 61709003)) (lf 62772943)) (node (node (lf 12853769) (lf 17350645315704) (lf 12853769) (lf 12853769)) (node (lf 15718443571) (lf 17068247281716) (lf 15718443571) (lf 15718443571)) (node (lf 28105611464) (lf 6626089265810452) (lf 28105611464) (lf 28105611464)) (lf 64874167)) (node (node (lf 29165431433) (lf 13215385795608) (lf 29165431433) (lf 29165431433)) (node (lf 10985778093510680) (lf 14525348215822) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 63069) (lf 9021514951204900) (lf 63069) (lf 63069)) (lf 206083))) (node (node (node (lf 43855495) (lf 216393) (lf 43855495) (lf 43855495)) (node (lf 86569) (lf 14592710305820) (lf 86569) (lf 86569)) (node (lf 8036632260609156) (lf 15971287879740) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770887) (lf 16386402865208) (lf 62770887) (lf 62770887))) (node (node (lf 27560057477) (lf 13423689620496) (lf 27560057477) (lf 27560057477)) (node (lf 14911036943) (lf 7471478959269928) (lf 14911036943) (lf 14911036943)) (node (lf 53843653) (lf 9023572777425928) (lf 53843653) (lf 53843653)) (lf 25305976197200)) (node (node (lf 4938833749578622995) (lf 14038120544272) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 15717386773) (lf 14183642995788) (lf 15717386773) (lf 15717386773)) (node (lf 6128983214411523092) (lf 6909076073117716) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34559356649)) (node (node (lf 16005653) (lf 17340433496088) (lf 16005653) (lf 16005653)) (node (lf 96829) (lf 14522132745252) (lf 96829) (lf 96829)) (node (lf 25475613) (lf 6697972254930982) (lf 25475613) (lf 25475613)) (lf 220435)))) (node (node (node (node (lf 4650039322884967428) (lf 197927) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25442841) (lf 14182021897240) (lf 25442841) (lf 25442841)) (node (lf 50691767) (lf 15971282112550) (lf 50691767) (lf 50691767)) (node (lf 54887) (lf 9020141366966314) (lf 54887) (lf 54887))) (node (node (lf 22722974341) (lf 218455) (lf 22722974341) (lf 22722974341)) (node (lf 14107824649) (lf 11842340016158) (lf 14107824649) (lf 14107824649)) (node (lf 14114132489) (lf 6624438387743752) (lf 14114132489) (lf 14114132489)) (node (lf 16042568028328) (lf 9021519246172228) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 23529856651) (lf 26217626654) (lf 23529856651) (lf 23529856651)) (node (lf 13080233331854) (lf 24204329012) (lf 13080233331854) (lf 13080233331854)) (node (lf 32132404935) (lf 16786373242892) (lf 32132404935) (lf 32132404935)) (lf 34022484723)) (node (node (lf 28635902613) (lf 8737700825816080) (lf 28635902613) (lf 28635902613)) (node (lf 7664854567) (lf 14522662278152) (lf 7664854567) (lf 7664854567)) (node (lf 111303) (lf 8596691142857764) (lf 111303) (lf 111303)) (lf 34560404157))) (node (node (node (lf 5511685) (lf 207153) (lf 5511685) (lf 5511685)) (node (lf 24337795717) (lf 17062862831640) (lf 24337795717) (lf 24337795717)) (node (lf 50163359) (lf 55341104) (lf 50163359) (lf 50163359)) (node (lf 16661580728514) (lf 16381571008560) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 11279883) (lf 213361) (lf 11279883) (lf 11279883)) (node (lf 45963947) (lf 8878852511131678) (lf 45963947) (lf 45963947)) (node (lf 31329718921) (lf 7329775102217224) (lf 31329718921) (lf 31329718921)) (lf 66439853)) (node (node (lf 6581132813) (lf 26220216374) (lf 6581132813) (lf 6581132813)) (node (lf 32662973107) (lf 17068245708846) (lf 32662973107) (lf 32662973107)) (node (lf 21274129) (lf 7331287736023054) (lf 21274129) (lf 21274129)) (lf 8883537143515348)) (node (node (lf 48049811) (lf 8883523556536336) (lf 48049811) (lf 48049811)) (node (lf 7664855593) (lf 14526153000972) (lf 7664855593) (lf 7664855593)) (node (lf 25473561) (lf 13491047002148) (lf 25473561) (lf 25473561)) (lf 17346916961))) (node (node (node (lf 6907426824589445) (lf 197951) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31050257063) (lf 24204306460) (lf 31050257063) (lf 31050257063)) (node (lf 5840189336398889988) (lf 17620552712242) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60132005) (lf 8176267260102706) (lf 60132005) (lf 60132005))) (node (node (lf 9431338016052228) (lf 221561) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 49633933) (lf 8881051534403614) (lf 49633933) (lf 49633933)) (node (lf 8247326714725514) (lf 16373517938696) (lf 8247326714725514) (lf 8247326714725514)) (lf 62758575)) (node (node (lf 19499129481) (lf 6343651677450256) (lf 19499129481) (lf 19499129481)) (node (lf 7126927893) (lf 17066620928052) (lf 7126927893) (lf 7126927893)) (node (lf 108115) (lf 12251944214548) (lf 108115) (lf 108115)) (lf 127609)) (node (node (lf 14863981684872) (lf 8877339877325848) (lf 14863981684872) (lf 14863981684872)) (node (lf 50166427) (lf 14522665423892) (lf 50166427) (lf 50166427)) (node (lf 6237280849675981850) (lf 6626366559638566) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 198921))) (node (node (node (lf 5509485063) (lf 216397) (lf 5509485063) (lf 5509485063)) (node (lf 14103629349) (lf 17066889341980) (lf 14103629349) (lf 14103629349)) (node (lf 27038279) (lf 14526166108222) (lf 27038279) (lf 27038279)) (node (lf 8671741968485542) (lf 17624163474488) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14041896524426) (lf 13424497027096) (lf 14041896524426) (lf 14041896524426)) (node (lf 14914706987) (lf 14182026091560) (lf 14914706987) (lf 14914706987)) (node (lf 28105345677) (lf 6624438924614668) (lf 28105345677) (lf 28105345677)) (lf 124531)) (node (node (lf 47001235) (lf 6344063994313744) (lf 47001235) (lf 47001235)) (node (lf 32932981427) (lf 27699232846) (lf 32932981427) (lf 32932981427)) (node (lf 32941386437) (lf 8598063384919060) (lf 32941386437) (lf 32941386437)) (lf 34559349465)) (node (node (lf 81439) (lf 13218338596888) (lf 81439) (lf 81439)) (node (lf 42445339164) (lf 14525085546532) (lf 42445339164) (lf 42445339164)) (node (lf 32815693) (lf 8386822127777830) (lf 32815693) (lf 32815693)) (lf 205077)))) (node (node (node (node (lf 99973) (lf 207143) (lf 99973) (lf 99973)) (node (lf 20003) (lf 17343117850648) (lf 20003) (lf 20003)) (node (lf 25954184879) (lf 28364529706) (lf 25954184879) (lf 25954184879)) (node (lf 58947) (lf 16791473513520) (lf 58947) (lf 58947))) (node (node (lf 27017945737) (lf 213345) (lf 27017945737) (lf 27017945737)) (node (lf 31317117577) (lf 12530071661598) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877871624) (lf 5851894024521736) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29152811) (lf 9023170124238928) (lf 29152811) (lf 29152811))) (node (node (lf 27824823943) (lf 26222869534) (lf 27824823943) (lf 27824823943)) (node (lf 16380782791822) (lf 26888683592) (lf 16380782791822) (lf 16380782791822)) (node (lf 14321487285390) (lf 9020137340434444) (lf 14321487285390) (lf 14321487285390)) (lf 34021435061)) (node (node (lf 14592728181394) (lf 13769702936592) (lf 14592728181394) (lf 14592728181394)) (node (lf 5588619149531696150) (lf 14525078206472) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126675) (lf 14315683864612) (lf 126675) (lf 126675)) (lf 66448061))) (node (node (node (lf 18098693) (lf 205107) (lf 18098693) (lf 18098693)) (node (lf 15692245061797) (lf 25811237916) (lf 15692245061797) (lf 15692245061797)) (node (lf 34410429628) (lf 31193878576) (lf 34410429628) (lf 34410429628)) (node (lf 30722629) (lf 17620136927280) (lf 30722629) (lf 30722629))) (node (node (lf 53287563) (lf 219505) (lf 53287563) (lf 53287563)) (node (lf 61692587) (lf 13769706606622) (lf 61692587) (lf 61692587)) (node (lf 8177644761352328) (lf 6626362533106696) (lf 8177644761352328) (lf 8177644761352328)) (lf 33884326060)) (node (node (lf 10876100105) (lf 50380867) (lf 10876100105) (lf 10876100105)) (node (lf 48064147) (lf 17340694577198) (lf 48064147) (lf 48064147)) (node (lf 21273105) (lf 6274108103346196) (lf 21273105) (lf 21273105)) (lf 8883330578753716)) (node (node (lf 6414433838244998) (lf 12389920552984) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16255315497) (lf 17620542750732) (lf 16255315497) (lf 16255315497)) (node (lf 56994505) (lf 16789594468388) (lf 56994505) (lf 56994505)) (lf 67500737))) (node (node (node (lf 10231303) (lf 198981) (lf 10231303) (lf 10231303)) (node (lf 31052357287) (lf 28499290140) (lf 31052357287) (lf 31052357287)) (node (lf 30791799493) (lf 28374507576) (lf 30791799493) (lf 30791799493)) (node (lf 31252071) (lf 9023990731434034) (lf 31252071) (lf 31252071))) (node (node (lf 9434638161548292) (lf 212349) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 8468586027) (lf 25814978600) (lf 8468586027) (lf 8468586027)) (node (lf 12502469133) (lf 8175711867140104) (lf 12502469133) (lf 12502469133)) (lf 29151793)) (node (node (lf 19498866824) (lf 10464712994832) (lf 19498866824) (lf 19498866824)) (node (lf 8202250773) (lf 17343125714998) (lf 8202250773) (lf 8202250773)) (node (lf 108227) (lf 6626913899537428) (lf 108227) (lf 108227)) (lf 6777925770117435480)) (node (node (lf 41760403) (lf 7470652178059288) (lf 41760403) (lf 41760403)) (node (lf 50161307) (lf 14525081352212) (lf 50161307) (lf 50161307)) (node (lf 108235) (lf 15965226033190) (lf 108235) (lf 108235)) (lf 198925))) (node (node (node (lf 4758337232222555140) (lf 216399) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7661178377) (lf 28504533020) (lf 7661178377) (lf 7661178377)) (node (lf 52792967) (lf 15971293122640) (lf 52792967) (lf 52792967)) (node (lf 27562537) (lf 7331843665856572) (lf 27562537) (lf 27562537))) (node (node (lf 10615537167) (lf 26212352024) (lf 10615537167) (lf 10615537167)) (node (lf 5444221935647476750) (lf 17343122044968) (lf 5444221935647476750) (lf 5444221935647476750)) (node (lf 53840525) (lf 6274107029604364) (lf 53840525) (lf 53840525)) (lf 64874163)) (node (node (lf 11416121877) (lf 10877029858320) (lf 11416121877) (lf 11416121877)) (node (lf 25414683285) (lf 33336389728) (lf 25414683285) (lf 25414683285)) (node (lf 8600134121530564) (lf 11429457447972) (lf 8600134121530564) (lf 8600134121530564)) (lf 17144231350488)) (node (node (lf 21381065870) (lf 7471476811786264) (lf 21381065870) (lf 21381065870)) (node (lf 66421437) (lf 15971281588260) (lf 66421437) (lf 66421437)) (node (lf 66435797) (lf 9021515219640358) (lf 66435797) (lf 66435797)) (lf 220441)))) (node (node (node (node (lf 75403) (lf 204075) (lf 75403) (lf 75403)) (node (lf 10277415441155076) (lf 7262019845134360) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 50691743) (lf 14525355555882) (lf 50691743) (lf 50691743)) (node (lf 124645) (lf 32779563056) (lf 124645) (lf 124645))) (node (node (lf 7047339141565572) (lf 220075) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31182900360) (lf 17065557159966) (lf 31182900360) (lf 31182900360)) (node (lf 31327621831) (lf 6625950216243208) (lf 31327621831) (lf 31327621831)) (lf 120491)) (node (node (lf 7258857692533894) (lf 26213924894) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 12866065) (lf 33868019808) (lf 12866065) (lf 12866065)) (node (lf 107089) (lf 6626088460504078) (lf 107089) (lf 107089)) (lf 34022484661)) (node (node (lf 77335) (lf 17068237844496) (lf 77335) (lf 77335)) (node (lf 25683650199) (lf 16383591111688) (lf 25683650199) (lf 25683650199)) (node (lf 126615) (lf 12254093272100) (lf 126615) (lf 126615)) (lf 64872127))) (node (node (node (lf 43324037) (lf 198969) (lf 43324037) (lf 43324037)) (node (lf 85543) (lf 23129509916) (lf 85543) (lf 85543)) (node (lf 35395) (lf 28366630962) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 12943168139314) (lf 64344805) (lf 64344805))) (node (node (lf 44906123) (lf 209269) (lf 44906123) (lf 44906123)) (node (lf 25412589221) (lf 25811271710) (lf 25412589221) (lf 25412589221)) (node (lf 20748875) (lf 13074970468360) (lf 20748875) (lf 20748875)) (lf 33882740908)) (node (node (lf 6581131785) (lf 27700019278) (lf 6581131785) (lf 6581131785)) (node (lf 92725) (lf 13769712373812) (lf 92725) (lf 92725)) (node (lf 28105874121) (lf 8174064210298900) (lf 28105874121) (lf 28105874121)) (lf 127735)) (node (node (lf 7656974857) (lf 20426274840) (lf 7656974857) (lf 7656974857)) (node (lf 16255314457) (lf 14522663851022) (lf 16255314457) (lf 16255314457)) (node (lf 56988313) (lf 8597928093448228) (lf 56988313) (lf 56988313)) (lf 201607))) (node (node (node (lf 52236935) (lf 206149) (lf 52236935) (lf 52236935)) (node (lf 15829952975015) (lf 25815440412) (lf 15829952975015) (lf 15829952975015)) (node (lf 28642216581) (lf 34415116344) (lf 28642216581) (lf 28642216581)) (node (lf 64869095) (lf 16793084132408) (lf 64869095) (lf 64869095))) (node (node (lf 27560057483) (lf 211867) (lf 27560057483) (lf 27560057483)) (node (lf 6589009423) (lf 6345166727175208) (lf 6589009423) (lf 6589009423)) (node (lf 11687544482993164) (lf 8177086256685064) (lf 11687544482993164) (lf 11687544482993164)) (lf 33870417)) (node (node (lf 27955370120) (lf 11564209944592) (lf 27955370120) (lf 27955370120)) (node (lf 15718443541) (lf 14183106124872) (lf 15718443541) (lf 15718443541)) (node (lf 15726848581) (lf 12939141607444) (lf 15726848581) (lf 15726848581)) (lf 6777925770114281528)) (node (node (lf 79499) (lf 25814970392) (lf 79499) (lf 79499)) (node (lf 25550742682) (lf 15971277393940) (lf 25550742682) (lf 25550742682)) (node (lf 113245) (lf 14315952304166) (lf 113245) (lf 113245)) (lf 206093))) (node (node (node (lf 22720877191) (lf 214357) (lf 22720877191) (lf 22720877191)) (node (lf 6587435529) (lf 14045636759580) (lf 6587435529) (lf 6587435529)) (node (lf 8106588688450694) (lf 16799551514734) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33481412265) (lf 9021518172430396) (lf 33481412265) (lf 33481412265))) (node (node (lf 23526186635) (lf 26218093596) (lf 23526186635) (lf 23526186635)) (node (lf 32123999911) (lf 17339889270824) (lf 32123999911) (lf 32123999911)) (node (lf 14919441935) (lf 18805186572) (lf 14919441935) (lf 14919441935)) (lf 16808995381)) (node (node (lf 4974933052512019460) (lf 11980312173584) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 12943601780884) (lf 14595934693452) (lf 12943601780884) (lf 12943601780884)) (node (lf 8600133718083732) (lf 7329778860313636) (lf 8600133718083732) (lf 8600133718083732)) (lf 16809519677)) (node (node (lf 13078081645710) (lf 13218607033368) (lf 13078081645710) (lf 13078081645710)) (node (lf 25953659565) (lf 14522670142502) (lf 25953659565) (lf 25953659565)) (node (lf 48719) (lf 8597241703982122) (lf 48719) (lf 48719)) (lf 215327))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x671819256e9e723f4847616186e265c9dca64a843205683d601787e2422908e4248f7a3e18f8a40c91763ee855206b8c2a2688e162ae8ac266e9e7722088d179cde1a64582fe66a95aa6718192013809a02499ba64a887e0f58ac21f8908e3e190b645d889e38689023a78eaa34899bd56ecc920bf95aa66395ba3f4846e024870556ec4360bf99aa064858665c9dca56e5e6b0348b4145eccba34650bb42e915645e5e1b022859a3f455bb7909e1a1f64fd332484710bfd5aa67199825cd9e6a1bb992a66582fe022859211c9dda32199ba66f8ac21458eaa0c0d5b278095b90bfde6a66586d666386ee64a95aa6718192645805e1659dda66e887e31b8ac279c88a226882fe3248d3e1fd8d790bfd9161659dda66e95aa6718c6e79a86ee64a805e21f8ac206486d6663999679c88a20b08de266099727729e763de8fd241491720bf830238481961e0864179dde6a1b5998e10d903278b5e730b08de210d90ae42e8f7a3e290623f7917a1948e121dc82fd79acc92165846d56acc9a79a95aa66a86f215f846d56ade6a16195a979bc0c61305e23469905556ade6a326819211b84721be86e6013808a64a999666399160f584361f595aa42285a63de9e22418995e1c7864956ac4360b087d6422908e3de8f864188fda19282fa1c6876a66d95aa20895ad79acc9a064997210c9dca79a846e11c86fa1bc808a64a99aa787991579ac59a645859666a9dca65c84320649e6a1be9e1e64a5dcb65c998234985b277280c66495e6b166991616599aa65c8432326819211d8022024992a7879dcb65c99821698d2616d84c233499c1064ddca0645e4f468901d772c67e10c843665c998e79a9996772845a15f99aa1ab86b264a99c637a856a15b87aa1ed9e4d772d99610d998e10c997219f9dca64a809211e8c9a67187a21ac99a979ac43265c867e78ecc92161846d064c67e0648c9211b8476165809266a9e3a64a5e670268c9e11d50273e19025798d046453cc323e4914d064c192663867e66586821a2868e66a992a67180923269e53165847978dc092770cc9a11e534b22180ca2898cce23f419319f9dc264a80927718192665478f3708f3a6724193770992a19f81927518dea67186b278d419379499721169dc264a82da02484ce19f99821c586727959e4240c8f7a414907e42290ae165859a66a99161ac99c619081923a7878e0dc8325225cd6a1f7cd3a2ee419366093463988aba2ba8f1a1f799ba6728196064887e3708db622599be67089024d25e5f22799b9796d0a22055e5765c998234985ae1ce99b5794ddc264a857e66a845a1ea87b615a856e7958dea7945e5766a867e7939e5367186b26655e4f75182da0249736792888a2ee8ae60cd5e4b317804a12d8c5e0128e9a0da8759770ddc2772997178ec6ae6655dc319f9dc21c59e3a79199c61af9995791cc9a37a847a00a86791f7cefa1f75dc37709e3b78e9995790de2e78fc59a6455e3b1ab9e3716599a978ccf1e3b48e61770d9961ab86be66a9dc26715e2f0568549770c4ce19f99823268dea11e802a00b804e022809a19e991666e8796056887e66d85ae152903240d8f7a3df902278b995e149849666f8c665839dc21fb89a235d5e2f1228ca232d8c5e34d99c178ad022789d1a640d5e2300880261308c4615e464b0b0864941bcf8a41b5e1f0f5815a1f5854a786ddfe4225e17468907d784ddfe3eb5e0f220809a32788c9782caba2b099ba781c8820268c9e2335e032dc8af977fd1a240c5dfb40891a64195df710d800e02886521c584c577cc00e1945def00c857977acb261d65de72df89713efd1263ef5de33ed9ddf46090b5776c09a3278471775cac24f05dd31c79995773d1824035dcb66586ae1a299aa1e8998d771cc9211e5dc33eb90ae06b82f62285dbf3e1914630c5ad364999c205d8d4615e4d7f1678d7735d8c3a35f56fb10c80ae175848d3fdd1be3fd534b32e9d65092cc8234542470918032092534737a86e639a4a5f2978a762999345297ca5e4d18a4a4d24a5f29b8a5e5be534f1db87824ff4ea73a98eaa3a89cdd3a9dd3a3a99ccd4d1d34e295934569fdad269f86ca6de5ad31b186ce6b45dbb02a8caa1235db714f85323218d1576cc1822ee5daf2c6817276ac17a2ee50cf45a90cd349d95e66085aa65c4d233498c363485da717f9da1252c94a24d8b41768cd463685d9f75b83fe25dc3b2012496b25d8b1e25a5d9b2208aea32588d1350cd422ee5d972df839d764cb7e0e85d8f44b9d8b46c90f9761c97e26d50f32658a393e5cf9643c5d830c7839d75fc8e62628a7e28b5d7b15787fa1f05d772398a3575cd95265d84f266143a72e083a10e4c3a62c9839175bc35a0eb83fd75ac6161325d6731f8d15758cd4e3568c5d757cd523578c5d756c3b60fc5d572cd8b22754c13625b4b872da87723ad4b032a88b022e18acd753d42a5aa87625a35d4b64a837a665416f059816e2ee5d470b68679750c42a1115d3f02181d5) (ReplayFast.packedGroup 6 0x660864256e8f87186882a5914c270bf88d265792fe349997210c84ce309800a7a28485309c2fe2348452115995e3288c263078c0e66580124bf8d2665c843213381923e18552663903240d8f7a3df907e42b9022121800202893061e2878664a8e9e0dc82da0cc9db60128aba240888279753070b992fe349997210c82fe1338c1e15490323de907e665819278048d36578cb66708ca23098c1e30382fe14f8c8666592fe349997210c84ce06488d2013808a026809211799164c099ba64a9606056861a3e1855266d998e40c87223de907e42b878a3a79db6240889e2ae8ac24d199c5234cc1e4bf8d2665c8432234854d428c40e1e148d366588d20bf853e321847a65792fe349997210c84ce064903240d8f7a3df907e4088786121800a3e1998e1b89d49234c2fe14f8c8611e995e32d99c23088c1e30399964bf8d261c7960a663992a1b586e666a88d26714e172fc8f31234d2fe65c84320649e1e153991640c8f7a45c8e15004d0a230888d2663801200992fe349995e0bf84ce660853e321847a1b886d61b9992a66a99c64c190323de9052422917219090a23038cb66709df2649825e6458e170648d3656c95ce3855df306481626459dd30f587d5428c8d2663802600482fe14f8c8611e86d64bf84ce4c190323de8fae1b8992a428995e65c96fa64981623e2530705492fe3499972451c43215250a3234998e004815200992fe349997210c819240790223de8f7e3eb917240d85523048c2a34a8c9211e86e21b586e664a99c65738f8a56c8e15234c1524bf8d2665c843223490223df903615248d30548f864bf8d262344f874bf8d26657997210c82fe13381923078c22154903640e8f7e3e19996408906a45140134bf8d26657997210c82fe1338192004998e116903640e8f7e3e1902241a90a23089996451c71e77c8485428d2fe3498012663845a40d8f7e40888d3657997210c82fe1339dd2122445b4bf997210c9e41004d0a216582fe114845a4c18152010803e00992fe349995e65c843213397367a7848a12396fa1c58012649867a05e81721f08c523778dea2ee854a18699c640e99c23e18d2e4518c3231b99ba3fb88d22fb8d697a7d2fe65c84327a2d0223df903679050a34c181524bf8d26657997210c82fe13399823078cb615499c240c90363de8f7e665905242886421669916097992618699b61c888156b4c28619053070bf930611492fe34981926b499aa1fa9645780dd4a1e15ad34bf81921f396460ef882a1f0530705480424bf8d26657997210c82fe0649606118854a40e8f8641a93063088ca232d99c26659e9666386664c2cd36317530705492fe65c8432349854a40d8f7e4088192581995e0bf84ce12296fa6498162582992a4c199aa1b59309582c6e24c2ddd2663530764592fe65c84320649e1d4bfc5866609ad266d930665785f6582803205a817664582b2649825e4bf930a17399c2334881e132560b4c19eaa65753076b499b666593061c787aa66353076b499b61619982582816a05d99160ac992609785be4bf930a20b9305582c42e6b499b666582fe133960a1809926780901e3de9e89582dad266d8586660857a35199c2170960e20796096b4c58666582fe13399827a28f7a4079e9e657842e16e8722772848a1218cb602b9ad17a7deaa05a81767a75eab0bf852666f85866608dae6709ea734f85fe15e5e9f64582fe14999be161998264982b2171825e7a792fd7a2d08a0bf9e8a11885860648d3e35b8efa1fd9ea57a8c25e1905e8b16199960bf84ce0649e8a7a88526321995e11e808a4c0860266d9dca586901e3de8d3e4228d6e3be81921fb9ea71f699a94c0d916064998264982b209793017a8de8a0bf998266f853e7a7c5fe5745e8b1619e8a7a6cd3e15e5e8b1619e897a5c42e1c7864d780c5a677280ae66d9e021235e9340791a27a3d0521905e8b0099dc57a1cc9235b5e830fa823979ec42e169848a123872602b99b61809925780ccb618199c1772c5a610b8722122848632d80ae670860a64955d336b99c1573cefa35b55bb09c992556ccaba2b099ba56ac882521c9ee23448a321f8c6e2b088a142dc0921bb8479418cb6e2bd4fef27a89ce2ee4f9b3de90621944c1b46890610c0cf9a3fb42ff66582fe66a95aa67181925cd9e1a6458c920c08c123058c1a3188c6e66f99ba7769e661619972772815a154903240e8f7a3e18fae41a8f8a64a86e266395ba3c0864e67287161c79e7a6574f8b645815a66a99820f5805e79c43035cd998206495aa6719e82024992a02699ba2b0830266f9e1a64582fe66a83d621f804e3e28efa3249486138995e3318d1e240889e42d8f8642387d5521c09202695b2119948556cd5b235d8bea2bf4303024809a1458eaa57384660c055cf5739e025745e830bf99aa78699160648fd21619972772843279090323de908a79fc3d21f55e7b33184c634680ce0348ede3b38b4179cc2860674f8b3249e1a64582fe66a95aa)) (q (ReplayFast.packedGroup 6 0x13e99aa1aa99723de9006468842a34985a61848cf66574d27665801265099aa1aa998213e8f7a403918242387da3be900646890325cd8d2634a8f0249292fe1684d27004994265c842a155854e0578d267959d49492d98234a8d6e31e9249079cc8a3cc41df0778026079401766580120059941782cb7a2d05e032e0839d77ccc7666e80963fb9d9977bc012650842a110843e31c8f9267140171ad86ba64a80166715db73348d4677b84c91b6c012650842a1b786da671992a31c806a1125d4b3349926586c0c613256172cf839d584cb8239f8eed583d00e460908e79f560b3258e613eccd2e3ec455334b85e20578551570d99600499421aa87161e14f7b004994210a8f793dfc0ae175842a3df848e3038c1e11093065734f7f10a901e40891a2469900640d844230495cd3decf7a10f8f7e67155bf570865a56f56070308b41424d15642455d31089371573c15e17585513ecc5da32d8fb156ece8656ccb7a3448eed521c42a13585e6122534726881a54c1ddfe401530300882393c0cefa35a8c8a6718f3a3c052ff27489f22ee517f23a8971454c3ce0f4992a64582da0218325426ccbe317506723b80493c0cf026724f9b21f8ac22274f930049942013807201a99ba64a8aea3e1c2da0cd4f7f3228012650804e01c806a01899ba64a99162208aea5214f7b10a8c721b184413bdc156097819d33dd032407854e1528c1e002848d329cb6e2d0486766084fa665478f00499420bfc68666541d303484c5064c096766401737a9d45004d9820bf84ce4bf997210c801214999be0058ef606499b6790903240d8f7a3df90521908dae6708cd2166991609799260319d6a1c59e59064d9820bf801214999be36b878e670401700492fe65c8192660801634b99c23248cd2074847a008808a4c0861675a960616b99b62079619074c0124bf99720058d2e6708c1e0bf852666f999666081d266a86d66638cf61c6878e66d41d30058c9234a8c2a30482fe004852666f999606499823708d6e6728efa3c687da671909a3aa8e0e3e4917d005c01200581d266a40170bf801214999be0058ca667081922198ef658186164c0808a7714ef74bf99723bd9981219d2fe65c99822198ef716b930666d48670bf8012665852666f86f26718eaa1b5998e0058ca66708f8666d86125848ee6219960d3b9cee62c88ef53e1c2fe66592fe65c843213381921c6854e1e29e1640c40174bf99726608f8666a8f9a66d85ae41986d6005998d419c2fe00499966608f9a66d92fe65c85ae14999be10c84ce064960612596161c6998e79199c6153949e3aa90323de905241f864210687913e6d3064194cf74bf997210c81921bb86f264a99c60b08de23e68cf5419c0123e199aa1e5998e0bf852666f81926608016581861257440170bf801214999be4bf997210c86ee1bc992a6718de23188cf63de903245085520058c3133dc2fe004999614999be3aa8c621338192454917233d8e122409e093e1c012074c1d241999b61ce934600492fe65c8f8666050674bf997266085ae4d141d307499821f392fe65c934616b906666d53470bf81d21189982004852666f92fe65c8432064854e40c8f7a42287da36b8efa6708d3635b50670bf845e00492fe65c998216985b616c99c26498cd20319066132530700492fe65c998216d99c20bf8526492c78e66f5067207924a1f18f8b0ef83ba01241d366080121f392fe65c819258681d21ee881e2088f8658141d366082fe004852666f92fe65c843206481d266d85ae15390323de908a1f68dae6708c9234d95cd074c0124bf99720649982074873a3e1c5b616c99c264988d333480c675a445b10c9e1d004d2fe349995e65c84320bf84ce06499961168012663871e12290223df90364199e9630a854d004c45a66592fe349995e65c84320bf84ce00499b61c8848a4088f7e40d9e420bf84ce4bf997210c995e349845a665801266d872212290223df90364078f7a422853e321819223486d666a854e1f68d2a57348d30bf84ce665995e00499b61c892fe65c8432349845a12290223df903614f8c8611e808a78b9915004c8d24bf8d2606481d21b98011074cf8658640130bf853e321801234d88d235b8d722fc87963ce8f31004c8d211682fe00492fe349995e65c84ce06499826708d2e1e58fb23de8fae41486420948f8a07496193e2d9c266092fe34982fe23484ce65c995e1168d2e3ec8f7a41486420948fae06487960048f86074c45e1b8992a0748f893ecc4324079032123800a1544f872089605234c45a4bf8d26657997210c82fe13388d26708d2e3e1848e002855240c8f7a41492fe0bf8d261339982190859a0a199153e1d2fe65c99c234b84324088f7e40d85520569e3d234d2fe349997210c88d27904c274698fb1234c2fe114845a4bf8d266579972133819240d8f7e40896fa3e19925116d2fe34988d211690323de9052665995e309872266d82fe234845232d99c24bf8d261338192) (ReplayFast.packedGroup 6 0xbd90a143ed0fa2485f672da8dfa7af9f637ab8eb97d7c1fa08180497afcb6a2f99ebd7b4c31e7b45f5b2949f297d5ca7237550cb46490c97d4cc5e38d8e7a3b84ff342a8ff141ad18241a5f4f3df8ebd7d2ce8638f8ee97d1ce863bc5f4338f8ee5663c8e62a1998d7cfc76e7cece763af5e2f2dd9e2d204c85e2045f3707180497cccaa22b25f2f33a9c757cac8da24a504f45a904e17c5f27376918e46491617c8cf6a7c7ce7e3ba5f1b22489213e3c01e4498f8d7bfc84a7bf5e2f3959e2d7c5cc7a3174af72aa8bee2bd5f130ef962b2648bb94efd62a10293bd7c3cb3a0e555b744f9105439d1be43955331fd95b54efd3be54c5f0b2a88b4e0bd8e062f68acd657caaa657481b2aa88194efd3be58a516745a91657c1cb262cf8ee97c0ccea3af5eff1968f797bec4da65d4aef22b8aed7bdcf6a7bcce7e3d153bf7bb93bd418caaa2fb8e564185eef2158f0178bcaaa2fb9e2d75cdbae1479d717bac4821cc5ee745a904d4efc41e4ef51af15187c51d3c74e46b5ee37ab8eb57afcaa20bb9ebd7b7c3220c480497b6c3660ed83fd7b5c98a2ee5ecb0c380491d3d1b2462474b1d28b3e1d35d4b7528ead788ce967b2503740d9e221905ed30d59ecf2dd83997b2cf6e3d15ec72ea87bd7b0caa27afcdfa2b35ebb21288117adcb766605eb304b9d917abdd8a4625eab01d81d941ed1be41e5e9f3649e89443d1be4438b157a2ce8a3a48c5d2bdcb762bd50ef45a90ed79ece56797cbee3cc5e5b19183421ca48032008879795c82a1fb8871791cb4e2f98aa237e8f0e0f38acd790c34e6705e3f2159d5978bc31e2bd5e1f2d89e173398ebd77cc65a1c15def2d58a723025dcb0859d7d766ccc63475d6b05b8049752cb0e24a446f321846d671cb3e670c82675659bf3a08e7a3175177460917566ec83e3d14df32ac8df166dc5e271459972158f51663c21628b59832aa8bea2bd59732aa8af5657c8a62bb59432a0898a27d592b2aa8aed44ed13e44e414f34d8865052c14a008814d649ccba645cc7a34757373648d9a317561b3898e4631755c319687b956dc65a1ef547f2e083993eccb823ec53a30ec81fa0fb50bf51f95b64e890bd56fce860d995af1968751547c3b675687be0d6836619e53a356d93a220995ad4e8cf024e8841e51f548746c91ad428d1b64288acd492c92e43ed0fa454d1b243150bf102951d428d19243f509f21183667564feb43e91b23fa503339f8f72407c82a3d1500f32e8f413ecc3560e64f932aa8e423508c5d38dce1e38d8c5d3dfd13a44f91993dec3563a587513c0c34e756499b0ef899a2ee4d272dc8ee9111c072111481b2fa88a62bc48173368cd62d048133a58f45074ccda074478f31182ff02e84c1005c78e20599820bf99b61698016663801265099961c684fa206900640291a2469909e42090a2204478f005878e6634817205999533dcc7a346481766085a6005998e00499421a184fa1908816206486731e8d710bfc2fe004886665042ff005998e004994210a82fe65785f6184860e65c99c2649855240e91824038cf50bfc016663801265082fe349997200499422068f7e4019926468861a3ec99c1349c01666386066708cb679e901e4689006005998e004994233dc2fe206c012650842a10f8442013807201a806231c99ba64a991667189ee76648177889009005d996004994266084fa34999b600599721e899aa1aa8f02402900e4699182420908e1f5881616e85ca171995e670992633480c675a865a570837245448170049942660801665c87a266a8f0240191a240799961aa8d2666d84fa205995e14c872277295bd205c01665c881a6658012650998213e87a266a8f0240291a64158d2666d86420949006468909e33485fe76988161c584ca008803203180d26498a2e097898a0759915206c012650998200599721e899aa3c0900a46990566658d2666d84fa19086aa403918242387da3be901644990be4209006468901e1ed97366708dae34f99be31e8d6a35b89a24bf8fee157991666e8062097887e31d889a64989021b6995e331854a34587163a787891b6c72232d9485152ccc65864017665998234999b6004994213e842a16b80161b699aa3c0900640291a246990324278cf6415854a6578642054815e334825264986160319d6a08e87160f788191b6cd2666d998216b8012650999613e842a5cd87a63de86da401900a46891a640c905678b864264582524bf859e0774f7b6608012650999613e842a5cd867e1ad86ba64a99c63e48f7a1119006468903278b854e6458d2a4bf859e3cb8c8a35e4f7b00499425cd9df1005cd2666d998216b8012650999610a99c234b854e40e91824038dae36d99be6728c7a3c099aa1b6867e1ae8016671867278c46db3c099aa6658012650998213e86da77b4f036658012650998213e86aa3de4d276658012650998213e842a1ea87961eb997266a86aa3de9006468903234999c216d8d2e1534d2766580126509982))) (q (q (ReplayFast.packedGroup 6 0x282616b1079351859de8a3d1616315787b9844c3ba19e5fcf0d89fcd7d9c2120fd4acb2998ac93f3cfce3af5f6339d9f65467cb4e7d88acd3f9cc5235c4ebb07ba1120f84b037738fb52b4cdfe37e9695255c2d20db490f2d68955241caa224190f64429d8a443830246283862438eb9242c09679d49072a88b022b4890a0e18fe60c0910e4678905242c90a246910e4618eb9255cb4e2da945124fc95624f8b41857ccc232f8b41856cbc22b3524b2999249855d4562d79701854c432111614f324859a11e614b3818bd27b861472249f31850ceb684fcf7e2fe613b05785b245161371639e9984cc56e317612f3818dfe5165e27789905584ac1360cec356764432f0ce802a0cb612733184c9848cb4a7f9611f05d8049846ca2e76861172868a957a1cd3e7a161138068a0d843c16a15e610b2228bb980fcdfe80f61073268e5d241c9063ae6103208886d83fc89273b44ab12a804983eccba31f8c5d590cf6659055330ed953183dc08a11e60f33408d0e31760ef3229309837ce9683760eb1858da1839dde222660e33448ef1837c8323d160db13f9c41835cf5a58f56433d89641406d0a640660d33658d8e31760cf65c992a0c6a0cb32388c9831c8fe2d060c32b19eae3ab60bf38282f61f49ad5466ceae3f3cfce46660bb3128e6182dc7663ad60b303683a182bc8e628a60ab0d583a1829cbea6608af237d888e4ef60a31829da1827cb3a7645e030418352780609b39e8df1585cb22585609702388c5824c8da46c608f2f08b4629888927f6422b0838049087c21e08a8049822ccf27cf608739f8ef1820c12a0e4607f3daa07b39f8f41752dd4a0b9a077036839181cc12a0e8606f19c8df17c3cb1e7c3606b3428c5d752d0ca4359d49819cc9e79d60632cf83a1817d0ee44d605b0d383a1815ca4646c605317f857214c845e012604f2398a91812cd3635c60472238df664a604321783f180fc77e3ad524b2248bd24929f317b8dee22b3603b02388c980dcb3e0fc60332f582f23828acd80bc0da25b602b3448d0a232602702c813d808c8563d1601f00d8325806d0ee40060172cd8ef1804ce8e1978df1803c5721f04f832a8897225a88d62238f827628ac5802c03e0c951bb3678a313e5cf9646e60073508a222675f3b1dc9f39800c8e628b5fff2368a057fec0822315d4b37e8ce67525ff72c983fd263c98e2ee512305881e10dac36a4485ff37638ac57fbc1322de8d127e25feb2cf8f517f9c8927cc89b27f8d0de4405fb32f08e067ec5fdf2189ef57f6df32762912e2fe50fb2f4889243e9f317f5cf9645b5fd3248915226c5fcf0d680497f2c3b60fb5fc732588c97f0c98a28a5fbf2368a0d39ccd8a2834e6739c8c3e3995fbb25f8a057edcbc23d78dfa7eccbfa7ebdd8e2b35fab0d682e1795ccd21325e173508da176ecf6678551173e39115573cc82232449712587594efd3be3ab54a70268c9e11e53bf2c3892146fcce63d98ec146cc97e28051a72e58f11468c09623249b725e818a26d51932628a2d463c9ca2ee5183344896945ad0163ef81b1455d3be529514b01e80822bc51430da913f02f8b4122ec8ba64a51272398965448c35e0124f933888f91447c5ae11651071b29105446cf6e795444731d844542ac42e573464b10d8649302c4f676e448710b8485194c436194464f10d864d195c436195448f10b848d122c42e122455710c8555153c432153455b10c8559226c87e226489f21f889d2b4caa22b4444310a8441113c42a1134a072ff8a052b3caa22b34ac72a88ac52fecbfa30243e330083e1283cbfe2834a032ff8a01282cbfe282444b10a844910fc42a10f42cf42a82cd3f3d13e3f3401f460801d3f6d1823f64fa74608fa542cd1a642c4fd74698fd5402d1a640250df45a90dd444d19244450d7464918d430d1b2435507746c9075412d1be41250a742990c13f2d1263f24fab4498fa9421d1564214fdf4558fdd30cd1a230c4fc74688fc530cd14230c51174528c312e7d1222e74b174468b15444d1162c54fcf4478b153e0d1122c542cf3f382cd007cf820075fa732a849310b849177bcbfa77b5e3331f9e31657cb6e2fa995d7e8c34e0fc4b8739d8b852bbcbee2bb5f9f2e09f45228c06e228455310c8551769ccd276948c322088c1233c88223342e32ad82e12bfcaaa2bf4af32aa8af12becaaa2be499f222899d231c88223148cb22088c923fc88623f5f9b0d583a57b6c8467b65e2320c9e217e5ce8a37c5f930d283957e3c8ea2d05f8b2398a8625c5f8725f89b17e0c2127dfc3b621383f57decc4a3465f770d087312bbcaaa3938aed403ce924035f732cf83997dbc8e62d051071af86ce6d650ff2238965438cac261d4f0f3828f0d436c12e0d39d912b2cb4a2a88be622490e22b2910643f913e46491ba4368f120f489c1438cbe60f383ca3c489c246e913e4384f0f2a88be61f48f0d56dd5b646e49272369d86249915345490d57dacc8634750a30d5839d3c3cf0e) (ReplayFast.packedGroup 6 0x28c88f686b643f77b8a7244d916637663eb196845e8fa4ca72aa8ca590eca522368a0190dcbba801c17a80140bf02f893a23f64331c486fe37a8e5d90bc3b62fc8bb990ace7e2d064270aba42304c8a8d907c12a34755b756d8b8d904c136904641b6ad9ac61a19a81905ce761d9a2132f1a21188ce2326d9641322088862df896d903e186764640b10291c51ecc7b22ee64072ab88864a3ce964a35a5b7119a5a16c9c0d8ffd0de44d63f31029211485e3f2317a3ee485a3fd900cb722bc528f0d58b41485cf623d5911a4a3921639f840a66e92458ffd2768ff8aae39f88862e08b420d3a3718ffd1e210792058fec3661d663f3317a3f249c63f70d38b418fccc5e8fb90324a163ef3d98f5a49c911a4a263eb1d284a23e287bd8f9c2022658a2d8f8e2523d063df2d18bf988dca6e3745953654a23581acaea2334f172148f453c2ccfe81a4b8f3c28b8e3c55fb72d69fb5896c176351a2598f6c40a4b663d72da8e760d09f3a1dc918641e872d8f4d53a4f1840252c63cf10795398f2c4124da63c7008803207655ab0238c8e56a63c310592a58efc022009824d4d8c37a4da52974a584224d8529310284124a4613705aa1358eecdf23174c0b10b8c098edc49a03563b3321808a11c63af33184bd8eacde219563a714090bd8e8cc8614ba39f01f84718d4c52a8d4639b4058faa03963973ea90158e4cfc607d638f0f58ac252b638b10594f18d9c2ba075630315985628d9a30213163873318cf58e0c0ba8dfccd2131637b25681418ddc37a4dc637348b840a481636f8da94f210493718dac40210294258d9cc4e12c80498d8ccc6131635f02e80b218944ab15884a98d6d57e51b841e4e3635755e889255b45534019dfe1546353331a34f02e84c58d2d65a551c40a551634710294f98d0c81e21a633f33484bd8cec95a0ab633703184b98ccc66637c632f02e84b98cac6e61f1632733184c18c8c6e21f1631f1c794898c6c9a22a363173b48e5d8c4c9022a3630f15785a18c2dda614e6307130a30300e8c5d8bfcfbe06762fb10295218bdc40a5bb62f302aa2b58bbc71a19362eb1c884898b9c42255f62e302a84918b7c9e685c62db0aa8a918b5c1768b4c0b209362cf34b85598b2cd2e15362c709481d58b0c0c6183824d8afc0ae17aa2b5006c656006914d8aec38203962b732d848d8accd2e78962af3558c5d8aad2a64b984024b147db3be87d98a9c37a4d962a377fa1398a7c15e8a6c5b2789de261906297579a293548840a523628f3349e6d8a2c06210f6287031824d8a0cb823bc627f1ab86b66df627b140850e65d62772de8b8205162730e2895589bc17617e8579068c0662269de2068626b0159d41899c0d20318a2d83acd363348a1a83a62630189d41897c9467835e2778985597a9dea6009817e060a22a2ee625b18285797d9c15a16a85596aadf666aa86c26cf5f671a5869269c483720d9f65281c8da2948a05895cd8a2968a09721cb3e3d08f4633486121d084c96b0cdea19e5a7b69e9ac26d8869e72161eb01d829e87a53cf52e841e4f35ab31ad868a6c85a7b69e9ab21ad9b4969ec6861a29a791cfc2de1cf8679894cd3635a624f0a98a99892cb722fb8e3a64a62472548c8202088cd890cc7a3228ee188fcb562948bf988ec2d605c804985ecb567a5cbca2fe55f3031a1d5568cb76044831a0e54d0b3428eed546cde27a5547b0208c8225488c94e6cd3e324858635c458333a8ce657c41e3160808a07853834e095a285e95194e0d38251e841e4e6623788c9b666c084ee651623388c84d6141996188cd99a1369bc188bd16644d622b2fb8bf279d620b2408d15654d95214084ea146992d654e20a14384de654620b88299314c0d302075610f351a10d889c07a05162232b095f5884cb5a29aa211887c4de13a9b29886c4623948701885c03a7a24fd301f8fd1884cf66850620f17f84bd84fe13e3af620b13d9aed4e0c40a10493813dbcf6e21d5ab78829ab66d486be69b5ab71ae86b66ad620b7239aaa1b39b3d881c40a54f620300b9e8968acb027505a2702580493a8da2a3a89a2587fcbc62fe61fb20f9f5d87dcbc629a8bf987cc22e088804987bc08e87ac16207561e75568e7655261e3024809a2bc61df3138c5636861db30e8da1480c41e48061d71328e923348f51874c11614e808a0af4b932e48a01873cdea872cc8a39861c364aa1c265c61c765c992a0b6a1c3025832586fcbaa1f061bb2398a1a25c61b720584c9767dd6e86c83fe7678bb623d8a2d86ccb3a0d88a2e86bc99601261ab2ed83fd206cb6e20661a72db8971868c0860238af17d7e17e7d7619f43b8b15866cc7a14e5f5f7d7897785f83fa0fd836225d619707f820a012619304580fe012614f022a14d863c1620905e9f3d19e9e3d2618b0ed83f5861cb262ce896d860c8f60838a2d4a4c4164a4617f0eb835a0fc5fab40688993adc3ae7ea474f3ad874e3c5617b100945d85dc3ae2ee61732868a9185bc97e)) (q (ReplayFast.packedGroup 6 0x37e8b4e2b196c604b8b7e95b96a639d9eb20e48b3e0b99ec243d9d8a91b90e6462965a3aba5763389f8a5b7656f37e8ac65b18a030d59eb118bd1b697f88ae280840a53b862e04b8a6a7ed82e60e451b710294e518bcbca2d694ee18b94e1280e36a4dc48af97f8e9e22ba61650994f25b5968a2dd87d237f8f7692591aa46d90e6435a5a6579a46a5a9876682d8eb22c1a56e5b78a4a25fa576280965a360a6272148f49988c62a987c0c6131661722b8e9e2d6840a2f294e65328dfe3dd8a6a2fe9132435a0b67ae94d522be5fe3a78f76985a36a10280f67b496d698195e65a98cea39d88ae461919641e91667ba965a2148f4a3608d9e373a61b29296dd22be6168da831e102a5fe7b4a60603d95e65a98cea2dd8e9e3dda08a3ac96c637d812e2be961622ba3e1985e5fe53c93725398b5a2f280f67b4a61329a948e5358bfa7d3ccea39d876e7d35eeb0d1880e7ba660f3238c8a64a660b37fa0b5981d4265a980f61db95e5980e05653a5fd729588da07b8d8a7f565ff104840253c65fb2da877239d8fcd464ca8246465f792085a197cc40a53265ef10294e197ac3460f84cf31de8cf139cc8da39c65e72a288a627d56070329605978ce328046147299a1457c9ccea7c965df02c80497c9cb627c9608b2d8a089976c056112647f0eea47d975c04a92081fe0ab65d304a83a215085320d4a125973c11e0c58391825c9de82565ab21487f296a65cb31a844d970cb3a0e853674da84524d94843210a5c1267c16e26765c70318239970c7f2858514b22c914a868a1e20276093290a09196fd7369654cf333c8eb196ec8a62db9066040896596dc1ca0af65b32f2a1432d6a1417f5cdd67f58a0d582cd9e9654f132bc960a65c49b32f78f122e589b13b0cce62d890d63b08b0e7874ac72998ac596ac55e86f65a71dea5a52b1cbd22248ce62b160532148f5281487c1270c35227065a39688bb95a8e5aa2b496a17e3ce9a7e365af3a5884a3d44ac72d88ac591cc8e62a1a47196ac67e2b48e065c14e533948e2e31760c32d3a0c17c6d0263ed53bf2999f192b1cac64409d8a433918a4ef65a733a8eb1968e4ae1f09d87352899d293ca4e761659f360a595966cce62a95067221906559dc77e1dc9675851cbd2339a14643e9d8a2c3918a78760473098fa13b0d0d64328ec28118921965ce962168f51964ce963d0658f04ca58b31e8d1590cc712322a431961ce923d465833948e2e5cd657f3a5a46d75dca8675d657b3398a66375657729281ee927601b29281ee0f8a01a927657338a9d5d95bcce233996c62a18b6e239a56b04c8971959d0ee44065630af8a1a0ab60bb30da0b9957dcb61b09b6d6aadaaa6d69c7e1a79abd956cc423168e61955e1860e5655320584c5940cc36940654f14c854a150654b31384c1951c2be0ab821a2a3567b1db96797b8cb4e7b86543058a06702c8239444c09a81948c723188c2783808232085412e7d1122e7653f32388c194ed00e33d4c3b30e8c463466537024847594cc95a348652f058823994ace9a3a39d5d7c9ca667c9652712e84be0338815270c8ee32949bb26e8b8a270652311485a1947c54214c8cc6759651b20a8869945e50e2ee55cf25095cd944c2da1ef650f3238d3a35a650b3248475941cd3e35a65033118d6993fcb222c9875193ee4ea87264f702c813993cc59a35d4f4f3a58f4d737dc427378dae73564bf37aa4bd93bcc8a3238afd93acc3e3148d69939ca4687f64e37629ec1937c16a076422b0808229936c4a614f64d73268475934c8e632964cf157862108cc23201264cb20a8f49931cb5a2f18e067fc5deb2c89de918bcdfa7fc44ab18b84aa18a604f25ba04e25a490b3238909930c8e68f960b739da0b57fcca622249ff22fe64bf3268e6192eca3228e88e62a664b7322a4b38948f5192bddb21f064ab20e8f6d929dd463f9cc3e3f940d703f80d5928d14a0e5649f362a16d926c02200982397c9df263af649737f8b8d924e49237f8dfa5a164935a48e065ba648f2218aae2d0648b2f19ded921caaa2fb816d920c1b607080497e4cb760c39f91035c20a12682ba03588f62a3647f19882e191ecb1a2cc83950b8c34a0b864772c68b320e65f732c89f718edc3520355c5708288ee8ed5aa77119c562b09aa591cc9722598c8279d646f3dd8f1503dc31e82040f303c800203d4eb33ac8b0a3b0646b0d5a071125c85a3a58356125646748a8049918c3520428395917c84e756645b2188f45915ca8680064532f4a145492cb4a4925dbb2d59db9801cba68015fb32d69fb143ecb4a43e51bf2d591bd89ec50a89e551b1a39519913c35a0fb627f13fa269855c6be89f5f3b243a1552a9cb6a7ce42cf2a982cd8f7cbc28f7606b325a06989cccba33d620f334a20d721c0ce721604302da271078c16a07860330d9a04154cc84654c44472d4a03110ac42a1115db717f9db5912cdee3148c4a911cda23d45e371be9e352bbcb6e2bb64431999f9586bca36) (ReplayFast.packedGroup 6 0x26481855b0caae84256bf84186fd59fcdf68565617773a2614cbca7229e932d46fcce637351b72628a31443ce0682d51032df9d5143fc8be2bc423327989d228a42270898231437c98a29fa0ad3ffc8527a74ac70ef8bb926dce067c29eae3ac49231de8e068f78f7e46f433b339a43d035c33a0358d66455473729696bd035d0de5b589b603590de1cd968a5b88e062b143e32cc835275a40d743796d643789b62d88902248833a8db90fe2dd8bee3a794f25a983aa3398a6639d87663af8ec24618ffe458907a0f8965a49c80d644043e339d8b623398ebe461907a0d1880e0f8873216f85ea95e51035a98d225799cc67ba8a8e455965a1578852367821a18a492343789225b550cf23c8b41300c7fa45549230ce8bee8db83562dd89b62d895a291a90de43f8aaa3a5a4065798b42339877a2358a663b090ea30096de45588f244091964338922223a57264a51035798b762408cf237da0ca64a50ff78b9689437d1b643f90de26da4c682950df46d8b5a2f189b62988bfa43f90de44c840a43594d639d876676e50ff1cda5f1437e36e26d8b760d58aaa3a58b422358ce646d8b5a2988bc62fe91324328b7682c89293fde15e3464fcf025896526dc73626d96d65b1968a53c90fe5a98e761d98fce5b88b4e0bda1493f3e36e0ce8bee830812e7e48b7e49ca4e20e84c03292a57646ca59e59649b78db89b604ba5ed26dd1b626d8fce102873629a8c02820a36d3f3e36e1cd89b63f3a5ee102a36e7e4833a2fba0c22dd8bc62d6873648194d65328a6a39d87662fe912a44c90e64358ebe3389f8a53aa57652f9c569214fcf84aa46a820967e2dd82e65ae9fb25b049b726d840a2f18b5a98449b726d87361028a6a8db8392300c2e653b9fb253249b78db83562dd8e962aa8b42235a5ee7db840a2f18b5a53a8a6a2fe912a439a60295d94bd1cdd10e2d8a36e0ce9e2e81496d65b888927bf8ce62998736036812a24b95e6433919682247378db833a78ba0525b8910e5b58ac637d8a6633994f27bf83460ea88922f892722d8890230095e682082e691490fa43d910223588da3fd907a43791665b787f691089b6596880e0f881ea1cd8a3a25e9fe51cdce76360a0d295ea21a16f86461cd49b70868d9e95189b628e4c032998ce639d83462248aa22d88c02822876e46191968518fce41e90ce0b988da7ba892e58596de7c9965a1398d9e99587317bfdefe5a96053102910e2d8a36e0ce9e2e814a08291c94e6298a1fe44c90d6822948d91cdefe53560530b994e682394ed443d10e0eaa36e0ce9e2e985812e2dfa0aa98c87f610292725b596a60d1a65e579a5ce7aca4722cf83525b78f8a814965a203a019997e36e04b8b7e82a96a639d833a78b96e22d392721fd876e7cf918641e9eea596885204b8b7e98c9eb20e483520c5a00f3e2a00e0125f3f33a9f3d98cc34a0c28395985e632443e36e0ce8c029978aa22d394e653c94e22f48a6a04b8b7e87fa0aa44a912e44c94d64399d8a435834639d910e235a6662df812e2d3a615999c33a8db812e2dfa0aa53594e648187f691f9e2e7cf948e9739eb291c8b3e0d494ea3e2a57681494bd985cce2985896e820888e0b99f31998cdf6884665f78b94ed996c2ee2b366572028f512f5c1322f5665365c8afe2db9e0d993c98a86056bb29c8a6a5ae664b3239e75980e5963608d9e98055cb57293aa1de93dd572c77e1e095c9991d00e96240d704a9f922dd8bee951a1a29218352035664392082ad81ac09681a663f2c78a2d818cb228185f573399f5598ecaf27f19971981d0e6815647f0c2a47d938c352921cbee2aa8f8a0128bba921817a0ab5c5704b9c558d1c55e18760c32df831a4524a1f0d58e962128f522aa8bee2dda4062d08f8a33388fe2878bb9715c3527155ec388b8dd5210c65a210519b38aa06d3e0c4e68bc4bd72a2a5b518bc1ea0ae458343391350cec33a8d196f10cecc0218b85822a88dfa2d3a36e0cea0c298e96a60d18e762f58a822a296de5b188da33991992f5cb4e37e8bd63e096c63399ec13e0cb4e37e8bd604b8b7e3e060c31028339752c2e68204f833e08ce23ab839246282e693850ff280a36d0cec62e8db85822d38bd653c833a5388a7277b9fb675291310cecb4e37e8bd63008a8a04b8b7e0ce94d60d18e763e08ce27aca0c22ce90fd7b0ceae4629d8a5219ec20f38b8d160e36e16096e2829c40a53b458318ba62a8298be698ea6322d88582102968a5a98dfe1f4a5ff1d98e761d345833a78f7697f80f6348840a9818582735663b3a7a6373dd9eb9829c62e98a8b7653c8b5a2f2a63644c90d6432a63a5358e765388ce629c9dba82987660c794c998aca8a98a663b2dd9ed291a94ca5238dfe96966372fe9dee28f94e298ac81a0c6a62998cc40a5b1662f8608f8998acb762fa8aaa20688a604b830e259906605b8992979656f95ba5a5985ccea523656f462948692548af1d9874d18be5fe3a788ae18b942653c96d65b88be6)))) (q (q (q (ReplayFast.packedGroup 6 0x58fa3cf44691558f2e3ca8f3648f00e80460dba48d9e0cb723bc677f6f085026e8677b2d28acd835e55e656501f8358e7e3d5901e45560d73bea0d59ddd03245567736e99a4a1759bf1249c892249676f3338a26368676b184a33d8f2c40a8f254bb10294b99d9c4be8cf8e923d04feb3fa83859d8ddce10a60d7590a0d658e4a3331e8d6d07cc1f23f2902d091ca32091675f27795cd9d6cc8280e40eb0dc80e99d5cb7664a4f9b01b8f998b8c2c28b8517379391718eac2c28ea6753020a0c99d3ce7a19e674b1bc9dc19d1c12a0e960873daa085838cb7a3a1a0e1406cc76227901a10a67437f38b419cfce961d6673b617985a1c798019cdc2ee7cc47b71ed8bb9996cbda996673339fa0219cbce4a7bf672b01d813e00c81d59c9cd129c54a4f2f8819629367232fb8bb99c7ce8239e9d5d047c11e0e7671b1ee87c20ee9ac1390ce223909735979cb7a3bc65bb2de9f6d0b5e71a2ed8baa2a2881a979a62a0b5a59e06ea5ba7b7671b2ed8baa2a288aa07189f59c5cb7a25c4ff73218ff58bacc9a8ba64e3319a4e174ac3b621587c15bec27a8ae50ab7939dfe5be8c1e42a59cf6739d3a2469d29961c4be8cfa5859c4c8567bd670f31e8d699c2c8623d45ee33819ee19c1e0a62ee5d9304d9d9117cc63636285f19c0c34a0c2947d9bfc5a24555fe73d99fe58f3d3868f394659bcca926578a95557e6f255766fb0d383ed9bdd33e18e965d924e6f2556555f924955d9bce6f25698e0a56666f337f8e065675de377881ad9bbc2660969909924cdfa554499f2678bb95b9e4925bd96e6382968d976cc7297666eb646827a67566e737e8dfe5544d7f2798d7d0f8c34a0f855bf21195bd9b8ccbe857894a2338b723485e0b3478d1a3a19e090ecc3b20fb655f14184ee6be5abf32e8d3648551076af910695766df1b19b3d1a6c69a6df5c7f71f868e1ae9b4171fdb5a1a89c7d9b6cb8283861033178d1a389866682653373a187514bac7e684052d31f9a3414aad3364b492aa79092e99b5cfb27e6807a0cd66d330d8cc685ace6e3bb4ebb2368eb94b4e16a4b4667b0eda6799b3c4523c28535263c98e317667b2139d79951e67a95155af3a195ad4d4c0d213052eb4ba935210292d19b2c68672e66c70d4810a76466c37a28f413e3cf8e41041cf31e8ee506fc1be07380499afc82215e64ef93b8afe65c89ee2dba0399aec5fa3319e6d9adcc8223350bb2b08f9a42e8e118e2ccc68b9c1d213180ce2d052e74b9a2e68e292c58b9c40610293394b9d46e8b992e59acc5868e866af37886519aacc721b3806a1126397016a39603b66a731a84498b8c71e8b86687135844987be1ee87a8965549d5fa54993b21079495549e6865499e4257a66a320f8f6d863c0b286363b3164a3b16aedaba1ad869e7245abb6b286866ae42fb0b082f99a7c4da13f9bb1813ceca8138a998f0d38e8f094259a6d9b22469cf11bac6ea7514ecb2de8a99398cc7e3b28e619a4c63e4c5560300996019a3c3469a3656f3d6a56d96cc822980522b3d99229580c176851522b3d89601489cf5e9a44ebf491922648a92421d98ebd8e5e39610a613f2d6a13d879cf5e37f8e7696c4ebf2d68bca3d78bfa44c90d63af8eb237fa1e59a5cf5a1f4a56d9a1e686525656f37fa56d9a4cdfe96c668f0eaa0199a2c7ea946668710295f99a0c54214d80ba132667f21583b63d18f4a2cfa25a0ff62e37938c1a8b88c22194667b99e83f13dfcb5a3399dee3df8ead99ec3a20e680b201ea23999dc07e99ccc8611d65372ad8aaa0cd64a39289c7636a9c6d928cdba36b9d2d8facb760c6a4a18bac6fa94d4c0b3198c0a22690b240861d721583b696855f387595f20d883fd452cb6e4525c97207a3e9723c4e28ba5b7f6df9b5272586aa7235b7f99c9b7e1a19cb599cc6821a49b6d28cca2a28c88f608e666f2e08ee999ace6e9008e61999c05e0f5819d898c502898665f05581a5995c0ae16f848d985db266d984ea6bd5a7369c86a66db6613205a0c5980c7ea21a65f36ba9ce21ad9b99967c2d60c9657b2aa8ab239b65730d39fc97bace761db9ee9955ce963d465470d383f9943d4ca5a2840a55364e32468899931c73a2344a77094932e29d96c56afdabe6b186c669c4d4b35285795afd6be1c156633d89661927cf625ab48bb3908b7222e6463292a49d801cbb6801615b2d1a15981bce8e81b6453273a50d913cb4a91461b32dfa4610ebc3ae91349072d98905006c43600660cf2fba0cd0d6c35a86c49272908925930c6e6921cdea39b60172c7a015413d04e400647333e88ea2586407360a21b2148f51852ccee90f614794285a1842c04600b8331841ccfa3bc60b31e58759694cc8a39b59e7679827e69460a72ad8ab219e60533c2853d15cc5720615fe73d896f54d7cf624d7473729c87357c9ca820ac5eff2dc998159fcb4659f4d073418eed7abc03a010888608e8a2d59dd6764f787664ff5dbb324845235c5d6b2a1a4c1754cb7e9555c57) (ReplayFast.packedGroup 6 0x60c448760f872213584867a18489121de7260e983e1c884d630886da60c865200384851b6ccaa612983e1b6984e2cb8b3211f875a2ac8ab619e87f61fc8a31121c4867a1c5ba60b5e732ec87ce1f05e4701d8aae2ad816297757335ec837e5cc5e2b5eb837e5cb57235e8837e5c85c7f2c68bb96dfc4da01586b60dfa39a9a15a83322a579010c03a010823949fd1061e596c1441d1066a0a15669d86ba6b5469b1a69c7e6df469b1a6927d6a0d10685586aa1ac9a81761cd2e176a2f275cde2a1565c670149beb0a080ed426ce8e4265bab21ea6fd495c2da0ca5253509933a10694f1488c91249e51ff0ed87bd476e0d281f51cf49491ce488925610291fd473d1ce495830208588260fe91fe0d391d9473d256473842247f4c0b0168c09580c1625804f7f3d98f7d49ec07249e501b01c90196e1c3569cf5b2f2d4a73569ccbc669c5b031619e856bfc50697646a71a9a3a928ccd3628c5aef0a7a541671cb529964f9b31b8f99398cde639855432229541670cbae8014d4b0609d85300c18235248bb2fa88b91fbc7ee300597791aa5d1658cb76833433b3d98339655cb6a80f59330efa4ad58fcf5a925510f2f4a1212d3cb4e44355437ab8301466ce8e466482f331852a20ba3514a2ce82331a2814a0cc363128e8233fa78239b527b31d9faa10a52632e08f75497c08e56a89ee869a0c9493c6168a3503734b85b640d854d3f9c4e61388fe5491c8b222a8bf543fcbea43f44df49184de6cb84ea6e144df13784d271952476fa9baa1409afd13cc4f24919d721458512658524713c99566e8851a6f044f313c924613984ea666524713c997613d9c3913cc4e213c84ee661523f491923e98584e213c9b31491d2469df84fa1429bad491daf66bb85166c0523f13484de58f521b009804205d8975483cb7e0488395482c4d209c86424169dce40992037508c0e99551fb0f29e7147bc90223f51e7561957a37e9581477e36e8d651c330f9f793afc5b68b2490720982168624837367a7090c0c30220d89061029271397c7e6946490720d8302102882a980924d20dd2069a291f90e1c0d64b9430320d92723afa6a220d920e39791ee3af91c24798bfe4a291de4a082ee37e9ebe442830249c8b6a220888642799c24978b260cf8e761dc9f622418386338a02e49e51df20d92724708e5e3af8e9e48f4e5f3af9e4249c88373af921a7908835315cb96791483720991c23a799c22c9920a209a18a20d909e3db804200e824247092423168e9e3108e5e00b804619ea10a96c847a5b09202477483720999c60ed88363158c4e911523f6708b26209920b4829242220802e01183269568af948ec7e648cc82621a521b4868ebd482cbee482521b4708e9e486922f78f8b3e3dda021487c8560eda03691b521b2228aae90b9262215a18a47d91e64708b5a939912a4398a4607aa16e36091c7471999547dcf56475e022471cb3e78f4ebf3af91d6471923d3afd21e479923e29691c28fb8ebd47cd1364598dcd3afd1f22d6802e011804200e9eba9198e7647d8bce2fe9132435921a3af51f333991f248c4ebf4918b5a3a788823af8eae37d8dfa5509239487d1c23a7921a3dd882a980921d486d11a48b51f33388cea9049219470d1c247c903249c4b0b2918bc62c28b0e2fea05e46c521304b896d474c5161429931470d1f247491c1472ce7e3da8f15470d212470a40a47251c3484804200ea57247051d3105842610891d247d9e424815f2b33b9f2949dcbea900521348492754a1ce7e3c5527740ca371484df8248452431f98869476c41e476521339fa1de66551f38fc92424849286107927679091f18fce3f24a1657395ca796090641b87da05e8245ff30d0a5f96adcaae2218b764a34ebb3628eb969ccb467fc56c39069ab61a386a269c51c710791f5470d1c210791c549fdb7e49fa6de71f527f6df86b271f52677aea02292352373929541479d1e6499520b0ed96c1479d20a49f840a107923679091e5550cb76550641b6ada41a1a2869e6db667714ba6757d6cb567d6626f34fa26d9eacbee64a4d771fb87ea35d65db1aea5d9930cc9a93067a765ea7a309c991d7b3c6f2935514f0c79ecd10bc42e32d914d9e7cc5219e678b33aa7890fdc2166638bb60fd678b296a13d849c5328498541804cbf27b5536b38e8f314a6d29a1019369419c97225a88aa419563f1359c3952ece2e80453cf58f94ba4f355430c78af94cde6d619b933552ee78a55094ba58f672f0c7a72d9e6c34e04d83a59e5c34e917536b1039369878e1e2770529b4b084024a6661379aa6119e4c4224aa61772ada1759e3c95a2a65bb76f29af61a89bb59e2de42455678710193111bacdea1ba5b630d483a120bc82e0bf5a276899c366ef84d26d85a276899b2e1389afd689c4d613e9ba93f9d97665584d264e4e173858fe566ec4164b0501f8f3901d590c12e7aca6c60e4834a689501f9e1901e4558f565908e7e52e99ba55064e3016a4e19e1d01e)) (q (ReplayFast.packedGroup 6 0x5f49e7260b984a14587921be88c51e4d82e60d984a14587921e2c43660e974e79c804e5f48b2e2c68452148852e60d984a1e2979e0f58c321b998523bb8eaa52d4c335ff98362cb8b3260c87561c794a11e2d84a5ff983601397d22cb8b322c686fa1b898523bb98321d58eaa1c7962510dde7201397d22cc8b1a10d845e7de83a24c244375d3971e014982e09f9e7201397d261598361449f7a1be86e26149832231982e144804e5f4846a19f9ebe3a78442613983e5ff8cc601397d2110984e60b85127af8e9e3788ab22ab8aaa3178d2a3558d1e4448902610887e31b84363e7907e03b878a02887168d8443710d8c1a77d8c3203b8faa4178d861905f7b5c7982e60d851260e974e79c804e5f48b322c6979e0e783d60df936560fd82e60f9e4e112583f02a982e144867e01397d23e7907e039878a0df871e60f979d7afd82e89c9ebe61397fe11285c27a45f630dd93657afccc6346585760b90be14498351ffde7201397d21ff846645547ff2aa8ab61ff832a1ff983a5d3979e0f5a37660d47ff60e974e7af979e0f5982e79c804e5f48aaa2cc8b1a60d839e45594ee114846a5238516138984a5ffa24633198421ff8ac26138d1a6148ed236d98557afde7201397d27abcbb28c85e7301397d22aa8ab62cc8b1a7ab9e722aa8ab601f83357abd83a2ad8ab22ec87c619e87c22079eae5d398365e786ae0f594c97abc04e85397d17a1cb322c683a1277caaa2ca8b1a25b8972277911179cc0920ccc3a20cc5beb2409e0560fc6e260c530b2aa8ab60ca520b32aa6553f7c3ce60e4f83020a649302c28e03b444b1708f81110ccba1ff404f013983510ecaaa79c40732468c09013c04e5ff8fde60b84fa10e8cc601c90124029086415844219085a6112977e173984e1ffcab22ab8c7a4c2444b331854a79b871614a87860e0971d110d82e110977e0a382865c79e465d34443094825e09a82765d3971e611807602e852a8de407360b84fa3f7807210f443b60b84fa3f7984a31a84424029056482971e01c843a791977e09c864236b8dc2171984e1ff985510ed82e13e8fde112983a31a84424058fbe10e8aae2ad974e16882860f4a3a64b0819e054a19101ccaaa01c806261095aa5d3520b612982e13e844a10e8aaa036854242f9bea79c85a140acd363684d7f0e08785231d8522cb8b1a6128eee3aa95251e4d74e5e7a4760f2a2a5112cfde01397fe60b84fa112974e0a1a28a40290561908792482984a3708dae3719856613984683a977e17187ff3ce983d1e4d82e5d3828613e8fde8a2900a415864216990163ea8fbe4049086018804e5ff971e0e0902a1e180e6331871602884c9112d82e13e88c62cc8b1a35f971e0e883820a3844a4ea87fe42f444b5c7982e13e843a150804e5ff8cc60158fde2aa95aa31e984231d844a40490164218faa1e480f23a7a20935fd82e13e88c601397fe02e9e465df82727a1852a6128dc237198566118f2635f5e872ab8ab642f87fe92092f979cc902246891e610a0966115beb0158fde13e843e4058faa01397fe36b9a82613924e5df5a83029826a03b520b331974e2aa852a891984231e8d1e240895a49e89aa611502b612982e5d380622aa971e09f80e603c800a240891a0699842268a53d231d02a5e7837a40aa4763f7804e5ff88c65c7982e13e93a614a806a48248c740a979e3f7804e5ff8ab22ab8aaa2cc8b1a03685060df839e4e993ee01a98529aa8ac240598423ea920a3318c8260b9a82317974e09f80f24ed890235588c56a0caaa023a6b69d78902611829603c520b6148b2e2c6984a3bb8eaa4fd502b2aa832e2cc8b1a2ad833601e83a13f7c67e1aa86ba60e8f2f01a98511b6c08694d406b3cb9a81013c04e01a86aa1a1983a1e5983101ac4d62aa806a4058faa1b68c7631c8c6a610985261295aa891974e5c7806202a827a03b80e6240837e81a979d1bdc9e62a646db01a90163ea86da61080721bd974e40a9e465c780aa3f7828e60b502b01a86da61080725df982e16f92093f7c4d68ae46f7013806a4018c1a1b6984201c902a4048fde1bd909279f5b7f2ec87c51bdd83a6df98521e598321bd979e0de83ca0be46f701e86f694d5b7f60e879654698315bec37a0f28ac20c1502b01a86da61080724058faa135902a5c746db4058faa121974e2aa86da5be971e25189da7fe56fb01884d640ac0aa5be46db121974e01884d661186da02080965c7979e02a82826df46db611974e4058faa1b6984a371982d1b6caaa891a6b65c7890202a9be9121caaa56a406b13584421358aaa01a404f135847e2aa8b2e2cc875a1b68486408900a013806b31d984256aa28a5d3404f121902a42190224028b2e2cc847e1d686da60f87221358aaa2ada686013806a5e787860dc8329121cb2e2cc847e1d686da60f87221358aaa1218c1a4019e727e984926128c0e9a180720159842891971d79cc4d62aa800202aa6869a9971e31d984a89198411b6c67e1a1a0a6) (ReplayFast.packedGroup 6 0x5e897222b083d64de400f000804e31b887e0568aaa2cc8b1a110800e1338526114801a01b82e62b0839e0de93c101bc5261338002056806e1bb97c25c59d865e6406f14984ce000815a01b8d2e0cc904603797165c686e210b8de25c940df056827e124401b5ca98b67619809003c442000804e31b806621f815a19f8c8610c8aaa2ad80de006972a5ea98b609f80921b88d2e0cc987e40e8de241a8fa676f8656328800e347890203a8329006c04e00084420378436056801a11b827e16486e212497c1164c04e110800203784366df449316da2b111bcbb28c89715006c44231b8066056867e3218a9e14484e25c3973e5c5971a5cb8d2e0cc86e2331903a411903e5c98d1a41a9dde45d90923788d1e3a78e0e1f586560068e122408f063bf83c60b18cb232b8abe226843b2698b9d10dc6ee16597aa5c5851242f40df37d806621f815a2aa8b322c682e62b0839e10d86d616593c242f837a10c972a61f98b603782c23e3833110dcb1a2cc82e60e7815a19f8aaa1c184360f5911e524937a10e972a62d827e0cc9e12999443b2aa85125cc84e21da971a1ce94d910dcb1a2cc839e2aa98a25cb9e2a14493ad013cc6e000815a19f807e14b8436110804e2b0843a11b89a226a848663498ca0cc895a94c991640e8e9e94091763be8e19121cac201980020568aaa0f584864298f9a24084929998fb63eb8fda77f83325be98b5124d4920948632050a35e53044870568fc247e446f019815a22890ae4299dfe3f0833206b83d6634443b2b08df601998620f5843a77888a110ecce22aa8b2e2c689aa26b986a256a5325408eea3d5a43e543404f110843614b8c6e21f8002056843201389a226a843a61c97a261a8d2e1b8895a61699163788ca2798855510ec52e000815a10c843a34b833240e846e5eb98ca1b8895a62099163788ca276f446f000815a0cc903e424852e01f867e11b86e25ee895a64587da940446f000815a0628bb22eb8aae2ad8b2e2cc846e33180ba0bfa3520128752183818511bc33240e90264118d2e16d843211b8c22378987e601988e138895a789848e09480a2050446f76f842e328981a256991510ec44201bcbb28c897c1013c44214b807e31b8002013806d0ccc5b68b3406f019815a5f097a216d8d2e156903a4109dde3ef889a0698902094825e05080b25dc404f10d9ead000c04e5f480020cc806e10dc5968e8406f01397d2000833210e985201b8436610984a60b8aaa2cb8b1a60d8eee1458eaa121846e1bb979e2b092aa57d812a0de9455121c04e32497d111bc04e5f480020cc807e794443b2ac8aaa2cb8b1a32686f210e406f01b974e0a1982d10ece6e39a8f1e3bc406f0cc982e791977e10e827201b443b01397d20cc807e00085929d2985210d98426128aaa2cb8b1a1b6979e60d8eee2b086be3aa969901bc04e5f4833201f8002164a74a614984a10d98423198aaa19f86ee1b598365e798323aa8ac201b8de24aa90ba0aa89126114437612804e5f4833201f800260b8aaa2cb8b322c69e063278946611843a1649e4683d84729d2977e1b5852204c98523bb827610d443b2aa804e5f49e060cc89466118c9e612807e000982e2cb8b322c6974e0a2859652984729d286d614881326148eee10dd83660c87565ff8eaa1c793290ccd83610e804e5f480020cc859652943335c7843a10d984a01397d200083325e7837e2c68b320e78b2a610896e24693e21af8f2d10ec436612971e01397d200083325e7837e2c68b320e7982e1448b2e1bc98523bb8eaa4ec84524f244375c7804e5f480020cc979e0df8b1a2cc839e60b85122ac8aae2aa8c8610d974e10e852633193ae317846e1bc98522b0984211ed1123559dd911bc00201397d2165846d0cccaaa2ad8b322c680921bb833110ed7fe02a805260b827e14480020df80e63e7843a11e98321a2a2e111ecab22ad8b2e2cca0b219e443b60b8512000804e5f4867e1b5a2e260c443701397d2321971e0008b2e2cc8b1a02285928ec847a42d85261b5979e0e797fe1d598320c1c37e1c793b9000c04e5f49e727ab80010bec9a244440035e7804e5f4843679c8aaa2cc8b1a60d80021b998520c182fa10e98422b08c6e1669e1a121839e4f04487133843679c867e60b804e5f49e468e885225df984a5ff8eaa4829172386443b12184350c1d85260d837a10d804e5f48aaa56a98422b08fde01b8efa79c867e0c18fe242988a2268a4f1000d79e00082fb0de9835000c78a13386fa5e798320b0983679c867e10e97fe1c7878641f90827938c1a3f586520be8c22000849110ec78a1be843601397d22cc8b1a14885265c7839e277984a10e93751e2c04e5f49e1a10d46fb3f7979d10dc4361ff982e60d86fa1e284e25ff882e21a478b10d8aaa1bea246610878a5d39e7260e804e5f48bb21e4979e0f594922b0a32a614479301397d260e974e10d878a60d86fa1ff9e722cb8b321b8983221a83d220b97fe1d5a31d1bed8361e2804e))) (q (q (ReplayFast.packedGroup 6 0x2aa8b2a2c6828a37197ee62c804e4058fbe06989a226a82fa639445b14597d9113cc6a31897f50dfc37e5ee40df00380de5ee84420dfcdc65ef42fb992a53e0208971037c01e003815a19f8b2e2c6844203798ca63b83d60be86e662b8eee63c85163aa94b611494950bec05e0b1d7ea03ac0ea97240df003844203783d60b140df11080de0b1cdc663340df056805e0a2819e3ef905e3ee90923ed9dce062867e44780de371844234d867e63882c65fb804e10f84d2164981d0b1c67e3248d6e3be87e1037c44234d85462ac8aae168846a3178cd237198b260784e216a8641007c00e00780de62384423719891037c01e19f97a600380de620911e62183d6017815a06282869998fb63ef905e77785460b182fa26889da6228442624a4e25c982a65e085b261f851619042fb0be844262442fb4099dce19f82fa97297d50becd362ac8aae3249dba3178cd260185aa13a920a520861a5e042c734d8ab22ab92c2168845211a844231792be6248cd213a9805037c05e056854603797d603a867e013987d037caaa2cb8b1a1bc987e62680de622801a2b08eee62485163aa95f61149635037c05e2aa911278189a224080de0698fb63e982c65c985120df80f10b1caaa89189466248dc662340df0a2827e62389465c9400f007815a113800e1b580dd003c01e056800e037d8960b197a5003c44e037815a151867e2aa86e611e8452119863200397aa62d980a62e805e0f5833240e90424098fbe11281ae5ca89a2121911262a400f037844e18c867e00385565f0400f037844e18c86e605685462aa83324108fbe36b845a5e69826607805e0f5800e0be81ad116c0de113863216d815a0cc8dae40e902611e8466114854619f84e211284928ad82520a280a211697be11ba37a5ee46331b9815a1518aaa60398d263598a2138864a76198ce5cb800e89198c511ec44e037815a11e980e63498a2138864a42f9d86633852e5cb447b037815a19f847a5f097aa5e685b634b84e20a19e2511ec47a155d82216a845911ec5b6116445f62e8ac262a444f056844e5e597f20b1c05e0b1444f037867e018844e401804e18c843d113c15a77f833260885aa45140df007815a19f80de11397ae5e997c25ea86d60cc85565e5444f00780de113815a19f845e11e86521b798fe62e864e5fd465305698d262897de193c332155d306013447b1b986d6635445f00780de11385462ac8aae2aa845e15586d66338cc61498c860038c5e11e98c5155c01e037845e017815a19f82c60568ab22ab98b65fc98f60138cc64019dfe1558d2a7c5445f017844e056867e19286d636b98b611797f1192cdae634444f056854619f9896620833240e9dce61f804e5f5844e36b9891113c6f26268526003988a1659dd9037c64a331844e03797c1113c3d601787ce056854619f8bb21f5845a423908a42587c619685a616d85b27739dfe3ef9792155a6668cd8c1209f844e5cf85225fc464b2ec87ce151867e19287c6196845a16985b616c84ca0319791192c7ce05697c216d833277f905200797a61518bb21f0865a192882213284be03184ce7a89771192c01e5e9865a1518bb21f0818a455a6fe11484be13197aa18380ba5dc97161449ea1007c5462ec864600787ce1f146331349809164c61233484ce13f82fe5ca448b056867e117c04e03ac0ea405443b334861213244372ac8aae83b42fb0be98150cac4e21c78cb612242cb13a97ed0b1c2ca0cc401f00797aa056805e0b182c2017815a19f865630a85560b2c0ea410401f056867e00782ca3eb832a01791f90cac67e056801e0b290060138ab22ab97ae5e586f20ca906e40f85564518d2a16a8c925e684333348c5d0cad7c6378867e05682ca414951a193a2ee5e687165ec88d29da977213385b27a842cb77f8c1a155914684e8c2a16a864e19587160b097722349799007c01e056867e5f098d20b082ca5fc804e4019dfe306855630a86550b2c05e05686f263f86a60b1d07203acfbe47e401f056854619f8aaa16d833240e9dfe773906a41480ea00797ae01397961bc97c6003951a5ed979a891852610d404f01884fa10f401f41a9dce056843219f805e0b086a619286561c5871e1c68c1630b844e00780a201384ce8d8980e60986f25f3404f7a8804e5dd97ce5f8860e15240eb056833236b903a41a9dce19f80ea5ef98ce63e805e0b086f219597ee30584fa75040eb1a980df36b97bd01bcab22aa8c7e3c7a315013c04e1498452117980e9d29825013d0be8d884666039ece609401b3218bb2013800e01b8526114801a42da321006d85e2aa8b2e2cc8b1a0e7801a5e897221b58ac29ce8756502406f003804e0008c8601b84720248b1a2cc839e2aa985e5e89722775406f1108c6e019887e056867e32184322a78596618971261c8d2e00686e26168de2155903a41a9dde45d9dbe1958ca232c8cae0b182ca3468d1e3a789023838e122268f063bf8abe10e401b61798622aa8b322c6839e) (ReplayFast.packedGroup 6 0x19f80de0b082c60ca843e40490920139e7e630404f19f80de0b082c60ca843e4049092013837a17297c277498d10dec67e03782c20b1832a10f900a4159ad10cac2c201397f20ca8dae5fb432b0b0804e5fc9796037800e0008d3e01b8cc65f385c20ca97de0f5837a10c855e52044335e597f234f806e0de832a3318ab22aba6ce10c8db65fe44332aaa4323c687110decc7a2aa901e21994ae5fe8d6e3c68dba5fd97ea2b089da5f9432b31e8d3e162901e5fe8f2635b42c30de84522ec818a0b0804e00380022ca8b2e2cc82ca337a26e148a47a0fb82860ab832a4b6437b037800e000858642f432b0ab92990c1c5c20ca42c300380020b28cc69ac85862cb8b320b084321f3837a40786e691e982a5d098be5f2989e1d5830510cc2c200380026c0804e1fd98da36d98d10b0c00e000939a2689b020b28cc69ac80de0138aaa3c98f1a0de980e5cb97ae63498d609f805211280aa408902e42c8faa22882c10dec00e00082ca3318ca29ac858634f80de2ac8aae2aa90be83ca47a781837a5e6847a05d91569af88690decaaa0f594ae4d9837a11740df003800213380de13884e6113858610c444f03784d213897d910ccfd25ca437f0a181b1037c37e037979a133800e0008aaa1619dda407981660a9b021fd8f1a603a38e609437f03797ce13e9809037c00e00080de331806f2ac8aae01b40df037837e11697ed0dfc4fa14098b1037c00e00080de0b2cab22ab8d3e3248c5d037ccc6037851214698b1037ccc6037973a1459729037c4ce003800230d807e11c8aae2ad80ba15a804901bcd3e7c5405f17f82fd013c05e01397a9017c04e003800201ba25a1fc98a201b83d6017800e000a25a1fc844201382c610c80de0b2867e1f5837e42342cb13482c9037c67e03797ce583843d10cccd210d8711037c4ce493844d01bc06e1f383d6037843201784421c48436334844f5f38502607443301782c6013867e5e18ef63ed837f773a28a5f640df013805e0b1837e134867e10f900a41580de5e1437f5dd8ef63ed902611097ee0bec4ea48240df16f9ea101bc06e01387f2628406f013800e000806e628980a1e880dd01bc05e013800e000847e62887a2407801e1c2806e62f42c303b9bea63140eb13a9f1a482405f0038002351805e013867e5ea98b203a98a60be98a215f87a21bca25a037987e62e978660282c21c984ea4829dfa9ab42fb03a800e00087ce161837d03ac00e0008d46017804e62c97aa2ac8aae2ad8b322c686061e698a20f580ea114846a1198c5e334980a13a948216f978605d804a02c972a0e79f6103ac79a1818d462ac8aae896949a5e187aa16f87066028c9a10c405f2ac8aae32e8c86317404f013800e000805e15f8019037cb2e2cc844d017c04e00380023518ab22ab805e3348c5e1188c9a77ca20d017c04e00380023518ab22ab805e317846211a8c8603790bd017c04e003800219f80ea603979a0be83d601790963ef8ef65de858689640eb32e80de328804e0038002351867e2ab80ea89690be11e805e12183d61f591564239c9640994a211ba6561c7978e1ea9781121d78a055825e995902276e8c264d1447b5dc825e99585be7a440eb003858600040df1388516607404f003800235180ea1c480de10d8ca2334853648f86fe003800219f865a1ea847a01397de5e597ce5f883d61c8948911ed0064049e4e42482fa11b98c277497b111bc5ba72342fb6039dd25e640eb1fc800e0008d462cb8b320be87a21c280ea113ddb61e687510bec00e0008d461bf87121969db603ac01e037cab22aba0f9007c53648f90bd006c7e6455400f03a80de007800e19f801a1b582c60be844211385aa16c85ae11b981e6048dc23ce982911be0ea1e5978d113cb1a1b78b2e1108eee34d86d6056867e2ac8aae12297f65fb844e37085163aa97fa3ce846e334a0ea3179776323825e8a69ea25f98c2a4168ac245d8e1111bd7e22cb8b321d685365f3872257642fb0569796013900677f84425ef8dc25f28f3a5ec85ae451401b03a801e0038b2e2c6801a5eb82fa1b997c61108eee5ef85163aa846e114952511bc3d252d42fb00385460628712168901e11b97c9006c18a03a800e151867e006871216882fa407804e404909277498da11bcd363228f1a35b401b03a80de007800e2ac8aae2aa86e6006845211a8d361108c5e334846e0f5848663e981e13894922b0847a6394487145a4768a9446f2c68b2e3bb8aaa635848663398c63aa8516888401b00786e603a80de00385462aa8b2e2c6846e63584866318ac20068eee6338eaa58d44872aa847b276911111bd01e2e88aaa2cb8b1a0f594ae0df8f3a3cc99023ba93ce37e94b50dfc86a45542fb06285465f785a20f5a4764d840eb00780ea0be97aa003867e11098a262c911e37098a63ce98bd0bec6d65f640eb018800e056867e11097aa03a98b10b1c0620179795037c01e03786d6003815a19f84420df805e0be82c663b42fb110815a)) (ReplayFast.packedGroup 1 0xf003801b1fc8019013cb2e2cc8751003c2c2003800201387aa1bf404f))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,14524141822477),(4,14315832778760),(5,14317174956040),(6,96949),(7,31183686820),(16,13423693340815),(19,28369841842),(23,8424893404237449),(26,32938752692),(27,31333131947),(28,3699591022661129),(47,15833180768905),(53,13213634720287),(58,18499644968463),(60,9293627408785417),(61,14661586334353),(71,7611458537465989),(82,13766483845257),(83,32139221164),(91,29583022731),(100,32936921749),(104,923708835992394799626),(111,7226151114709638),(115,34425137381),(116,26757124263),(119,27425579149),(120,27425327757),(121,17626203273404),(124,5315868105148994566),(135,6837815472627332),(137,7296520127323780),(138,7296516234747524),(140,16383072373901),(145,2198916658883004014218),(146,17073763356869),(178,30925477541),(179,15238272583739411),(181,7508385776350865),(184,12252776573075),(190,20217631886863),(191,15828877659785),(192,105667),(193,10351840919839271),(203,28501422229),(204,20493315102218),(206,8328099959344),(214,3754291407953403012),(218,13356179985540),(223,9434640984054276),(225,13215379550751),(228,40183944),(233,33460399240),(235,41756302),(236,21380013195),(248,7753914012998276),(253,14251959336593),(266,39209685029),(267,7335878853892539431),(269,32946113747),(270,16449638321798),(271,20073077033476),(272,62771923),(273,23381421615641),(274,20218437193225),(291,10351220965264902),(292,3908838338076682),(293,24607806105),(298,1125715986284631447641220),(311,8177090298945577),(316,31182098473),(338,16036111404687),(339,40024693803),(340,39354914319),(342,20492643227146),(348,7119289777199243),(352,181065),(380,5443132182185135118),(395,27955367951),(422,16792832002101),(442,32931145365),(445,28104007821),(461,14183106134609),(463,16655796233879),(466,25549431974),(467,605618015213880818563128),(483,16172475043465),(492,15146523655851),(493,15146523649707),(503,31598945434),(507,129725),(512,34426159797),(516,67202719),(517,15903245291158),(518,28642218644),(525,33071914655),(528,24609382061),(549,8882159390136474),(550,11406618723912196),(551,11406619797654020),(555,310076423789506979104321077),(558,33480354509),(560,15696548434117),(562,15695473642116),(563,15696547383940),(564,32125832847),(575,15833181032070),(577,27833745041),(578,28507736725),(579,28494066265),(584,1182774781673063344681),(585,850138490570293909512),(591,8671395412546198),(594,8671395410446998),(597,6414433838246534),(602,15970888681608),(605,13357121608836),(611,2236207381759397299354),(614,31598945419),(615,4223124271870850189),(620,3510866666510282426428),(621,2310107476485237277),(622,22825623914508),(624,16933632422535),(640,27025814161),(641,11758256689549838),(642,11759150178276366),(643,11759150178274318),(647,4565150862651231364),(652,33885639340),(659,11686650724760081),(663,14183645126737),(669,26893918737),(681,13238136266059289),(689,29583053963),(690,2310249450929689117),(691,11970670340647444),(692,7471473197640288),(699,34017225417),(700,15147331848340),(701,17418832654996),(702,16796599290004),(703,16797136160916),(704,150285),(706,4511792034520653),(709,7642263195390348310),(723,13238136261078581),(737,13238136269205017),(739,26130613856316),(740,11759150581194310),(757,14114515931793),(766,12393708111573072),(768,27291900075),(770,4758337853919071236),(777,201485),(782,33347719848),(789,3511010781703863309853),(809,16933632445590),(828,6777925769837701673),(829,33347194024),(833,8777846450663625),(834,8777846450663593),(840,33347178664),(841,17625670871253),(848,16455553885338),(850,27702433451),(861,53576381),(863,10981448363298825),(892,33081648818),(901,9024618095278252),(909,8918790232984770),(912,8777777055892655),(916,8918513877615797),(919,98997),(920,17350524261044),(921,17350658468020),(924,11757088458169870),(936,2254688741746790397964),(937,9023585660496494),(940,13238136269230136),(941,23932512403),(942,739295473156717556758),(943,40026006059),(944,1990149329749390343049784),(946,17140329846928),(953,34425137384),(957,9432782736202244),(960,49888921),(962,8777570231616681),(963,2310249451334429213),(964,2328765853883132373140),(965,67234991),(979,34422226103),(987,66421438),(990,25549431961),(991,4265433515735113),(992,28507736713),(993,14592735259268),(994,26078940292),(996,2301041589711654978714),(997,195407),(998,22280832846357),(1001,203529),(1002,207625),(1004,33468265108),(1007,207629),(1009,199439),(1010,207631),(1011,3898442266671648901),(1017,5851894027407911),(1018,6146009968129091592),(1019,28239563418),(1020,221981),(1021,4475783660685052566),(1023,34419606703),(1026,201509),(1027,67228391),(1030,5782117830693),(1031,88193),(1033,203559),(1034,32138435758),(1036,127681),(1037,7634449879056),(1042,211759),(1043,5174006920213449742),(1048,17414668774036),(1049,2143720755092259411080),(1053,213813),(1054,211767),(1057,204601),(1062,8706651596096695),(1063,93855),(1064,14868009003144),(1066,26737658318351),(1068,201541),(1071,45174824),(1072,213837),(1074,215881),(1075,8671258779164310),(1077,215929),(1078,27019522705),(1079,31998188233),(1080,8599498025885717),(1081,211791),(1083,217935),(1084,16383070510219),(1086,1876493624525753364),(1087,14872049166469),(1088,8176613566010009),(1089,16792828323893),(1091,2996179539890708),(1092,28507736741),(1093,276136600307031751799606276),(1094,129729),(1096,14041896262276),(1097,7614145858209928),(1102,220001),(1103,8670227165942407),(1104,8670227174593159),(1106,15146926024837),(1107,28635902614),(1108,170825),(1109,98476),(1113,217969),(1114,10314247464557060),(1118,17074569463976),(1119,8178677569393288),(1120,8775229330510472),(1123,15146525498010),(1124,14252498297486),(1126,34020895415),(1127,1118157804029904973844),(1128,15695473642133),(1129,13378874288150076),(1131,25279673387),(1132,11759150178277958),(1133,16383207119502),(1134,14321487273614),(1135,12956661290934345),(1136,33349817000),(1137,122015),(1138,66450095),(1139,51207214),(1140,5779596979229192),(1141,131231),(1142,8918789828746946),(1143,50412696),(1145,4548368743007840798),(1147,15833180736585),(1148,24275184046160),(1149,81537),(1151,25550742687),(1152,2716933309988328447492),(1155,13833189533829),(1156,4186954117812400785),(1157,16661580728449),(1158,25546276491),(1159,17350644555423),(1160,3699935565598757),(1161,2256065244646371381),(1162,8883526779060776),(1163,33887977631),(1164,50690207),(1165,17139789556377),(1166,50686623),(1167,31182112809),(1168,50691253),(1169,17347023047301),(1170,3665026206672904),(1171,32122162831),(1172,25809723488),(1173,14592593963652),(1175,8177094602594952),(1176,17694785372313),(1177,17625260328600),(1181,17139791923348),(1182,5232362016805),(1183,16793230977077),(1184,4620569624287471785),(1185,67236527),(1186,17625666899609),(1187,14871644696217),(1188,20438893087),(1189,5569595503295512),(1194,28491950096),(1204,50687669),(1209,50412688),(1210,34410425007),(1215,28239541389),(1216,3681070253720017546),(1217,153381),(1227,13769702949457),(1229,4493057397053534870),(1234,32130567823),(1235,6767926818665001),(1236,15832234676391),(1239,4548364061617734160),(1242,9024618760350396),(1248,33327493240),(1254,53565093),(1256,21380014731),(1263,5912387944550011462),(1267,66148476),(1310,31326309001),(1311,33460399252),(1313,213885),(1321,26488166565),(1326,34020880053),(1351,16655664113823),(1356,34005150367),(1360,14319869312144),(1361,6767377861860381),(1367,2328764795595381860894),(1384,14657823253125),(1386,55675533),(1387,17136699140758),(1388,17144231334569),(1389,23450554263612),(1390,17143951617705),(1391,33468279455),(1392,13081981577898),(1394,6767791535354425),(1395,16039743163012),(1396,13214566068241),(1404,6697561039388314),(1408,6627054722293387),(1409,16934037429895),(1410,54357679),(1412,33484296345),(1413,27295064541709),(1414,8777776389260469),(1418,15146524423307),(1423,26130210125877),(1424,7085622605193866),(1432,8879679293669934),(1437,6767930584920633),(1438,3284962043658266665),(1439,23397530905108),(1448,8881054486424160),(1454,14045667181137),(1455,2328765853329610073236),(1456,16791486146613),(1465,8883532701198453),(1485,16662251275439),(1605,31333126312),(1609,32139219112),(1610,16797136956100),(1612,15146520508555),(1616,7754814357316236),(1620,15965241806889),(1621,6777926045398493721),(1623,32805067465),(1624,8918442332754073),(1628,16797136956052),(1629,7611804286005905),(1632,16796599294612),(1635,14252096437905),(1637,64609439),(1645,4294045636832810511),(1646,11839102795292),(1647,17144362944706),(1648,32131618447),(1649,23380213643801),(1651,2365478844541708590153),(1657,3752000702277491721),(1673,14315974336553),(1674,18498971519492),(1684,17350255028404),(1686,3537448471198988335),(1692,4511584128113225),(1694,7330603511881781),(1695,4185966406041653301),(1696,4758337853920645636),(1705,4402422312391178288),(1706,6626916070092853),(1708,6274095890325525),(1709,28639587993),(1710,9019451219405349),(1711,16662252603521),(1712,16860746704530),(1723,11978432912009),(1727,20081805642249),(1728,66148005),(1739,11969020128410137),(1752,29031207047),(1761,25549425817),(1770,17617463625868),(1773,4401787484004968998),(1813,7224499296082059),(1817,4758656093816885766),(1823,29584888986),(1825,67194519),(1847,17624190746680),(1866,49370271),(1871,14038809516682),(1872,20079519484420),(1873,16654588274325),(1874,22722978325),(1875,4474338760936452153),(1876,8176613286291592),(1877,8706509853774489),(1878,49888918),(1879,17418568697005),(1880,17418568702658),(1881,17075374771400),(1882,27835835019),(1883,25543124622),(1884,20286484796938),(1885,16383071298190),(1886,17411574946458),(1887,27836912270),(1888,7614485953326216),(1889,3908425618297865),(1890,213845),(1891,181077),(1892,27022144150),(1893,13833189533832),(1894,16042292236455),(1895,3754291412116249732),(1896,16454879108267),(1897,32132126375),(1898,15146511048331),(1899,29584858763),(1900,15146515510411),(1901,16448427742887),(1902,16107785507493),(1904,16860476164740),(1905,24204364420),(1906,14252499091089),(1907,203557),(1910,26486067365),(1911,203589),(1912,11440147370611716),(1913,8177095005516424),(1914,29175148198),(1915,24206461155401),(1919,199467),(1920,17133872687239),(1921,28506688165),(1922,2153197032738893156502),(1923,27432946341),(1924,153357),(1925,4313548795871321242),(1926,44124813),(1927,13238136269738552),(1928,66421431),(1930,3807662936205324825),(1931,34013014681),(1932,9059252440496820),(1933,32928516757),(1934,24204103845),(1935,81558),(1936,50675353),(1938,1144975072032787807147140),(1939,199463),(1941,16448428265094),(1942,5590769657777778201),(1943,17626207201980),(1945,26488164517),(1946,8670227170405511),(1947,15828877659791),(1949,15696548432516),(1950,17626199062709),(1952,3446882592060413062),(1953,55390856),(1954,33213237442),(1955,26669745721360),(1956,20278834384912),(1957,12393711870980176),(1958,23399061130),(1959,17622838639791),(1960,10699422553873933),(1961,2337826603062436910759),(1962,7189451020506249),(1963,7436846110427797),(1964,27017948305),(1965,16796194517652),(1966,131255),(1968,12428894231633968),(1969,29712021682),(1970,3843903184819522692),(1972,28636441241),(1973,15146524973722),(1974,48053902),(1975,7507627165947014),(1976,1182775521026580179476),(1977,217903),(1978,10915477798539807),(1979,81561),(1980,67236542),(1981,66450110),(1982,4788929347997221),(1983,17143954774676),(1984,6777925770110070825),(1985,34425137303),(1986,23380884744733),(1987,26749511816),(1988,29583055499),(1991,34425137368),(1992,34022484184),(1993,7297272013985928),(1994,5911824444034404872),(1995,9023159384956969),(1996,11969020535539732),(1997,3699787515171247238),(1998,17070924280404),(1999,13238136261865001),(2000,17626208522421),(2001,17625667186871),(2002,9024618759286453),(2003,12428895703821865),(2004,1211263826574299211346114),(2005,6633810580962841136),(2006,11547633910583816),(2007,13357121610372),(2009,10492233734966797),(2010,16042560671909),(2011,8670227180917398),(2012,64828052),(2013,5588619561984085017),(2015,45956750),(2016,45956753),(2017,11687544483519044),(2018,8177645567419016),(2019,8142461598002838),(2020,28628559496),(2021,64087730),(2022,33468265096),(2023,17625667169945),(2024,25543128217),(2027,12428067177802260),(2028,2310106995455191572),(2029,4406374609231892),(2030,11757088459230222),(2031,11759150178275854),(2032,16383207119558),(2033,16863704746628),(2034,41757838),(2035,13352958760068),(2036,491976252532953694112836),(2037,2309507622560095775),(2038,1182342260393806694420),(2039,34022448799),(2040,174925),(2041,17350644531809),(2042,62487703),(2043,17138985554577),(2044,1182775028582410907161),(2045,14937669579918),(2047,11757088458445326),(2048,14321487286926),(2050,12389946037892),(2051,3501491284324453508),(2052,17414267706010),(2053,34425131207),(2054,1425850945823847446),(2055,12389946035844),(2056,67234975),(2057,7047339143139972),(2058,8776947720344196),(2060,48053914),(2061,33201667738),(2062,15695473642125),(2064,12528190827145),(2065,137993),(2066,32137910444),(2067,4493762392988131464),(2068,4494115953346694280),(2069,11759152459979334),(2070,29032788616),(2071,181071),(2072,64828040),(2073,6132957785691273),(2075,64087735),(2076,14866129955985),(2077,40183817),(2078,67236590),(2079,66450158),(2080,22722979985),(2081,34022478040),(2082,13238136257932841),(2083,4510276845343252),(2084,22967089928777),(2086,33484302002),(2087,27030008456),(2088,16454879106703),(2089,28367743155),(2090,29039080072),(2091,16383207118025),(2093,6777925769841634869),(2094,17350658477748),(2095,4402138085548386845),(2096,15146926027397),(2097,2273100447006618365062),(2098,27432946308),(2100,16662251282114),(2101,1736990112672211292710),(2102,9016002874722825),(2103,67207863),(2104,17625659043497),(2105,9471478259026436),(2106,32132910735),(2108,8530729728574633),(2111,1921998826287517700668),(2112,4223583046047722152),(2113,9024343482675401),(2115,16447354001037),(2116,16654588274331),(2117,16452058947727),(2118,2208536560722821863054),(2119,6837538849098884),(2121,6415535634976902),(2122,27025822361),(2123,4547097972903799320),(2124,8530454177733291),(2125,45700749),(2127,1182775521852833964088),(2128,1182775522677467684920),(2129,3393052018089203844),(2130,4510277783805993),(2131,47270541),(2132,20075359522853),(2134,23380216818196),(2135,16042699105430),(2136,13081980264109),(2137,17623652861118),(2138,1192337413392952388069556),(2139,11759150178277902),(2140,16452059996303),(2141,29580934803),(2142,12393711870976073),(2143,49888915),(2144,14321487258247),(2145,15969947823752),(2146,49888910),(2147,7259957204163209),(2148,6837401410671753),(2149,6837813727534724),(2150,15759486568584),(2151,6038981728046451734),(2152,15147331820165),(2154,13975596903566),(2155,4294759445659458692),(2156,27017947271),(2157,3898511326529268870),(2158,4313618889333612168),(2159,29712021674),(2160,4403268670215762066),(2161,4403268670215775896),(2162,17350658483380),(2163,17350658451635),(2164,8177090702156421),(2165,7755020652083359),(2166,16454885153966),(2168,4421283068725254309),(2169,2256063799249366581),(2170,27417975433),(2171,1996002546301737705101),(2172,7296517979840132),(2173,24206461153357),(2174,13357524263556),(2175,12393708110520397),(2176,33213237381),(2177,8737565265936925),(2178,17073763371081),(2179,16448427479207),(2180,4265433515727416),(2181,33213237383),(2182,64609455),(2183,6625946055496231),(2185,7048439730082438),(2186,17416687291012),(2187,189281),(2188,4185192348241653801),(2189,12956659805872145),(2190,6836439740124292),(2191,12393708111568457),(2192,17625670863576),(2193,31328406153),(2194,34022468292),(2195,14389803556489),(2196,33885636812),(2197,11758256689536526),(2198,32123213455),(2199,14389802781321),(2200,10281065629633037),(2201,14321487269511),(2202,20079519484425),(2203,23130361487),(2204,33348768424),(2205,8775843361131652),(2206,18281157157),(2207,20079521843721),(2209,7259960295104138),(2210,20073077033485),(2212,13216729580072),(2213,25813924904),(2215,3732916477632527),(2216,52223563279),(2218,13215385853968),(2219,8530454180627629),(2223,20218434833935),(2224,7261128526208650),(2225,14037734197265),(2228,7259959083209865),(2229,7259960831975049),(2230,14390073039497),(2231,16452044267149),(2233,4439649310553493671),(2234,32927468181),(2236,10351839440555529),(2237,17068231507485),(2238,6766965544996893),(2239,14251596992222212),(2240,586198478063903916389377156),(2241,4367733418490417319),(2242,4313618197298628744),(2243,12942795163788),(2244,28105611337),(2246,28105609293),(2248,6627123038336149),(2249,16035036089990),(2251,12530342776457),(2252,33081648821),(2253,12530342776463),(2254,8212348083182732),(2255,16448428265639),(2256,50690231),(2257,13080234118286),(2258,13217534860317),(2259,15829951401609),(2260,31320526473),(2261,3826102573794101790),(2263,16378768200327),(2264,16036109831814),(2265,3754182279005016196),(2266,25809665565),(2268,26222869601),(2270,4204719950711295108),(2271,16448426692230),(2272,16448426692233),(2273,33347162279),(2274,4439754863669760167),(2276,7010348564458771462),(2277,1299467168106156550),(2279,15691170269833),(2280,31317904009),(2283,16036111405223),(2285,6977933679333511),(2286,4440143131409745074),(2287,14179607584389),(2288,13215385853976),(2289,14041896524423),(2290,23126945889),(2291,129708),(2292,23126945888),(2293,2310107472457124889),(2294,6062589029399056),(2295,24206461151824),(2296,17626073516236),(2297,14321486209675),(2298,15146913442949),(2301,8670227178536601),(2302,16930540702879),(2303,181069),(2305,64577135),(2307,15969947824776),(2309,4265293521382965),(2310,2309719967764617801),(2311,4205462953214157449),(2312,7367717403566729),(2313,3772271310626167948),(2314,17140195888278),(2317,8424211453392015),(2318,11759152459977801),(2319,4510759496225328),(2320,64087733),(2322,16726531597998),(2323,23376050819604),(2324,66164421),(2325,14252096430734),(2326,34424315551),(2327,45956758),(2328,22962928639502),(2330,14868013200017),(2331,17350658719919),(2332,8776811894903492),(2333,55390868),(2334,28360124552),(2335,47526547),(2336,6837676288580230),(2337,8883328695494835),(2338,24206461147721),(2339,8670225161075864),(2340,2328764795595381598750),(2342,11978433175173),(2343,8879680367411766),(2344,17623379148911),(2345,7190143057090709),(2346,66421423),(2348,17350385572030),(2349,17350390028478),(2350,8388132922269838),(2351,8883537127237285),(2352,17350247147173),(2353,16449637535375),(2354,67230913),(2355,16380782795430),(2356,16933634019990),(2357,16860475116164),(2358,15973970956936),(2359,7189454645172868),(2360,22279223282185),(2362,66184908),(2363,16797136136333),(2364,33876429453),(2365,5921439236297348),(2366,17350658463924),(2367,29175148210),(2368,66178764),(2369,33882740907),(2370,24203315844),(2371,25817070644),(2372,13081973959315),(2373,8881608290568858),(2374,99004),(2375,8742587437762696),(2376,6627123442307724),(2377,7614279934628007),(2378,17419230342829),(2379,6132957785692806),(2381,28367202948),(2382,34424869544),(2383,28507738309),(2385,7613181492802198),(2386,13423695974022),(2387,6415535634980488),(2388,3898511325723962502),(2389,62487735),(2391,3392558803611570697),(2392,16451776092296),(2393,174927),(2394,4186954599251923601),(2395,8606190692905),(2397,22962928639519),(2398,17350251357876),(2399,17350644559535),(2400,8918514539260591),(2401,13081173905575),(2402,33347194056),(2403,8741766830563977),(2404,67230903),(2405,62484143),(2406,13238136257932825),(2407,12390349482628),(2408,3970570573867219098),(2409,13238136269204009),(2410,29709655725),(2411,122039),(2412,50683565),(2413,14321211220616),(2414,8777841881485974),(2415,16660765961903),(2416,29043274376),(2417,6133578140294794),(2419,24337789573),(2421,1792492791837898116228),(2424,32670838453),(2425,17625670865097),(2426,10066998415078414),(2427,13769690615839),(2428,4620282295109085237),(2429,1792726980670341587590),(2431,605618015141862262730293),(2432,50691245),(2433,14538717854997062),(2434,6777926045390630453),(2435,30793642197),(2436,4439156316495236758),(2438,14182007218765),(2439,15829951401615),(2440,2199312553989791895719),(2441,67230895),(2442,14664815948433),(2443,3754291962407887492),(2444,14867740567176),(2445,33887977655),(2446,3970782161138690180),(2447,14940098106510),(2448,3500890259753341062),(2449,34424869576),(2450,28507736708),(2451,14321488044679),(2452,8600133716494996),(2453,10351221367918095),(2455,9434636551461380),(2456,8628502081608248),(2458,2328711811237892155540),(2459,17625670871193),(2460,16035841395332),(2461,31320001161),(2462,34003049119),(2463,34404914847),(2464,8178604277584548),(2466,98989),(2467,1425850946901786141),(2468,6767375970229289),(2469,8606188851741),(2470,2364720687567690043964),(2471,9018623878515209),(2472,66421407),(2476,31317641865),(2478,16034633436815),(2480,17624191322306),(2481,52769415),(2482,4618309484540093989),(2483,2300987368115119936166),(2484,1192337413392882056915111),(2485,8775501788295826),(2486,9024343474786969),(2488,2153215047137264479364),(2489,3825396545472490014),(2490,5005819829559822),(2491,9638992945679),(2492,16796195593360),(2493,8738941809258545),(2494,21381067406),(2495,13219417114764),(2496,33467740819),(2497,7754467668747930),(2499,33884328652),(2500,66450079),(2501,8776879538801800),(2502,8633253143079082),(2503,17419512677549),(2504,17414671144090),(2505,8775229331034760),(2506,7191376240384649),(2507,17139791915673),(2508,67236511),(2512,2272848033494997996676),(2513,17133872688273),(2515,8777906835777170),(2516,27432946313),(2517,16797136160921),(2518,16039071025805),(2519,16039741299332),(2520,53302546469),(2521,17616659370151),(2522,16449638322343),(2523,16455414144143),(2524,3392699689545523247),(2525,127660),(2526,11970670339854868),(2529,11839102533149),(2530,1182775521371123118121),(2531,16039743135881),(2532,14587881891869),(2533,45956761),(2534,17138171854489),(2535,16173551937170),(2536,3391712454533980680),(2537,6624438387745288),(2538,17418833472196)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30452,get4 s30452 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30452 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46451eb33b8dd5038ca5603851a7334875945ccbf690d5147362a43942eca6a37447fb367a2190eec7fa2149d7a0eea00d425cd7607190965b850b7215a1893f0c1c642e4eff374915a45790e652191a62824b932ff8e761dc8ce62959e1e23691867fc90e62e44d770718efe2b4c1c65b845d71349b75071e51a07190b50fcce8e1d441c74468ad29e48ad23f083f279081c61758be2397914635d959e55495661f49032554959e566955e2d6a5fd451c1c617583f22b48e5e3f09e422f8881e28091729558d76360958a5668a6a77ba22e46f4d771028ad3446903247a81c63978e665c197025ac96962b487d21d98d7672d508f114997541bccea4084f2f890a3e10fcd11a0fc950e5458f2e3d7908d3cbc3f2545937a5438f2e41b908e536882607185d62d7914687d506f4278f2f0fc8f2d3f0cfc240c906d3c7e4ba2a443f344681c62fd8f1e20983b686283f22cca43647151fb2ed87bd45dcba63cc511f359901d3f0d11e3d6911a5c141c726881c63f08d6658c4fc326881c644789a207191765998fc2397969679095963a796a239991ea5ac880e1d9882a72f51eb207a60258c517726881c696c9631447d0325c04fc326881c63f0917647a903226881c69a8911d47ac7ea58c517748e8fc326881c63f0511f5c1950e5a587d25c0950e514832e39996a25a582ea6b54fc35148fc254350bb10295790f2c12e90741c70f294ee07183ca44790b945cc3564cd514744c90d69829242533511f96c94ad42ed4ee42e881e98094ad42ed4ee53690325309e4251c880e446882a490951654494ce399876637f9cbd42dc7ea52b50a707b8e7115cc1ba26483be07f85710f2c1c60f290971029eee55e4c9b3218c9a3bb507f032824d28eca3a0c043cb17581c60f2840a790881e98095353dfc35656b93350f2d032102882a4909e42446959e559959a39d8bce9b98f7e0f24f0733b9f590f2d58a54d84224aa8a8a04ba5b5071c1c60f2909e3cb45ef3d59eb911ec63a17b43cb071909e3c141c707183ca11e907d424ce7e3d4506b06e9f3511ec47a0f247e72ce83f911ec7e6104841e48c94710f2d4221f9937a48c8f05071c47a41a81c60f294ce54594ee2f294da2d78f2e10992aa241950a2968bfa44c90d6982908f40c95110f2c41e071c32e11e85d64de94224fb91ea516940a40c8e665158dfe1d99ac63c184220f292aa68781c687e508b2cc83f911ec47a53b847a3bfc41e508447b9a88efe3c184793bfcefe4de508399f9d2941acf56475906941fc41e53b50733d896e941bcf623d9970941ad1de40c8f664e045d754196d25bf840a5649e421754abf04b8abd2d9c12a81645d71079441038cb660389f290bcc5d60bc9371410c2ba01d82b540fd9a213d9bc940bd5ca5a3502339da13d277c9de7249b561ae9cad277c9de6dc86a27384fe368e9b2a16c9b193f7dc161739a413f6cba62ea81853f5cfd66dc9b3a144994d3f5cfd666984fa6624fd7141a0d93f2c1f63f2905d3f4c8862228a2a0c04fc310095953eecbee38a8f31386e14e3869dc53e3c5be6e74f732aaa7213cbd37a51c84125434f1f3c1959610094513c1c41e3bfc40a4e44eab8f2a3d1386c07e0ab4e1300d80220cd4e0f087897532bcb7632b49bb299889226e4d872d68bf932cc07e8e89dc23b94caf2fb94a6878a7a9328ca1a1c2464b6ae864a6a14c7f31f8ca26a8869e70a4ca31ad86866a74c7f6c99ab269a4c631a397d51b3e59e2ee46bf97c86ce1ae86be6a146cf6b286ce6dc4c330a5826a6794c2f39d8f7d30acd9a3a4a219308c8326e14c1b39fa5e5305cc1657e8f6e48a4c173db922a3d695fd300cbea2dc99292e7cb9e14185126cc4b9f70e84fe6d94ac70bd8acd2afcb7e7e24aaf2a18da12a7ca6a37349df1a1868e6e6440f8f0a2aa109840e55f49af4b991de2cd8b2248449a715e8c022b1490f24389a670b86866cd49a71ae868e6c8490f70f9b261a89c29231c85647f48a318280b228682a6090c17609048774ea95d61dc95e9219cc6a1439d4120bc1a68119c65208c15a1369d851ffe5ee55b47f73878df11c9c72659647e3320894a2d08d161f6cb72233466b19a8df11f5d66259647a31eaa3b91e6cbea7b547932dc8b411e2ccba3cf8c821e283ea1e1a49a05c8bba3fba22a894478b320894a2d08d162dc88ce94fa49a0f98fed1e1c0c27a047273d9965d1c7cbf227d471b2de89651c2c3027a78da11bec52649346f387a99b11bbce5a65c46df7ce890e2d18b5251746d317e82ad1a9cdfe1df86d1195c6a64e5465319586511b6c02280746d710086a710284064ab4657100840a4fc46534e2841e555464f10692ed192db721a29b5518cc31a0e445d70bd82ea5084593009a009155c40a560448b3d894f1121cf7221d447b104947111bc40e4b542f30bc94ed118c40a5bc445f168901d116cb763c4444f799992910cc8d26f9437b024a6710cac5d61789bdd0b1cc9286642c365e84f671340df9848759) (ReplayFast.packedGroup 6 0x7169b8213f80561549a2e2479d0a31a90163ef8faa067800a03980ee9a6837632391a26b6491f1bc855268b99b27169b8213f805631e891e10a843e73c91a2261dada1ad9cb9247c2524058fbe3ea819e0028d31154c25266c97120a89a661548c767424553029971273c9c5a6e084fe1548a8e16389fa10a9c1e401815e16ca3911bcd9b27169b825a686f268b827e4b3891e240972673c898629a9cfd261c9022509785247d69a4b392ca2988a9a73f46f371699b25a6891e240898673f86f229a92cd261db8271689865e1dd0a5e18865247dc5a66c8a9a73f86f224792c9406c9427834d330e080e52f0ca6a49e41536e09c5a01d818a28f82aa9e39d0a1408d3293781da707815205897926999d0e16ca04a2a68c8e2408bc134cc2aa9e39d0a1408a3e062858e7079792743a1722a69a66240894616c815e2f0dcf2854901a49e90062f0a3de77f912e15690c234c89bd5e4e78e5e3cdae742578b88ba1f531ddb8266c80a671684fe73ca69a8e545536e09c5a31e951635ca04a73c8d3e7438c76707855289f578713f80564058faa6a08dae699a17274349876e09c5a5459cf231d8a9a2408a3e13f8056062a26a406927a40190162f0a3de7939dfe3ea912e6a090c269989be85c898674383321129c1e6f985fa84d578301d82aa8de570301497028119a815decfaa067800a03b574f707977a5d3577f36b9d0d5dec0663bda2a23eb57777169a2e73f974326a828a019974206c8c123198fae7429dfe9ac972e707577331a90163ef8ef65d3cdae6999d0e0a9a1715d0c0660a289aa83981b15cfd0aa40184295cec06677888995cdc51a3e98dae03b9a8274380aa699a0ea6f9573324099b209f80662239cfe25a89aa06c8fb63eb9dde77f889a304972e4e69c1d5cbc15a7d9855a6f985a616c8cc61499e6e699572768b9c5a09f80666e084fe10aa396405800a8bf5723707815a0cc570f6e0842a13e9cb9068c15a019828a5c381a23eb9d0a77f971a0cc9d0d5c7da2e0199c5a6e0971e4058fbe3bd9a665c3a24e73f570f0a2970e06c571f10a8c6a13384d27429be631e9d995c6ccba14b9f695c5da2e0149c5a09f9b8213f8c7668a81b1068c91226a8c660685713323a039247c91e2459d0a9d69cf15c3c9aa9d49cf15c2c87a53957071449cb95c0c156095819d5bfda6642a9be55bed6a6596848257956eb286a0a15b4d5e618d96595acd6d65b888925b1463f4ce863e57943830e09cb95a8d4be18e92c51bcc28a09d82961bc443316a85b216d84315a6c87a53c4f2f39f8eca3cb46f369986f268b46577848331193c64e195569730f8c5235b568f2959ffd599e35655c565f548876e55856439b29c9958dc326967a51158ccae61f7464f100864d589c4e66c3560f2fc95f557fc29e14c55fb2dd94a6878a75557dca82262a62e7b555db382a12e51855d7158862a8df861d05ec17a3dc445b2dd845a65c43870f783853b0c7663b05507541896556ec2d287055af1faa3414c9c1964c9555f1d9955d567c45214e44337438432699549b2628a828609499566e1ce192559765e9c4a2459c45564e7666ec558b24f8d15559d1d647753074c18559557cbda0bd9ee1555e1321f0555343b91b1533d4ce92455373f4a1ad032c60a032486701588651fdce7a1fd55271b9a4bd546cbda6cb4c6b31aa26153bc1c653b50a32dd90a1545c08e9d75513312a6d1543cc369b8550b38e9e5d541c882590550331e9abd536cb5690654cf3a7955d116cdea11654c30d48b4152bc8627a750ff0c890fd526d06a0ac50cf3a690cd290c97e2904a3b221888a28e4a1f23d8a1d525c21675d53973e288b9090cb82392831e9cb92360e49f7209051a71579395290ca427ff50a30c690fd3e4cf8a012856a1f24d071eea1121f040df2dc8aaa4a3835639f884a96b87521d691a619c80d2341935204a90a20c68f8a0378ae63e440df2dc8e7e1d68aaa3419352342a0d20374d0739f8b722aa8d9e390929a341a611524e442522d29a886498f2398719090d47a3bb40cb0328a2609048bb2aa88ba2fa898d520c8b22be40df3a18b722aa95ba03748972aaa60e225547328b8301517cb7238e9f21516ca8a91c54570c0a195013c65a570874a93f804e15b88168c1545333b9c75510d3521d6540b324a68115cc57201253ef0d480fa0e853cb2fc99414d4cb4220593514f0c23646d53bb2368a424399fb94eccd628ab53af2fc8d5a3cc8d4e960a6c14e5e622933411f0c5811d429ca564295393808932a3a49da14e0dd6e19e537b86485314ddc21686a998d4d9ce96217a3f94b0c862383c83685f83023834837218883608d92c13c9cf263dd53633a5885e3d452d74b599954d1cf423549e894cdda4a66d9bf14cac8563d2530b21886294bbe0224b5c8564b0cb3e0fe52bf21583b61f252af00d834a831520b31292094a6cd9e0c0973548cce7e3d5a02148acb7a3b852132c79f21482cc5236851ff0088456045a125464c216)) (q (ReplayFast.packedGroup 6 0x99c971a257961a7c7463f18f966218d863a4be4c7370485aa6f54c6b14ca1267219e69319cf5a5bc4bc34a08ee50ffdfce0ff4a7f05d83ea09349ff7ae9db5261c98669085aa68f498716c8f8d247d91e16c996d245c29609f9a21039c0e666a827664741b314d8cd29a041ab0da8755001c1aa00181b1232cb2e3d048a34c793223d79319226c85a3d340eb05d80e9219c00e5d646fb05d86021e146576f89bd22b09a8d156d90e0a28011140c42653c438328587b10dfc51a1399bd90ddd8d66318ac25eb423b0a3a7a1078cfde16d85b269841a33d0815333584c903bc90223240eb17ea5c5039c29609a9a5d022c25208e405f71680ea73f837601780e603a9cfe03b9c5a8e8852e166992668b8902254974273c405f6e09c5a0179d0a14080ea73f808a2688151017db82716808a03b80e60689be613480ea73f89a20179c1e0789a2e018828a06c8fb63eb9dce77f9d423049f65078dc5a0689be616a84d232e9cfe26898da27b807673c842a49e9006402890242a90569629a660a7934a80981ae186886e29d864106bcb826bb8e7e8fd41a332e8c7a34d852a64982fe4939d7e112405f03980ea73f80ee716808a26881a268b80620a281b23ed9dce40981ae699805e6f984d2480405f32e852a01741af63680b20789be6134842a73c88820208f8a3fb41a363689d227c858e06840e703a9cfe0399c59054c15268b89ee4889cf103ac37e32480ee02289e668b89da73c806671689a20e09d0e34d819e7428c6603a9c1e05681ae5ce8fb624090261569be60be9a660a9a115156c07e02e852233482fe05086122a0870903ac0ee0df8382743819e7428c9201f808a2799a2e2769cf20199c5a16188a211c9a661488ef603a9be50e0c37e02289e668b89da73c806627889ca71689a263683827078586068c7b20684383056865606b437f02289e668b89da73c806671689a25c390163ef837d078c52a9ae419f2569719054c28a018916a31a40ef05499b2716838273f8376022815271699b20e080ee68b80522689cfe0a581b23ed90263eb9dfe06781e2707972e307855a6f980aa13985aa123455b32e8d3632486fa149992675f84ff368844b1848709078c08a0549c5a66c838203b9a2e01489a273f829606c8fb64098fae77f819e3f185868969a660ac81e202981566f984e616f93125c08a5207d419f68b99b27169d0e1129be65c89d0e71699b273f8296161a26e69982b246d89fe4c340ef66c838273f829602289a227b859a8539e1a73c891603b896a52a40ef01684ce1499be602a80ee3e78fa279390b2112889a7438c0e067848e16a9c1d0e0c08a26889da2799cf268b805a09f81b23ed8fae3ef90267779dfe417a4e274284fe6f980aa139844a7438382707972e16a8c1e12344ff2799a2e2769cf22688cc6149991633d890229f889a0c08c1231b972e7449c1e34f961a78e438309f8cba5ba9a660789be613985be19041e332e8c86769852675f8d1d068c86e455419f84392ea455415366c9c5a02289a26369b8201584fe0549a2e5c5827e73c81b222089da3238fb63eb9cfe773902677f8c6a89aa28a7428c0e3048c72744819e36e9d0e34d8a3232e81a2707815a7d9855a6f984324268e36721894a96241a3636a25a7a99a669959be5067c9da73f88827169b8236e9d0e32e93b237a9641054dc5a6e084fe26889e627b9cfe73c891649e408b06781a274281523249c5a0e0808a054a25e73c81e268b81a27429c5a161974d078c59a0aa81dd068c152716808a9aca3a251e9c1e1669cf268b81e273f977624081a1078c152022a3a21669a2e51e9cf2019a78e25682520784553716837673f4153054819f73f969a29a9709054db82716808a5a6815268b8062067895a5dc9d09067d69a02281529d4971e73c408b716819e73f808a0ddcdc6742408b0679cfe716808a05380e736e9d0d022d9b2039808a68b819e73f8552716827e0148c9216183765cc9c1e3eb9cf20569dfe22091120cc9d0e32ea2521bccfba75745537839cf226a891653f419f66c9c5a0229a2e09f8052039855224086f2742939a707815a06797363ed48030649ad91bcc90228f9a2e716969a33889424e69cf2707815a0678fb63eb9dde77f972e0cc8c1222791f28f7455366c9c5a0229a2e09f80520398c9278381e2742a69a5cd8fb60dd8383812977d0ddc586067815a70741e368b9c5a4e68a8e707815a0678fae77f8332743992628684ce14996fd022dc5a03981e2707859a022912269985b2786a14e324a04a93c9d0e36b9d0a149880218994bd039d9b21bc80e60dd9c5a5a69cfe2409b8213f80561549cf20e0a26a10f8c727448192261438309490163ea838203c455313f8bc10ddc9020949c5a6e084fe015837668b972673c89427428c6a5cd90163ed97790dddc5a6e084fe01582a26999a823e8900a0dd886674243777169b8213f951610a9cf1039c0e673f969a0dd8a725a6437729a94fd039c6f209499b2) (ReplayFast.packedGroup 6 0x2fc8d663cc8e3e8749dc54cfcd363688cba7bd82be03fa0863b98b1a3caa43676b83e60934e1b32c804234d8d9638693022fc93ca22096714c0cd963248e7e34da04a115886638d91da36c867608a4e1b20e82b238d852e3b94cb3356804234d8cb23868da232e908314e81324478a8d386ccb221e80423658a122868e1a0ab4f8742091dd386c12a1178e1a14d4f1f21591dd386def601b87b22ea8f2a7c192e932ccd5a0108d3638683023688c4a32e8c1a2fc8d663cc8e3e32c4e1b3248e7e21e804234d8d962a09fee2869dba4e6a04a7838986115a24a4738e3636c964e591965259594be22482f63e19acd356c87a0108d9e366928638692fe3568a923c782321868ee1356cd9a3678d36356870a3598d9e0c0861a181825a117807e4eb9dc54bfd33a3d9933d386c04236783023668e1a4bf8f463a29d5e40752ff18682b5386c0423668d9e34d8e1a11786061c28d5a90882c5386c04236783023668c923b8861a4bfa04a4eb8e194bfcd66909522b34d8cba6498da22898719372c53614c8cba96340630189a0120bcdca4d69bd5014ce7e010950248a8f4e6e99bf265e9a027129e06056805202a959620b4cb332ca05148acdca31c46576a9865616a9c0e6a68ac27064c1b3068a8d44fc1ce35a4faf39f92293c7c45e18282313b8cd36324870936fc37e14d42c30b0913d36dd4a61c7a049245c9163728dbe7134db337c9d5d2c0c3022a399be48a49177128dc273d488b2e99671175c5d63b88e1e485423308c89162c04887166853511dc5e2077807e11d483b221888a51c423320e99dd010c87a0108d3e3d2823205d86027a68f4281e8e8a3a48c66369cd5e48542333538a3a08c4d4f81e8c6534ee53a178927934bcd3e9b04b0369282627124a1704a91dd274cd3e269483b6808276688427b0738d6d075c27a20e81d526ac2863eb455b2858d49018db2a1569a4a711806210a8b0299749170a2825e697416b05a9ea9219cc5a485429b0a68866712891666a48670a0828a65e483b0a182790a6da02245990d08fc23e0a645d739e9215174c07e59042c31099251010e07a01041df0b081de6e9455b71189aa712437f7d0a14d010c87a010901e0cacc663d08e923a28c9235492150a6dc523699c4d091c866618423f36d8dc274041df0b081dd08cd34640741df0df9959076c55a65e9a020a09c49075c28e643404321e804211785d657f966d010e07a11781d60a6804227489e60768986174816220f8245076d11e4484043075829a11780424488986174816220f9301010c1d60a6845e9a881de058a49a010934607641df075829a175898642c823a14d84ce0ca41d7232845e59b8c660588f4a3d08b360758d4e35692fe08ca2160f9823d075c45e59b85d6075a1ea14e41d731e8c663d0845e59b81620778d5288081d5188e58a2cd8b2287b429b20e86210a4c29a0a4432b9e3832a36c8dca714432b0ca9bd67049cfa6978d2e8af815e75c41e73c78d3a2e981e5385ce1e3854d3b35c8d3a3c756db75881dd5a6c9e63cb45d721e85d5073cc8a07345d717591f281f9279175c45e426969a175566f261862659b569b02ca35e261966d175c5e242697821758dca4c6d31a6e945d771285d66f55347357934559cce363cc566f1c9a07e1f553433d893414cdd05a773a27d488d2228eb4fb7468a4c9078c1e24cd491f2479979039c0e63ed997959adeba23456633849e01488ccc68c980d2488564389d8ef1574ce969d9528b7e7928a13254ff3ea905e19050ab42a9e8d092c8a6092423b08ea7a54d7c41e4a9427b09e99794d6c5be6974fb73ed9c4908ec23a0999a494d5c9022a6532332e8a1a768513f574925102dc0b644f407301c9cf1261c9869dc531f01fa4d509ec27a680531b4c69b290b0c2c213a84e666b4c07301829a4ce531b13584d270c425b09699de099990d4c4de6639591114c3cb722de9e054bac3ee47752cf0bc93dd4b2c392477528321892e549ed5e63d995e9488c0ce782520392796a547cd5e63d895ed468deba883414b4a28ef22de814945ade2a6284f5b45a8f663d6935945ad35e4d55123448966a3d89671448cf663d6966d42cd31e3d99319319dfe631996ed426d09a8359bb9426d09a136a55e6d6509b64f84d666445eb262a265178c5e217a9cb21359b791e4db5a1369bb91a2c7766d0868a69d47771a186b66ab45eb88785e1177c5de6de993e1479b59177c5de141850a66b45e7572877650a45df72c850e664425b096827a64745db2aa8791174c5da1779bde1749c15176dc0a73985da6f345e36f69afa1429bb9177c5e61779b9d0cac32a6f79b9e1789a3d0cac5ea0ca85da69845eb70585ea69050171819e9d401cf6253e4fdf36392153efd6da3d896d50a4c29265e4fb709b9a493ebc25a6924fa353c8f6653d4f9f3b68b41122c48a53e4f8f1819ef13d3ce223494ef74bb91dd156c9161564d3304d840d31dccba3328ef1257c07e2578ee6586a4d5257c07e))) (q (q (ReplayFast.packedGroup 6 0x7bd911e09e99c285c89160b2c29239f8d3632e99261108da22de8a267db878a1c686fa0fa845e550895d09ec0424479ef639f806e09e8c363248c8a890845e45d8b1e3b28606846427b447806e09e89160108d362a48eca36585d509ec0420148e7e01b887a34d8cba649827a20e8e3645d92e6916a002368427b0108052447a04a01b887a2a4a78e367825a4c58986161909a4be406f014806e09ea53a245427b01b8042014911e09e829224599c27bd8e7e34d8c7a32e99260538da22de821611082be0f2811a0b2a1461ec87aa49984350b2df4a923a10109ec2b601bc05221e804201ba53a49e85e20778c9201f82a611c8d6616189861c98d9e18788622a3812e477406f0108d36447806e0a48a1a36886562a3406f010887a39f806e812a2422e08f8501bc042014806e3068042014806e0b28d36357827a3658a120ab87a23579ef60108d361ec8f2a48587aa7e547a3014804234d845e26191ce25742cb6188dc2633427b367929a3878b0101be33a649405301b887a31980520b2804234d888609e42cb01b887a31980520b2969a018804234d8c7a32e8a32344858e15e871e1f58a7631c471f3678623186870915ec87a31989867bc92821f542cb014887a01b8c660108d360b281ca09e42cb44f8c650a6cd369c381ca28c40634d09339014c2ca2458042018829221e806e3198e7e34d8c7a32e84423448da24d28fde3169ef215e805211786fa3e787a1014c04201b8d369c389a221e8c6634480620a487d60b284ce6c0852e0a6805115ec87a0108cba34d80620a48da2085857a285853115ec52e958429336782910b2c06221e806e319804234d8a1a0c082923688c363128cba35ba6ce2f04293366861a1828ee2117406340782ca08c887a01b8c6639f84ce0108d36245950232ea70e0a487d6368898620b898a161806227a85790a4c04201b82ca21e8292245883a31e8c66344844232e950239f8d9e1888f8e52b845e94884563d3840e2e083924ab8335188c52e3e3845d0b2c87a01b8c660108d3609e829201b887a3198f2e27289e239f804234d8d620b287d6261857a1888a9636886572de8c75188cd963f7457b2ac87b23d142cb0a4806e21e8c6639f8042367816a1878a96218a6da103429321e82ae04a8ef5076cd662a6a04e3eb88823879d5d06bd17698f41270e991dd01bc87a010806e0498cba3658d9a84d81ae261853e0a7a18d06bcdbe1c94127447812505acd9e0c09015049c126245804234d816a368806e0b2887a076812615e8a2606b87264bfa1ea84d829231c41af344853201da02606b986230198c915ec06e05aa1360b2804234d887a076812620e89861c98e7e34485329ca8e3699b416b0b2804234d806e076857a14ea1ea01b853a05a887a4a0861d05ac58e05a457b0108d9e0b28d3621e806e0768126053858e15e861a7bd86223d1457b133861e218857a34492fe34c80e515ee75a2979bd673b9b76697973e70442cb04989160108d360b28da201ba13621e81da049814e070857a57f898515ec7267fba02a892965a594964e59596ba83f42cb0108d3601b81da3728042049887a7f79ef61868a160ae41db324a14e0438bf23cc8e2e485412701b804234d89e6043812632e8d968b68539049c06e279887a0108d360498a9285c8a9a367a13626187264738e7e3b28d128909f51049c04234d806e279810e0aa8531043ddba853406f010810e4cf81261178042356810e0b281da896817615ea73201ba06614e457b21e804234d92fe369829a3a2a022819406f01b80428968d5e34d8da22888e7e7bd87aa1ec886610dcf2a36c41db0108d363568da204382ca21e883a08c8e3e4bf41270438d5a0108d364d68c92043804234d8d960498bf2359898a3cc8cca1c7412704382ca21e81264bf829a14b8915049d39a0108d9604382ca356887a0498a2628881da0438915076c04234d887a35682ca0438c924e681267bd8e7e76e852e110878a21981da5428e364aaa66e4c5832e195412708c89864c5410f0b28d5a21e804234d857a117911e2a4a1722a68d962848cb24bf825a9e3812604389aa3cc8c8a10da04a2ee8da63168f8926ad2fe3ca89aa6808ea29bd4cb37bd8d123eb8f2a10d87b115ec87a45582ca356887a0108d3635985862a4a1722a68d9626187264738d1238d8fad0b2c0420b28cb237242cb15e8d5a0108d360b2935931ccc727124ccb36d888239442cb0108d5a21e8cb21c9857a36582ca0858a160af42cb20e82b226181164e682ca583457b356804234d8e1a3688cba420804234d8d5a3868da23328f4632e887a32c872615e89860a9853d15ecd364e685862fc89ca15e8f321ec802678d82467704e1b356887a32c87260108d962a08a1a2a18986962939a14d4cb3356804234d8cb2386935b368933f32e8915386ce1a1178cb27bd804234d8d96484a25a1ea8d5e1fd8866476521320e8e3f38d91764848a2d386ccb2356804234d8e1a3688cba0ad933e) (ReplayFast.packedGroup 6 0x9648cd60aa406f0288042148852a04380537ae81b100bc04202880ba043806e00b82fe1e3a326313805100bc042028806e043a07e02e852a4a28ee61488d3633481b238da0e200b813d028c1de05280e6028810e01091223198fb6078414b03980a2043806e010a33e052a2723d68c661748832305414b04380e6010a33e028a0de0b240e7028810e01b81ae84d80e6078814a08e88a1052e07a039c1ae028806e34d81de3d680e6279814a9c38541077c0a221e82c9076c58615041af028825a01b887a01840a301b810e06b80a2010a386076825a07785d28cf9e2249e41db4bf9e229d940a307681ae01b81de028823a4bf41df043a13606b806e28e81e210d90b1028c10e076a13606b806e0108d363348da27888f6e721843a02881de8f189e617a41df1668541028c43a03480223348f3e9628526110893e1f880e642c80a269641db06b806e096887a4bf41af043804206b9ef611da76634d8cd2368873a13081ce1fd803a47641af07781ae0768915077c1ae076806e279a04e54295a9076c10e01b80423318d1281e86f634d921236841af043804209e81da20ea07e34d8cd236881ae22281dd076c27a01b804281f8d3633481da38589fe1178c92485427b043806e0108cc61498d1281e845e34d844236892122a68bf235989d1043c57a21e8c6609e810e1129e1a15e887a49e832a177444b15e887a319806e15e887a4bf825a043832b0108472324a39e35482920ca410f15e810e079c87a319414b324859a35e410f010814a148849e01b81e6117810e28e8f423a28449043cd360a4810e30f8449079c5fe17d8f49052c57a01ba4aa4bf80e609689e62a48d9e28e93460794053073805266f8149174c25a78685dd15ec04215ea079112dd5e5b642cb01b8062039969a096427b0b280423318cf609ea0790b2c87a010852a01b82ca28ea07a4bf8c660968437039934627981e50b2c04209ecc7a10d406f01b80421748476174806e1129e1a0108d363348da20bf84c200d803a526829a17782ca49e827a30542cb34d913e33480510a6cd360b28299174c06e1129e1a11c85d2175a4ca31945d781e85d378684720108612174887231945d3010857b34d81ce0a44473010a4aa7218472232889a81f8f4249ea53a2c885de02ea55111ce4aa0108d3618482927bd8f4631e927a3a5a38217741df0778a2d0b2ccd289c82ca649444b112806e010847211dd5d23d04473010844a21e8f4a17d845e407a07a0ca444b010806e4688d361178c9211282923348da20bf9f25112d1a21178c9234da252812844a334a33e130a30652e8022851444b324843734d82910b2ca86915883a222427b20ca76901bc27a01b887a353427b01b8a3a010a07e3d093469648cd621e827a0aac72613281e200c9e9909ec87a010806e3d08f4a17d930a477812a818406f010806e3348d3609e8c66073a25235b81ca0a48da22a0898a0ac8a2e14aa0150a4ccd2367844909eccd234d886e1848832368843a00d803a02e949a35aa70e502406f34d8042334829236882aa043806e84d89fe35785863699e8a2ac8f460b28f2a1ec8a127ae82b202e8439043cc42219406f34d901e357a16621e82920aa872634d804233482523598da63ee806e04395aa69682ca0288812477812a84aa51d028cfe233484ce10e81b202880ba962890209e42cb34d8cd236891767e5a4561cea58a06c406f01b845d0aac1ce34d8042334886634d8042334887a39f9c8638d967299b84350a4c0423348d3636785fe184870a322a1be3cc427b8e5891d08cd9be38d8db1077cb1e2cda24101bc5220ab405338d8ee5010c1de010806e28c8d3632e8c7a09e805221e91f208c9e1a163931a15e871e18f423301080526498d3601ba70e32e887a09e806231982320a48da2286898a0b29ef108cc232256825909ec27a077c87a01b8c6639f805247c804234d85e20779b02174803a02c89861f58d9a257427b01080526498d3601ba70e2a2887a0a68cba319827a36888e64648c7a0aa8a8a0af427b32e8d3636782923e383020ac895e117406f014887a01b9e1a34e805201b9e1a21e804209e85d6178847611ca2de24545d709e887a014806e7bd8e7e0108d3632e99262de85d6368865605887861109f6d195e1367868472261a6924c645d721e827a7f792e509ec87a014806e786827a178847611c82a2245447701b804234d8d9e366830238d8f323eb89f22a3891511ce13626195c509ec87a014806e7bd804231e827a11d829e186922a56a808e11c4477010887a014806e09e883a6498cba34d8476368888a915447701b804232e8c7a0149e1a21e9fde8a5909a0aac3ca477427b78682aa09e909a7f7a29511ce22a4da41af20e8da27d48e3606b44372ea92e909ecd3632e8aae649406f014887a0108d3601b827a94e927a17881de324807e11d847279e8d66161911210d829285c80b293d81422dfa76e25844374bf82322618a92367872509ec06e0148042)) (q (ReplayFast.packedGroup 6 0x201406b0068069013c7f2013429f30d9d610a6ca3a12a42933a095110a3c01a5af42873d88a9d08dc47e3f9421f08d8302087427b3d890b900bcf5600b42733d9942907de1f607d426775290bd096c34e951423f65a994e13599a507dd41a07d941508ec7827c0423339f948a3899491079ca7229681e650541f71088bfa4a98a5a079ddca50741e34a5842610792b9077c2c24d792c5076c40a56141d742792e5073d9ba51941af2db9481069c2161f99191068ce76557419758f8f9685b405f2248b4a065805e29382664ee90d105adeda4e0415f2ae82ee4b341530c282e1053d5d6012414b56c8d12064a40d04fd67675341270dc934e1da96a903ad5ea0359521039d99a7339a1a7009b662089bc102acd8a2e440a7029a6ee9ba40a70a382720a19905028c17617ea28501ccc2a8868e8a4ec406f82e8da1018ce767dd405f2f48925016c2760a29905015c28267540534d38875010cd7653b400b00b99b2716828e002802e71680420149be64939d0e5e3802e010800a0149be649380c68d8889a8c94053002802e716887a66c805e13995e610291d65484043002802e716887a66c9a660108052742851a36b9d0e34d91a2707815216c8c920a495c5014c02e71699b25c1802e0149cfe010800a716887a57992fa36e8a5a0ac9d0e0a695dd014c00a31e80423318d1e00b98da48885a66999c5a66c9706002802e71699b201480ea3ea9e1a4179ea268b404300b99b269980a67169be613985be010815e742404300b99b27169be6139887a0029a6616f95c631e814e34d8cba89c99260108606018806e1c2400b00b9c5a66c828e015800a00b8551015c02e03984ce016852672e805617e9eba152405700b9b82716887a66c9c1e9bf8056404900a421905619085b610c85ae743871673aa4c6726868635f4057015802e10a843e6bf9cf21ad9d1227b8801016c02e00284ce716887a66c9be602a91560169c1e163813e16e9cea21582be4b9405b02a802e16a8642028905a4148c0e3079dce77fa27e7d99b821669a2d002c0e600b9c5a01ca0ea743978e00b80e601ca0ea7439c5a21e98da31e8cc600285fa152805a1729cea1d187422118126562405b00b805e596909e551400b01c852600b80e683a9d0e1339c5a21e99b2707a6fe16d849219082a2279800a4168fa6016407303984ce00b9c5a66c9be602a814a742853a32a816a05d939a1619e9a26889da169807105adc1e16a80a1052c02e66c9be602a82c603984ce716814a7438cb617080a1052cd3632e8a1a1888da1039c02e0529d0a716977e05a802e05299b269980e607689fd039ccd234d802e716826a02984ce707815216c8c9203989fa13f416b00b814a7429c5a66c9a6609a80a61339be616f815f32a80a1052c02e69984ce71699b20529d0e173814e14980ea36e9cfd03ac02e0548d3e31e80ea279858e35c40eb00b9b820159c5a09a80a668b81567a880ea416905627e8fa630980528c681a5053c02e7169a6674385ce66c826a0299be632d80a1052c02e71699b2699826a02984ce21e814a6f985260539cfe05485fe769a1360ac933a4cb8a6a75f9331054db82716826a70785b28a786423049335053c02e72e9b8232e8d3631e9c5a636814e17f9da684d89fe27e8a1268b80ea1719cea1ea87b23cf9c9a2789c861a1a2525628f2a08c8702496414f6e09c5a707a6fe16c95161909cf29d89059052cd3631e802e71699b2699826a02984ce63685be010813e28c814e2fc816a269404300b8042716413f00b858e16180a21909a2e6e08c0e5859059043c58677640eb0558fca7a840e700b9c5a707815e07d8fc67a340a37a4848d01bc83a34d9d7e2398a2e222a251018c5be09a84e600b94fe014405b00b8a9a240894273c805a302405324089426a0805a73c404316f90aa707402f010805200b924e0288475014c04200b80a20148062148887a0318c6601b80e6117810e6bb40e704f80e901bc06e0a9a26e59a8fd24d14063028804200b80c6039806294b810f20488d20684063010805221e9c8600b80a201885429538cc631e8d162049eb247740e7014802e01080e6043413f59a9329043cc6659aa4c9039c02e0288062117804289b80c635785ee59a8d2e31384c9018c0a2010802e03180623d0a5920544063010852604f802d014c0a20108052028802e0189eba9534063010802e028810e21e80c61498ee605280620398e7e1328ef22dca4c293f885e94b81d5052c042149802e010a07e04fe0ea245410f028802e21e810e9539f9a20491dd043c0a2010852639f8ef24c3810e04f40e70738c460398bc104fce7e073a3e2010802e08f8d3683aa5b635b410f010852600b837e81f8d363348da24f29301039c45235b40a300b8042185860e3d2406f0a78522117402f028810e010802e7aea32d00bc02e079804204380a2014e07a148852a014402f01080a202e810e00b82fe8c98cd208f402f00b810e010806e28e887a4d18f42) (ReplayFast.packedGroup 6 0x129a15e14f812a07543db0f68d663a68c4e09983562dd8bee2aa816e7e38b4298e88fa0c3a48274f43db35982662fb85a22dd8aaa0d590ce3528e9a3139f8e2d08bba98e88fa05f9ec9099cbee0d5a3e9073de229a293ce3d892d2073909e9a286d60f681c6527903252da3ca9a28a0252a8a727ec892209946431908629073d09e1b583da9a281cd1b5d09e1b58aaa2dd85c29a281ce9a284228f646d79a28ea913adbca70f84d213984ea6db99a299d9cd11adc6b6531877a53746b71d7876e53446ab870a1c60d78751198cbea9d546572d79e95194c63647a464f388a06d10ee52648f41ab2298439011c02a01182da06a4643086945518fc3aa97a462329c91bd187ccfe936444b6aa844a1ab868269b444f2dd844d08ecb6a08e461740f9cd1184c6121de875e55a4613552876e55645af16b969e1d796b50a4c5360a4a681181cc4a33f8e8285a45e71ab9ae9171d1fa17187b909cc272178cf8a01287be19d9555177c1066d845d72f982f6382a779174c79266444f33b984f24c7923d173ce822dea10516bc77a59e444f16b844d15bcb1e97041e73d981e511bcbb62ea859a27d446b04682ae0af8a868ef437f025a0c908fc23e0dfa69e5894467829862a1878cd28dfa2e600da74d0dfd98a9a79b3909cc3be09c4323120872d078c1e24a486d611b937d078c1e219394750c4cece33184ca03380d2176404f38ca44100ec65a1d2804e00ea549013c37e15b856a196a5e201382aa0b183220c48e5a792404f0df856a119846a0da804d171e13627d45c320ca5563088e960d58a0291aa612367935115ee71e99b43db10890320f68e5e071840a01b92de4bc85c206892e256b92d90f6c3da01b903215e43db102911a07185c60bd8e5e40c83da2d1806e2f394ce2b39d8a462a68a54fa0b654b45c7397806e9a295290f6c81e3db85c628095ae207903239781c62d1806e2f394ce17382f62b3910a7628ff244b8bfa28f85d23c38b9a96b8c2221a87ce0f6818a0ad82be04a924d174ddee56345cf01b9529171d03278885c5172c06e19445c7397832e071806e399841e4e2939e82f87ea4e145c34bc8f5e44692f516cc31616c839115ec40a3d8911a15e45b301f807a0b245af8ba931e0e4457b3d995a5154c8e675a9505130c292130406f7bb806d14aca6285e44870c78e4a48da72e78382c911dddee29c8cee7b0445f1db9ba106bc3ce0f499e901bc06e077841e06b43032c88e8a3c4427315a87c106bc1ae2098f623d9a6a2121946106bc42206b41f72aa879906bd09e20981ae121a6a201b8bce4ad929e4ac92a21f48b5a39d819737f88ad01bd1f610781ae427806e07d813e065942a4ff81a239d9422215830208583fa4bb9d6e2c98b3a4648f765068bee09c430301b941e0ed819642793fe07d942a068942239d81ae04f8bce0798a5a50592268508b6e50b8df62fb8f72871995e35292bd07dc41e07d82f308590b507dce7e01b91e207d999636088560ed941e2968196517942e1f48bce14a9e3e8629f5e4f581ea0bc941a5368efe505863604688b28618d124ea42f3360941e2968aaa2fa88be3508bba368897a10e8a0a50590e644a9ded07dc19601b8bce0bc94222d1a71250b8e0a7eb81f5065c06e06b857901bc41e20f84869a8806e3d88f66518406f42785ae06b883e121a17e9a88bce01b83b64719e3e2419f828628d822c98b322ce830216c81ea87e9172065847622c811a861896632e845e368a79e4af447711d85521d98e7648981e650e455350d94da5114477513944a50c8dfe30b4197504940e50194021f4819501bd09e16b81ae20f848685fa6a206983b64719e3e7e095f22c98b3201b81c60cb8e6615482f611d9ac61709ade1c89a9501bcbea350806e87045c32969405154c1c61549d8e8f745b329a8a5a50f45af06b883e12193f62d6a6a24fe8bce3d8909e4f691c62419f828628d824fa93d207a8a5a2fe912a44c90e6435a4622839f3e4f988da4e993e22f593b515ec41e4f745532f381c61b784762b145272a1898d09ce66287041e729c8ce684f41af10781ae48e827248c81af107923a077923a06b942a2d691e20ed85260068bce079953299e93fe21588c674a95f2198856a07d91324359f3e4ea84524de41e748e922e06bd23a9c481de48e81e62dc8e4a4788856471a18a7d78d82085832243f941e06b941a5369415079d23a5088b4614a93d647883b60068bce07d885674a91c678f912a8629f5e3608b3243981ea08591725079da2079a256283897a2368bba505924610e41f777b81f5152cbaa3cc452b7e081dd149d23a45543f319783f113fdcca1c89d1512ac4ce17944932d293bd123cf667d544772ae95d9037dab6037435b20e835911cc83a76740631dc80610b0c2520b0445f1829321112c6aa1dd443f0308a7d10ecb7a5164437071957910cde2e32b437f00695c10cac01a78c42ff006870d0b8c01a1c142cb00687110b1c01a1c042ab00686fd0a8c01a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c8a6948c4a1a9801a5b08e660a8947e0e4834a0d492e604483ca0a48f91069c5c247786a608d85c20a8858a00688564af81d60db8e7e3bb999631e8cba34da4b231781a6077c1de49441a72159f82069a4490dbc06617082a21658c663c986bd08dc5c22c982364989e3e47742372c8806617082a2165801a3d19eba3c5879649f864a6948e663128eda9a084be13c91f1075cc8a921406717082a2165801a01981d60cb82364988b820e38c6639985423f589de1e58f028a5423707585c20a8859608d85c20068e7e3a58e8a3198f263999d4627742371a9801a075832e384806617082a2165858a08d8f763bb806a322a4864af82923d487ca3de8f8a01e85428df923e8a54293006884a214829210aa29508dc01a3bc8f463198e661e589dd075c1d60198e7e1a98b722aa85c20a8858a3bb8e222b9842e4ec836e1e788562ee89922aa801a10e82360c391dd10ec31a477436f0068aaa3d48cd23338b420b4843a75192be1f283be08d80220c6836d10ed3664a391dd10be4b61e7889510ac4ce10e42371a9832601288fa53041d717082a2165801a3198f26075a4ea93e89de7ae9d4507dd5ca57a41d71a985c23c98c6601982a2165801a2fa81f64eca1ca27787961e99d4619b8e9a07584a612d8cd208d8662914875273742376578bea0c986aa889809671f89ca737a4a257299ce5b241d700681d677a835687141f71a985c20a88d563588f2631281f63a28f423ff8da107dc6a607d879e85940671a9806632e801a31e8d3631785c28948e8a08d8f2691b8f46482879e1e581f63999f9508dc6a60198cba0068c7a34d8c5e3a2a25217084420a8859608da06e7e5871e1e982da3b78fee3008e120cd807a0ca87fa10a89e2272a70510ac2da006833601e832e384871e3b78cba10a8d1e23f85322d088d20d390424b9442b82789650cacfee32e8c7a482a1267b58d1e278912508dc6a60198cba0068c7a34d8c5e3a285c289484420a885961628dea3b48e223b692be7ae8ffe3d1832e482879e7b58fee27882360f292e508dcc6a4498d1d019c5c200680663988f423b48f75019c0663a28df21e58f51019c6a617082a2165858a006a5ae75180664ec8cc632f832a243875a30a92be3d08f763b78cfe85796d2810a29208d9bb613e851264b432b1a985c20a893b232f832a3d0406731e85c201983110ccc5c2477431392c83073d28e7e3dd406731e8d6a34a801a96b9d4617082a2165858a167879e2148756243875a1f78bf62b8842e01987461a186ba13e9bfe7289caa10a815a16d9305019caba0c19b4e6c499ee6d19b5216d8c6e019854e1f5903a2778dba4099dde3dd83126d2889e6bc8902138a2f28af8a9a64d82a668d43071a399f66c79b9605685b60cc87d640e89de4098f760c483066c2442f24384d26c59b6e67c9b5e6cf9b6a0568de221f8c6e16d83321f59046277842e3dd83126bd44d3243874a13a86a21c59c8a720815a16d83321f5903a2779dce3dd831210a84d26ed44eb243801a7019cda730815a16d83321f5903a2779dce3dd831213a84291d6c75a5f698ba1a8987d1d6c75a31897f51d6c6861ae98991d5c01a01a963269447532ee99021ae97f91d3cb823bb474b1d19a1e1a89a0d1d1c6861ae9a111ced86643897a11c9dbf67088dba70947232fa92768728afd1c7cd2699b832d1c5c6ba1a89bf9172d3f2172936d1c4c07a3f3470f3829a711a2c93223f444b11286891c2db8a3c69b8d1c1cd66065470330da1d91bfc6a684746f71bd96891bec8f6083a3b51bdc06e94345076599bc61419b051b7d78a09e46a71709272481806e8dc45c39a281950bace4632682c9065e77606541cf33b9fd5065c6f6065a3ce4f381ce407963a5878dfe1f482ea1b795b67c242eb07382ea8f381961bd84024f191562aa8b761a99622170a7851a9d3ce58e961e10093c61f48dfe2f98e761d986fa1a9a56e42f46fb58e93ce4078ce23ac918a5218b8d1a9d61e37f901e1a9962e2d8874d1a9cb7604d854252995fa8619d56754896a81ca4d22b9a6f10bac2ea073953a073909e58842eb073963a1be93ce06586f6073961e39d953a455883e1f4901e790a18a47193c689682ea65592be462864641d86a51bec1ce455a6a254e41cf1bd819601b86fa1bf952a8f3819645581ce01b952e1d98e762d68bce40793ce1f48dfe1d346ff10281951bec19601ba2051bdce5e4554197455903252c94b6455882a4558f6e4f38bca45581ce5288e762d6901e490886a52787ce06546df07191551b5c93a2538b41099c84a3a586d627083569348aee6ad801e0998bee2aaa5564668f8a96f9e151b5cb760998aaa4a38a1e2aa8b764a3801e23f8e96450a0a910cd5828bd94f50f6e4a271e9d3a3719d31007c3562dd8aaa205801e0d581d73a6875a1e58755007c3562dd8aaa07584320f6a15e00743db3a684ae12993510a2c28a0978276685428b695828a67641d79a28b762aa835678b8bee0f6844e) (ReplayFast.packedGroup 6 0x2d8139201c07602183911f7c06e5a246ff17086f653246fb2919f850c0ce8a75183011b7e44e7f889b9188d15a45b90e644e91462e29ded0c4cf6a81f9f2231d8d8e0c445573d886dd011cf66188403f00f80450c0ce7e0c0443f94285a10a7ca5639c428b30f829d035c5c2035427703e86f909bc60210f412737a80e9014c05221d812650a42630a299fe691826270d405b02c86fd015d46e560843626d954d004c056004855609d9919005c05600582760169919015c26e01541f707d902d058c06e52340c705880c601245e30e387c5155c05a30c801113cd4f65bb87f6155405b30c80590b5ccba17841ab06a87de0b584f1200c3563a18b82510467f5a9806e53544ab4ce806e4b141f719f84aa07d47f75bb806e53d47d74a187d512dce7e12da219051c902051478b4d2856913edc622449c6d0a5c4fa66140d300c80d215a427709d8262642426f09b8789015d9e60a580551fcc5c24b9451b29996c5143cb9e146850e6c945eb17a84c91fac9e246347931868ca1146c51a2e740671e487ee01947a77df821217087a51f9ca6a29b93391f8c292886475b01b87591f3c5c21f3a61a5b547df388995d1f3ca6a29696cd1f2d56251b81a256047a79e581dd1e8c30e01245f312085f11e7c12e2e085532a185511e6c3a617781960d2822a14443070c18f511e4c01a1e4879717096891e4c5c200687961e4806e53247970f7801a9434793170801a553478f2c1a606456478b30c99e60959a091d8d372532876253547831e094f9185cb1a2ac86151e1ccde03a478301b96f11dde17601284d202689f51d6c40a55c41db5bc806e076475739e8e8208d419747f8195174c5d206545b716d819509cc272065446f11b81951d4e16206541bf06f819515ec57a065403b00e8195165c596065407301c8195053c14e065458b16281951d2d59e065474746981951cde3460654513144819513dc4f606544eb13a81951c8d08e06543bb0ee81951c7d602065471793381951bce30e06546c796a81951afc842065429b0a6819510bc42e065442b10a81951aee30206546b735581951aacd52065459b1668195115c456065458f1638195161c586065457f15f8195159c56606545631588195114c45206546a735881951a8cd5e06545a31688195157c55e06541b706d8195070c1c2065468f0d99f8d08dc23606541cb07281951a1c02e72e466f3d5a7323194663901a0550ecc3b201246170f2861312f8eed178cd4603a45d31a986f116dc6a617842731a98271089c6a608941bf1a981bd16bc6a687c459f1a9a16515ec6a615e45971a9a5d5096c6a609640731a98071053c6a6053458b1a98db115cc6a657d456b1a9a7410ffc6a60ff454f1a99395144c6a6990429f1a9829d13dc6a64ec44f31a988b913ac6a64d143bb1a983b9134c6a641a44bf1a999bd08ac6a608a44b71a98e410b5c6a60b544a71a98e5111ac6a67f343e31a983e1118c6a63ff443b1a9a00d10cc6a696f442f1a9a52910ac6a6920436b1a983690f2c6a63c2439f1a9a2390e3c6a63e2436f1a989750cbc6a683c432b1a9a0d10c9c6a658643131a98e350a8c6a67b742931a99e8908dc6a675740eb1a98c5d012c6a601240e703980661fb80e719f869a4419d46039809603a834e0cb8b269ea992a2faa4e903ad10619f869a7518c5230f80ea35c87065a540eb0399106008895617092e62c9808619fa30e65d869a7518c4a30f8b3e03a8eee11a8d1d03ac0e6441802225585c24b98b26021867e8c399761a69d4631284ca08d8f5601e8cf603a42371a99106039808619f869a7518c5230fa1661ea9ba903ac0ea08d86b6184840a16b40e719f91061a682da039832508dc23688c40e7441867e1a69d463148c3e0b68b2603982929a283369ea866235e42930d4834e2c986a60128c5230f83369ea866235e92e615aa5f5075c46256141a715a8195060c90234740e71a9910619f869a0b683520129d460698b323fb890a2b88bba0f881821f0a4ea441838a0d4834e19f869a7518c4a2c98fba3d581d63da8f3a21492e6132997633d80e508dc5d218586c66bd84f664e40e74b980ea10c877a33a80e5075e68a92941a71a987ae3e2835258d409f1a98b320308f8a76a804901ac7365b18a565b7406701a80662dc81a5019c09e01985c20a885960068c663c99599069c6a60278c8a01a806617082a21658e220758d3689499be317927620689da32e8cd214d948a83481a61e98c7e69e87365b441d7027806a01985c20a88596424879631f85c21e78e223228aaa0a885960068e7e5228f4296b88563b4842a0698722940a6828a496d1069caaa3fb8ade945409f01a806617082a2165927e0db9efe2dc8afa323a2520c4406b0699eee1a981a608d801a01985c20a88596167806a1e587a6075836e39f8eee3d48c7a32e844234da2523178fee81b86764b986a632e8d3631e8c5e11083ca0e7809e0d485720ca406b069823601985c20a8859600696c2)) (q (ReplayFast.packedGroup 6 0x3398b6214696de25f88da23496b27f448d317096c65b788da2ff8a8e1a496ee3398b625b5851a1de8f562aa8bee99198ea13a9eba2288d825a9957e8248e760d1a19d1a4c5c21de86921dea07e3d58b822348c7681f928640a475b1d694e5234c3121de432f1708c6639f832d1dec5c21df877a3c748cb0c9a66d1dec5c23ef85c23d59eba4808c6639f8f421f5877e2158b82202848a232877a7c78e46389832a2348f6255fa68e5b748d317081d5232c5c2122877e215802e1f481d5122c5c212248271708f5655940430f28041019c06620946870198685043c06604342470198245178c06617845d301985d116dc06616d42730198271171c06617147530198751231c0669c6454b0198549002c06600248bf019a5a122ec06634148b30198fb910fc06610f469b019869922bc066231443b0198439228c066875471f019871d1bcc0661bc41870198185227c06664c489b019951d225c0667b1488b0199a7d221c0666f648830199cf11f0c0661f047bf01987bd21fc066741487b0199ba521dc0666ee47c701987c51eec0661ee48730199d0921bd6c601b94e121ac06e5b7486701983b621387c1217d29a15f48432de8cfa45f45a301989e616847df01985a10ffc06674a42fb07287f107cc7de532415721583fd02bc15602b85be07c82f900bc06600b42e30b782d20b846af2cb86ad20fd006102900601b8f62561483b41c96e11f5c7d631945af01985ad071c0661a681c50f8cb7686883e11a4e712477450f143869120ccfee992482f17084f120ae05e922482311a9fc91fbd2ee23493291dfc77e31947e3351859d124c06e943840a12495811ddc776523465f0c9865e0b147a38cc80e91b2dce21b29ac91e1e5ba2eba4551dfcf567bc477b5a48f625a2476f38a8e4e03a473b1818b7617746af2ca8ab21e1469f5a9957e8d296fa5b481ee203904e18f4693666a27a64e451b29a8519199e34a51a401b7e084520068d3656f88c606c86660f2467b4dc806e509416305896fa01b83ed196cf6653c46070c687a1136c4da66744e31389e6515fc2923d4457755f8a6a55c451753d877e4dc44e753d876653544e33449e05124c77a548444b579948e058a2f9103c5c23dd43ef535848252f4377479957255b957a69c957d05fc17e76c432f3d58ee90bac7ee3cc42ab26e9152124428f0ba8231089c22654d424706182aa1bf420715d87e1077c2923d041c70b186fd058c16257941871129aa9043c10e06197a61b097d5061c6961a49795056db267be9ba1043d8825f7869e5eb404312f874d003c5c220840030108bb20619e66006810e8c880420619e660068bb204387c62cb8aaa0108186000895256a9e66170800e3be8b1a1b98eee20b4003061804204380022aa91122ac84f627695aa79985c20038efa2ca8b322c689721108cc633e815a0819d960a3865a0144187170800e3be80422aa91123278ab22c689da11486b613d8e6e0cb86065b9987663e8dc663c400f01980422aa91121c1800e2aa8bb293081c5003cb2a2c6800e0108aaa44489da25c85c216181de114818604d867a10341df2aa804244487061708b1a00395aa2cb8eee0779e661b8882d003c00e07780422aa91122ac865a79986b60cb400f077a0a61b8800e2aa80422cca24676580422aa83ee44441872ca8b1a2a2a569003cb2e2c68eee077a0a62aa804244485c21c184525bd800e5ab876e57b400f01081de82986e26178aaa00395aa5d54043010858600040430108186081c6e2081415b5d5985e602972a62d815a1399d85081cbb200691ad061c04206186e600681df2ec81c716187c5061c59a01082062408b2a2c6818625b81c609181de5d1975e5d48f9a110939a42b97660009dfe3af41df077800e5e883d60dd42475da800e61d418701082460dd873a061800e5da43772aa94ed091c04207785c20068bb22aa8832061845216195e21f1865a09197520f597a1091c00e5d5851613897628d49749077c01a09141871ce800e06141c701081de06181c601041df5da81c70038739061d7462b0975d010e14e071807e2ca8b1a99d8962010857e061882a91d815d061cbb22eb8ab604082a60618049057c5c2077404317081c6010931e04d81320774043853882a17081c601f82062aaa50a04d813201083761ab94ca5a0815e4c9974520cd7c65da83d663541c717080662c68b2a25b8c862ac8aaa20c882a853a47a2aa81c61ab94ca4f796860bb83d25d1483395e8e6a33e82351abc8325f186ae62e48331ac86ca5ea41c72aa837645a81c519ecbb22ac8ab61f087c621186791ddc63652f42071dd882a1dd85c22cc8b1a0818396483813694247771dd858601987061708b327ab882e51f820520bcc663dd987a003976d1ddcab606fa6c60fbc5c2081cbb22eb8b322e881de4778a8a4e883ee0818775071c1c6508482b024a535209c02e744482312a92e5147c51e47445af0b291061bf436f85f85ae0db481f756921a11a4813) (ReplayFast.packedGroup 6 0x98c9d92973835216587210b3c5c251b957e2f383760b3882d0e1c5c210da3de44c90ca2d184f2599a08e0b9a0821128cee81d892d015c5c251b92e6477802e0078376170946e00b91de4b9801e07585760154377170946e3da81d5015c5c23d584ce51b957e2f391de20b849233a9022015826655842cf17091de4b9812e2df84ce55f8f5682a9562597857641b427b170882e55f91de00b84f20dd852a44c90d682295627b4a50e37f8cf1075c5c2076957e4b991de00b8f563dd92620758e7e146844a09e86360e187fa199427b170844a39f92e647781d655f8be23d5a14a13c879e55d82ce09ea349146c5c204aa0820e982e605293ee0d284f2823957a144842a1ce82be0808a8d0e1c5c200b957625f8e7e076957e4b991de0e190e6146844a04aa08205284f22a3862e281451b17090e600b897e076957e2f8827a199851a26f90c244ba1fe2c18661146c18a88686f236486590e1c5c225f8be2434912a46a86fa26fa3de922888e06283d255e84f248d8b8e270812e37d82ae7e495b22be871e0c680490b3c5c255f82ce4568dd20a2cd820a242cf439a4061558b06815427b18d8d8a155878e09e41d7170851a29a8a4a1e796dd00bc5c21d696d5007deee170801e075957e0b3802e20b818e0e1402f17081d600b801e0f483ce14996e21b784f10b3c5c255f818e0e1882e15e8e1e0b34583170a34a362869d149cbee38e82e9007c5c21bf802e0f483ce0758be201b840a173812e0638a6a149957a2fb82ea1748df638e801e20ba4165584527170a3de1609fb244b888e20b90c2149957619fc97e26f45cf06385c213c8b56268a48a823913255e90d61a0402f075867e01b840a00b86fe173812e00245cf17089a213c8b56922913243585ce1a0c266658945e5588df682d882d173c5ce10d467f170802e0759eee55f838620b945e00296e2173867b04b84f116ed0da00641db17081d9075c18e1bf81d6002812a04b844a13c8cee21c900e64541d717087d27bb81d5160cb467f642df25a84f1091c2de0b48245151c13613c45034e483fd13ac71245244ab48384f111ec5c295f4447262a0ae13c442748f84490cfd452112428b30a885296b8745055c5c219f40ab17080a9038c5827d640ab19f877219e401b170801a03884aa05585c29c487f67bb867a22b864621584f20638ce602a8d821098d9e085828a1549eda0fe83c619f833e1468e761dca59a8f59186465907a459872a16e8dd5109c5c213c80aa360818e1fd9eee19e829e2e4869102ac5c206387f67bb867a0ed93624b584ea19f821615480aa0a740e32158f02038429f170886a53a41571708781038c0e2049c5c219e40e310685c2140401b1a081261709eee22b885613c867a05590927e0855242d81ea08596de912829e43a90ca03895e60068899055c5c23be921e3be85c20ff8f764bb82164e4412704985c22158efa0c18d820638bca01b84f229c9dee44a90e61099eda4bb81563dd442717081ea0859fbe53a415717084f206388563be83061098bca77b912e762806e05587a61dd41571709eee4dc801a532844653b8b7222b801a8298e7e0ff855e06981960ed878a05544272f29dee44d916629c8d823744127170818e13c8b5601b8efa21583fe22b830642d85463608d46182934a07a96a24cb84aa52f9e9644a913641290e6459847a7ef84261238dd611f94ea19e94f63388d962e0834e39f8b424d9874e8298e460494693427867d1a0c3b62159fa2057466f1f7865b3248d6918fc5c21dd44773628a5219484764568b8a43991450a2c8560eda0122cb8ab23d4828a0ca45ef81e85e67bc44f317085ee13c87fd17cc5c298d45ef17096c5179ce7e3ce8d8e36588c9173c902268889294f8881154c5c2596806e52f44f3170886d13ac86280d8f51112c5c211242c317082c1122dca61a59ae5118c6ca1ac85e50f5c71e41f428f39f828d0f1c5c2539806e5b543c30d49e690cbc5c25ae406b170806907bc5c20e1419b17092c9063c5c2063819a1c18c65066c1ee066832e2e0882507bc18e1a985c23d5819a39f85ee3d087d619b92021228df61df880a00b83c255f96f21f486fe3898e4a0ca883a5b781ee18f8ffa4009d8a43b9ee667190a617c94265b1a6da47c43c3170883e066c706063c5c206381990b3c5ce08d418f3d9818d0aad32a21587e20ff418f3d591d6170802e19683c25b5818e3d5957e47792e62df812e82a96a60d182aa596880e80685525b742ab17084623c58c8e31e89ad063c18e3d985c2066c69213c418f1de8f56234818e22c84ea3658235063c5c25ac96e23d5877a94f88d25b586923e88be25bb96c6339851a00b82aa2c48b0e23888de23e83d60f1819a063910e26084ea17096ee5b18b627cc910a339926e49a802e3638d960b38df675984a6467968a1a086a20499c9d0b3e58a08d9d263779f96380911619182cd23ec5c25b196d60f386dd0aad0fa0f582a9234c5c25b586923e88be25bb96c6))) (q (q (ReplayFast.packedGroup 6 0xd183aa203806a165a01a14a840600385a604a818e07b882e2e0879901ac25607985a6130882e01a840a0cc87f22e0827a820a7460d28722065833509ec7f20cc85ce1a58692160852a2a0a64e12e8706076827a1e587d21d7887509eca82993a702134827901ac40a203834610085261fc90a22fa8aaa98a857213c83aa14a806a3ae426b37e870607641e70cc82ce09a8b5a0078bce06381e628f8bfa44d91661fc8a822a2853a13c8d8a01141e709582ce2f3801e09a81e61fc812a07282bd079ce763a782ce063844a1a781e69e287f213c853a0a8812e4378b7e2399de62598c8245e426b00782ce063825616987f209a844a18d84820a881ca09f82b50a8c6362a08a8a14e847613c427f8cd827b21e83d267e426b007882e1fc85a60cca746820812a2cc83520d281be14481960af839e1fa42632e08311095c1ae055840a09e41e3106800d05ec25605e826a09f99e105ed9120979921030de0e09880c24c48d024448e2a08d40c30988c9e03086aa0a4809a7838c9e444a22a0788b6e000881225240c3444809a327a22a99482624069e0e2db800204f86e21668012030875633e8589030c4523fd80c205e82a1098c09a327a22a09882ea4448262174813e4c4853e3358cd23d042633c68c9e196813e02691127838c9e88a81e299482622db917e16286e2871401300482b30ac800d098d1120268c9e88aa652783893232982d209880c205e8049098c59a04f80a5078c13e078839107dce922d0417b0e78179078d11278b809a327a22a1139e0e2db85de444860604f859a029817205e413f020813e0788c9e4449e0e88a9e2e04d844d078c13e51e808207d8df67f1812e04d89461128f1a063857a078870907dc13e1aa86a23e0a7522aa8af60e286d5078dcca1429d2d04fcf829d4813e24e894651e81e210b8ca60d98331078cb6e1a886aa184882e418815e04c810211280520a88cea75a87ce731413f9d480821a8a22a3e086aa09885ca3c6819238e876e06381e204f8699078c18e2db8aaa1a381e204c81f61a6c6866dc9aca1b086fd172cb6e871869a1ca85ca1078795098d47a0208c9e0009112783a25e88a8b6e24e86aa209826220e861204f842e3298366078461338e861120ecb6e1968ca62048f1a063857a732481356ea651196c6aa0a44263003859a114881293d865a0984827161859a78391120208c9e88aa25e04c81024c4843e99482a20ad81fa0cc47ff026838e20c47f79be81251f9dd2e2469d1d1f8c34e76480191f6ca5a29285950cbc4f20cb8a6616547d701b8781130c18e07b403f130803d1f2cbfe5548b15159c84a3df403715980351b5c2921b547a32d48fea7cc478b09487f11c9cb7e13c46431788676012451f0c984be1e8403700d87de190851e1e28212066464334d885218a42db7e48331021c72671b903674c40371f7808619080360b685e1190c7de021878a34d8852190478f21890911e2c8661fc451f1ada1e9143c5421128297143851e2e7829665145379c08b824fb8049109c5361094783102801d1dfd1c230e885d1dec96e13c41d704981d5095d97e681825669342af08a800d029c2ae02946d31b485fa029c0a6003465b12f865a10b80511ddcb260daa3891d8c34e0ecc3ae0ec475b0d283311d1c57629685191bde5061f7460b2ad8569170c8e613c457b1bd859629e85790e1c60a1f741db076838507cc5c207c416317081610fbc5c20fb45171708515139c5c2139472b17094c9014c5c201441f717081f51c7c5c28d2430717083051bdc5c21f946df17087611b2c5c21bd46b317096591a7c5c2597413f170813d1a5c5c25b4469317096f91a0c5c25ac466717091e5198c5c2498462f170a369173c5c2579459717096d515ec5c24cc457717094e914ec5c255d452b17096dd149c5c2509451b17094f1124c5c2535442b17093710e1c5c253e437f17096490ddc5c252f42f7170946d0b3c5c255f427b1709561075c5c24e341af17096a5052d95214e844903dc3b60cc40572de87d9000caaa0009e05007c5c200b91de4b9957e51b80f6943801e0158f56075844a05284f206b957a2dda46a5588bee2dd801e3d584f29229132298827a3b0882d09ee0820dfa24906bc2f6823414b17092e647780f6015844a04a946e00b801e0758f569438b7e84a956215d814a1f281ae55e414b04aa082818814906bc5c23d5946e55f8bce20b8b5a1d98e7687da212408912e37d8ce2430a7aa7e2888e1be957503dc5c203d827a11282ce4778b7e4b9812e98c946e063800a15d83ce0dd957a0c7a1b210a81ad0ddc5c247792e604b957e8f7849244b882e76283a659f9f0509ec5c203d92e60dd91dd03dc5c255f92e6477802e13c838609e844a82080f60b98436063a08d0e1c18e17091de090802e55f84f229883864b9427b170946e55f91de20b851a78b81da3d78279146c5c213c802e55f8a624b991de0638385124c5c204b8b7e82a95622d19f4e8f7437704b8b7e) (ReplayFast.packedGroup 6 0x8ac94613c41f722984f107cc8aa13c41e72a284f1078ca8613c411b04684f1074c93a13c41cf24d84f106ac93213c413304c84f1065cd0213c416b22d84f1058ccfa13c415f25484f104ac94e13c410304084f1042c10a13c412304884f1049cb6e13c411f23b84f1037c8ea13c40d72de84f100ec6be00e404322585c500fc7e6672401b0498332049811e00f853a00680423a180d60d585da23d8b722aa90ce19382ce1fc8782568854d010c04217c8019035c042049801a0cc856617c40431c1803e04987820b3403f04a803e058818e00680d6037882d00fc1261fc840a2b4801a3a581620d5815e06385a6035882e2e083123ec9f9a9d193ee7ac82e6036807a11284f233b924a1658a8200fa70214d822a54da3e62ca804100fcfb22e0803e9b540430d58b824338e9636385e60c983f22008d0a01041630498331057c11e102852904bc92a036856d047c11e04ac1261fc411f047806e1e0811e01b840a2968bce362818e00683320d58706076812a13ca23e188912e1949d8a112a46a820a7462dd82e64258666856412b0d5812e2dfa62a7e68396425882e0b99fb5047c12a20b811e006412b006909e04a413734484f104ac2ce063801a16983320d58b8291a9eb21a5844a07384f1049d09e006411f130909e0b340cb14180ca65284ee6da40cb13584d901ac4c220b402304a800d006c25601a806e008882e00680ca0478136436812504dcdf609a995e2b4412701b852620b801a0638b864629d8a6718ad2206995e1ba88ad047c15e003863a032806a008882e01b825616983b621595f204785ce058845d047c3fe21590b60068b7e04d870610383060aa9392343a1b9032c06a03281e27bb8125032c0ca01a801a0088256169811e0748d8245890d645690e60f1882e01b818e14a87ce482a16e46c81ea2c19f3e112816a16e812505ac01a04c9162435818e2a98ce20ed885622b95f21d28169047c0ca45690e601a83c6006806e525852a1f38d8a85b81ea4b540cb01a801a0658d82362829e525806a0658d8a0a78d8200880ca057801a047840e4ca411f0d3a4d22aa8b6e23981f62fb85d28308f360db40cb01a800e18e857a065801a362829e239802220b806e06382562b481a21e580ca0d38b7e3768ce233a844a440811e99240cb003806e032419701a818e065800e15e863a375841a06a8125065c19646190e601a83c6006806e0bc852a1f3a16e46c81ea23581e607c81261fd834e2df8bb22d08f360fe41f31f3819646190e601a83c601b852a46c8b1285b81ea41e8256008882e39d877207c87321cb880a191908a22583b622f41f301a801a06385a611f816216f81323758ce214f41e707a92ee01a41d30859d760fd8f3a4bb419701a801a095802220b8e76063819615e87ce085a45675d8bb61fd8aa608e8ce211281324bb9f8a3ce9ff5065c1d2008882e0658cea1128ce201a801a01b818e09585a6374863a003813200285ba1498b8607987ee1d241e737d882e06381f21188ea614f86da79541d3008882e0658cea1128ce201a818e09585a6374863a003801a04c840e3c8806e0748ad22aa8b6e7e288a1074c01a04c840e1a886aa0a4882e01b818e06887961d299963ce9e5633483624dd902906ac02220b8cea11287e201a419701a801a008882e01b818e09585a62a98dd6049863a1a58b7e2d9800d032c41a149402301a801a008800e032a79a0b040cb008800e18e806a0068b7a39f85a605890b60ff99968cd80ca6008b420d3815d008c06a7bb85a6095806a065801a01b85260d0802207485ce1a5876a06a806e14a8d8a06383c61f38dd245688ae41e90e619191b22c38321074c06a169801a04c8d120ed885657c853d008c06a1698256065801a0088a8a169806a39fa7126658702894402301a806e1498ad20bb8bda0958342169819614a8d8a006802209d85ce058876a074827a8eb81e509ecb7a9c58962036888e1e841d3058806e1498ad20bb81d2079c1e66a2427701a801a04ca72607bcb3a78f41e749588ad008c06e1498ad20bb819614a801a2de802600a811a07988d60088d12460906622383c61f3951a95991b1008c0220068842132806e1498ad20bb85ce058876a6a2809240a8505079c02221084ca01b852a2dea7261c4871a0589a9222a87d9065c01a2de8e7e01b82162a188e66639fee75d87862e985ce058a33e0d3835a13a85261c48ad21da82ee6a2406b079840a079818e16981961a58692130882e01a8f6a564406b09581e60ea8196130882e0d1880e01a8596806852a101800e07b827a1e585a60cc8b7a75a812e2afa3ae98c827617b804a3b485b109ec25607983460ea880e01a8596806852a07b840600381da06585ce100a696149879e20b41ef01a81da16981961a4869617381e6063825613c832e33b8dda456915e41e90c276294867ba833220b8b8207b8aaa121a5261e587d2221a50264541ef13c85960638ad21a0a44e0f389b1065c33209581e6)) (q (ReplayFast.packedGroup 6 0x2410b00e9e66327809a03b8546075a05a00e9e66327809a03b809e151813681881921d340c31c180c1041c03a79980221e28c9e026803a799854603b827e2fa810607580020d3825a1d8839a0f9962a1ce403b00e810a027c37620b403b00e834e02791120c78c9e02680ee0498399042c09e444824200ec09e4448c9e02680ee0498002114844a0cc82c20a8803a055876a042835a949830e6e84103047821206d83ae0ae8102012410b213a45e084a17e0d8814d00ec84600e40fb8ba86e63ad40f73bb81ce2d0409f027a47e00080f60ef8fed03dcc9e02681d601283520e8810a453827d027c2c2027809a327800208181e627589c603e827e2ee83b60e383320268c9e0758352760409f0ee80f60dba47e327809a07581e6275827e0279d8103dc0020f089d627180f62ee43c30ee836d03ec09a00089d627182a67c480f90eec09a00083ba2fa9f120f089c60a980fb2ee88220e380fa0cc43c302683c20e380b208143c30008fed0eec09a327800209f81021ff43771308281006c01a1d1435b00683ed0cdc01a145431b00684e50c3c01a18f430b00686dd001c01a001430700685190bdc01a12442e700694ed0a8c01a10a428f00683750a0c01a0bd4267424840d097da32674828274d42331828049087c5fe109420b006863a0dd410f006872a94d810d075c7262dd827d06bd1ee2d041a31ea8899067c01a15d419b222887e6b886c26e4410b0488109064c1920e4411f08482b5042c10a012404f158a2c5006c336006804d019c7261d4855e2318466017c1361d3404f013811e06b84060c08199006c04e017811e006833606b840a10181a2019401b047804e1c9801a0c5830a06781ae087a05a0428761067c1d6013811e101830201b819e06e41d720b801a13087a606bc04e04782ce0078422068419f00681fe06d80a501bc35203e83a5013c04e2d2805e076811e006818e01b81ea06781fe086820a06b882e075852a06e86fe1758f0e43d8b96439968d075c1ae20b801a01b819e082821a07f821201781da047804e2f6818e102853a88f912e76285d61b281bb9c0804a0c581120e441af006806e067821a08481ea01781da0138bda06384c20b3853a88f912a44b90e676294863158a05067c01a10881ad01bc01a1e9806e0b38406075802e006819e14a898a0bc91b9067c06e0b38406075802e06781ca029419f2368a5601b82ce130882e10181d600b804e2d2805e076811e00680da03e8022044844a33b892a4319d8a1758e7e1b2a70201281ba0ad819e1d38e4608c419f9c0804a097819e01c425f15887dd081c1ca0ad406f108840a075802e047806e0138bda0639dee44c90ca07280a60ad80da00882f21128f0614e41d726887d6268805e076811e013801a06383360b384c220b8b820198a662b28b9644382e60a341af10182a1068c3020fd405f017806e1c18781017c1ae20b84c2006811e01381a20b386ca0d3886220d8e0e0d6870614a8316165805e12a41af4728019068c11e013801a0639f0a0688e0676281ae46284969698449047c402047404f100804e047c62e075404f006825e2b4804e0c182661a8811e38a929a214820622e411f1a88b762aa8af61c1a7aa0c680ee1aa82920ee835204743070138b762aa801a01990a20c18e7e1069efe0c3885210e96060f08735106c4b60064307013879607687d2006882e103847a06b87661a140671e581da1f4830620b840e93e8dfe019430793a801a39f8306216843292d8c7a5844307006885215788b9013de2e0c78b76006885201383064a686c61bb43371e980190a8c7a60b3425f01b825e2dd8fc1097c06e10284362aa806e1e08bea42884220068852227825e7e481ca0cd8049097cbea2aa88522278c2a1c190a203e838e10e86061ef9ed60d2a47e2bc845a09780be176401b00685520a84403107841a10082ce0ec821210082ce7df83b10fdc1e60db43f312893650f4c08e10e43cf27680ed0f1ccba06043b31ac801a14643ab0c09f990e5c9ee1f7407701d83560da813a06d40df05880dd0e2c26a04f8275094c98a09443270c988627fa414302d8b4205081d10abc2f20ab82b10dbc1ca003435b0d383250d0c2160ec433708280a5047c11e2d0432f00883a50c9c86208483f9037c0de09a43231708a35094c5c228b414309481410c4c2524d5413b09481390afc2522a4400f0af800d0adc2b600342bb0ae800d079c1e600341e3078800d046c11a003413304c800d040c102003430319e800d072c1ca00342f32a0800d0a9c2a60034117045800d086c21a0034213084800d03fc0fe003420b082800d083c20e0034217085800d07ec1fa00341b706d800d070c1c200341bb06e800d03ec0fa0034113044800d080c20200341ff07f800d0bbc63611d425f3a5830102bc25e02b42eb2f186f90aadeba1fb42a3006871d050c902050429f24088c109fc902233427b2408d2109dc97213c426b25884f1095c96613c423b25084f1) (ReplayFast.packedGroup 6 0x2d96060ac403703580dd00cc03271c891271a40337489c5e3719d1900ad86a61b8daa61c401f23d820e28b40172ac816203a40130018002007802a00480820219951004c00200a801e48f8006014804e3238016015801e133800200d84be00e803231284ae004839635a4013133805600480ba954800200d84be15886ba15a875900cc006323801e13380160158052000803612f803a02e80ea1318ab22d08032026836900ecb3a2ca8cda00e405300a801e0008295005c00600a801e00080160148cda016925e002405b007802a005805212c84ce323805a04a81d6051405b00a8c8e00784ce0058c4a000805212b801233584b23368b4201687de091804a06d813a0d38789016c00209186b9004c0022ad8aaa1ae8011014c00248f404f1c1813d005c02a0078002005923d00ecb4205081d202f80ee08691b5005c00600a801e1338c8e000803603a803a2cd8e8e987a34e497801500ec002001801e00a8c8e00d80ea1338ab2323818e3d483da17d840e00487de38aa22a965a4ee2b6a2e500cc0063239e7603b8126000803603a8ab200a801e1338b3a2cf80ce8b982761d080760d787de016829900ac01e00c802a1338cf500ac02a0018c8e00e9e762aa947a00c818e00784ce0008cc608f950e1df840e96580c288a83e20149a260328dba056403b00c801e133827a05780020e5803200784ce0018c8e031877d00cc002013802a3238056007800200d9e7603b8aaa058803212f80ea38885ae05884ce000803603da38a1dd865e0d5859100cc02a0018c8e03b9e762aa947a015818e007800208f8ece3b49a2603d85ae0b482261f3402b063801e1338006323800202380820258086030823e1df8ed216b401f00a8716007802a000844a14c8c8e00080d200e813e00c86f500ecaaa0208006323800200d83964f0856211a80f200ea15e02f80ea15a8de637b81c503cc00210940d30208c8e0008036004a24679d86ae27a89ce1ec40c3001800203187dd007c02a001800211280c2007839618082fa005401f00080c200180c605287de023a02a20b84c200740c7163860200540c300086f20008032013c55e0e5403b2b58ada16b40330208c8e03ba1ea04c804e189402b0018c8e000808600e860e17d87de0e580ee00a844a04c80328b1402b0008006021803a00a860e001800202185f600180021f780c21e281b5030c3968d987dd021c08e02087de17e801500ec02a000803a021855e004862a0b680c5021c9ee163a1ea18a403b00086f1005c0160ac402b0218006323800200d844a03085f61f7839603481b618385f61f7808e323839603b8322004849e03a8ab200a8039034c08e03b80068b18101030c0060008e0e02380821f785fa05e82b1026c5620e54087021849e11240872028c8e000803603a844a126855e1ee86760f487dd017c28e362819d00ec08e8b18166267402b2b78ae216b401356a87dd002c6d21f74007001823a08a8002143400700a882e0048002339800627680ee5738c9600240072768005002c19a01740078c48082023800a004818e0008c8e0a780060298aaa2fb855a28683821ed803a3958f1a19286fd00ecbee65c8b223d4400b000803a002405f0b286fd00ac00a00a800200ec08e1f7402b0048002276805e32580ee0a7802a3928e2200e9ac20688fb20cc405f004800216b403b06186fe39282fd00cc02600c82c21d88789004c096002cc8e0f3400703b808e1bd40030008012001859a0b0800d000c03a03081da1bf800628f805e0c2800220b830687982f5000c00200e9e6600180120268c9e01580860028ed20cc8ec60b0853e03480f211a856a20583421a240f306d81fa02940870268c9e015800600e9e660008e7e3bba02a04d89d627186ce0268c9e03b998209f405f0268c9e00e80c2001800a10380560049e6600083320d98e960178b4203b81a9017c3660b081e60bc840e3a5805618783f206b401300489da8974013327803a799852214b818e03081da001809a00482c204c80ee07283320f7909e0c29a166ef9cc670d80ae0c19a5685e821644a819e4398dae7ef401300e9e66004805e04c401300182c1002c18e00e8006799809a327800a004852e27680867329cd63719c41021c6fe0c283360159f45004c0060b0800a07289da003400b00e9e6600182c203081da133809a327888e03b800a063830600b8a6a161a252021400b0638a3e07882a20c1802e0678b5e7a5a3fe0ba400704289da002810a268803a1bf8c9e02681d60309e66000859a1ad89ea273800609f9eb603c84be584a67600496060e78bb903cc18e076882e1038dfe74d805f29c8305001c18e07683721338546017882e1038dfe09799d268c80f28118005017c4be017400b327809a075803a0309e66000859a0028e6609f84e2598854609d80127c3839e20c400b04289ce27a809a00e9e660008aea0029e020e38bb9002caea04281f6063803a1bf80c220b952682e840e0928ce6041848a))))) (q (q (ReplayFast.packedGroup 6 0x80899643c88920058bba17998dd001c18e3be8b820c083920e99e860d48006090801200c817e05b899a00e40071bf800604da3620de844a08f8ed2039406700b8e7e214a21a1fe8d8206794da0c083920e982d20d4843a0c588060248386019405b1c98546001405700b818e29a8bc620b8d8644c90d601481da39d8b5a33881964088eae0c68df61bfa44208d400709d80061de40530c1882e1308efa10380520a08a6a1e9932a14092ee0aa9eba21583fe36596ea6fb84fe0df405320b8a6a3be840e2f78d8644d91660168056014844a373804633881320a082aa14f405b29a8bde361913645985a6082a236015c2823609329014c63633a8dd9000c0020c4404f000a311010c0020af403f000838900ec00219b403700088a100cc0022fd402f000802d00ad09e0a0402306382b6062a48a44b90c22988bc619f401f20a8a41006ce7e6654017323827d002c232022400300082c27bb8789000c70600081e6002844a33b801a076818e0bc8a3e072819e0c1800e85e80da44a80a643981ea0a29fbd003c18e0678306038a179002c01a07280020028d9a364802a007840e02986a61e4400b00683260cc81ca008801a003800a005840e989400b002814900ac01e02982120e180160cc401f00881164b08331006c01a00082f200785a200381ca069802a029814a83a91c6028402b00080fe045838e0128ab61fa401f00081e60bc801d006c0020bc81e6006801f112818e06783060bb828d006c0020bc801a20b840e13085020a0401b11480022798c9200680a601f80fe1ad801e0e387e9007e57a185401b324801611586b600680020a9800e3b9861614f87ea83a83320f98265006c0020a986b627889da00382f295e87ea05ca59e99a920a15f83e68b0853d005c00200883a67a18b8217783920d2809206f804a02981721fa400f1c181da0038d82338800206381e628f8dce45b913a85e8305004c06e06e400f01c80020bc870631e86b6020804e00082f23388a3e0798706020800e0c386b631e84be0f28ab281e857e3b487ea1eb8df1003c1da0638dda45b913a85e83b1000c1ca005801a1f786a634f801e15f800e004802a0ed803200082160458082769a0320c3844a33b835a6eb40331f78d3e15f82b27b6811696183c6109402b00781ca00687de207800d007c856003401b16183fe003c1ca0058012003801a0ac80031a986b60a48f520008042007846e16187c1007c7de14383c60b5867295340031a986b60a48f5216789ea27380021f7850e32e84420b5a20a1ed8ed2826401b072800e00687de000846e1f0401b07286a61ad829200380120ad80b205d8f528b48d9616d81120cc400f00581ca004800e063801a161833200783da00a80220c3833d00ac2b259a8149007c33207286a61ad829200580960f18f41006c1ca1a986b600580121f781de00a83c632e8082014845613d898a007801a0ab402b000818e016830e0a383b229c9c2200f85aa1489bed003c1ca1c18f3a1038f360058012003802a1f7800211b808e00d803a017803100ec7de3cd830e11483322128662008874e1f1803a14f8dea1cfa1b500dc1ca1f780020238f5600580123388ed23b7803a00d824e26489f62ef805601e830d015e43e1ac852a7f582cd00dc1ca1f78002023803a11b82b2715807e14b807500ac1ca004858600a8ed23b782b616b805605d824e1ea803a0b1810d00ac1ca00d8586005801200a84f60218cda052a2d60ad40870728cde02882b500acab200a8b423b587aa826403709b82b500acab23128b1e00e91ed003c7063ce840e0049fc223c84f600385861eaa5ae82685ea3b48425003c1ca7f088f213d91b6080820e1f7800e01f8641006c676178401700d89ce27a80020e5801a1a986b61c1801215f81de10380860c387b20058029021c7061a986b600681de1038036000813204d854100dc01a1a986b61c1808600d8136013c40e077403700686a61ad857e072801202186b61a9804e1c1801a3d0840e11180362158332147830202683d60ac40870b78302006870606383320f68856099401b1a9801a094898a170820e08582020cc87260c0809a09d80020e581f227a8cba11087b216d401b004808200681320b780028c28395006c012020818e0c3844a00680021c1902a00d882e1039f2d006c01207280821f79da600684dd020ccba40a401301c81ca004808208787dd020c1ca161800211b87c218682b5004cc7a07280820218cf609e917a3308012026800e0cc811a040409b1c983020954097008800d021c706020840e0728c7a0038132403a209020c1ca1bc81ca020807e00340830728586000846e025808231e80860358b820f1800e8d78145025c1fe71540870728c7a1ad84be161843e000808e00e846e01280861b980fa0548331023cba22eb89f5021c1ca00e8075020c1ca01ec52e003407710f804a19a84f60b8a15d016c4fa71d40578ef807a0ac405332e852e060404f12f8cbe346403b) (ReplayFast.packedGroup 5 0x8006067960a000400700b818e27e878a001801e01381ea00840070ea8331000c02e001818e0c18a6a003800200281da0148e7e00580128f786560b982a20d385d9005c02e002800206381da0148e7e06783065368d82886805d004c02e067830644b90c20ba888e44d91660638052035801209a877a01082a642d401300b8ce20a18d821e3805d002c02e000819e0c1818e00186a21aa8292002882e7f7a07e3da805e02094da0358ef1002c02e000819e25f800e0c18a6a2f1818e00183de0bd8b5a361912a44b913244d907a43990c2435916626f9f3e112800a20288620a3805e91891463738dd202b8ce2018805a0a8400b00b818e0c18a6a2f18d86000819e44a90e61aa86a20a480063d48f463608f2285b81ea4228035000c02e0c18a6a2f1818e00182f620d80020048d82005882e2d68d8644c913643591667cf844a0028dd2011820a04c81e211c81c20ac400b00b83060638a6a2f1801620b8d8644c90d644a907a01481da0bd8e760048d963638002001880a3cf8f3a17482e62d386fe129854a002858a0a880aa7964017000800e00180160d38b8290a8856422401700b8e7e0048d96360800200188360c18a6a06382a22d7a1fe44d91662159ef607682861558ce20c381b211583fa2c983623268271004c0024b58005002e6fa00140030038306001800220d8216082822e088818e3608a1a0b0834e00487260058e7e90a800a2ac81220ca816a095401700b8a6a2f1818e20b805236181da44d803e4598ce2375401300b8bc677b8b5644d855645981da123826220b40030018836085820a0038306006801200082c228a8bae0058b8290a401700b8bc60ce882d004c00600382160c182f6004a07e005401b2cf83ea3d4401700b818e20b8b5a29a8bc636191324359f3e11282c20158059004c02e06381da0068051003c1ee001c78a00182f6003819e170802e0c18bc60639dee44c90ca2d58a6a2358b3a0a08332130882e0cb844a33b812d003c02e0c18a6a06388d62ce82820d189fa0cc84c220b832e112800e517a07e0b98d822a88b462c287c9003c02e0c18a6a076856e036830233b800d001c02e0a0818e0c18a6a02783321e28006076945e47282e60a3a3de44a90e695d8262067400700b8e7e0c18bc606382f63be80660a3880e0019dee44a90e695d819e00486fe1c382e62aa85da0d28352005811218c40170e3804a080899606981b63f68bb9004c02e09080120b9803200983be)) (q (ReplayFast.packedGroup 1 0x63800210482a201a802e0d58bc6105832e0ea844a0c3a149002d09e0004007000802a000885a00181da7bd8069001c02e06380520f78306) (ReplayFast.packedGroup 0 0x282820018306))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  intro h16 h22 h32 h56 h78 h81 h88 h92 h93 h112 h118 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u125 := (R u127 (R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109) 127)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30452 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u16 Z778 16),(zp true [11,26,37] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1558,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),Z1558,Z1558⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z174,(zb 41 3 (by decide)),Z174,Z174⟩,⟨Z1002,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1837,(zp false [57,63] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2664,(zp false [29,51,54] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z330,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨Z1188,(zp true [19,59,61] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2017,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z2017,Z2017⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z484,(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),Z484,Z484⟩,⟨(R Z1355 u92 92),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zu 61 0 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 20 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z905 u22 22),(zp true [11,37,41] [] 0 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1609 93),(zp false [20,33] [40] 1 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z190,(zb 48 0 (by decide)),Z190,Z190⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1875,(zp false [3,17,39] [] 0 0 (by decide)),Z1875,Z1875⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z349,(zp true [14,59] [32] 0 1 (by decide)),Z349,Z349⟩,⟨(R (R Z1222 u22 22) u32 32),(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2050,(zp false [6,20,29] [] 0 0 (by decide)),Z2050,Z2050⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1403,(zp false [3,63] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [17,24,29] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 27 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z941,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [24,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1127,(R (zp true [14,31,59] [] 0 0 (by decide)) u32 32),Z1127,Z1127⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z366,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z366,Z366⟩,⟨Z1308,(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),Z1308,Z1308⟩,⟨Z2079,(zp false [9,17,57] [] 0 0 (by decide)),Z2079,Z2079⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,(zp false [6,24] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.2.1.1.1,(zp false [17,29,63] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z985 u81 81),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1778,(zp false [29,30] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z285,(zp true [7,11] [32] 0 1 (by decide)),Z285,Z285⟩,⟨Z1155,(zp true [19,22,26] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1969 u54 54),(zp false [3,39,54] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,(R u56 (zu 55 0 [51,63,23] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u22 22) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1324,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1324,Z1324⟩,⟨Z2175,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨(R u16 Z674 16),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R u93 Z1516 93) u125 125),(zp false [9,54] [40] 1 0 (by decide)),(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 17 3 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u16 Z784 16),(zp true [11,26,61] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1593 u29 29) u32 32),(zp false [18,30] [40] 1 0 (by decide)),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨bk49.1.1.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 42 1 (by decide)),Z178,Z178⟩,⟨Z1006,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨Z1849,(zp false [3,5,30] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2674,(zp false [29,57,63] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z334,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z334,Z334⟩,⟨Z1192,(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),Z1192,Z1192⟩,⟨Z2025,(zp false [5,24,57] [] 0 0 (by decide)),Z2025,Z2025⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z495,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z495,Z495⟩,⟨(R Z1359 u92 92),(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 23 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z920,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z920,Z920⟩,⟨(R u127 (R u93 Z1613 93) 127),(zp false [20,57] [40] 1 0 (by decide)),(R u127 (R u93 Z1613 93) 127),(R u127 (R u93 Z1613 93) 127)⟩,⟨bk113.1.2.1.1.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z194,(zb 51 0 (by decide)),Z194,Z194⟩,⟨(R Z1065 u22 22),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1879,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1879,Z1879⟩,(R u118 (zu 53 1 [52,61,21] (by decide)) 118)⟩,⟨⟨Z353,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),Z353,Z353⟩,⟨Z1278,(R (zp true [22,31,37] [] 0 0 (by decide)) u32 32),Z1278,Z1278⟩,⟨Z2054,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2054,Z2054⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1409 u92 92),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 29 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z960,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1742,(zp false [24,51] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z258,(m.conC 8 (by decide)),Z258,Z258⟩,⟨Z1138,(zp true [14,37,41] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨bk109.1.1.2.1.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u127 (zu 54 1 [52,62,22] (by decide)) 127)⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1312,(R (zp true [25,31,61] [] 0 0 (by decide)) u32 32),Z1312,Z1312⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [9,18,39] [] 0 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1439 u32 32),(zp false [6,54] [40] 1 0 (by decide)),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk45.1.2.2.1.1,(zp false [17,51,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z990,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1782,(zp false [29,54] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,(zp true [19,25,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u118 Z1979 118),(zp false [3,57,63] [] 0 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u56 (R (zl 55 0 [54,53,63,39,23] (by decide)) u54 54) 56)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1330,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1330,Z1330⟩,⟨Z2179,(zp false [9,29,51] [] 0 0 (by decide)),Z2179,Z2179⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u16 Z685 16),(zp true [11,22,25] [] 0 0 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1538,(zp false [17,20] [40] 1 0 (by decide)),Z1538,Z1538⟩,⟨bk45.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u16 Z792 16),(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1600 93),(zp false [18,54] [40] 1 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,39,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z182,(zb 44 2 (by decide)),Z182,Z182⟩,⟨Z1018,(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),Z1018,Z1018⟩,⟨Z1858,(zp false [3,6,30] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2679 u120 120),(zp false [33,51,54] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z341,(zp true [14,22] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R Z1196 u88 88),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,(zp false [5,29,39] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z505,(zp true [7,22,61] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1365,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z1365,Z1365⟩,⟨bk107.2.1.1.1.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u118 (zu 61 1 [63,53,45] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 24 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z924,(zp true [11,59,61] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u127 Z1618 127),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk49.1.2.2.1.1,(R (zp false [23,33,63] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 55 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1071,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1071,Z1071⟩,⟨Z1884,(zp false [3,18,51] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u118 (zu 53 1 [49,37,21] (by decide)) 118)⟩,⟨⟨Z357,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),Z357,Z357⟩,⟨(R u93 Z1286 93),(R (zp true [22,31,61] [] 0 0 (by decide)) u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2060,(zp false [6,29,54] [] 0 0 (by decide)),Z2060,Z2060⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1416,(zp false [5,51] [40] 1 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u56 (zu 63 0 [61,55,47] (by decide)) 56)⟩⟩,⟨⟨⟨Z88,(zb 30 1 (by decide)),Z88,Z88⟩,⟨Z970,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u78 78),Z970,Z970⟩,⟨Z1756,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1756,Z1756⟩,⟨Z2575,(zp false [24,33,57] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z269,(m.conC 0 (by decide)),Z269,Z269⟩,⟨(R Z1142 u88 88),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z1943,Z1943⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z383,(zp true [7,11,26] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1316,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 37 4 (by decide)),Z161,Z161⟩,⟨Z994,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78),Z994,Z994⟩,⟨bk43.1.1.2.2.1.1,(zp false [30,51] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2628,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1164,(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨(R u118 Z1983 118),(zp false [5,6,30] [] 0 0 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z455,(zp true [7,14,26] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1341,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1341,Z1341⟩,⟨Z2199,(zp false [9,51,57] [] 0 0 (by decide)),Z2199,Z2199⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z750,(zp true [11,25,35] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R (R Z1545 u22 22) u32 32),(zp false [17,30] [40] 1 0 (by decide)),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨bk45.2.1.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,35,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u127 Z1605 127),(zp false [20,24] [40] 1 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2505 49),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,(zb 47 2 (by decide)),Z186,Z186⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1864,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1864,Z1864⟩,⟨bk49.2.1.2.2.1,(zp false [39,54,63] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z345,(zp true [14,35] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1207,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),Z1207,Z1207⟩,⟨(R Z2046 u111 111),(zp false [5,57,63] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z509,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),Z509,Z509⟩,⟨Z1385,(zp false [3,30] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z932 u81 81),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u93 Z1082 93),(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1888,(zp false [3,20,39] [] 0 0 (by decide)),Z1888,Z1888⟩,(R (R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118) u120 120)⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1293 93),(zp true [22,59,61] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2066 56),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z565,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z565,Z565⟩,⟨Z1423,(zp false [6,9] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u127 (zu 63 1 [62,59,31] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z981,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u78 78) u112 112),Z981,Z981⟩,⟨Z1772,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1772,Z1772⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R Z273 u22 22),(m.conC 7 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1151,(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),Z1151,Z1151⟩,⟨(R Z1964 u54 54),(zp false [3,29,63] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u56 (zu 55 0 [54,63,39] (by decide)) 56)⟩,⟨⟨(R Z402 u88 88),(zp true [7,11,59] [] 0 0 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1320,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,24,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,19,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1506 93),(zp false [9,30] [40] 1 0 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 38 4 (by decide)),Z166,Z166⟩,⟨Z998,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u112 112),Z998,Z998⟩,⟨bk107.1.1.2.2.2.2,(zp false [39,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2648,(zp false [29,33,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z321,(zp true [11,59] [32] 0 1 (by decide)),Z321,Z321⟩,⟨Z1173,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1173,Z1173⟩,⟨(R u118 Z1989 118),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u125 125)⟩,⟨⟨Z475,(zp true [7,14,59] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1351,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),Z1351,Z1351⟩,⟨Z2203,(zp false [17,18,24] [] 0 0 (by decide)),Z2203,Z2203⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1550 93),(zp false [17,54] [40] 1 0 (by decide)),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u16 Z779 16),(zp true [11,26,38] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1571 u78 78),(zp false [18,24] [40] 1 0 (by decide)),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u16 Z2455 16),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z175,(zb 41 4 (by decide)),Z175,Z175⟩,⟨Z1003,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1840,(zp false [3,5,6] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2668,(zp false [29,51,57] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z331,(R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78),Z331,Z331⟩,⟨Z1189,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z1189,Z1189⟩,⟨Z2018,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2018,Z2018⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z485,(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),Z485,Z485⟩,⟨(R Z1356 u92 92),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,18,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 61 0 [57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z906 u22 22),(zp true [11,37,59] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u93 Z1610 93),(zp false [20,39] [40] 1 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 48 2 (by decide)),Z191,Z191⟩,⟨Z1042,(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨Z1876,(zp false [3,17,51] [] 0 0 (by decide)),Z1876,Z1876⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z350,(zp true [14,61] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1254,(R (zp true [22,25,31] [] 0 0 (by decide)) u32 32),Z1254,Z1254⟩,⟨Z2051,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2051,Z2051⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,35,37] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1404,(zp false [5,9] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,24,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 27 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z957,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [24,30] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z244,(zb 59 0 (by decide)),Z244,Z244⟩,⟨(R u118 Z1128 118),(R (zp true [14,31,61] [] 0 0 (by decide)) u32 32),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(R u56 (zu 54 0 [55,50,22] (by decide)) 56)⟩,⟨⟨(R u16 Z367 16),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1309,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1309,Z1309⟩,⟨Z2082,(zp false [9,17,63] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z589,(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),Z589,Z589⟩,⟨(R Z1434 u32 32),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk45.1.2.2.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z986 u81 81),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1779,(zp false [29,33] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z286,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z286,Z286⟩,⟨Z1156,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1156,Z1156⟩,⟨Z1970,(zp false [3,39,57] [] 0 0 (by decide)),Z1970,Z1970⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.1.2.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1325,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),Z1325,Z1325⟩,⟨Z2176,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2176,Z2176⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z679,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z679,Z679⟩,⟨(R (R u93 Z1517 93) u125 125),(zp false [9,57] [40] 1 0 (by decide)),(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨bk45.2.2.1.1.1,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 17 4 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u16 Z786 16),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1594 u29 29) u32 32) u63 63),(zp false [18,33] [40] 1 0 (by decide)),(R (R (R Z1594 u29 29) u32 32) u63 63),(R (R (R Z1594 u29 29) u32 32) u63 63)⟩,⟨bk49.1.1.1.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z179,(zb 42 2 (by decide)),Z179,Z179⟩,⟨Z1007,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨Z1850,(zp false [3,5,39] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2675 u120 120),(zp false [30,39,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z335,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z335,Z335⟩,⟨Z1193,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1193,Z1193⟩,⟨Z2026,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z499,(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),Z499,Z499⟩,⟨Z1360,(zp false [3,9] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 23 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z921,(zp true [11,41,59] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u127 (R u93 Z1614 93) 127),(zp false [20,63] [40] 1 0 (by decide)),(R u127 (R u93 Z1614 93) 127),(R u127 (R u93 Z1614 93) 127)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1067 u22 22) u29 29),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1880,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z1880,Z1880⟩,(R u118 (zu 53 1 [52,37,21] (by decide)) 118)⟩,⟨⟨Z354,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z354,Z354⟩,⟨(R Z1279 u29 29),(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u56 Z2055 56),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 29 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z967,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1753,(zp false [24,54] [40] 1 0 (by decide)),Z1753,Z1753⟩,⟨bk113.2.1.1.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z262,(zb 59 3 (by decide)),Z262,Z262⟩,⟨(R u118 Z1139 118),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u127 (zu 54 1 [50,62,38] (by decide)) 127)⟩,⟨⟨Z372,(zp true [7,11,14] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1313,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1313,Z1313⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [9,18,57] [] 0 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(zp false [9,17] [40] 1 0 (by decide)),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,54,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 37 1 (by decide)),Z139,Z139⟩,⟨Z991,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78),Z991,Z991⟩,⟨Z1784,(zp false [29,57] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zp true [11,14] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1160,Z1160⟩,⟨Z1980,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z1980,Z1980⟩,(R u56 (zl 55 0 [54,51,63,39,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1338,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z1338,Z1338⟩,⟨Z2195,(zp false [9,29,57] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨Z688,(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),Z688,Z688⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),(zp false [17,24] [40] 1 0 (by decide)),(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.2.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u16 Z795 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1601 93),(zp false [18,57] [40] 1 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk49.1.1.2.1.1,(zp false [20,54,63] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z183,(m.conC 4 (by decide)),Z183,Z183⟩,⟨Z1019,(zp true [14,19,59] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1859,(zp false [3,6,39] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2680 u120 120),(zp false [33,51,57] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z342,(zp true [14,25] [32] 0 1 (by decide)),Z342,Z342⟩,⟨(R Z1197 u88 88),(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,(zp false [5,29,51] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,(zp false [3,24] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u118 (zu 61 1 [63,53,29] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 24 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z926,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u22 22) u78 78),Z926,Z926⟩,⟨Z1655,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z1655,Z1655⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 55 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1072,(zp true [14,26,41] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1885,(zp false [3,18,54] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u118 (zu 53 1 [61,37,21] (by decide)) 118)⟩,⟨⟨(R u16 Z358 16),(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1287 93),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2061 56),(zp false [6,29,63] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1417,(zp false [5,54] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u56 (zu 63 0 [59,55,47] (by decide)) 56)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z971,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u32 32) u78 78),Z971,Z971⟩,⟨Z1768,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1768,Z1768⟩,⟨bk49.2.1.2.1.2.1,(zp false [24,51,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z270 u22 22),(m.conC 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1148,(zp true [14,59,61] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1950,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),Z1950,Z1950⟩,(R u56 (zu 55 0 [54,51,63] (by decide)) 56)⟩,⟨⟨Z386,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),Z386,Z386⟩,⟨Z1317,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1317,Z1317⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,19,25] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1498 93),(zp false [9,24] [40] 1 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 38 0 (by decide)),Z162,Z162⟩,⟨Z995,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78),Z995,Z995⟩,⟨bk107.1.1.2.1.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2645 56),(zp false [29,30,54] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [11,38] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1166,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1166,Z1166⟩,⟨(R u118 Z1985 118),(zp false [5,6,39] [] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z459,(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),Z459,Z459⟩,⟨Z1342,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1342,Z1342⟩,⟨Z2200,(zp false [9,51,63] [] 0 0 (by decide)),Z2200,Z2200⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨Z764,(zp true [11,25,37] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u93 Z1546 93),(zp false [17,33] [40] 1 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk45.2.2.1.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,35,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1606,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1606,Z1606⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 47 3 (by decide)),Z187,Z187⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1866,(zp false [3,17,24] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [39,57,63] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z346,(zp true [14,38] [32] 0 1 (by decide)),Z346,Z346⟩,⟨(R u56 Z1208 56),(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2047 u111 111),(zp false [6,17,24] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1386,(zp false [3,39] [40] 1 0 (by decide)),Z1386,Z1386⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u127 (zu 62 1 [63,58,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 25 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z933 u81 81),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u93 Z1083 93),(R (zp true [14,31,38] [] 0 0 (by decide)) u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1889,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1889,Z1889⟩,(R (R u118 (zl 53 1 [52,55,61,37,21] (by decide)) 118) u120 120)⟩,⟨⟨Z363,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),Z363,Z363⟩,⟨(R u93 Z1299 93),(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2068 56),(zp false [9,17,29] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1427,(zp false [6,17] [40] 1 0 (by decide)),Z1427,Z1427⟩,⟨bk107.2.1.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z982,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),Z982,Z982⟩,⟨Z1773,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1773,Z1773⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z276,(zb 61 2 (by decide)),Z276,Z276⟩,⟨Z1152,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1152,Z1152⟩,⟨Z1965,(zp false [3,30,39] [] 0 0 (by decide)),Z1965,Z1965⟩,(R u56 (zu 55 0 [54,63,23] (by decide)) 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [7,11,61] [] 0 0 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1321,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,24,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1509 93),(zp false [9,33] [40] 1 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk109.1.2.1.1.2,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 41 0 (by decide)),Z167,Z167⟩,⟨Z999,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78),Z999,Z999⟩,⟨bk107.1.1.2.2.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2652,(zp false [29,39,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z323,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z323,Z323⟩,⟨Z1185,(zp true [19,41,59] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1991,(zp false [5,17,57] [] 0 0 (by decide)),Z1991,Z1991⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z478,(zp true [7,14,61] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1352,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),Z1352,Z1352⟩,⟨Z2204,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2204,Z2204⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [11,25,59] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1552 93),(zp false [17,57] [40] 1 0 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zb 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z781 16),(zp true [11,26,41] [] 0 0 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1572,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1572,Z1572⟩,⟨Z2456,(zp false [20,29,30] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨Z176,(zb 41 5 (by decide)),Z176,Z176⟩,⟨Z1004,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1841,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z1841,Z1841⟩,⟨Z2669,(zp false [29,51,63] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z332,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z332,Z332⟩,⟨Z1190,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z1190,Z1190⟩,⟨Z2020,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2020,Z2020⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z488,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z488,Z488⟩,⟨(R Z1357 u92 92),(zp true [41,59,61] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.1.1.1,(zp false [17,18,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 22 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z907,(zp true [11,38,59] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u127 (R u93 Z1611 93) 127),(zp false [20,51] [40] 1 0 (by decide)),(R u127 (R u93 Z1611 93) 127),(R u127 (R u93 Z1611 93) 127)⟩,⟨bk113.1.1.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 48 4 (by decide)),Z192,Z192⟩,⟨(R (R Z1063 u22 22) u29 29),(zp true [14,25,26] [] 0 0 (by decide)),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1877,(zp false [3,17,54] [] 0 0 (by decide)),Z1877,Z1877⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z351,(R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u32 32),Z351,Z351⟩,⟨(R Z1275 u29 29),(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u56 Z2052 56),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,35,38] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1407 u92 92),(zp false [5,18] [40] 1 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 29 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z958,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [24,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z247,(zb 59 1 (by decide)),Z247,Z247⟩,⟨(R u118 Z1130 118),(zp true [14,35,41] [] 0 0 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨Z369,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z369,Z369⟩,⟨Z1310,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1310,Z1310⟩,⟨Z2088,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨Z593,(zp true [11,14,25] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R Z1435 u32 32),(zp false [6,29] [40] 1 0 (by decide)),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk45.1.2.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 35 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z988 u81 81),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1780,(zp false [29,39] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z289,(zp true [7,14] [32] 0 1 (by decide)),Z289,Z289⟩,⟨Z1157,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1157,Z1157⟩,⟨(R u118 Z1972 118),(zp false [3,39,63] [] 0 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,(R u56 (zu 55 0 [63,39,23] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1326,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1326,Z1326⟩,⟨Z2177,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2177,Z2177⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R u93 Z1518 93) u125 125),(zp false [9,63] [40] 1 0 (by decide)),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 17 5 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u16 Z788 16),(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R Z1598 u29 29) u63 63),(zp false [18,39] [40] 1 0 (by decide)),(R (R Z1598 u29 29) u63 63),(R (R Z1598 u29 29) u63 63)⟩,⟨bk49.1.1.1.1.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z180,(zb 42 3 (by decide)),Z180,Z180⟩,⟨Z1008,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1008,Z1008⟩,⟨Z1853,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1853,Z1853⟩,⟨(R Z2676 u120 120),(zp false [33,39,54] [] 0 0 (by decide)),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z336,(zp true [14,19] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1194,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32),Z1194,Z1194⟩,⟨Z2032,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2032,Z2032⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩,⟨⟨Z500,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z500,Z500⟩,⟨Z1361,(zp false [3,18] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u118 (zu 61 1 [63,57,53] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 23 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z922,(zp true [11,41,61] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u127 Z1616 127),(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 55 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1068 u29 29),(zp true [14,25,59] [] 0 0 (by decide)),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1882,(zp false [3,18,29] [] 0 0 (by decide)),Z1882,Z1882⟩,(R u118 (zu 53 1 [49,61,37] (by decide)) 118)⟩,⟨⟨(R u16 Z355 16),(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1281 93),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2057 56),(zp false [6,29,33] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1411 u92 92),(zp false [5,29] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u56 (zu 63 0 [61,59,55] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 29 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z968,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z968,Z968⟩,⟨Z1754,(zp false [24,57] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,29,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z265,(zb 59 4 (by decide)),Z265,Z265⟩,⟨(R u118 Z1140 118),(zp true [14,41,59] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨bk109.1.2.1.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(R u127 (zu 54 1 [50,62,22] (by decide)) 127)⟩,⟨⟨(R u16 Z373 16),(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1314,(zp true [25,41,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [9,20,29] [] 0 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [11,14,59] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(zp false [9,18] [40] 1 0 (by decide)),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 37 2 (by decide)),Z141,Z141⟩,⟨Z992,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨bk43.1.1.2.1.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z296,(zp true [11,22] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1161,(zp true [19,26,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u118 Z1981 118),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u56 (R (zl 55 0 [53,51,63,39,23] (by decide)) u54 54) 56)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1339,(R (zp true [31,37,61] [] 0 0 (by decide)) u32 32),Z1339,Z1339⟩,⟨Z2196,(zp false [9,29,63] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z696,(zp true [11,25,26] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 18 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u127 (R u93 Z1602 93) 127),(zp false [18,63] [40] 1 0 (by decide)),(R u127 (R u93 Z1602 93) 127),(R u127 (R u93 Z1602 93) 127)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z184,(zb 47 0 (by decide)),Z184,Z184⟩,⟨Z1025,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1025,Z1025⟩,⟨Z1862,(zp false [3,9,39] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2681,(zp false [33,54,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z343,(zp true [14,26] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R Z1198 u88 88),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2043 u111 111),(zp false [5,29,57] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R Z507 u78 78),(zp true [7,26,59] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u118 (zu 61 1 [57,53,45] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z927,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.1.2.1,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 9 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u93 Z1076 93),(zp true [14,26,59] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1886,(zp false [3,18,63] [] 0 0 (by decide)),Z1886,Z1886⟩,(R (R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118) u120 120)⟩,⟨⟨Z359,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u112 112),Z359,Z359⟩,⟨Z1290,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1290,Z1290⟩,⟨(R u56 Z2063 56),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1421,(zp false [5,57] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u127 (zu 63 1 [62,61,59] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 11 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z979,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u22 22) u78 78),Z979,Z979⟩,⟨Z1770,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1770,Z1770⟩,⟨bk49.2.1.1.2.2.2,(zp false [24,54,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z271 u22 22),(zb 61 0 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1149,(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),Z1149,Z1149⟩,⟨Z1956,(zp false [3,29,39] [] 0 0 (by decide)),Z1956,Z1956⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨Z392,(zp true [7,11,41] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1318,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1503 93),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk109.1.2.2.1.2,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 38 2 (by decide)),Z163,Z163⟩,⟨Z996,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78),Z996,Z996⟩,⟨bk107.1.1.2.2.1.2,(zp false [39,51] [40] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2646 56),(zp false [29,30,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z300,(zp true [11,41] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1167,(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),Z1167,Z1167⟩,⟨(R u118 Z1986 118),(zp false [5,9,63] [] 0 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z471,(zp true [7,14,41] [] 0 0 (by decide)),Z471,Z471⟩,⟨Z1343,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1343,Z1343⟩,⟨Z2201,(zp false [9,57,63] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨Z767,(zp true [11,25,38] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R u93 Z1547 93),(zp false [17,39] [40] 1 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.2.1.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z883,(zp true [11,35,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u127 Z1607 127),(zp false [20,29] [40] 1 0 (by decide)),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z188,(zb 47 4 (by decide)),Z188,Z188⟩,⟨(R Z1038 u88 88),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1867,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1867,Z1867⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [51,54,63] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z347,(zp true [14,41] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R u56 Z1211 56),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2048 u111 111),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1397,(zp false [3,51] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u127 (zu 62 1 [63,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 26 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z934 u81 81),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [23,54,63] [] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 57 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1091 u81 81),(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1890,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1890,Z1890⟩,(R u118 (zl 53 1 [52,49,61,37,21] (by decide)) 118)⟩,⟨⟨(R u16 Z364 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1304 u81 81),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2069 56),(zp false [9,17,39] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1428,(zp false [6,18] [40] 1 0 (by decide)),Z1428,Z1428⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z983 u81 81),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1774,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z277,(zb 61 4 (by decide)),Z277,Z277⟩,⟨Z1153,(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),Z1153,Z1153⟩,⟨(R Z1966 u54 54),(zp false [3,33,39] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1322,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z1322,Z1322⟩,⟨Z2155,(zp false [9,24,63] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1514 93) u125 125),(zp false [9,39] [40] 1 0 (by decide)),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 41 1 (by decide)),Z172,Z172⟩,⟨Z1000,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78),Z1000,Z1000⟩,⟨bk107.1.2.1.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2662,(zp false [29,39,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z328,(R (R (zp true [13,21] [32] 0 1 (by decide)) u22 22) u78 78),Z328,Z328⟩,⟨Z1186,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z1996,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z1996,Z1996⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z480,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),Z480,Z480⟩,⟨Z1353,(zp true [35,37,38] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2205,(zp false [17,18,29] [] 0 0 (by decide)),Z2205,Z2205⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [11,25,61] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u93 Z1554 93),(zp false [17,63] [40] 1 0 (by decide)),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u16 Z782 16),(zp true [11,26,59] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1589,(zp false [18,29] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z177,(zb 42 0 (by decide)),Z177,Z177⟩,⟨Z1005,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1005,Z1005⟩,⟨Z1847,(zp false [3,5,29] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨Z2670,(zp false [29,54,63] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z333,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z333,Z333⟩,⟨Z1191,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u22 22) u32 32),Z1191,Z1191⟩,⟨Z2021,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z2021,Z2021⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨Z489,(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),Z489,Z489⟩,⟨Z1358,(zp false [3] [40,46] 1 0 (by decide)),Z1358,Z1358⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 22 3 (by decide)),Z35,Z35⟩,⟨(R Z908 u22 22),(zp true [11,38,61] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u93 Z1612 93),(zp false [20,54] [40] 1 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z193,(zb 48 5 (by decide)),Z193,Z193⟩,⟨(R (R Z1064 u22 22) u29 29),(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1878,(zp false [3,17,63] [] 0 0 (by decide)),Z1878,Z1878⟩,(R u118 (zu 53 1 [52,61,37] (by decide)) 118)⟩,⟨⟨Z352,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),Z352,Z352⟩,⟨(R Z1276 u29 29),(R (zp true [22,31,35] [] 0 0 (by decide)) u32 32),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2053,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2053,Z2053⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,37,38] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1408 u92 92),(zp false [5,20] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [17,24,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 29 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z959,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),Z959,Z959⟩,⟨Z1731,(zp false [24,39] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z256,(zb 59 2 (by decide)),Z256,Z256⟩,⟨(R u118 Z1131 118),(zp true [14,35,61] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨bk109.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨(R u16 Z370 16),(zp true [59,61] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1311,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1311,Z1311⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [9,18,29] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z606,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z606,Z606⟩,⟨(R Z1438 u32 32),(zp false [6,30] [40] 1 0 (by decide)),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨bk45.2.1.1.1.1,(zp false [17,39,63] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z989,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1781,(zp false [29,51] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z292,(zp true [7,22] [32] 0 1 (by decide)),Z292,Z292⟩,⟨Z1158,(zp true [19,25,41] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u118 Z1975 118),(zp false [3,54,63] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u56 (R (zl 55 0 [54,53,51,63,39] (by decide)) u54 54) 56)⟩,⟨⟨Z429,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z429,Z429⟩,⟨Z1327,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),Z1327,Z1327⟩,⟨Z2178,(zp false [9,29,33] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1519,(zp false [17,18] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk45.2.1.2.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z790 16),(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1599 93),(zp false [18,51] [40] 1 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 42 4 (by decide)),Z181,Z181⟩,⟨Z1009,(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),Z1009,Z1009⟩,⟨Z1856,(zp false [3,6,29] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R Z2677 u120 120),(zp false [33,39,63] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z340,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),Z340,Z340⟩,⟨(R Z1195 u88 88),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2034,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2034,Z2034⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨Z501,(zp true [7,22,59] [] 0 0 (by decide)),Z501,Z501⟩,⟨Z1362,(zp false [3,20] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,20,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 23 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z923,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z923,Z923⟩,⟨(R u127 Z1617 127),(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 55 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u93 Z1070 93),(zp true [14,25,61] [] 0 0 (by decide)),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1883,(zp false [3,18,39] [] 0 0 (by decide)),Z1883,Z1883⟩,(R u118 (zu 53 1 [49,61,21] (by decide)) 118)⟩,⟨⟨Z356,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z356,Z356⟩,⟨Z1284,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),Z1284,Z1284⟩,⟨(R u56 Z2059 56),(zp false [6,29,39] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,59,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1415,(zp false [5,33] [40] 1 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 63 0 [61,59,47] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 30 0 (by decide)),Z87,Z87⟩,⟨Z969,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z969,Z969⟩,⟨Z1755,(zp false [24,63] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.1,(zp false [24,33,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z268 u22 22),(zb 59 5 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u118 Z1141 118),(zp true [14,41,61] [] 0 0 (by decide)),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1939,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z1939,Z1939⟩,(R u127 (zu 54 1 [62,38,22] (by decide)) 127)⟩,⟨⟨Z380,(zp true [7,11,25] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1315,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1315,Z1315⟩,⟨Z2102,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2102,Z2102⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [11,14,61] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1495 93),(zp false [9,20] [40] 1 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(zp false [18,20,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z149,(zb 37 3 (by decide)),Z149,Z149⟩,⟨Z993,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨bk43.1.1.2.2.1.2,(zp false [30,33] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2626,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z297 u78 78),(zp true [11,25] [32] 0 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1163,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1163,Z1163⟩,⟨Z1982,(zp false [5,6,29] [] 0 0 (by decide)),Z1982,Z1982⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,14,25] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1340,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z1340,Z1340⟩,⟨Z2198,(zp false [9,30,57] [] 0 0 (by decide)),Z2198,Z2198⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨Z724,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z724,Z724⟩,⟨(R (R (R Z1543 u22 22) u29 29) u32 32),(zp false [17,29] [40] 1 0 (by decide)),(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R (R Z1543 u22 22) u29 29) u32 32)⟩,⟨bk45.2.1.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,31,61] [] 0 0 (by decide)) u32 32),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1603,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1603,Z1603⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z185,(zb 47 1 (by decide)),Z185,Z185⟩,⟨Z1031,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1031,Z1031⟩,⟨Z1863,(zp false [3,17,18] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.2.1,(zp false [39,51,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z344,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),Z344,Z344⟩,⟨(R Z1199 u88 88),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2044 u111 111),(zp false [5,29,63] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1384,(zp false [3,29] [40] 1 0 (by decide)),Z1384,Z1384⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u118 (zu 61 1 [57,53,29] (by decide)) 118)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 24 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z931 u81 81),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [23,39,63] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 55 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u93 Z1077 93),(R (zp true [14,31,35] [] 0 0 (by decide)) u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1887,(zp false [3,20,29] [] 0 0 (by decide)),Z1887,Z1887⟩,(R (R u118 (zl 53 1 [52,55,49,61,21] (by decide)) 118) u120 120)⟩,⟨⟨Z360,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u112 112),Z360,Z360⟩,⟨(R u93 Z1292 93),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2065 56),(zp false [9,17,24] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z559,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z559,Z559⟩,⟨Z1422,(zp false [5,63] [40] 1 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u127 (zu 63 1 [62,61,31] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z980,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z980,Z980⟩,⟨Z1771,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1771,Z1771⟩,⟨bk49.2.1.1.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R Z272 u22 22),(zb 61 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1150,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z1150,Z1150⟩,⟨Z1961,(zp false [3,29,51] [] 0 0 (by decide)),Z1961,Z1961⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1319,(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),Z1319,Z1319⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,24,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,19,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1504 93),(zp false [9,29] [40] 1 0 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 38 3 (by decide)),Z164,Z164⟩,⟨Z997,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z997,Z997⟩,⟨bk107.1.1.2.2.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2647 56),(zp false [29,33,39] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z320,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z320,Z320⟩,⟨Z1171,(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),Z1171,Z1171⟩,⟨(R u118 Z1988 118),(zp false [5,17,24] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z472,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z472,Z472⟩,⟨Z1350,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z1350,Z1350⟩,⟨Z2202,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2202,Z2202⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [11,25,41] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1549 93),(zp false [17,51] [40] 1 0 (by decide)),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.2.1.2.2.2.1,(zp false [18,39,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 20 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z904 u22 22),(zp true [11,37,38] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u127 Z1608 127),(zp false [20,30] [40] 1 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z189,(m.conC 10 (by decide)),Z189,Z189⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1869,(zp false [3,17,29] [] 0 0 (by decide)),Z1869,Z1869⟩,(R u118 bk113.2.2.1.1.1 118)⟩,⟨⟨Z348,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z348,Z348⟩,⟨(R u56 Z1220 56),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,(zp false [6,18,29] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨Z512,(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),Z512,Z512⟩,⟨Z1398,(zp false [3,54] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 27 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z936,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u22 22) u78 78),Z936,Z936⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1126,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1126,Z1126⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (R u118 (zl 53 1 [55,49,61,37,21] (by decide)) 118) u120 120)⟩,⟨⟨Z365,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z365,Z365⟩,⟨Z1307,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z1307,Z1307⟩,⟨Z2076,(zp false [9,17,51] [] 0 0 (by decide)),Z2076,Z2076⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z579,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z579,Z579⟩,⟨Z1429,(zp false [6,20] [40] 1 0 (by decide)),Z1429,Z1429⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z984 u81 81),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1775,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z1775,Z1775⟩,⟨bk113.2.1.2.2.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z283,(m.conC 6 (by decide)),Z283,Z283⟩,⟨Z1154,(zp true [19,22,25] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R Z1967 u54 54),(zp false [3,39,51] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u56 (zu 55 0 [51,63,39] (by decide)) 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1323,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1323,Z1323⟩,⟨Z2169,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2169,Z2169⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1515 93) u125 125),(zp false [9,51] [40] 1 0 (by decide)),(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨Z2329,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 41 2 (by decide)),Z173,Z173⟩,⟨Z1001,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1833,(zp false [54,57] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2663,(zp false [29,39,63] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z329,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z329,Z329⟩,⟨Z1187,(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z2006,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2006,Z2006⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z483,(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),Z483,Z483⟩,⟨(R Z1354 u92 92),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2206,(zp false [17,18,39] [] 0 0 (by decide)),Z2206,Z2206⟩,(zu 61 0 [60,57,29] (by decide))⟩,⟨⟨(R Z776 u111 111),(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1556,(zp false [18,20] [40] 1 0 (by decide)),Z1556,Z1556⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
