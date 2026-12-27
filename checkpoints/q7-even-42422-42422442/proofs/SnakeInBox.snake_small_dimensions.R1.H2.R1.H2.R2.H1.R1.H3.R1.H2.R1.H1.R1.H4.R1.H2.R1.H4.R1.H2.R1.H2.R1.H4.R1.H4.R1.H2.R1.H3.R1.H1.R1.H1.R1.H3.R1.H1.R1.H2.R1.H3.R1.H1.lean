import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080950779503992862) (lf 57349) (lf 57349)) (node (lf 4094009381) (lf 8855301933377975222302) (lf 4094009381) (lf 4094009381)) (node (lf 53331750395977) (lf 6272640672762163413028) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243)) (node (node (lf 10403029131) (lf 1080969471201927232) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 7527172396562072010796) (lf 29140480991253) (lf 29140480991253)) (node (lf 614427) (lf 127554758180906) (lf 614427) (lf 614427)) (lf 17114833147)) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 9371954895824997842998) (lf 8523358271) (lf 8523358271)) (lf 7449944167) (lf 3522847)) (node (node (lf 1351843) (lf 13825064988) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 9372063005305799114848) (lf 128106595131529) (lf 128106595131529)) (lf 110016824868412175078228012) (lf 3252619))) (node (node (node (lf 1597587) (lf 878301994975412276) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 94569274638376) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432137) (lf 104464611000356) (lf 14027432137) (lf 14027432137)) (lf 16443662517)) (node (node (lf 9887797121271134789636) (lf 1144037461594194016) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843421) (lf 1540156) (lf 1843421) (lf 1843421)) (lf 139104664527037)) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 4362592317) (lf 123158993305676) (lf 4362592317) (lf 4362592317)) (lf 66528037642313) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 927853678659469340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710733) (lf 1114120) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 1135007172595253302) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 909375) (lf 123156577386536) (lf 909375) (lf 909375)) (node (lf 729111) (lf 93469628776486) (lf 729111) (lf 729111)) (lf 7986896951)) (node (node (lf 9597722761) (lf 6641539518842936737816) (lf 9597722761) (lf 9597722761)) (node (lf 105015642742935) (lf 8265060178308352278580) (lf 105015642742935) (lf 105015642742935)) (node (lf 1925349) (lf 114361826410556) (lf 1925349) (lf 1925349)) (lf 140204578824383)) (node (node (lf 86871821664394) (lf 1144001175226662940) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490495621) (lf 139654083887216) (lf 13490495621) (lf 13490495621)) (lf 128108474212521) (lf 3490127)) (node (node (lf 2751782921) (lf 9297915704756752678942) (lf 2751782921) (lf 2751782921)) (node (lf 130306960629957) (lf 129751768203276) (lf 130306960629957) (lf 130306960629957)) (lf 132507192058063) (lf 1144021517937393688))) (node (node (node (lf 10268778631) (lf 16107462768) (lf 10268778631) (lf 10268778631)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 129753781469226) (lf 8120901705) (lf 8120901705)) (lf 1693419988264583272)) (node (node (lf 12013723795) (lf 6715425574329711493144) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 138550679928886) (lf 68723570810925) (lf 68723570810925)) (lf 7047258181) (lf 3375385)) (node (node (lf 12819095703) (lf 864790088797028380) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 9371954901322555981888) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059) (lf 3539297)) (node (node (lf 94569476931722) (lf 7600878300367170224158) (lf 94569476931722) (lf 94569476931722)) (node (lf 12322920480632667160590) (lf 103363622961166) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7584161873) (lf 136352529055772)))) (node (node (node (node (lf 1138821) (lf 1135014319085289502) (lf 1138821) (lf 1138821)) (node (lf 7315365933) (lf 8855337962174994251806) (lf 7315365933) (lf 7315365933)) (node (lf 12396716473473078755400) (lf 91270471270436) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 66528306159669)) (node (node (lf 11476787339) (lf 1144019869408149568) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 8265060173910305767468) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056413) (lf 104465550524466) (lf 2056413) (lf 2056413)) (lf 17114816747)) (node (node (lf 2080563207) (lf 7600923333064909127704) (lf 2080563207) (lf 2080563207)) (node (lf 69823216672799) (lf 113262583201856) (lf 69823216672799) (lf 69823216672799)) (lf 16040927463) (lf 3309875)) (node (node (lf 1351717) (lf 16912449564) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 9372081028500401651824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127639757) (lf 3449251))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 8264952085320225423400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 1343524) (lf 15101206729) (lf 15101206729)) (lf 16712114405)) (node (node (lf 13758472325) (lf 756688302966538264) (lf 13758472325) (lf 13758472325)) (node (lf 9002857884217955877012) (lf 131953475846196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2072797) (lf 1605700) (lf 2072797) (lf 2072797)) (lf 1139548161054703804)) (node (node (lf 1261056275853262856) (lf 774706000279355420) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 565315) (lf 139651667968076) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 3342661)) (node (node (lf 3691323431) (lf 1144027563506122780) (lf 3691323431) (lf 3691323431)) (node (lf 59928551661581) (lf 127552476479496) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368015970476) (lf 3539327))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (node (lf 7449600043) (lf 139649252048936) (lf 7449600043) (lf 7449600043)) (node (lf 1540295949652901910) (lf 103365233573926) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 16712130803)) (node (node (lf 14026924169) (lf 8855148807692109463576) (lf 14026924169) (lf 14026924169)) (node (lf 1107989974220161174) (lf 9371954894725486215220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 114362363281476) (lf 1925351) (lf 1925351)) (lf 140204511707326)) (node (node (lf 10478164980977407000588) (lf 864783491727163420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 7527172407557188288576) (lf 1630279) (lf 1630279)) (lf 136904835670185) (lf 3424599)) (node (node (lf 7046766629) (lf 98966650126366) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 107761535320076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144046262788374758) (lf 107214463729692))) (node (node (node (lf 110511187370119) (lf 16644595832) (lf 110511187370119) (lf 110511187370119)) (node (lf 133602945179827) (lf 8264961094718503436332) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777865) (lf 7674692304856976687146) (lf 1777865) (lf 1777865)) (lf 1121531563521933528)) (node (node (lf 15944596496403) (lf 9150395792063801491480) (lf 15944596496403) (lf 15944596496403)) (node (lf 139101174472885) (lf 7600923349557583544374) (lf 139101174472885) (lf 139101174472885)) (lf 7852564549) (lf 3490073)) (node (node (lf 12953313433) (lf 1144013269854748700) (lf 12953313433) (lf 12953313433)) (node (lf 57729796874249) (lf 9372062987713613070400) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155) (lf 3342691)) (node (node (lf 128654337392778) (lf 105563719991326) (lf 128654337392778) (lf 128654337392778)) (node (lf 1071971074416656582) (lf 6936714443421567451156) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132507192074449) (lf 139651063988252)))) (node (node (node (node (lf 1138823) (lf 11275624488) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 9371864810638310735902) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 8560054952304818077732) (lf 14027448525) (lf 14027448525)) (lf 66528306044981)) (node (node (lf 7453250302387237781643) (lf 1144024267454660680) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 9371954890327439704108) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056347) (lf 9002857882564526833714) (lf 2056347) (lf 2056347)) (lf 14020088513050675216444)) (node (node (lf 10268893319) (lf 9298059816646293913624) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 138551351017536) (lf 140200686117023) (lf 140200686117023)) (lf 16577847527) (lf 3506487)) (node (node (lf 95119098552453) (lf 927847081589604380) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 91268592222216) (lf 5302231115) (lf 5302231115)) (lf 132507057823949) (lf 3375485))) (node (node (node (lf 11074084997) (lf 13087719478) (lf 11074084997) (lf 11074084997)) (node (lf 352295) (lf 9371756729744811786280) (lf 352295) (lf 352295)) (node (lf 16443285653) (lf 9002857874867945439268) (lf 16443285653) (lf 16443285653)) (lf 139104664461493)) (node (node (lf 5301854223) (lf 10200776728) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680279) (lf 7600923348458071916596) (lf 34638307680279) (lf 34638307680279)) (node (lf 1585320401323098192) (lf 1933420) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1139544861982818492)) (node (node (lf 14563877013) (lf 864777994168942620) (lf 14563877013) (lf 14563877013)) (node (lf 1663171) (lf 138552290541646) (lf 1663171) (lf 1663171)) (lf 136904835915977) (lf 3539273)) (node (node (lf 819747502366670982) (lf 1117024657037197340) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 90169349013516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826572574799) (lf 878296495538143256))) (node (node (node (lf 13356032135) (lf 13423108168) (lf 13356032135) (lf 13356032135)) (node (lf 368681) (lf 9298023796645367906344) (lf 368681) (lf 368681)) (node (lf 2023623) (lf 103365233573926) (lf 2023623) (lf 2023623)) (lf 17114783987)) (node (node (lf 1712269) (lf 92369177608216) (lf 1712269) (lf 1712269)) (node (lf 1548349) (lf 9372080995515052818484) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 129756331606096) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 1302559) (lf 1144006672784883740) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 9150503900445091135552) (lf 15503794375) (lf 15503794375)) (lf 9150634525732254580904) (lf 3490139)) (node (node (lf 128104447402149) (lf 8855247890182446678046) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 6936723447322287325198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144045712696983758) (lf 548892))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089971177462849698) (lf 109962706092076) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 16711950553) (lf 103365502009386) (lf 16711950553) (lf 16711950553)) (lf 136905708339416)) (node (node (lf 99516071190675) (lf 9297978751853001097240) (lf 99516071190675) (lf 99516071190675)) (node (lf 138551351550132) (lf 9371810780636921724982) (lf 138551351550132) (lf 138551351550132)) (lf 15638241477) (lf 3473693)) (node (node (lf 15101075615) (lf 918834384642424860) (lf 15101075615) (lf 15101075615)) (node (lf 99135754527527676485877768) (lf 9298239987019668127816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68726792478797) (lf 3342701)) (node (node (lf 3020251149) (lf 131951999451166) (lf 3020251149) (lf 3020251149)) (node (lf 1071970524325265550) (lf 9002812830075578630164) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1085498367919587536) (lf 819744752982736926)))) (node (node (node (node (lf 1204363) (lf 13087637548) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 9298239963929923944478) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 6936777502612443775012) (lf 15101206735) (lf 15101206735)) (lf 16712114419)) (node (node (lf 42334217805837) (lf 1080987063388209219) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 8264961099116549947444) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 127555966140476) (lf 6510321693) (lf 6510321693)) (lf 139105067245805)) (node (node (lf 10671546503) (lf 9150512885654113337368) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287656606) (lf 131954818023496) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15503777959) (lf 3408193)) (node (node (lf 99517413499013) (lf 1135012667535654940) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 8560054936911655288840) (lf 15772278987) (lf 15772278987)) (lf 132507057627309) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1008906378532012067) (lf 13221601413) (lf 13221601413)) (node (lf 516135) (lf 105564391079976) (lf 516135) (lf 516135)) (node (lf 134154915709076) (lf 114360215797796) (lf 134154915709076) (lf 134154915709076)) (lf 2023543)) (node (node (lf 13892706439) (lf 1080947480969052184) (lf 13892706439) (lf 13892706439)) (node (lf 11437512780695877238806) (lf 9371810779537410097204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272273) (lf 8707718990081450033212) (lf 15101272273) (lf 15101272273)) (lf 1720444884832075838)) (node (node (lf 1946378259) (lf 1008893184392282140) (lf 1946378259) (lf 1946378259)) (node (lf 11953940561512599404548) (lf 138553498501216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132506789388489) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 1144052852273938460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8707628891700623392780) (lf 112713566560397) (lf 112713566560397)) (lf 8523735119) (lf 13087473688))) (node (node (node (lf 40134926082057) (lf 13826023502) (lf 40134926082057) (lf 40134926082057)) (node (lf 925737) (lf 9371954888128416448552) (lf 925737) (lf 925737)) (node (lf 1777753) (lf 127554489745446) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 3422740499) (lf 94568200896536) (lf 3422740499) (lf 3422740499)) (node (lf 35738221912093) (lf 113261912113206) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 134155988795496) (lf 1990819) (lf 1990819)) (lf 3178761)) (node (node (lf 1288063580368977934) (lf 1080958476085461020) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15503777927) (lf 9150512907644345892928) (lf 15503777927) (lf 15503777927)) (lf 7315742763) (lf 3440993)) (node (node (lf 127554691580068) (lf 100066161770526) (lf 127554691580068) (lf 127554691580068)) (node (lf 12322920481182758551622) (lf 93468018163726) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7584211049) (lf 112161125400604))) (node (node (node (lf 110512261243017) (lf 927847087293972544) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 131952938975276) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 107763548586026) (lf 761931) (lf 761931)) (lf 8389615731)) (node (node (lf 10268876933) (lf 112160387203096) (lf 10268876933) (lf 10268876933)) (node (lf 4362592311) (lf 9371864823832450269238) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 3408159)) (node (node (lf 1843393) (lf 1144014369366392860) (lf 1843393) (lf 1843393)) (node (lf 110514274869385) (lf 8855446074954330406990) (lf 110514274869385) (lf 110514274869385)) (lf 68726792429645) (lf 3482023)) (node (node (lf 59926403964965) (lf 7379562407478526738462) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 1212436) (lf 62127843434573) (lf 62127843434573)) (lf 7852679219) (lf 864780749256523806))))) (node (node (node (node (node (lf 90117) (lf 1080950779504255006) (lf 90117) (lf 90117)) (node (lf 3020201997) (lf 9150449838557864919070) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418185) (lf 91270471270436) (lf 62127843418185) (lf 62127843418185)) (lf 16846315699)) (node (node (lf 11476770955) (lf 1080971125838446656) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 7600959372857044434988) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007643) (lf 129753781469226) (lf 1007643) (lf 1007643)) (lf 16980599027)) (node (node (lf 2080579607) (lf 138548666662936) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 9372080996614564446262) (lf 69823350956063) (lf 69823350956063)) (lf 7047274567) (lf 3309861)) (node (node (lf 1368227) (lf 15033171996) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 9372081019704308629600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091627) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 6715425583125804515368) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 127554355527716) (lf 132506252353741) (lf 132506252353741)) (lf 139104933028069)) (node (node (lf 11610988683) (lf 1144037463741677664) (lf 11610988683) (lf 11610988683)) (node (lf 846776247694688404) (lf 112162266251316) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101305037) (lf 130854635290686) (lf 15101305037) (lf 15101305037)) (lf 139104664395965)) (node (node (lf 1261021641035644936) (lf 9298275989428408090648) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028284) (lf 131955086458956) (lf 175926223028284) (lf 175926223028284)) (lf 66528037642281) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 1008918473160097820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 103363220307976) (lf 59928820162629) (lf 59928820162629)) (lf 9298240007368016167116) (lf 3441023))) (node (node (node (lf 2617319431) (lf 1135014320695902262) (lf 2617319431) (lf 2617319431)) (node (lf 909327) (lf 131952670539816) (lf 909327) (lf 909327)) (node (lf 974919) (lf 6936741474914936373286) (lf 974919) (lf 974919)) (lf 8523800679)) (node (node (lf 1171597) (lf 6715326495137909162008) (lf 1171597) (lf 1171597)) (node (lf 135802505322663) (lf 8855446060660679245876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990885) (lf 129754989428796) (lf 1990885) (lf 1990885)) (lf 140204310388927)) (node (node (lf 33537051025421) (lf 810740295393411100) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369609413) (lf 138555109113976) (lf 15369609413) (lf 15369609413)) (lf 136905372803273) (lf 3539279)) (node (node (lf 7046766631) (lf 9371702681051725103134) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 1146892) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735759) (lf 107212987154460))) (node (node (node (lf 11342520455) (lf 16107044931) (lf 11342520455) (lf 11342520455)) (node (lf 30240126951443) (lf 9150395803058917769260) (lf 30240126951443) (lf 30240126951443)) (node (lf 5973286937) (lf 1392682) (lf 5973286937) (lf 5973286937)) (lf 1693419988264583256)) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810909) (lf 139650191573046) (lf 68723570810909) (lf 68723570810909)) (lf 7047258149) (lf 3408153)) (node (node (lf 12819095695) (lf 918833285130780700) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874309) (lf 9150666030031676768320) (lf 57729796874309) (lf 57729796874309)) (lf 16846282987) (lf 3162467)) (node (node (lf 128654404575394) (lf 8264961087021922041886) (lf 128654404575394) (lf 128654404575394)) (node (lf 131405666967751) (lf 114358739402766) (lf 131405666967751) (lf 131405666967751)) (lf 13577312605488510992464) (lf 138549404860444)))) (node (node (node (node (lf 1204357) (lf 1144003926154002462) (lf 1204357) (lf 1204357)) (node (lf 7315234829) (lf 9298059819944828796958) (lf 7315234829) (lf 7315234829)) (node (lf 114912858317001) (lf 93469494558756) (lf 114912858317001) (lf 114912858317001)) (lf 68727329415221)) (node (node (lf 13624270987) (lf 1144021520621748288) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299797) (lf 8265069181109560524844) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810587) (lf 130853829984306) (lf 1810587) (lf 1810587)) (lf 2072701)) (node (node (lf 3691241495) (lf 8265006119719660945432) (lf 3691241495) (lf 3691241495)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (lf 16577798375) (lf 3326259)) (node (node (lf 55528894341157) (lf 17046683676) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769480) (lf 9372081032898448162936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127639725) (lf 3506553))) (node (node (node (lf 4630618117) (lf 1116991674574110772) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 8855247895680004816936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948553) (lf 7674692301558441803812) (lf 16174948553) (lf 16174948553)) (lf 136905641205941)) (node (node (lf 13758734477) (lf 774702701744455704) (lf 13758734477) (lf 13758734477)) (node (lf 1098981675319459988) (lf 136351522422836) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353229) (lf 1704016) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732)) (node (node (lf 1261056275853246472) (lf 810734797835190300) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 581699) (lf 123159127523406) (lf 581699) (lf 581699)) (lf 136905372803303) (lf 3293511)) (node (node (lf 6912663591) (lf 1080987063388209180) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939109294114947140) (lf 6272631652368769122316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298226494919463764140) (lf 107212584484888))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (node (lf 7449436175) (lf 7600923341861002149928) (lf 7449436175) (lf 7449436175)) (node (lf 1777863) (lf 127554489745446) (lf 1777863) (lf 1777863)) (lf 17114800375)) (node (node (lf 1712271) (lf 9297870665461944008728) (lf 1712271) (lf 1712271)) (node (lf 1107986125593821334) (lf 9298239976024551850036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887)) (lf 140204243271870)) (node (node (lf 10478164998020038606868) (lf 1008898681950502940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5302198343) (lf 7600977398250670227520) (lf 5302198343) (lf 5302198343)) (lf 9150666052579048063176) (lf 3490135)) (node (node (lf 57727112224777) (lf 7084360459103108497438) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 114358605185036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1080995317913796814) (lf 107214597963804))) (node (node (node (lf 10268778629) (lf 16912769148) (lf 10268778629) (lf 10268778629)) (node (lf 133602810945683) (lf 9150404810258172526636) (lf 133602810945683) (lf 133602810945683)) (node (lf 2040025) (lf 8560136020396645777450) (lf 2040025) (lf 2040025)) (lf 136905708437736)) (node (node (lf 15944596496389) (lf 9371756720948718764056) (lf 15944596496389) (lf 15944596496389)) (node (lf 139101174472877) (lf 8265006136212335362102) (lf 139101174472877) (lf 139101174472877)) (lf 6778560549) (lf 3522841)) (node (node (lf 15100797081) (lf 12214255644) (lf 15100797081) (lf 15100797081)) (node (lf 99135754527527676485877828) (lf 9372081002112122585152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 3211625)) (node (node (lf 1417261) (lf 109961766567966) (lf 1417261) (lf 1417261)) (node (lf 936862535504150670) (lf 9002749779680795328532) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507057856721) (lf 774708756708950046)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 8855364983772758523934) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 8707628904894762926116) (lf 132505178595529) (lf 132505178595529)) (lf 68727329300533)) (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 134702859460787) (lf 9372062976718496792620) (lf 134702859460787) (lf 134702859460787)) (node (lf 137453719077018) (lf 103366038880306) (lf 137453719077018) (lf 137453719077018)) (lf 14020088513050138345532)) (node (node (lf 12282175639) (lf 9371846792941266337816) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833759) (lf 139650862661696) (lf 140200551833759) (lf 140200551833759)) (lf 16040911047) (lf 3522871)) (node (node (lf 125905692598437) (lf 1008911876090232860) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 6936741458422261956616) (lf 13893214411) (lf 13893214411)) (lf 132507057823917) (lf 3391869))) (node (node (node (lf 13221568645) (lf 864791194952532022) (lf 13221568645) (lf 13221568645)) (node (lf 516139) (lf 100066832859176) (lf 516139) (lf 516139)) (node (lf 134155184308420) (lf 103365099356196) (lf 134155184308420) (lf 134155184308420)) (lf 16980549813)) (node (node (lf 10671480971) (lf 864774695634042904) (lf 10671480971) (lf 10671480971)) (node (lf 11437260579116744491030) (lf 8265006135112823734324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556802136) (lf 1949806) (lf 193520556802136) (lf 193520556802136)) (lf 2089087)) (node (node (lf 972861642219094152) (lf 900806791724777500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (lf 136904835915945) (lf 3375437)) (node (node (lf 1035927981128999074) (lf 1144046255204073500) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114897932) (lf 6272640659568023879692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523751535) (lf 810737553325326360))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 532525) (lf 9371873823335123632168) (lf 532525) (lf 532525)) (node (lf 1630359) (lf 104464745218086) (lf 1630359) (lf 1630359)) (lf 16577880247)) (node (node (lf 1712265) (lf 7084306412609045069848) (lf 1712265) (lf 1712265)) (node (lf 35738221977645) (lf 105565330604086) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 130855843250256) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 1288046537603203086) (lf 819749693805658140) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 13490512007) (lf 9371864829330008408128) (lf 13490512007) (lf 13490512007)) (lf 9150666052579047833768) (lf 3318163)) (node (node (lf 128104447402121) (lf 9150395795362336374814) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 91268994875406) (lf 1695823) (lf 1695823)) (lf 1974385) (lf 1597468))) (node (node (node (lf 11342651529) (lf 900827140743299136) (lf 11342651529) (lf 11342651529)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711885001) (lf 104465013653546) (lf 16711885001) (lf 16711885001)) (lf 136905574121688)) (node (node (lf 10268876947) (lf 9371765728147973521432) (lf 10268876947) (lf 10268876947)) (node (lf 138551351550124) (lf 9298059833138968330294) (lf 138551351550124) (lf 138551351550124)) (lf 15638241445) (lf 3490077)) (node (node (lf 1581209) (lf 927841584031383580) (lf 1581209) (lf 1581209)) (node (lf 99135754527527676485861384) (lf 8855446073854818779212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727060930637) (lf 3285391)) (node (node (lf 7315234859) (lf 136350046027806) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 103364025614356) (lf 1712209) (lf 1712209)) (lf 132507124990160) (lf 878301993499017246)))) (node (node (node (node (lf 1335435) (lf 1008900885470511148) (lf 1335435) (lf 1335435)) (node (lf 130304812884139) (lf 9372026940224896368670) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948559) (lf 9002812838871671652388) (lf 16174948559) (lf 16174948559)) (lf 136905641320629)) (node (node (lf 9887797112474035109892) (lf 1135030259721961507) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996881045) (lf 9297978767246163886132) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369933) (lf 129754989428796) (lf 8389369933) (lf 8389369933)) (lf 139105067245757)) (node (node (lf 12282224791) (lf 9371954879332323426328) (lf 12282224791) (lf 12282224791)) (node (lf 139650863194270) (lf 136352864600136) (lf 139650863194270) (lf 139650863194270)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 125906229502117) (lf 1144019866924613660) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 93467615510536) (lf 13893197963) (lf 13893197963)) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 11074183301) (lf 1008906383028650038) (lf 11074183301) (lf 11074183301)) (node (lf 319503) (lf 109962437656616) (lf 319503) (lf 319503)) (node (lf 134155184144532) (lf 127554355527716) (lf 134155184144532) (lf 134155184144532)) (lf 8523817079)) (node (node (lf 13892837519) (lf 1116976278524887064) (lf 13892837519) (lf 13892837519)) (node (lf 11437512784544503480342) (lf 8855337974269622157364) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709823844560) (lf 107764756545596) (lf 123709823844560) (lf 123709823844560)) (lf 1720444884563640382)) (node (node (lf 1946378251) (lf 1080950779503951900) (lf 1946378251) (lf 1946378251)) (node (lf 13758963909) (lf 139653010145376) (lf 13758963909) (lf 13758963909)) (lf 132506789388457) (lf 3408207)) (node (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 130305886871693) (lf 8781415867995595816972) (lf 130305886871693) (lf 130305886871693)) (lf 140203907735787) (lf 864780748853870616))) (node (node (node (lf 9740205152082650513412) (lf 15033720928) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 925761) (lf 9298239969427482083368) (lf 925761) (lf 925761)) (node (lf 6510288969) (lf 97867943788586) (lf 6510288969) (lf 6510288969)) (lf 9372063017957968363702)) (node (node (lf 10134659219) (lf 8264916047727113371672) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311917) (lf 123157516910646) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 130857722298476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293449)) (node (node (lf 10551816850382935736334) (lf 1116987273641295900) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8486430125394151096454) (lf 9371873836529263165504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3473761)) (node (node (lf 1044928033423917192) (lf 7084369466302363254814) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322785372643846045710) (lf 104463134605326) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 7584211025) (lf 112163272884252))) (node (node (node (lf 7379454317793297612932) (lf 1008911880586788928) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538661834789) (lf 136350985551916) (lf 33538661834789) (lf 33538661834789)) (node (lf 1007709) (lf 8560226092389193351210) (lf 1007709) (lf 1007709)) (lf 8389615723)) (node (node (lf 12147957909) (lf 113259898847256) (lf 12147957909) (lf 12147957909)) (node (lf 35738356211743) (lf 9298086854736732602422) (lf 35738356211743) (lf 35738356211743)) (lf 16443547845) (lf 3440927)) (node (node (lf 123158188507288) (lf 12885426204) (lf 123158188507288) (lf 123158188507288)) (node (lf 128107132035269) (lf 9371954909019137376334) (lf 128107132035269) (lf 128107132035269)) (lf 68726792233005) (lf 3506545)) (node (node (lf 33538124898317) (lf 7527136360068471586846) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412361) (lf 9002857866071852417044) (lf 53331750412361) (lf 53331750412361)) (lf 16577896691) (lf 878307491057238046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080971123556745246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 9298023791147809767454) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192781) (lf 6936723459416915230756) (lf 62128917192781) (lf 62128917192781)) (lf 1126035163149394098)) (node (node (lf 13624254603) (lf 1135012670153392192) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 8265042159511796252716) (lf 64324987412501) (lf 64324987412501)) (node (lf 1558312547454107674) (lf 130853293113386) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 16980599019)) (node (node (lf 3691192343) (lf 139648178307096) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (lf 7047274535) (lf 3326245)) (node (node (lf 1400995) (lf 16107044892) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 9298276037806919712880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057873101) (lf 3408249))) (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 98967321215016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 129753378816036) (lf 15101206733) (lf 15101206733)) (lf 16980582645)) (node (node (lf 13758472331) (lf 1144046259834699888) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319574692) (lf 113261777895476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980386013) (lf 134153170223166) (lf 16980386013) (lf 16980386013)) (lf 139104127525053)) (node (node (lf 10330573011789929414664) (lf 9372080980121890029592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575613) (lf 136353133035596) (lf 12953575613) (lf 12953575613)) (lf 62129453998121) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 1144026463994478620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368016167084) (lf 3473791))) (node (node (node (lf 4764803079) (lf 1144014371850010678) (lf 4764803079) (lf 4764803079)) (node (lf 2886000655) (lf 136350717116456) (lf 2886000655) (lf 2886000655)) (node (lf 581655) (lf 93469628776486) (lf 581655) (lf 581655)) (lf 8523800631)) (node (node (lf 14026924173) (lf 86871619387416) (lf 14026924173) (lf 14026924173)) (node (lf 855784546461073558) (lf 9150593965840568942644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876163) (lf 130854501072956) (lf 1876163) (lf 1876163)) (lf 140204511772910)) (node (node (lf 33537050976269) (lf 819747494782369820) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758931077) (lf 139654620758136) (lf 13758931077) (lf 13758931077)) (lf 136905372803241) (lf 3211601)) (node (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 8707709956493916209164) (lf 130306960629901) (lf 130306960629901)) (lf 140203773485263) (lf 94568939094044))) (node (node (node (lf 13490004103) (lf 16107724912) (lf 13490004103) (lf 13490004103)) (node (lf 11289920812058490978322) (lf 9371756731943835041836) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8120901657) (lf 7010609518202224869418) (lf 8120901657) (lf 8120901657)) (lf 1693419988264484952)) (node (node (lf 801725406134829203) (lf 7084360455804573614104) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 68723570745373) (lf 7379562420672666271798) (lf 68723570745373) (lf 68723570745373)) (lf 7852630117) (lf 3424537)) (node (node (lf 855771350710796430) (lf 1008905279020367900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120437257) (lf 9298239982621621616704) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819) (lf 3260771)) (node (node (lf 1053936882281627786) (lf 9297978755151535980574) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 6567779561946705330196) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107241) (lf 138551552344092)))) (node (node (node (node (lf 1335429) (lf 1144021518340046878) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 9371846796239801221150) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573325) (lf 6936741473815424745508) (lf 123709085573325) (lf 123709085573325)) (lf 68727597867109)) (node (node (lf 11476885643) (lf 1008916280780783688) (lf 11476885643) (lf 11476885643)) (node (lf 64324987297813) (lf 8855446056262632734764) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 134152364916786) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 10268893331) (lf 9150449835259330035736) (lf 10268893331) (lf 10268893331)) (node (lf 106115691372703) (lf 131954281152576) (lf 106115691372703) (lf 106115691372703)) (lf 15638257863) (lf 3359031)) (node (node (lf 88255274378863047984037892) (lf 900825483422728220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443753096) (lf 81372987424776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307900154029) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1144013272338382900) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 9150395800859894513704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079633) (lf 8560136017098110894116) (lf 16175079633) (lf 16175079633)) (lf 16712114357)) (node (node (lf 918828891447050372) (lf 810731499300290584) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 134155988795496) (lf 1843297) (lf 1843297)) (lf 1139548160517701820)) (node (node (lf 10268893333) (lf 819741997224149020) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 131955220676686) (lf 1614019) (lf 1614019)) (lf 132506789404873) (lf 3424585)) (node (node (lf 100616656707719) (lf 1135030259721961500) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344237589254090412032012) (lf 6936714439023520940044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9298240007367613317292) (lf 878288798956634136))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (node (lf 7449403407) (lf 8265006128515753967656) (lf 7449403407) (lf 7449403407)) (node (lf 2023641) (lf 134151559610406) (lf 2023641) (lf 2023641)) (lf 16712130791)) (node (node (lf 1155209) (lf 9371657641756916432920) (lf 1155209) (lf 1155209)) (node (lf 1107989974220062870) (lf 9372026952319524274228) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892547) (lf 129755526299716) (lf 1892547) (lf 1892547)) (lf 1148555360443678910)) (node (node (lf 10478164998020038606860) (lf 1080956277062172700) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9150666052579048063144) (lf 3359067)) (node (node (lf 7046766601) (lf 7527082316872943042590) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898132620) (lf 129751768203276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144046262788374734) (lf 286748))) (node (node (node (lf 11342520453) (lf 16913031292) (lf 11342520453) (lf 11342520453)) (node (lf 133602945163411) (lf 9371765739143089799212) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777817) (lf 8707709972986590625834) (lf 1777817) (lf 1777817)) (lf 136905708437720)) (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (node (lf 139100905971885) (lf 9150449851752004452406) (lf 139100905971885) (lf 139100905971885)) (lf 15906709733) (lf 3375389)) (node (node (lf 1581215) (lf 864791188308672540) (lf 1581215) (lf 1581215)) (node (lf 99135164195684672269221896) (lf 8265060189303468556360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9224444023324234301610) (lf 3309929)) (node (node (lf 3020251173) (lf 112160789856286) (lf 3020251173) (lf 3020251173)) (node (lf 1071971074416656526) (lf 97866467393556) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1085498367919587536) (lf 878296495940796446)))) (node (node (node (node (lf 1335431) (lf 810742501865848876) (lf 1335431) (lf 1335431)) (node (lf 103915460059301) (lf 9298167906335885885470) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 93469494558756) (lf 14027448521) (lf 14027448521)) (lf 13724936101522781798452)) (node (node (lf 42333143932939) (lf 1008918479804039244) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321741) (lf 134152364916786) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 10671546515) (lf 9150503878454858579992) (lf 10671546515) (lf 10671546515)) (node (lf 105565935550622) (lf 113263120072776) (lf 105565935550622) (lf 105565935550622)) (lf 16040911015) (lf 3350935)) (node (node (lf 99517145063557) (lf 1080969471201902620) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 7231889363602151653384) (lf 15772262603) (lf 15772262603)) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 10000375941) (lf 878307492667850806) (lf 10000375941) (lf 10000375941)) (node (lf 352271) (lf 9297978760649094119464) (lf 352271) (lf 352271)) (node (lf 120960776175764) (lf 8560226089090658467876) (lf 120960776175764) (lf 120960776175764)) (lf 16443547829)) (node (node (lf 13892706443) (lf 900803493189877784) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544503578662) (lf 8855301945472603127860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556802128) (lf 1998964) (lf 193520556802128) (lf 193520556802128)) (lf 1720444884832141422)) (node (node (lf 1269787) (lf 918821190502694940) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608430249) (lf 3391821)) (node (node (lf 1035920284480454790) (lf 1135043453861691420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 93467883945996) (lf 114912724082829) (lf 114912724082829)) (lf 7584211023) (lf 878301993096364056))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 925741) (lf 8855446054063609479208) (lf 925741) (lf 925741)) (node (lf 2023575) (lf 8560226090190170095654) (lf 2023575) (lf 2023575)) (lf 17114783975)) (node (node (lf 114358739894408) (lf 9297915701458217795608) (lf 114358739894408) (lf 114358739894408)) (node (lf 35738221977629) (lf 109963377180726) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 129757942218856) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 1288063580369010710) (lf 11543085084) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15503843527) (lf 8265069192104676802624) (lf 15503843527) (lf 15503843527)) (lf 9150666052578913616040) (lf 3375457)) (node (node (lf 128104447385737) (lf 9297969747952281223198) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 93468018163726) (lf 61028331806735) (lf 61028331806735)) (lf 7584211053) (lf 107215269134364))) (node (node (node (lf 13490135177) (lf 918839888039215168) (lf 13490135177) (lf 13490135177)) (node (lf 1089970077883973778) (lf 113261241024556) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564270233) (lf 7674728333653995716650) (lf 14564270233) (lf 14564270233)) (lf 2056315)) (node (node (lf 12147925139) (lf 105563317338136) (lf 12147925139) (lf 12147925139)) (node (lf 138551150149804) (lf 9371846809433940754486) (lf 138551150149804) (lf 138551150149804)) (lf 16443613413) (lf 3522845)) (node (node (lf 1843353) (lf 1008906378532012060) (lf 1843353) (lf 1843353)) (node (lf 114912455614661) (lf 9298167931624653324364) (lf 114912455614661) (lf 114912455614661)) (lf 68727060930605) (lf 3375473)) (node (node (lf 33538124898341) (lf 138549069316126) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523156041) (lf 104463537258516) (lf 44535523156041) (lf 44535523156041)) (lf 132507124957392) (lf 10940039198)))) (node (node (node (node (lf 1597579) (lf 1008913530458210348) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 9298275992726942973982) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 97867541135396) (lf 123709085556937) (lf 123709085556937)) (lf 16980549875)) (node (node (lf 9887797121270128132100) (lf 1135030259721961539) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460773) (lf 9371765743541136310324) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241755165) (lf 130854501072956) (lf 6241755165) (lf 6241755165)) (lf 139105067180221)) (node (node (lf 12282159239) (lf 9150666008041444212760) (lf 12282159239) (lf 12282159239)) (node (lf 139650796011678) (lf 138551887888456) (lf 139650796011678) (lf 139650796011678)) (lf 1908841) (lf 3506497)) (node (node (lf 6641602578041397330052) (lf 918844280247222300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634004080183119200394) (lf 127552476479496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1008906378532118582) (lf 13221666949) (lf 13221666949)) (node (lf 909351) (lf 112161460944936) (lf 909351) (lf 909351)) (node (lf 729159) (lf 129753378816036) (lf 729159) (lf 729159)) (lf 8121147447)) (node (node (lf 113810124955787) (lf 1134990677302804504) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 9298059832039456702516) (lf 105015642841255) (lf 105015642841255)) (node (lf 106994141370981130044981282) (lf 8707800054874742849596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529086)) (node (node (lf 10671579283) (lf 1116979577059786780) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 136355548954736) (lf 112713432342661) (lf 112713432342661)) (lf 136904835899593) (lf 3440975)) (node (node (lf 2751782949) (lf 7084306415907579953182) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 93467883945996) (lf 130306155323589) (lf 130306155323589)) (lf 132507192090831) (lf 878307490654584856))) (node (node (node (lf 9740205152083657170950) (lf 15033983072) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7583834157) (lf 9372080988917983051816) (lf 7583834157) (lf 7583834157)) (node (lf 8120967257) (lf 103365502009386) (lf 8120967257) (lf 8120967257)) (lf 2039929)) (node (node (lf 10403094675) (lf 9150359763266782461976) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 131953610063926) (lf 68723839311901) (lf 68723839311901)) (lf 1876069) (lf 3244301)) (node (node (lf 10671579287) (lf 1144008871808172060) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 8855446067257749012544) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 3490145)) (node (node (lf 127554691580040) (lf 7379517371482252951582) (lf 127554691580040) (lf 127554691580040)) (node (lf 12322920481182758551566) (lf 130851414065166) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7584194665) (lf 123158389325852))) (node (node (node (lf 2885787659) (lf 1008913531800387648) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834773) (lf 138550008840236) (lf 33538661834773) (lf 33538661834773)) (node (lf 761883) (lf 8707800044979138199594) (lf 761883) (lf 761883)) (lf 8523833459)) (node (node (lf 12147925125) (lf 123155503644696) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956087) (lf 9371873831031705026614) (lf 69823350956087) (lf 69823350956087)) (lf 16443547813) (lf 3473695)) (node (node (lf 303139) (lf 13422362652) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 9298240000213807661152) (lf 114912455598217) (lf 114912455598217)) (lf 110016824881924623630630956) (lf 3195253)) (node (node (lf 59927477723179) (lf 7600923336363444011038) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 103364025614356) (lf 62127843434569) (lf 62127843434569)) (lf 16846332147) (lf 900827138461597726))))) (node (node (node (node (node (lf 1106053) (lf 1134996726899245086) (lf 1106053) (lf 1106053)) (node (lf 4094009357) (lf 9371810767442782191646) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192777) (lf 7674593222366639472676) (lf 62128917192777) (lf 62128917192777)) (lf 2007157)) (node (node (lf 10403045515) (lf 1135014321366990912) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 7600977387255553949740) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810635) (lf 103366038880306) (lf 1810635) (lf 1810635)) (lf 17114816755)) (node (node (lf 2080563219) (lf 7527136356769936703512) (lf 2080563219) (lf 2080563219)) (node (lf 8523341879) (lf 112163071557696) (lf 8523341879) (lf 8523341879)) (lf 6912794663) (lf 3277107)) (node (node (lf 1466531) (lf 16643981340) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 9372063014101892137072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507057873069) (lf 3424633))) (node (node (node (lf 2483101701) (lf 1008905283517022260) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 7084360464600666636328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948557) (lf 134151425392676) (lf 16174948557) (lf 16174948557)) (lf 139104933028021)) (node (node (lf 11610988677) (lf 711652306021744664) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675319574676) (lf 123157382692916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810637) (lf 1556542) (lf 1810637) (lf 1810637)) (lf 1139548161054703836)) (node (node (lf 1261056275853262868) (lf 756691601501437980) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953567420) (lf 138552156323916) (lf 12953567420) (lf 12953567420)) (lf 66527500509225) (lf 3260741)) (node (node (lf 1368103) (lf 1008919572671741980) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 114358336749576) (lf 59928820162573) (lf 59928820162573)) (lf 8855504637150434525356) (lf 3506559))) (node (node (node (lf 11208302727) (lf 1144021519950659638) (lf 11208302727) (lf 11208302727)) (node (lf 7449436199) (lf 138549740404776) (lf 7449436199) (lf 7449436199)) (node (lf 974871) (lf 97867675353126) (lf 974871) (lf 974871)) (lf 7986798647)) (node (node (lf 1171593) (lf 7084261376612771282968) (lf 1171593) (lf 1171593)) (node (lf 1107989974220161190) (lf 9298167918430513791028) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 134153036005436) (lf 1876131) (lf 1876131)) (lf 140204511772862)) (node (node (lf 10478020865789331144716) (lf 11274616860) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789159081) (lf 3359063)) (node (node (lf 2751766537) (lf 6715425577628246376478) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132676) (lf 103363488743436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452495) (lf 107213926793244))) (node (node (node (lf 92919001325703) (lf 16644333688) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617462112403) (lf 100067101294636) (lf 100617462112403) (lf 100617462112403)) (node (lf 1843417) (lf 7231970447087142141994) (lf 1843417) (lf 1843417)) (lf 1693419988130267224)) (node (node (lf 1220629) (lf 8264952076524132401176) (lf 1220629) (lf 1220629)) (node (lf 106115557138605) (lf 7527136373262611120182) (lf 106115557138605) (lf 106115557138605)) (lf 7315693605) (lf 3473689)) (node (node (lf 1302681) (lf 1080962874132037660) (lf 1302681) (lf 1302681)) (node (lf 57729259970569) (lf 9372026958916594040896) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3309923)) (node (node (lf 1053936882281627786) (lf 9371765731446508404766) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 90169885884436) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107217) (lf 139648916504604)))) (node (node (node (node (lf 1597573) (lf 810740302842593320) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 8855355976573503766558) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595533) (lf 7674611236765148987428) (lf 132505178595533) (lf 132505178595533)) (lf 68727597867061)) (node (node (lf 13624500363) (lf 1135017070347386952) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995749) (lf 9150593961442522431532) (lf 103915996995749) (lf 103915996995749)) (node (lf 1663131) (lf 1458226) (lf 1663131) (lf 1663131)) (lf 14020088513050675347516)) (node (node (lf 10671562903) (lf 9371810764144247308312) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117047) (lf 136352327729216) (lf 140200686117047) (lf 140200686117047)) (lf 15638257831) (lf 3424567)) (node (node (lf 99517413531813) (lf 918839882200645660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 90169080578056) (lf 1663051) (lf 1663051)) (lf 139104396091621) (lf 3219847))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 9297969753449839362088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443449493) (lf 8707709969688055742500) (lf 16443449493) (lf 16443449493)) (lf 16980549861)) (node (node (lf 1171471) (lf 819738698689249304) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 139650057355316) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401323098192) (lf 1900648) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9335178535360133824700)) (node (node (lf 10268876937) (lf 10603446300) (lf 10268876937) (lf 10268876937)) (node (lf 1630403) (lf 136353267253326) (lf 1630403) (lf 1630403)) (lf 132506789404841) (lf 3457353)) (node (node (lf 127005875314855) (lf 1144037459110920220) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827885064449117683724) (lf 8707601870102859120652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1957999) (lf 774708756306296856))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 7449600015) (lf 8855301938875533361192) (lf 7449600015) (lf 7449600015)) (node (lf 1777815) (lf 1359910) (lf 1777815) (lf 1777815)) (lf 16712130743)) (node (node (lf 14026907785) (lf 6641584554839210524696) (lf 14026907785) (lf 14026907785)) (node (lf 9076653868811560468630) (lf 9372062981116543303732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 127557308317776) (lf 1892515) (lf 1892515)) (lf 3285391)) (node (node (lf 10478164998020038557708) (lf 1134999473395925020) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13893181639) (lf 8855355995265201438784) (lf 13893181639) (lf 13893181639)) (lf 8855486620552901755048) (lf 3391835)) (node (node (lf 92919941079177) (lf 8264952079822667284510) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 6272631653468280750094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144046262788341966) (lf 1335324))) (node (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (node (lf 819754100241744018) (lf 105564659515436) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101272265) (lf 8781496949281563050026) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933528)) (node (node (lf 29139004465157) (lf 7084369463003828371480) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565801316524) (lf 9298023804341949300790) (lf 105565801316524) (lf 105565801316524)) (lf 16443580645) (lf 3391773)) (node (node (lf 1843359) (lf 900819985864507420) (lf 1843359) (lf 1843359)) (node (lf 99135754527523827993837576) (lf 9371954905720602493000) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1941613) (lf 3178861)) (node (node (lf 4094009387) (lf 123155906297886) (lf 4094009387) (lf 4094009387)) (node (lf 1071971074416623758) (lf 6936777493816350752788) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507124990184) (lf 810737553727979550)))) (node (node (node (node (lf 1597575) (lf 11544059948) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 9371954882630858309662) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 97867541135396) (lf 132506252353743) (lf 132506252353743)) (lf 139104933028083)) (node (node (lf 42333143932933) (lf 1080987063388209187) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573477) (lf 7084369478396991160372) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 104466221613116) (lf 8389402717) (lf 8389402717)) (lf 14020088509751603462204)) (node (node (lf 12282159251) (lf 9298077831044803428376) (lf 12282159251) (lf 12282159251)) (node (lf 139650863194294) (lf 123158724870216) (lf 139650863194294) (lf 139650863194294)) (lf 16577781927) (lf 3375425)) (node (node (lf 125906229469349) (lf 1116998268757737500) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 7674611221371986198536) (lf 13758980235) (lf 13758980235)) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 11074117765) (lf 918841538581725238) (lf 11074117765) (lf 11074117765)) (node (lf 909355) (lf 9371765736944066543656) (lf 909355) (lf 909355)) (node (lf 134155184308372) (lf 8707800041680603316260) (lf 134155184308372) (lf 134155184308372)) (lf 9298276040563618513076)) (node (node (lf 10671480967) (lf 918817891967795224) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 9298023803242437673012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556769360) (lf 7674701321951836094524) (lf 193520556769360) (lf 193520556769360)) (lf 1720444884832141374)) (node (node (lf 2080612379) (lf 927828389891653660) (lf 2080612379) (lf 2080612379)) (node (lf 11953940559313576148996) (lf 136354475212896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136905372803301) (lf 3457357)) (node (node (lf 8486322021408760414342) (lf 1144050653250650140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 6936741460621285212172) (lf 130305886871749) (lf 130305886871749)) (lf 8523735143) (lf 10939990040))) (node (node (node (lf 40133852209159) (lf 13825761358) (lf 40133852209159) (lf 40133852209159)) (node (lf 532521) (lf 9298167911833444024360) (lf 532521) (lf 532521)) (node (lf 135254427353238) (lf 114360350015526) (lf 135254427353238) (lf 135254427353238)) (lf 17114783927)) (node (node (lf 3422724115) (lf 6715389545532692463640) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 112162400469046) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 130857453863016) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 1288063580369010702) (lf 1008900880973791260) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13893165191) (lf 8855365002464456196160) (lf 13893165191) (lf 13893165191)) (lf 7315742795) (lf 3408225)) (node (node (lf 92919873962120) (lf 9371756724247253647390) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556295) (lf 6936741461720796839950) (lf 61028197556295) (lf 61028197556295)) (lf 62129856913489) (lf 109964249595932))) (node (node (node (lf 13490266249) (lf 918841539252813888) (lf 13490266249) (lf 13490266249)) (node (lf 1089971177395601554) (lf 123156845821996) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711884953) (lf 8560172049193664806954) (lf 16711884953) (lf 16711884953)) (lf 8523849851)) (node (node (lf 99516071190661) (lf 109961363914776) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3359007)) (node (node (lf 15101075609) (lf 1135007169977434140) (lf 15101075609) (lf 15101075609)) (node (lf 128106595147973) (lf 9371954907919625748556) (lf 128106595147973) (lf 128106595147973)) (lf 62129722466349) (lf 3457393)) (node (node (lf 24741897609229) (lf 139648580960286) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 134150351650836) (lf 53331750412365) (lf 53331750412365)) (lf 132506990739664) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 819754099167117364) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178579145) (lf 103365099356196) (lf 132505178579145) (lf 132505178579145)) (lf 139104664576181)) (node (node (lf 9887797121271134789642) (lf 1135030264486920288) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134702859460757) (lf 105565196386356) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369885) (lf 134153036005436) (lf 8389369885) (lf 8389369885)) (lf 139104664527069)) (node (node (lf 6715326495144419672198) (lf 9298239960631389061144) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (lf 66528037642343) (lf 3522881)) (node (node (lf 8412526040113757855906) (lf 1144024264971190300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 134149546344456) (lf 1679437) (lf 1679437)) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 13221798021) (lf 1008913531129298998) (lf 13221798021) (lf 13221798021)) (node (lf 516111) (lf 113260972589096) (lf 516111) (lf 516111)) (node (lf 974937) (lf 134151425392676) (lf 974937) (lf 974937)) (lf 8523800691)) (node (node (lf 927828394254614662) (lf 1143997876691763224) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505322675) (lf 9371846808334429126708) (lf 135802505322675) (lf 135802505322675)) (node (lf 1892581) (lf 8781587031169715273788) (lf 1892581) (lf 1892581)) (lf 140204578889967)) (node (node (lf 10671579275) (lf 1134993975837704220) (lf 10671579275) (lf 10671579275)) (node (lf 15369576645) (lf 138554572243056) (lf 15369576645) (lf 15369576645)) (lf 136904835899561) (lf 3457359)) (node (node (lf 22542605918217) (lf 8264898036627138740254) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 103363488743436) (lf 130306155323533) (lf 130306155323533)) (lf 140203907735783) (lf 1008913529116033048))) (node (node (node (lf 9740205152083657170948) (lf 16107044899) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583834153) (lf 98967589650476) (lf 7583834153) (lf 7583834153)) (node (lf 6510288921) (lf 104465013653546) (lf 6510288921) (lf 6510288921)) (lf 13872496543863466164312)) (node (node (lf 12013707411) (lf 9371720692151699734552) (lf 12013707411) (lf 12013707411)) (node (lf 33538661785629) (lf 136351656640566) (lf 33538661785629) (lf 33538661785629)) (lf 7852597349) (lf 3326221)) (node (node (lf 12819095707) (lf 12080021532) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 9150593972437638709312) (lf 57729796874311) (lf 57729796874311)) (lf 15906726091) (lf 3514795)) (node (node (lf 127554691563656) (lf 7527091324072197799966) (lf 127554691563656) (lf 127554691563656)) (node (lf 12322920481182758518798) (lf 1163278) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 7584194641) (lf 131954482479132))) (node (node (node (lf 9597722763) (lf 1080969471201902627) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299827) (lf 139649520484396) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007691) (lf 114360618450986) (lf 1007691) (lf 1007691)) (lf 8523833451)) (node (node (lf 810731505810817156) (lf 131951596797976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592287) (lf 9298167919530025418806) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3490079)) (node (node (lf 417827) (lf 13690830876) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 9298276029010826690656) (lf 128107668906181) (lf 128107668906181)) (lf 110016382146554406048989228) (lf 3277173)) (node (node (lf 59926403964941) (lf 8265006123018195828766) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 114359142055956) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515) (lf 1008913529518686238))))))
set_option maxRecDepth 524288 in
private def p27953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2e25586ac81b312f406c87690e2a1c2a72cc1a90575395e16a8dd89cab104c6824e53820a0ae40e281289ca3040c17f8d788f2718ec33b83011b390b1e33182c70f25393e24f80ed1c06370c0934e3b88ca38ea726c6771c91188672582a70c4218d426d4e4b81fa03d40114e4985c6183c71b4e478a420dc2722c4a90d5d390e1c984929c8303cc0114e3f8c3a136a71ec2d50645385624b86771c2938ee0938d570cc50b1e3ca8784858b0b1422a82c69c731bcc3af879899ef33dc0aa406b8cae389a030c06b00c2008a71bc45d1b17125c6c5470d8f3e1c3271ac34b0e8f1e7c3a384489c67194432a84da9c63098415b4da189063682717c46d086d38b623784ba8e3f1c8438f4e2b8f4a1cfe3bc873e9c53165421383cc9c4f1a043634e258c6612a43554e2385f20c8a710c1371c4137f61848dfc9c4312642598e1f8eaa1bde3cf86f71c3b0c146724e1b8c1e198a70cc45d1c2f12642594e158d6e36ac25940d9856a0aec06c82649c2703ec21b4e1188c2383e29086649c1b0c2c6cb44af88b6101c257440b8176102a705c0810045382620d83ee9c0f19dc6d04e058a6e380426d4e0381da0b8c0a54df58c8a37d2700c5830d0a1a9a6ffc4f3033d35ae0a58d6b0f3937f633b8de59bca33926fdc4a9086d37e624c8d9e9b771c5c38e879f0ebe1bdc3ae8dbb02a937de6cf81030ec20554380c7210e0137d618386b69be712443554c1d851230726f8c7890e1d37be24c845f1b3e37b60938deb8eb237a63c486e49bcf193432484da9bcb1d146d04d799af205526f1c7950f261a4a6f0c67705ba366a6efc3011bb1377638b871d0f3e1d7c37b875d02aa376e23e84b29b370bf46cd8da29bb312646e34dd78b860fa26dacdb50ded3756344868709b5374e01a80ff003202b26e8c6870c09373e25384369b9b0cec2194dcb88220e4c1e445df892e1d543c884b50bbe1a4a6e4c75f0eb909be06f826e9b8f117c6d8cdb1096537160a58dc38dde1b8a6e0c137020635bc0aa4cfb99f6049a6dfc35308ad36f625286aa9b1314dc6c44dbb888212ca6dcc61b0c56136a6dbc5bb0b7e136a6dac79f0ea936ce25987550f3e1bdc3ce8d8e9b23127c6c847138e421c4a6d8c3231b5f1d743af871c9b5b11cc2a186709b571d546d4c79f0f39369e25585950d59369616e8d729b47191417e86b69b43191418486b69b230c0c6c84d9f88be12ca6cec6b71b371e743cf8d998e2e0c8a6cbc5b30d71364e24b8d731b261e4c21f87950eae12ca6cac7950f25364e33b8d730d6e1e4c3ca87a09b2319dc6b987930f2a1be43d08d8f9a0e05526c6c5090d89362e34884b30e831d043c94d898c9614ac26d86890b761b126c3c6291a1e136a6c2c6170c46136a37fc75f0dfd360e327866c9b03342c0a546ef8f2a1bba6bfc4550cd935f63ae875f0f1535ee17d8ced1af30c8c37b879f0e2d35de0898657059135d632586c69ae719dc3484d71826e33b46b7c14b1adb1bdc6b5c79f0dd935a63258d678c5a3596235866c831b00b40c64d63894e0cec21a4d6188ca04a26afc0831a49145e28c851708ad357632b86c689ab134426a80e304e9356e26a84c9008e06d26acc0350159355e3c586e98ebe1ba26aac4ed0a99354e277854c843b13c41bb855083cf1584041821d03cd34ee2878d3a9aa302342494d4f88e6115a6a6c56103c50a660c382989a9713ec31b44b98896113425c429981be0a646944d49894210da6a3c64f1a8b11cc2a4866e9a87124c04083b9015935061dd83c5092516062ac85809a7f0d4c011433786520cda69ec46908ad19ce277854e8cd719ac22686729a7701340dc478f89a217223bec56909251dae3be878f0ed51dfe0c0803b053606921e0c3c1076e124a375c1290daf1b5c37546b1891a0f32354c6a909121ac23b9c05108ad1c9e19483390c2a1c9c3b9877e9a4f060401b821f03391dc60c08d268b5b06042d646d38da61dc269cc181007e13fc0d14d3789ca0ca401583a906711dbe3b7857e8abf15742af84929a6b04741664d338bfe18da383c56103c91b3e36787069a630cb401f84ff068d0f462b085a687970f4424383ca9a5f0e5c1e647818dba1c963c087249a5b060401f84ff034134ae2b5808f03cd34a62ff82749a4f13f42ff827500160692692c56703c916b613782710016130c0d245a98b5213042d64d238f3e1bda690c4f10a95347e27b86a69a3b07740eb84f30a95346e04784929a33136c2e085a69a2f02242b081e88e5f14542ad85d08aab1e1c3c4871a897312e4362848d07d1154e3bc872e86ff155425f855286ef0dfc1bb84569a2b159c2e54d138ad20792688ccf502ca04fc011438d86a20d4c0dc4387871a112c1c34d0f8aca158c2494d0d88ea04ca685c6ef0e831e543ab46d58daa1d02684c0fb0265341e22386b688170d3c1c9840b07d534161a783ee9a071074680c4a3097533fe1c983c699fb180c13a45cf8ace07a22e6c5cf0992173267dc6f70f3e1b8267cc657063533de35b87458dfe1d7c3d34723811a079a204c365066a1024391878f0e8933d608a813d02c933ce277854a99e316242cd84da99df260c16c8a7699db04dc6734ceb8b16167426d4ce988ca198a673c2fb19cb042c0aa4ce388be12ba040c081010a124a670c4d5098200ec0d24cdf81be09ca66ec17d0319) (q (ReplayFast.packedGroup 6 0xf6a7c4c3f71d9d3e1e2ad85a69f0b1bbc0a44f838e7e1e9435d4f8180720d1a7bfc1050c8a1cac3d386b49efb1b5c3cd4f7b8a8a19aa7bcc11b0cae3dde18982c89e9b118c303843b06663d341b64f758cae0c4c3664f738e6e1bc27b8c01301fd3dbe36386c505ee16bc0ac83dd1b7f1cfc37e404b809636fa7b6cebf09253dae33b86b49ed3049c7b3c4470cc50eb624e86ef0e6a052424083ac9ec31c1c6d48f609ecb33c41ca83c69ec7194c13486049ec30f647afc47f0d693d7624186b69eb70d041c24f599a4636a46d0cda11ced3d5e1cc85bd07d10b1e23282c69eab19dc7a9c63b0d69355e7a08d571d2d3d4600c80fe81cb045c0724d25811234927a7cf411aae3bd27a6c44502513d2e31d86b69e9316e435d4ec18c0e3b021f3cd0f07ce0e727a3c34f07d53d167328ebf0d553d0e1cb83c89e8304140944f3f8c76385279ec34b07b53cee1ca849280ff01fc0564787823a1e1a79cc6ff02b13cde23884ba9e6b0c2c73f4f33820604dc0a94f31893212cc09b8f2f8eaa348c0a94f2d80ee11cc2a48ee89e57069c0ed477b8eae12c236ac3d90bc61b543bd4f29822a008a793c63b1e4b19dc35b4f239ce21a42072c26701c93c8627d83469e3f0e4c1f44f1d8b6a0f7a78dc39107b53c6608a80e49e2f14540dc4f1585ee0592789c43b1a620aaa788c6810d911d36002874c9e1f3b0c37f87a71e1b16cc35d4f0b86c21d1a784c4f1068d3c1e063806d1a2134d60d68d349e0b128423384ba9dff15cc2f14efd8e963bf477f83330c0e10ea781c03f09fe0692780cd7d096d3bfe29086669dfb1cb43a5852106d6110c3324efb8d021b1277cced90d893b3e1c883d89d331bbc3b14ce38932338a739c433086e03f41a34e03807a0d1a6d2c39307d536462d983070d75361e2d883d89a9b19dc7064d19881217d2684c64f0cdd1e7e303868c8f2b00bc01984348f1b0d0c219478981ce10e23c3c11700451de630c8d868813156c68c432986521022393ce911d3113a627487268ecf1914739476585ba36423b1c49f1c051d7e1458ece8e73104c39c418d89d606323a9c49f1b491d460c28d4c84cb11b4684417f82fe099219ac32906690ce61948338890b1d7c242472b8ebe1caa379c75f0de51cde3bc873688931e24224474b8f121e1a3a4c7950e911cd63ca87348e531e7c3a547158e2a1ca21a6c75306991b6e3a986da8e9f1e343a744bd8eca12f23a7c76309791d363b384bc890b1d44242474b8e9a12123a4c74f090911263a484488e571d2c224434d8e560d3277bc01904e9373623484a71b993bd631e8ce89cb712a472d4e9d88ee3a72137c18704dd34ee0c18d3a9abf06146af4d17830a345a694c1871a511dc614b8770871b060c1c64d158a2a3452689c1851a2533f60c38cfc8b9f06142e741a5830206920d1c18103451c8e0c28722833f06040cf41a1830206820cec181033906de0c181b68373060c0dc41e1830a07820dac183036906ce0c181b28363060c0d8439d86620e721a3c32d068d0d6e197835a83d306140f441e3830a078a0f2c18503c909d60c3827484ef061c13b4273830e09ca138c18704e1337e0c38cde9aeb1a046ba4ef3861e01aa6e8c6511ba1079e0c281e69a5706146954d0388de340a702c66d0cd639943248e049de31a2434385bf1b1236e43354eef85ee3b0a776c35108ad3bae202857319a13ba61a7841507153b9e0828ee588be04a46f58ce29dc70e4c1e64ee18dd61d8276fc4731dbb150c3344edb820a0aea72dc62f1cb5363632a8d8c9db318bc30e8db69daf1a0474a4ed58b0638ca769c34f08ad3b461838e149d9f0a3460f4ecd826e37f2765c11302651d76325866d0ce2186c6c446e59b3e1d743ac875f0f121e2c3728e8a9d930ccc30384329d17119402c85271d153b1e09b8e1c9d8b18f433142c78c7619dc24f82e30c1e0b1c3484ec3820605526ffc1811bfd3b0607384369d7f1a1434184da9d7b10441e34ebb89161244357472d8f121cb273dce7b0cd53ae66f581229d67163c7594eb788c604a2390c6e50f121c6c19146f58e421bd275ac2d10d553a2e74581289d67160c26d4eb194de095c5104a8987ea2a22757c61f0c6236da756c6650f061e763cf879d0d6d3aae09b81549d5335f43324ea78b2a1aa2752c64f1d47189c3364ea188ee19b26d9cdb308823a7e21f8cf69d3b193c3384e9b8c4e19aa74cc5c30d8a1b2432b83149d2f18f4332476988da1da274ac3131ab93a4e04983b09d23170c05d86c508a23822747c0a900450cfe2198dcd067e169a746c42d09753a2e22386649cb31bbc38c470f8df61e243878e5886e30d2c1b84e8981ce37ee2358dfa9d0f06041524e858ce2143422b4e838c9619b2740c48b0d5d39d61528e75054d1b46142827f0295001600287530da139fe24c81371bed1da631987689a4b06146924e7d8206049a717c4a91c5d39ee2f286a89cf3039c0a54e778612339273ac03b03411ce61a78dd68e0f1e7c39c412b830a1c1a091c12b0882048a739c3071cb139c6241847b029539be0938de90e3539b6220843f057539ae17e83229cd338646d78e3c8eef1de43bb4d7f889e35fa733c4ab0b2a1a9a732c64d0a5619a2731c4570cd2150c1ad4e61820a37ba72fc4ab0d4d397629186649cb70cfc2194dfb8c4a37ea3b4c4a91c25) (ReplayFast.packedGroup 6 0x193c089866f026600ce01984f107020d1a635c3e9017e035210bc217006e02b2616c0cd01a60f223bbc1e904491d6e3bb875a89f713dc27d86a8982330446198203178d30461008207176129ae5358c6b03da30b2535c1ef04023042106c20d03fe2edc0fc8bac83ff07fc535420d978a30bc0fb8c6c83f7389c0fd820d1825389e5dc81f5175d35d600e800f0159347e27c81a091af235c1934c5b89fa067a620cc3f0a9929ae1088c0c94d33e840a948d791ae3bcc17490ab05d61a043648ca70466434c62d82af1882053c11f8bd492a712a43178d1f0865235e1758ef311ae254c12a817914d1235e46b89539c4e194434086c91de61a0456e90cd21ad235e1758d751de6235c12a8a6a8ef71bbc3bd48d785d63bcc46b825512a5235e22e8ef3093212cc3ab86ef11ae04dc0b689d891af436417582d11de6052c076825502e6235a86ccef305d22a5286bc82f106236da61ecbb1041630f286ac723092540de81b8664a1a7159c0f1406780ce008a754c45d0a463aa425950d1826e3edc37b86ec991b32345f6828d182d3e9e27c819e829f14547d34147828e11f40a750cf88ba12ca866c4a90b1e18bc35350cb87ba11e425850c981ce4272863c6c90d9619546ea50298a8e40a2862c4950961430e24a8405096143063038dcc8edb1db429443e58bee0f942f750bf830606040ed50bd807610ea85dc03b007e10d285cc1b90caa145436650af8b8640be20d85f4a057042c31e845d061240bc800d00109653b563568ed50d553c063a58de9215d383e22e84071e02383a6b1c4691b9a358c30380e7205542de2349028a16b125c2584f859f0a1be2859c465024d42be23290af1de942c623f83d8a15f3b04093502b8c7a40aa853c433214e10da856cceb0d5942ae13886030c021b1a854c4370866037c853c03d01fd3fde1848ff71ced17f675f85fca14b33d485181651a22123c1ab83eaa147114c08c83eb21430e6c011509f87de0fb4229848f02c942762348d62a13711a41c5509983ca159c2b085f2a12f13242a55095806a00e421a4ef99d7e1ab276ac6811daa3be2849c1e51a561df2848ce330d9501b60368063004540f601b903ca11f151c2fa508d891a0f1a845c0890b9d42266918ec6a10f3bd46be8df8a10b0d5c05c83eaa0b301dc82c50838c8a3852840c1a705753c6609e8f18a0ff09c430185ff0d5541a609b9068a0fb040c804507b8a52016c36d876ca0f31d5c6fc5077820a402283ac13d092541ce1fb907187220f72837c22720db08bc04181e89c77181c71d506b8b2e1ab2834c0ed060a33ea794c1191e51361e20183910696361a833c105020624b2832c63d0c7625e2831c3110d8d418622686c6a0bf04dc761505d873a124a67dc10b19f6339282dc57b0d25345e1128d17045d41662a3842b070d415e31e863b160541562cb822ea0a341440f6820304022eda828d0511756081c606505383da08141008c6ca0a307c40f78baca09f036c08f504d8076412e27e81a4a0930c2c4ec5047860a0c1c4fb50458b2e089a821c10319f63b0a820c47b0965401e35d8dab09613cae286850b08ad325679582ba987f13bc8034c1d987e325460e8c92992b09fc1418c32987f30fc64a8cc6a07f19143cec79d096140f627c8223034940ee0828126a073198c81bcd7d096140d631d863d11e540ce31d863d160140c6232874b1bd2199422381269fcb11947f2502f88fa11ec67b4c9584f63252816c7130f5140ae0828e3aa0530d3c209838aa04f0bec08590259bba0c8a7f2c4970c1e3f9425950238c621aa2810c3091cfd407e0768126a03b165467f501b8c9e36b23cec79d0ea94066295866aa02f12ac2ca83c6a02b3e341ef501388e6150c1c14ef18c961b1c77886caa023143c0dc4eef9dde0c9a787c30b1e1d403e2388d82a01b39dc37f87a706121914786500b9b2a1a42804c0ed1bdd401e27686a89a17342c6fc5005826e387469187551bf1400e303874b1de940067ac87549fff103c1f64ffd8662124a7fdc0b102a53fe617b83269fef1d1435d4ed18c8a3b427fac5091ba937d633b8df49fe711540b24ff18d8e1b2c74186710d121a1c28484ef09b53fbe6ea86c49b431c446f886ff0f4636827f6c03703493fae31d86628a8314d42a084da9fd313d47f3c55b09b53f966be8ef49fc736a46a64fe18f020cd27efc5230ccd3f762a486709fb71d646f487550e1a0414093812901ce015415381dd04c2069c15c4fd9861e375436347158e2a1c127ebc5c70b8a136a7eac43708661a9c07c8fd389ee0d1a7e7c6c50d8e16bc17b8fcf07bd39de09b8e769fa30d6c22b4fcf8e861c040ab4f8b9f16054a7e6cd2302ad3f2e7db8fc99a1612ca7e3c78b1f8b372425945fd8bfa18da7e1c5950b1e0d1a7e0c74b0cc53efe1a783e89f7b33c475f86a69f771d5c791c6ef1b2a3c8a7dcc47f07613ede09b814a9f6b170c3624ed58b1e3b52394c3910e513ece2ca84270bed3ec624783cc9d37151474d4faf86963b3a7d6c4771f5715143384fa98172008a7d3c04d03713e962938e9699ff103c67f476f8e9e1dba7d1c64b0ce13e866da84b09f3f1a047cec64b0d893e662288f989f3704d40b24f998d9a3e5e0af84929f2b112c22981329f2719147924f918a7e136a7c7c47702653c761a58f1c9f1b1cfc3ad4f8b888a))) (q (q (ReplayFast.packedGroup 6 0x63c23c51f986060bec5804a8d84b6094c5464a5584ae096c52a51f7831e41526f1c3231af21c642418de2817302e401151f582b208ec15d51f380ee03528bbcd231b5245da8f8c63d08ca1c5c38d870d0e9637a415b8ef5050a049a682c4151a0947be340906aa2ff0fe4058917e81731e1c0d68063017247b61ab8052a3d701dc1c544d98b8605fa263c4c709b218da8f4c4c10b26479e0f48228993f00dc8d34c87993e0a1c6134bed97da307c643828117e5135e26284d70c6d479628a81dca3c71314266854c9a77075c69d81dea28b133419784d3066245128f0c1130599477e16682c50ca609d28eecda90d7531066c68c40a3b700ec0d151d98cc61e0c6918da91eba3b0a8ebc07703b9475631d8f0ca3a700ec8d451d1831e0aaa8e7c0df04e906c60d881b3009e145a8e6c4671a923c8489051cb9b5236428e4c08f03d10d4e1a98d3ca38f34ac249447980c606b40eb43b38302061411243af875e11e41d951c596760c2456d51c384fa323a789c6331e254706226844f059546fe0ef81d70a1e33ca784c37b1e1146f627c81a2a37715842d151b9889a113c16451b7861e35728dac2c5059a045c13a519383b2464c0ef51b38cae1b2a8cac5ff232946c627a84f7087546be22686cca35b0e441fb85b90f4a1aea8d5c60f233143161fb90c4a35313e40d24fa9816a3ea28c8c63b061646428d3c4fd0345141e1858b3a82ff106c1f6405d856e0aec0bf850700b9469631e874b1be23bd415b860704c20a9a8d1c2011829468634086aca0db089c342906c8edb0d3c69e432b86561db28cfc3510a3546761878326a3370fdc5ab519988ba12cc3ac874b1bd23da28cbc153015e0fc2891c34f2245465627e86369e2710dc2348f12a327011c0dc433f88d20cfa8c8c81d0d6d463e24a8d9ea31b13f4357518b9cfa46266f58d9ea30f0bec57150ffa1fe27da8c2c2d7064635e438c8483230736548c0c2d70c1e1a428bfc5b520e145e66918da922f145f61818d79090636727dcc47b1f7145ee2b9868ea2f30c0c8bbcf4b09063b0a8bac4650cc945ce297853b1ba945c631e863b15e145be0c781d6a2db0cbc22b510f89521a040404d558146029c01148099aaa13b488646cf985232bc8878bc28cc332a465883a9178512f626084c90aa1017e0c381830595017636784bc80030174000805e8547198421f866684ef0aac15185ff04ed201e403880900453d1e20a8f468dab15cc290840307220d2c36a50fb830643ea8b5c499200145a631e8ea8a03f041480f4f4f88ca3d3a7efc4651fbd355e2328d568117121c04550f785fa43da6c8c6451b2107fe10981fea093412435990469f6f119474b4f4188ca3d021a6c4991f6d0cae195834c8ecb04dc3b2516785d2456a8b2c6771b45085e0418216831b11c4741417d82fa0632890c46722414136150904ca2c7129479b4e5b88d2396a858c5b121621ae28b0c677060636ca850c3ef07da0d5c850515f8caa19446ea8db70d910f9e1fd834b07b10de6249808b81160f9a024c04906f20d6a874c39121d1457619784770c96115a8adc6270d5145660da82caa2af01cc2a75155884e0f228a9c467094210ca8a8c32d0662128c21283c6a29f0cb419784cd098a11bc2148383070a01dc2a6514d8c960cd28a5c421226d452619684d7098a11b421a843301f618da8a3c67710d945162e483f0a28712443565141885644da89fc44702a944f6007801d015a405e2139016a2770624106820f03f544e60f6820518c144b632b912ca02f0cb41989016a26f0cb4197807508ea0e1289ac41b22692ed65e081f3176944d6198832f1bad44ce2cb82ed0d51404e196832f202544c62358434a25f11dc197864f225b044c22b512b82360b32894c18f03bd449e23b8e82a24b063c1525123816a0e6c1f550e5a1ca168c2ae86c48d2b1bbc6ca8e710d2944862508434a09f413c06d800701fd3e462998f90a23f14242b184da8d2f11c43258ff08d1f1a3c23d8696a23b04dc87c511b896a36d40ab4f498e021ea47a4481d88f6120c6fb47eda08e2b8a3e3c007001202fa3d8c7c70f621fb473f881ca23300340564d1f806e347a88bc08303c1445627980370341444e28781b2a22317e40bf510f8392080c51041d389e6075401881a0836f074c0db510d8992169a0dbc50f008e06da885c5150365442607880e4a1f7143c87d5107808e06d2882c0470361440e28781b4a203034c2fa50ff86060bf44ec50fd8932116c80050fb836a005c26d50f98cee36ca87bc30913d143d618d82c8a1e7011c28a81b4a1e30bfc4fb50ef8b1a136a876c13709320522713c6710cda14ac6dc47818c5a389a19ac4770ce10ad618589c485670ad422382b2813700ac19a8781013533760138cdc86fb0df46984c178952124a5f6d0ed17da0a1c60b50ed84fa09ec5f350eb8b721ae2874c34b07f60f6a139c5ff04e5439e27785090ace33cc30c84daa1cb156c2d150e388d612a43128432a1c317041aa83e8a1bf0d0c1e34f6d89563db2713c47701f6373c7138438a1bb13b427a8668a1b7116c1fd84b0810f03740438022a1b3116c25b50d7883617c27b0c45b06960fec2dc84b71ec21d52026c04d21711e963d287a70e7e37241ec843d09613e0e2d88d870c8a3e0a3cec45b080e1e72836d06d03c542ae29f866e9c4f) (ReplayFast.packedGroup 6 0x4b92683c15702b2120c68352ed8a624bae1a88382a56702c495952e98b2217da805c48320161c62973c5150b954b963aa90419a4636a435c86bb090644fa2efcda90bbd377618187170e3a37746d48dc92082341a971c67705ae366a5d6c20b17594b863268670a5bf1d5425a52dd86620cb41e752db8cee1a4a79cc30b1e714b6622190b09e7319dc8758f390f4e11046e492309e733ce487552d788be409a79cc7a701623ce296ac6770d714b4e7c683daa5a30d541f552cf9a1e1722525c0b114954b3618585b3103a1ae43d38ec39b921bfc6cf847d1d854b2e22f810306121914800881d08fa33da964c64519ed4b1e2ba8692a58b11ac6e752c388be462a960c05501a93b9e02c8ee6a57f0c2c87552bd8206056295dc45f246148fe0588aa4a41f0fdc9074daf9b5e12da3b5c45d0ed545de40e810308ba18ec8bb923ea57332a41b38caea247105489152418a724902932c45d1cf90d7e932825b06bd490629684da81230e5c04852358b320f341ca91c9045547768ee8754a46715bc9204ce788ae00541ad45e38a42178a3cac11321e914a62ca841f078d140e208844987260fb21afc45d246a0bec91985f9021643a431e8795096612dc23e8ce70df61d2c6f884490cca0aec1af84df0a06070c29452b78e821a4a7ffc3931ffd3e2e3838d23090611fc7c552b5868a10d214cd09d0532373271dd09d1b9a039c71d4efd88ba148494384070eb212e477e52b38d8a1b1c2d782f71f96055c23e848109623e341ee52b188fa12c2865c657061e1b2a7e5c6fd1a461cfc3aa90ca9e3f103c78f4dd78836375a714c0d10bed387e1aa8e0898ab12647e54c35895638a25d2ce1f096106fe5d28c35037e3152876c4991f9243b2957c397017d4ab61aa8456a5571d140ad51ad892a46b2954c2d106994a9e2588d7d242d466e202919aa4a7494c3aa52a589521a9a951cdd11b6d4a862d88990a53f1a046d34eaf8d02498c75786c4a53b003400f80fea5370bb48e85299829e077294bc6810e4d4a5604080ac9ecb12ac21080771b9a0cec30e83870a6a3d942a05293886e10ec2348d30a2bf457c3634b49880e10145a452919b3a49be9378322a51f36a4786528d99d635541155289880e1184944528b81ce4a262548efca503101c9405287880e12da942c6630ed71e0c3b5878aa50740ac45752818eaa43628c4d0431cfa11f48c44f21886a3c8421b527f869643643aa87071f1149f67e2871c9f8f18ec756866508f63f1a756c63b1d5949ee181898aa41b12ac05585a10d1945e608184610c7645e418187830dc23b0c3328d61241a1bea93ccf6319e21aba93bc2fb060625e2020c47501f2010293ace79086d1dae6d48dc90ed549ce0c38183059d49c62cb82eea4df1c643778e70a4db36d470c51878606461a935c6331a9149a609b80ed2085499e12b8a40a4cb117417d9027246a09fc919518f8eb2463a722c6331c893c4e2548f12a4c71a0473340ef820603ba930c0e7012643b292fc74b1d89497622e8e1f2461496e2cc822ea4b30c2c0ab525789ee13d421952558c1e3b12387c10b060a1c3c70e52538e0e45fa7dccdc31cf93dce24492209c7338e430a8f731f7138e624f8e38a3d71144226854723d538e6172857b0c2a38e43494da588223692928c42b071541c61fb80b120e1493e3038438a49b37542494b15962a101c1fd8b2c962b2c541ff8b1890af21441fd8856a4971e2c6e4923ca493372486d52478ade082c5da43ab85c20eaa922c42106760f226fbc4971bed462e24b918a9f4b11847d252438206042c478476ba0823d2a30ac49d01320532294c6150ed614a2900c427079518263048322a1d3117491887958eaa1c3469190e88d1b0e4c20883cc8973039c81843ab8aea1a3a1a0c3ab24021a32020c3410f2a425485d8040882f12e42e18417090e12241f484510d89394609b8e50a48319d43494faf87ea3eba91fc7551bb633da91ec45d246148ee05583ca80cb0cec2348d3f00ca0e1291cc33b070d48de16e895ea46718f408582b70e22372437f9232a46b3b143c1878b1a463724919cddb19cd48c624b84b2a45f125c81cc45d2071484e16a8988a3eb0bfc8c2c2d70c1e0c8c38d874b1ece461423e8d789ecf11047b346098c1235e26a5c4351a9610da874c63d23e93f0605890e88e870bfc0ab461189361a4c23f83aa8c131c6c220921282131bd43a141078a4211843a5866708863842077c13705fe055204ac49d026e0b5431d83031f823b2471e8d9d0c12184408381090e2e1c6438d867f1b521bbc3a586bb02960534332850101de02543a6522d85ba35ea8fac2fb021647d278dc3f71e3548ae22e9026a4530c24569435382220d4a814c0792051489e32c8eeca44b1da456452238f2a04ca910c3150d8d3f06181863b22fa0c8c2208fc10e35487e089921d80f2343290dc6310c3e136a90cc4171e093a4e11382250ade3a4a90bc523054548562b5839ca4271d2c7b352118a423eda6a4c4671a91483e2218ece9a7f0cbc69f43af81260eba906c3610891482e31d8e1aa413119c84a91cc9d9318ec8be46678e961cb43338ec906d5481e2b8874ca3b3119431d830323b1460e8c187848aef15dc1d844b98b86105c25c84baa40b36dc36252038cae1b12900c3330c0e454a8ffc1af059547f6276854aa3f7)) (q (ReplayFast.packedGroup 6 0x4d9a6d0c10b1b424c2a9d6c62d1a914eae09b82d51af10ec639983b0a753181c70953a78c8a1aea9d2c42d22c546ce18991b2a74742ec82553a1a6060024995539f830606040ec530f8ee64c3a9cec00d253a47326b6c137069a35b40aa501d89564072623cc030502311a9cdc29d18b53fa62fb8fe90be94e660828766a6f712a487186251bf619ac6b2832d09e200f494e864d0c924c0c26d8ebf26f54e5e13a82c8a60b12a423586251c092e9624c8137174915b62dd856ca5d318cc9824329861e46cc2df83288a7314e49745395802e008408f916ca72711ac33853918c9611cc29e8670a71f07246255333860a4cca7fac64b07023fd43634c318c9630c419a4eb780b23ada9c6c30527114e2e22f901e9e8b438c31284a909f63d129c4c49f05c64c1a7fec01d004205047fe53879f4e316c354538586164e02727c1371c9d108e2118f04a70704dc0818e4ea70304dc8214ed5885a3c12544c4a90d023b52542c6191b6d2a0654083fb15112a0654283f715014dfe6f5903aa6fb0d2c97d537b8abe1a9a6a1c0391a854446236843281af035c88851f1820a47c29bccd2d08714b0604992c09e03041478053778606410238ac4730c9e3f7219bc4eb066e05f638a817ca17b00fc85e537585d641aa9b9cf2908ad19ce32784771d3a19cc33653718d063d8a82dc49f05ca416a7afd0db0b721d543838da91ebe0f9a9b7c4a91bf6189487186a7007a0f047e9536d860639fa8eed1dd1bf146ae24f80ed23554dae0739366a6d3120c0a653678c5a4b129b2c64b1a894d8e02a846907093d367a680e702454d8609b9160a3b704dc18182dd029a1bb46918da91d56111c792407180e204ca86ac07302650cf618091ac81bb15941ce4065867a123c2458421213a491402080dd260602940328e4a867b123c2458421067a02a41e44eef826e3bba603c4730715072e27e91da837f061c0c182c48313062460381c5037d06260c481cb037d31d631d86ba972f31d41b38b968bdb30c42f64e0d861638343a28eaa9d733ae425945619a56158486a535f81ce35229aec2ff05f227629adc303026e19dc16e8d9d26b3111c6bc52fb820a407c3a386e0a5934c2486986c49a9f142c795837708d60dfa617c54f0a9a193c6a74c0da0a630bc0f98c0c990f042c09b92c898831a04620475fa5f61d7c6434cfd861e195c6bb8cfd0d8d408e2c790229f7f16f47df5357866a13bc893535585aa35ea9a9c2d5093235c29a8c7071b523b3c9a7c4430d694d3631d865ea697193c164534988be38529a3c11305914d166e48d9ea58f127c17292c6a6870c2c79f5341861645da99fc40509694cf617286149b0303b46c08df89b2f19dc6cb515b8b2e456a79fc45d1e7d3f1621f8fc4a6770c0499cc4971b8d3d7638f83229bbb08ac14d82289b5f191417e9290992301440da4c319b121a1c7ce4c1b85e2328260cc7171bba36ec6d4843f1eb92fee2d9904097e31aac335866d0a163afa5f7c63b1b392fae0fc8c7097d3117c6d7832297cb164426d46cb89da19aa1c0c64b0d950a260f581e0850f16641e5427b870238b2109cbe504260a1c144827b17e12f965f28be918620a1460c4be984fa0a2c60d4be597ca2fa413f8bea850f084c5f7828317f5084e146828705023242106c2dd14f907ee10681fb042607f45d5533782361b3499ac49102c94cce058810b02b138b627885509a7f10a4716406988ea34fc011806907094cc618888d69e8715cc1c8849f0cee361c39d87351b2a1d241d881430d25010603a8475094e0cec84e842100820e140798d3f014a3d0a805c47d201516060fc858089d317e4274532f97f20a04647532d86a20e2266dc5d90bba336a995c0dd02813cbe09b8f2f09694ca609b93278c7a1c3a992c1810306075a991c2270d5e1a140f45321893a127c5ba503788ba40da98fc6ef0eae12d2534c13708ba1264534477b88ba12643bd834ca63b1174798511b826e446a98dd1bd0456067298cc63b0c7a2a7232fc45d0a4212bc6be865ea62f00c4667c4f30345176e2ed85d9199d4c462ff82709c7f12a48668e3f0d4d476e15091daa17302240f44bada6222eb27f9c3791fe5046685c804d02320592709c46d1c253a9e31982e91d4d4c563838da925fd3fc6187865708d63fc2989c5c31f3d483e6d487070b72483c35a4637a26218da611cc230386300a5f3cbe7050a309a988c2050402080c5e24bada62208245d65311975e081c617530f8a2e3f42986c6811b794c2e32282baa61315a40f1530781da37028adc2ed22b51ca624a8728a60b12a434086a6a607037407f530186023c321ebc3d70e911b3632b86cca5ff0f7c1ee84431ebd4bf63aa8da90e1a18ec08282fd057608f435d4e2b82b2055c22284470902120c1f08e2b0d794bee5f98bf705122f9a97cc64b1f59341e1818d06a32f04042299196a563044c327805e8a7b14f42988dd49a0f36a46918d06a3d705640ab844125613f2e37e8fcb0e7e10f41ef5187892e12d23c6c62908d61e3287fd18721fd022e247808aa39310ac8f5456b8ad64722731ce651cc53da62328f689fab12a47ea4695893e1a528b0c49722c1439e0c290e6a14704548514fd9820a393a194c6571fb100a60148328a5ef14c433452f5872a15b2979c6251b994bc623592ef8c4a360a972c30b0b66) (ReplayFast.packedGroup 6 0x11843334e638712398a93cc4ab24f1469608291a48e8f18ec3a34fd588da3f5292dc4651c35462622f9188a48b02ac92d4529895614a2914c45b250d48262539244a0d71294835518b894248228a7c3032451450601683388ee706e40278772a237193429993929d571264755509b821635b2772d39b26f1312e01c83c321363f4a611c29301c634a226ac4d51a1d2e7625392b497232e745c881cd18952e760e081c31739300e60181bd1845300e9c78c0299bb139c66e4d97827e078261ccbcb19a2084461c4be38932446a5edc3011b2d29a60398f8e90b3116c70a474381621d0a42ac4991f75214e33b877b82063832251c4d3098a128a26bc5250e8a4fd21c4c77b10ba0e241f98f0487131dec42e84d7109e0e240a88859003a005c05f80b104b62f8c21688648ef7135c427838902a2216499a87d310a621941ff877a90a71f4c8a0885307f61dee24c80b105fe446a26bc17910ba135c1c48bdb10b205cc3e987b902061dec53488528ef7040c22e842b0ef60fdc42a901710da43248c5477b89320cb419793631dc9135e0bc8bdb10ca453c429885907fa118426b80e7071221743e98e170ef61d5416881731a463bbc3dc514f8fa62f6c32e914f07122f6c42c885d08ba385c3aa8d2327d5135e5ed84d710ba11741c487d31c2e1d54691885927d705cc7fd87b889af0cb4890438997b61fdc9fc838910ba1f4c32e832d02e2213c9f7886d05ba119c890915327d6135a9fcc7f7071205ac42e43898fee05b41c452b98c7a04143a3524f88660a8421a5151852a0a5c21d4f4d975a288226bc32d001e008407f84d7087112e6076919887131fdc5ed845d10b20cb419793f90f723d348a88055249e12cc3ac92b90c0e11a41c484390a3a12e295ccbdb08ba493c25987590e960cbc7628ce9106218e408d8d3ca49f12643e951518fa6117419684991c323ae43ac80e70e9637a46b08469249e3d9a7a6c853109e1ee48a887d30f723d3428e832d257145463e983fb21b21d643a5832d054640c430380e722a210ea7a6c3fb21b21d646f4874b0e5a35847b38f4d22a312a4253886d10aa0e448a853f990b22f6c42793f910e21f4c70c87590e9611749fd8ec527ce20c29fdcbdb0c0e0cb49fd88250c1e21b42549110a7f70cb45fb53f9a7f21f4a97ed2fd1c314fe631d8e190eaa36a49fac5b906021aea8a8c7550e0e0b746ec8241047e0f72858c5b91ea93f060bb93ee97b73f045ed87f6894745449fa84a297b72f6c43490b1109e49fe0bb93dc97b742c44348bdb225e4f725edcbdb1061451e09b815697b7005c00e8fc1017e0bec18f885901620c545ed4fc19f8205bc42e50b190ba3f0643490b11f8221548a3885910e249fc0b6884ea4ff49fc4299013262b096c432527f821e1ee422f83f7092a12c43b0871f24fe16bc7cf886d262a0c8c17b8380a62b0b743e9514790d242c442a885907ee0cb42dc87a521c6451a96fd31525bd494e1fb8495087e110c2588f8d1d9d3f0685888551f82494c4324d0d80ea3432929c85907ee12543fb925309693f063fb885910d242c4809885510a6116c86287550e0e3f02954c0ed25523bba89dc45b1f5e1c1c89d47a5892a0e443d293510d6a1d5421f84b0a29736d48c350b190d24f6c25688592296214c1a5845b07f61f4c9f08173109e12c43aa8d230e0e36a4897883119da1fdc087887122ca42c4436901710c942c617e90b08a4b02c492c43718a4a0dc29edc32d001e008423584a708664f6c2539130a7ef0b7496d44a3865a0cc421284a307913a1e1838e869d333a643ab4ffb820604dc7fd51e385ba0e1617c8dd8870711d4196832f07060e1403c91e2a7eb02ac2d25155865a0cc425391549ffb4cc47fe53f388d24fb6254832d001e00849f6843494d30fec0588a68a7e331a41008c0ea7db4fb421953ef865a003c010912122a64fb631980fea7d70a7c65053e998e207cc6614287884e02ac1435149894e45229f3c32f08da44b29cac3f507b70e441a58faf04860f6a99bd121209a454a99ac4ad02f5418e18993369fbb0c4c74a811b266932362398fdc97cf003c0108be71ad203fa5f3c64b065a11ac21a84890d8e418c187939485030a04646828317cd44ee3aa90c49f43116c1fd8ba483f744ec0fd4eab9f423aaa9f0d3e30fba127c9f053e3892e4f8a9f2c1c7185148863259220a7c712649ef410f821e4572809c42b20254f8619690e3113d4f7e19690e30fc94f76196800f004244848a993db8c5a03fa9ecc1371cfb371473e516d88d6193c8b653d78c5a2fda9d8c46d08693ff63408ffc97ef11b49d84281991a2fdc1408c26a62f075498b4b8d80b22e329eac64f023645b288ec30b2239450e2459142a7a716d45ad53d188ca4e0a7dccfb9028d4f3e85d8ccea79b12a421953cb80760a6c0ce53c988e219a27ddc2e31bf203b47dd4deb820a42cc6f590ce9b5736ac8674f459e8a0cb48714f4588d63d129e3c2f721053a1e22f90829ceb3a1c73a53c58b3217ca808c1d72022077a9e1c0bb1c114f062d89350a77f15142fb53bd8c8a0c1c8d653b982f24ee476a8a78a77736a498053b984b629ba977c47125dd4ede07693b4a6e3187c9b853b58c764ed27d5c64f1f550f8e1f185cca76b0b5494853b380120692785c1050c7a3edc7858f40a76303ec21c53af81f6)))) (q (q (q (ReplayFast.packedGroup 6 0xf74171816b026e192c2e9849f0d0e1a24246848908d61a4476084db0df21d5c9c88ce31d0a465c58a84b48de705cc229816b07ba045409b88fd0ec61bb46918ff11c3a2b6a08ac1150de6352c5f9885b02e21fd26a5c85d02e21fda5f9c6f3022a2fcc4f7816b062230c61c0864b19c52fce379811507ba114c171816b02ee37bca0180ed17e60c9434b4bf382d63fd45f946f3822a4fdc4f486bf82de2c2a348c5390c5219a208ac16b27ee1a444f4816707ba114c325849f27ee122447a8fbb1bf2181c3ac8de908d642a49c590a715a604547bb469182da05ac1ee845305c61fdc3fa869107be0c94650469187ba114c0b5849f118a3eec3038c3082d70f74229849f27ee1a1c340867509121afc5878a9f0c1e0b8c34887990f2e1bcc374874b1aee27a40b58e49161505ae58786870d0212246a580e702d63da447a4d77953e0b8c587849f27a204dc73c88f48d7f114c35f8179154e3bbc0b489c9026e2aac22e8e170eaa348ca0386870d0212249ff91cf1aed501e17b830f19ca2a526bbc45d02d2272470b81370eaa348c6bb94059c3a2a52777c6bf1dde4fae0b689c89ddf1afc22983dd155605e455388e31bf21d54691813727d60b4477788e2a7d737e43ab84891d8211a477e8aa08d7f0f74229849f0d0e1a0433a848905c61afc9f5816902ee2cdc4f7860f026e1a443cc86f31cf339e49ff53eb8d7e0b8c24f867525ce183c34887990f2e1bcc374874b27d6500c0768f68a80723f40b888c4a7d74b9c171849f0d0e1a0424493d1026e23f473c8d4aa5cf05e459b46bf85c61afc58d890101da37e43ab86ef069a44c60b689f2963719d472446bf8d0e1a0433a848902d21afc171849f0cea1a4434986070c1e15cc4f9846d164a04dc7608dcd0eae12bc58d46bf85c61e643798e4913e644c41a6445388a61afc0b988b0a55336248a6527f88ba183c7f2d24b1d8919ce325868704e2338c33944538d7e114c6a74def861e06fc93f86969a9f05e44c1445387ba125c2298d4f12d611ac6f74f4787f63b9a6f7c7d30f9e192c3438689272219c44be8f911b12251c4c284071dcd353e3e987cf1fe2114a618c64b1ac92bce6a7854e88a7114c4c181790d7f4fdc4bd4453a7ee25ec4af83dd130e183c33a8e371fca0b448ce896a87bb1a041ee898887bf1a1c1c0914d05b2447a1eec3df07ba05a422943dd8d020f749fb83df16221a040bb8b3887bb1a041ee89f48a7313c4277843287bb0f7c1ee86870d02122422986bf070214e432b81130592473c9ff45398d7e1a0457083050d020e0429c48418eaa386235fc6870d121a0417b830f0a72453423b82d91bde210442186bf1862136c5798add1e56116c20381011d5537be340886d10d64e446188b1d167e37b622d8407174914e609b8b4315c211746728d230eaa385a1efc3df1bda14e4a01868101da37bc08189f487bf1a041ef4deda7ee1a04588853902e24fdca0183dd27d61a045888df90eb237a49c590cb15c114e6340890287bb1a041ee85391205338e248848908d6359433885090ef11afe3408841108614f229cc17308a74fdc3408b1087bb1a041ee83df96724fdc0bc8b1087bb1b049fb868109220f7422993f728060f7435f85d307be0e243408b311bda0fcc29c46bf87be1afc36086870d121a045988b3f07fe338c3ac8de927162b8497391b487bf1b04340849107be114e080810302ca27d21efc5c30d821a04248848d16222cfc1ef816513ea3d1c58e840719c61d543ab8d230dde4aa21efc45f01da114c1f583f307bd14e61fd83f70d0e1a044358b3f163a2c9c29c8db69bdb117c07683df9bda338a1eec0af0b5e1a04a02940719c61d545888b311a461c1c1ef83dd088a12040a9816d13e9501ea0383f307121a1c340940910d62cc46db83fb07ee2c7429c8b26a8131a0459f54078d020ffc59854058d0202bc22f80bb13ea040c79854038d022ab29fbc68127ee2ab49fb9237280544c607393fea09f096c55447738a2e1dca7fac64b0d0e1a24244929d08d644c46b2862909b619c47958ff502c2413a9fbd3f705ae500e3408c1b863e306a8c0c60f23021e643cb86e90e963da26a5c4671a9550061788bfca7ff11b46a551318042003c19680ff22614ff694e8bec9d83127c33a84890dde36540a58ec10d2118de69c84fd0c6d4fee01d8ccea7f319c419a847102f54fde340831f05e2484c65053ef89f213d43af53eb8d022ce2339c6870d12044c23b8e9d272230c47c88f2b0ce54f2698782cca27f0c0c89f8f24a73717549644fc5864636747e2871ca71f00240f4536383d6434a923c1d918062882630c1cf220d2f1625383cc976b07bc5e24bafa48e2ed40f88c6097572eac101820b03e2304a5d5cbab175e07b45dc4bab83e608145d553579a0e1d52664c4510d860fa25e4d357179233241d38ccca6af4d5c66883a517994d5e1d183a917953a2e3a58de91d154cd618a9203063533e667c831498330c0c60c4f2f89323cba7e3c45d1f8d3abe80b8eaea643119481d52c9893e4fda95ac151266915b6344856c866f00b419b51418cae4b2216cc64b26ad083616c820c8b03139c2c044eb89d64502943c64b2791035e14280d69f7f0e647df521589324c828a2d1450711347e1118d1e811f023c90a478d894e1e3289ad13507110176222805c8ccf) (ReplayFast.packedGroup 6 0x18de17582c514ce0bac17482b51e060c94254877f086a1dc48dc42c596360b1457182eb05d20ad478186370ee23eec3bfc4a9087518de15a832505d60ba431b91b90efe1a8c9d1477f85d60ba415a8f030871067601881cf033918de17482eb056a3ee431b8baf056a18dc175877f209a0ba40b980d11ba614f472f42c5858a3e4475e4fbb8efe130c8e74fb983c607847d6c4c127653e460b682e905d60ad40b9830b118a24bc0768bf9046633840f18c629eef0c2c4f94f51a74610ca162c2e9152a0ad458d832505d60ba41628aab12be2abc7a88f7182f22a9a7a8c499219e1d54691816d139204dc612c30b2082090c0ab42c59ea23a14162877118493d46327866b0ce21dc4227934a984b193c6bf82cc840707b41018bbc981744e460581f31849180e8e7860325493c8e9978c289b8724145a289f7069a370c9324ef782f215860b988fc856b158415a4e799bf2433c48042b582da0bac58d8a7f064a0ad46534d598c0e360a6a8cf2b0aa1305606885f29763020c6ac46a5976207c460a456185d630a40f68eef18c61a9434e8560984304bc01780fe851b32d45fc828d18512fd677b81e4850b0ba414282eb0b5a09bc9888e79064a25ac4af8d51194a2fd41468c209d7b0c946534d5186123bfa142c2eb05d20a14351869b12aa354475e4eff82da24ba777ccb1040a30a276ec4fd1fd90a16174895f05d6255464782e9050a3af663181ed03e607c46148cb1207a2f0a142c2eb05d232d4142828317f230a467081e29d0b07446ff4e799636262a67eccfd1c9311dc6c14d519a5635440f04e039846124a6f7c0ed08ca3ee261ecc3d040a080c5e64dc582d64c0c82e478f89961e3a08ec11d1ab936ee16c8a468edf04548db463f8cae18fa37cca33060e2922321c64b0c7f04543634557894e11ac21944e586063c9431f86430cee127c09b87651b76476c37c8d950e924b242ab84e504160e843b74dbb826e44fa16cc9bb05b228cc5208a45128e04dc92e42d99466251c09b8a411bfa29246b481371bfa292432588111026289408a8f9d0d8e16bc17b8ce52712234489382d90c3236dc7eb8a43147e0ffc0588fca9aef04549104d4b88ea3ba25e2c5990156109c115856b17891af61f483eb0b5e02bc95586bc99fb09c498886011d41338e1c98ebc988f101477f4c3185fa40fa5f9c49f21660b746e24be79bd246940739320971b2aac16a898696370c9446b47238e46471a550d35d15a60c144f448619b760c8a428c4730c963b7241dcd0f1bcd1bde24f8f228de7454c7018d488d2f12fc886468789560f32339c46b08ad18de27c82210efd153e24c931f028d14f6246848921bd04763438657236a432c28a81b5002604749cb44538ebe473c60e43df88ce429a1eec6870d1236dc8484381800e3dc219ac59901560f32188d2b11075072e0e5863682ef06bc16641719d8241e20b5c0091ea104561ee845327ee19d40b58a9f022a2c3c7248b0b02ea05ac9fb867508a62a7c08a8b0f07ba392458588f527a205bc4f44115a7ee05ac4278687109604545868d890c964e4a0b5c11508a60f740b5833510ca21840b88b3502ee27c4188816911fe46ac6188b3c82ef218443282e30d0e1a2433a84891c922cf40bb88ff229a11dc16c867307be14f47c890fb0a9e3cac17b830f148604049e78add0352311a0bbc6751c922cf4325886110ca4e2417b8aa082e3045419a886110ca05ac22983dd02e205dc4f888ff27a24e2434b8b3c866b05e437b864b0de605ac22983dd0d0e122442d885d1b120cd447e885115b64e344f78311070236dc348c46b0d21214642e885b1fe11bde37983dd08a605ac37b92e727a220960bc882382da27ba37bc6f702f223f237bc2e3093e05a4244817713de1a1c34093ff01ce03cc67e90d115b51bce1ee845302d60b8c411882516361a1c34084890de6240409b93ff01ce03cc1a68cfd0dda1bdc56f482587ba114c0b5882308be46ac9c1913090470f74229816b05c61a1c325846b104604840768be717e60484235929d0ce2003400a81210a8a150c408807b171a2142411c4890c9611ac34886870d1220944118ce3229a3eb487d93cf226a36240c392b1102220bc0d4810b060a311e6238d6c99c7192c23586870f6e1ee45f9cd890ce12096343831102d21ee41c087b71b6d208e34387f70fea4aa446246f3920205a44f9416b87ba114c0b586f311c605a44e48177154e04dc5558e190eaa348ca03875708da3b0416883268de705b42298115155205ac0bc8aa71556119424689c902063cc405784d9247d05ae08a8aa90c96208c34388251b124e4a08ad3f702d6192c08a8a9f1046209437989c906222a8667183808de74fdc08a8a9f02f2114c09b8115104a208c9fb8a9f02d60f7424f8aa71fe22a543798e7f19ca238c691914d0eaa14f42578aa08de720944118ff1060a2a5208ad3f707ba114c0b581150de62fcc47a815109124fdc42786870d12212c32584770d22136c339868105e24fe4742911b279e04b45f64bf3826e4e243b182f70dda348c235884f1096192c343848907021a447eb8ffb16111bce0bc86f28d2f0bdc34b46f382d6114c08a813707ba0b8c379885b08d63b043ab8df902e61eda379c16b08a6045409b83dd05c61bcc5f3846b27ce3b0441886f91c391bce3798453022a)) (q (ReplayFast.packedGroup 6 0x7345c7419f83b2077c0238f172201022e04281e3017e06040cf84fd040e0694007808b0bde05b42548f451db21ab42fe831d0a2a206a045c0851f66067c27e8207034a0024018858301161a7c34c800b02da0504249437997c208d4637824317ad022e1ce841b0bea022c06a42078c66067e0cf80851f6602fc3548207007e3f4c2158077211e4a6406a42078d5202fc3bf91d3064e05b47128681063906de1988c6c833f02147d993872046068401d8f12810b1dc40db816d030230fc05f8327040e021482682950d5239d42f2852f0fda3acc6e8831c810b081c19381b702da060461f81e3017e067c88a8037227a14bc75f8da7015a02141bc86a9054e179475986011df60c721bcc1812436160c2b6831c833f081c0cf81e3163616547894207836e067c61f81e31d0a3fb458d85e5176507c60f88c71040e2ef20cfc1b702da060461f93b909521a0c19382f70f622edc51e819f06f214bc75986ac947b060461f8e251e2603f475f852f0341206e40d8c530466311240dc231047231ca0dbc1e3147a41449dc80bf064e05b417b87b109521a0c5458a211036031c0db8c6317be09146274a8b985228ec0db81bd189d28f60f1913d019a3014254868310362a1a51dc1c71741206e61f852f03ae060c7598ef88fdb0cbc19883e907111dc606887708f5f303482981ef0412304a3b8c5eb03c62c6c354841b071230fc06984a90c661ab41bc8c6b15163afa1bcc18106f2067a367c6cf040e08245e046cf977e082c64d42c5865e0cc41c4841b0589179e04181e71a261ab20f1c19d0952179c0f186ac858b0fa46928d2b07d5078e162858303c5179e1629308881341243f642c5817e0bac0b68327030a0c74123d135151102fe15682c5017e12a412384090b2e41b49ba44098ea24c243564247817e0ab416290450f5e1654123801b20a2205a123c7af0b06163c2ca82ad058a02fc822840902f205b419382f70ee21a0c77984db048e16bc2f285e70e5e144c40d81d9180641440668c4b070e28fc5208a3d227628ea123c7af0b06163c2ca82ad058a02fc822840902f205b419382f70ee21a0c12385f501a2034c0ef86ce848f136c2f5850f048e30166028c1f03da3172602c1ef23451ebe15682c5017e4114204817902da0c9c17b87710d0612a477986a90d5a18cc31786850f5e136c3e290510fd6034c40d85ef151714bc543ca2115074f945d0481b8a12145492347eb8be614242fb47c581a238a428485f28f5f133c63585d1182a2eb2204c41b055a0b1419382f7095202fc0b6817908121aa435686330c5e1dc45dc8c0b18d51dc689e90510f61102615682c50d060c9c17b80bf02da05e42ca858f08121ebc92387b103061dc2341c4a90d06187435547af8b1e0ab4162832705ee02fc0b6817908121ec454187af10361f1473f87ea9507160c2c784db0a1e2a06627823118c5091e1c49241150231fc669824718ad2a065408a8b150e10045414c01980207bc6024c43840207b46214c6d865e16b41c44c6b830e4ff440a4bb79b4e109c7d98595176d2eee3b58fea881316542c1875120a2030c89e801b0812387c26d401b803644625dbd11f0be51f862008eaa8ee3106c68c44bd8c4e406205fc2ad058a02fc19382f726e2408c0c0816d02f23bcc25492f10c661aa489990bd034212f40d78eb30f7221743b887e10f8645dc3f447719cfe1fda25ecea7095218cc9498295055a0b148119133217a06843548e25091a4dc40c0816d097a1dc48eb91c11ce51dc60c081d30bd617942978eb3002e00741978c6a897b033489e81dd06f314bc75f40bf83020ab41628ef3017e165c8a186a909fa0de471480c301a217cc28484a926ea343c2468ebf0ba20cbc2d64379817e165c5da82ad058a1aa41158771234e00241bc842b097a173c2f744bd855a0b142cb822b03d24bc425e4bb581a64c5c2fb4771855a0b1405f8597045615ac35484fd22860604779837908360e243b885ef0a5e3afc60b47718ace17a48f285d086f3035484585f2817f06040b682ad058a3bcc7819387176a16542c7903d2352474c004800b001e00c40a08bb701aa02fc5dc84a90c6e1dfc1bc844d089e1dc42fa8e8505952ece5d981f183e207bc5e34bb9891a438475f4bb39772081c5dd823d17652ee6637823d18852ede2c782ad058a0c9c2f581dd05860af40d78eb31d7e18743024bb5a70e0604354904b0ee213f400784a90c6e1ab4226844f23fe3afa58dcb1b176e07c45da4bb7963631b41038bb89637082410581f3176d199669482ca87cb08ec62142b5a53a0ad205fc7c7034a46a427983e50bde17dc06481dd035a06bc05f8fad0ba10f967d38dff033e17bc1f284bf098217422d6c41b07d50ad675f8e3e8563141c4f742af88da18da142d1b91b9d05fe05d817e833b0b14156828505d60ba415a8f0316360b4487193370c6e11b40ce8aaf120a2cec076816d1b85067617482eb056a18dc234846d08b23c0c99b90e3058a0ab414283251d7a067447e901f0dc2348c73b8822833b0674480938b0dc2348c0b68e7713e5067624c8645055a16b478190cf191e32a4653875905620abc3a59009189e199447b819d06ce2e8275ec63708da3c0c99b88e3154e40849f5463789523c0c9d193cc858b0bac17482b51e060c941628637209a3eec9e691b914cd) (ReplayFast.packedGroup 6 0x206e25582eb0b424682318d29f05da498c30f86310d02405c2ca84ab1d5e457c6db8e3319f20e5497a8d970925205608a8f9c901f077c3e2c53b22e636dc36647b381623c723d8c58517c91dc62218733847e0f8234fcd7d1d89199671e81a90bf71c5c38e85c18e1a372473684b28b7b30440f38c048b5b0fc41c4456d898e3862282c7571c2d13ae21393be89c7126488e44d1814a3a3a263d0890ea9130e8e5879089730be415b40ad85fa02b21b8c2fd08be0c8c1b88d9a87db0c2c5fd437188f649f21a0cef10c850b0e2a182c180ea352a141d2490f4d09ce11782730449087e268821f045e09ce92b91ba843f16a47a6421385820b0c98741e39a62493a0ecc5b10cee126c2b9839126a21ccc3c883408393118c02c8370837316d436a417d82fa13aa0c1c7cf10d60b7442540b98b1e2a7a056cdf90eaa1c340828645261608f48ee4007883602ec0db81e302ce0a0c0038505030602e4056806d0372179405d81b700da077a0dcc0bb0836035426181b71ffe0fb48508487091a0e6405393ef09b616ac35585ff17d902b60c28213015a0334828822518d502b6006841b217e03542f285451ffe131c2cb80ac8173106c05d81b70506001c05c8183830240f403680d48173001c14180bb036e06e408d80b903b2075c2f2806d0392382205cc0bb0372001c141816d03c606dc20d816f030601b405c80d503be029c0f3851d0bca15148d98c050f6229ba0dcc0070176130c1418167036e087c0c1806d03be179470483570371087e0ec81d70a3a151402a806d103e20ac6ab87b2800f02ec261828302da059c0f181b7083605bc00385050b5a170c2f2910b0ada12e4139880f09c6087c73d86171d6516b60b685ac84e71d7c1398bec8b5b106c05d83ed091a427c74883168a0b03fc610803501a913468288225144112e60c085bd2379001e14180bb098612e426885e5144a15b40da9107000e46f454144d1823602ec261841b1caa38242fa844b08a20d5c2768d510d3e19b2261c5c11c3d12e60f18167050612e405d811b036e106c2618e090b5a1794243848d091e0594268856d0a0a20447f485fb0cc9141635585fd194113460da82bd000e03fc8de8bec8987078c14180bb036e106c1ab811b08a2017c011834f08961a7c0da866d059609d426184d10aa207a42de8c050ebe491c61085048b7b3e9c018850489730a0c0b680bb083612e453785930b7a427c1f68e551c1217d40b0848d089611441ab83551aa23a44336869f01760c5c84f469f9a5245622deca6f0b2617042f28a390ada06d4883800703462a0a2b6cc03172200c48de44b983c60a0c0f58fa702563012141c1e30ada0a0c20d85f3097202ec20d80d50d3e16f48378771150d1a7e01b8cce897305b40669317175a08bc75842838ada078c05d81b7050630840369317030e2fb434f4283a64a02ec20d80d50ada14ec0db828303a214147f64283897202ec20d80d50ada14ec2a381e3036e17cc2de8283210a16b4011844b006a00e421c42838176035424383931f020a0c05c803508750a0e05d80d5202241bc14144b98176106c06a81e30ee212e42e18e0920c60d5c808477183d61ebc6958d5f07d912e62b68545017606dc303841b01aa14740b6816703c605bc25c8227014e173c85044b994de1ec425c8a9111b6255c5478301276d12e625c88dd0ee2237a25cc7c51526257424c84b88f8b0c047e38e5712b51ec65308a6514c61dc61808fc68d3f03340368bad045e2052109c1870302084a2fec2d72425163e91b8aac8b07100486c456d883617da282c0bb01aa029c6aa90a323d913f65458c0289c728bc5188a23144e37844a14283a10a0e4c282421f945a28c451188cf144e250c97e8a2883c705b414181e3017606dc20d82ef05e2165c10f90a5213e029c2e780d5006208a210fc16d05de0bc42cb81670506078c05d841b02c2138c27e821f176a035227ec3170b9e0bbc1788597036e08a406680a71aaa03fc05c835700a60af47918a831449138e2cb8367883617ca141d29705e1078e0b681e283db117c75c41e382ce0b440b7884b0f6e216c4378ddf0f9d0726228805e833f18f481b402782e6009a045c08b191d02fe5458a20804f009c17581e3208a06042cb822b0f8a1aa427e80c3036e3afc2549374804f0674013408b98520a0c65a40858b1e16548718de7007a3b7c7e940478f1a3afa013c0bf010a3ecc0458027006e033c81181a101a2033402340cfa352412c3544047806e17d405681dd00223c5a013c1c903c6022c01380470476030c5e74047810a078c05f808b033e011c01380ce8393078c042808b017e067c02380270462033e60080d1221617d2013c1e3017e0214045819f008e1ebc2c78a6b1f6608040f6802706ba3e04633836306ce4fc40678b92804f02fc042808b033e011c0f6820103c629ac2e98583085617d42b681c909c608ec5eb80c11726009c0e34583810a078c05f808b033e011c53581c903da080427187af0b1e3ecc2e98f8118ce00b406885f52216310c0e38b93018208ec5eb456da216310a282c007002202b20e3c0430a0a41ea023ca210ada07240e381bd1752011c62c456d987607340e18b8f1812011e06780471e2e17d20cfc0bf010a067a045c08503c602fc0459051248e067c8858a210bea034c103ca3b1876))) (q (q (ReplayFast.packedGroup 6 0x3e2412d8b3f1bf21d5c377811b15522cb43b180bb1f35146612d8b228087019415b804304b6048e0b388fe8087485428c804304b6048a021c25b008514665908ad71bf21d646f4938b15450ade235864b0c5a0adc08d831322da49cc22b8c3b059219bc28c8051192209a49b2853f1baa0d6c7eb86cc856f059c1e0826304b62b745fd838484c7096c59a41ff87f22caa0d5d17b0c0e15cc0ff8692824737e43ac8de915ba4e2c8f18aca80872e4c56e8ac316fa226444b810505f203b471e87210e2e1c6438d843f0e1a1bbc6ca86f71bd20adc7368763028e39c4309860b0246098c02181ab0276025c9038692886f0fac1c4439784ae23520ffc6111ce20786199878880cb05bc1cb8065202e16542c686251bf64bcc235878d1cce399435480e7091a3afc1688c3511422244049849908b63f240a3406580ca246c0b38427167612640f08df9120907863ab81e1258a181c21b8aaf01da24120f0c0e702d60c7c1788dcb094e1e343778d95086e051c738860701262d1c2ab92350d260d140d281e103fe29fa48dd3670c5a4ebc0738dcd079e246c5b7cb6f12092ece59d8513920a144c5b7ce6115c52b562a192389237246c5c18b0116de0b7417c84630e4101960b3878d08d644d43258d69022a3a0c3218f9d1d2218640b085bf1b6e0194673439782ce0e5c2c6877784b62d022c6c46b0c4a3a0a210c4991bf212cc22d8912872f0e5c48283971d0a2cec6fc8757079e1084303854f886e144e0768aae886f372c37b8b4688430f3c235864f0236115c2538dcd214e19a4009813d1e56395c1ad43cf8c9e359a1cbc39707810196253878d27b611ac84e833b08424a7426d80651e750f0612d88fe872f4f6c2a78115179e0e5c24c8df90eae1bbc1e08135029603b41c28e9515290f0608a84a708d6390c249838f1d2a37e43ac8de90eae1d54383845f179e0f0430383cf01da0e1454a43cfa0761bdc57043c188be129c21b8dcd01ce40ec56a8ad917662b721cbd3db0a9e129c2358397027e04f48538bcf063e0bc423583c10a262ff21e0c48f063e0bc425393030862425485d83cf151a16343bb4397a7b6153c1cb83c10a2703b455343c1979e0c7ca004397894e4f6c2a7811509260e541cb856b063e0bc43c6846b0c964a741e0861909b6295454680ab044a064479484570a263e72210c42125d90f0625384930ad6155c1e083b904562a322a7c4a70f1a11ac32593670c5a039c2ab8dcd0a9e04d409f8ddd1d1e126422f8df90eae1d643778de91d013a3e07a80fd08d6216c52a8a8d1e52392c0c7806d08ae01440eb4ddd82360c4c9398c3b1c9606b4648454f81ce192c7478ea70932117c6fc87570eb21bbc6ca8de91d0240ec56a8ae1105e120c56e840705ba1a4c963825f0a9e15bc5338a33012619bc6ee85330ad64932753c64b14aa2a34055866f0a66216c6ea8493078215ac6ee4e8f82360c4c61d816501764c3a742cb3b08be37e43ac8de91d0a039c0769367155d3a1681d8ae29d03052c81d8e7b85ba2b8273ac2d505ba2b4272bc0bb08222ef42248513259d39562af85a49c53096c56e4df3891637ca70fd1fb031e355482a4bdb96860c0433b8bdb0d2643ac35c8b3d0ade2cbc2d783669bff11d481447958c9e11dc2a287950cde17fc8e78dc2980f01d42158c069beb3b3456d4dd1826e1c3e57f870f14ad372e16e8b469b8701cc7654dbf942a37844f14be58e3236545f287529b4b0be45714a318c9a28c26cbc24326ed357e32793469aaf19147fb4d4b99220b2a694c4ab1f79346616a8aae9a0345ac54a4cf985aa2a9a667c2ed224932d62558dca993719dc37686f51935324622b85171921327e212923a993736a43cd939b0d71323e1818441087e05543a2930098e70b546d74c6f8dea1e6c8bd4c6d9bc2271a635c25b16f9319e2e18e5498b30b745a1459f8b3e43ba62bc25314f5314e25f853b232503de17c8ade80e303dc0384c43822a3a523d9c13713e51d3e1fe87b28db31d3c36c440d881a3b8a61dc657062644aa610cefb0b1638ca60fc013021a3f4260ac227193e08aa609c2d5139114ae335852b0a6e36246ea8f62981b192c08d831324e646cc1a085c30711188e86e84a50c461a9a605cdd51f39302616e8b38980312cc3aa87611a461c7c6768e3d13a12fee16e8b3e97db095c5214be58c0e39225e7c31f05aa02e25e0c2d914ad2c5e16a88e2962b2c5459a8b15162e2c541fe8b2a977f168472f45038176140a5dec0bb1b492ede16e8902976b10946804bb38b6a0f9a5d4c2d505ba27525c9c2d505ba2b1a5c7c39101623f3c2228f6e9527189c0c647218e4240ea547cf7d0d252a1e20d80bb213d29ae2d790d68bf337e43ac8de90e961d546d4870d0c7611941838105210e4e2c7db93211e960adc3a385f909be03a433f805c94cb0bb48fb4a63893e03b48c04a618d020bb405d85c70b8a0594675921b1d011cc63c892da8dd745fc6df8ffa8393072402c86eb0e6128f60e68e969477194c1644a318a8a063c8c94a2d9fc61e42513c3f91e85288e3b782e72339288632590dd21c91c3e322870e92b736a46fa49579e7e09047aa49439b2a1bbc99e848320b515de04c857691bf04dc78748dd861a0c9a1eec3dd22bd178e1fe85e291b70b4435748cf80ea455a415c63b1d51207e18983dd1d29) (ReplayFast.packedGroup 6 0x39d42fd84550a0a170453446298272121415b86290e3a1b9e38793610dce0b5412b8a2e8e1f04dc9ad870e8e3b11ac2a2866f0c0e1d943c48715979e1b9e24c86959832199618183228bf717ec320c25714b118a6021813907160adc73a84850e2a17ee24c813721e221822e0cb011706039c24f8d708ae30c0c1b68639060604dc3c4849f1ad63c92282c4550932472453480e71ae20d3457a86ef08b6141229bc499026e2182289c38908361fb2272c46b0c5214dc3344485808604e415b84850aa613942898ba907160c7c178831b0602325a289c38b0a26095c4e145138716287c24c81130c2629a4303843101ce41640a38a0d0eae116c25944e58aa62ea41c58a15142e0c045f28322890b010c15b81390aa60e2c242804309c90cd6213833489cb12645d484e50ae217042fd89e5138206a428945fb893219dc7e245c1860215c6272849913ae279c4e190f10cc9139624c8ba900e615140ee81a709ca0c04289cfc5064619dc38b871d0b822792272c54500e607740d3849913ae279c87885fb1c7912164e789e3142a4b8c50b443f9b2e341a1fac1031af10e861fa8f3c872f23ac9aa88f2856f0f3c316804302720e2c15b80fb275e4f5c90a8397084234c415582d1074210fc6bd8ae0887f4d8457182d11af50e8616884210742287c4f28a0b05fa116c6d843a187422762210c0750a863e5460343a19bc227da1cbc38b072e4ebc4f78421074100ce316803288430b746e88b82874348542e98b39026e35ec5808839107a2bdc33b84e523b61e843d38d9525920e84242439781f611ac28990d4856f010c09c838b087e15c415b82dd0d2a2494478916b08b624443208396856f0adc34a8d7b11e10ade31684211b9a11ac9b08d7b11e60adc57c4641a392359a210c4210d2a249447890fd122110869b084210eaa348c67680ef11e515c61c5857105ba19022b8c38b0ae2287c4f28371119515c61c585711bb2230c6f088cc8ae30e2c87f443f808604e41c586e70c5a11ac21f857126b61c566bd8b008dcf36fc50b438ba26a0e2c2a992b11c923a7430c8d8887170c7c6b48d768273010c3a686e704c6226409c8a110226096c1c58acb05aa095c52d871514d22dc4073845b18a90e2e72486290c0e3a74089846b05ba246c46782ff0266039c1c54a1184b62b749aa8acd26c22b2a09cc0430e9a1b9c13188990c9604e45e78113026e126423589cd01ce29a464882cd05ee21824e6c34d0dde1d5c70b82ff088235b209cc899093211ac12d8add26aa0bec6768acb1802348c16e825708b61d546b88a2b157612d407380750a920fcc09c491b9d3a044c2358f2a91ab28444ef92e31399226612d89f0912f0c7c6bb489181f22e723c4cac726aa2bfa3b9c30327551d4e23193828e9b18b401986e78086154a34ad36d1cfe0bec5814647a6d60d32320c8cb13ca02b450f45799bc2286a2b8cd7b15fd00ce6bf80328aa70c7c0bd436d869a35b4377836c871735b40a3836d888214120a3c2dd0ded04e67ca838a812f3c24335405788c63c141f980ed05ba12847ec903b25f604ec09c86e30dce18e432386410dde154c34881470de6025c30386950af215c41d4874d00ae0db2305c0ed093e0b747ec903b09062a3a188c31104b64c1459a433d81da0cf2019c62d01f64f5c9d78f8f006619aa2abc5c31f39107e20f8ad4888f0fdc2ab9072808705bc02143c18c5a39cc29c8d088087010c223860b02ce37ec3a983c121c600f41968625095211ac853929d2606004c06d88ed0c9e096c47f8edf1cc61a449b7841b17711d4e1e08dfb01ce31cc0b388e287831da4871832d0c4a12a423587b71c0a0f02305c16712061dcc47e860b179e1d4c30383011b251dce31681670c161d4e30988ec8c17378448144478086048422382d105aa1d4c6fd8773015a182c94e8f45209d182e305882f1e8a38a23b9c75319f233bc8ad82628ea70b7416a8c090b1e18b4056861315c1111e6ef84468e33122c09a9274888f111c6fd80e706020cf2305c46b1d49111e3058b390602111c30387531eba1e6a223c4470c27193c6b24447888e2b6a305c3cf0c150dbe199836e8c172ce46f08ada8a9f02b454d45198c9e11ac6a393c88a2711546b3433da4de0cf2223c64505fa378494880e701da37ec563443f85ba31ac106824504ae295a19ecd9d0646111c21f8e6e835716e4929833c80cb03b4639404382de010c0d58064859f117c81d41ab9676059c31284a908d606ac28990a9023624143278d191bb20bdc16441ab9bf6039c1e78b6e82c310047734065808601940d5816102ce11ac5d9864f16762ca430589051b96153c303811b1922115c1a48dd905ee0b3c854848b02ca02bc05d85188c17193c2a2866f0c0e24142a7cdf90a9e1d5a0b0c04302c20f3c0b38dcb120a36946ec45579f1a12d228ccdf90eaa1c1c78d825714a50ade15b8b03070a095c106824514b90ade6fc875705ba250c15b8245070a095c51b42b7870a29b2122c545146219ba0d5c0430eed058659d80438b1a192c18f8043181a44d46b4811505e22f3c3218f9d02c2058c5f0846b1d061dcc30c862918a236dc0c2824518e1010e03292150c9611ac15b8115179e010c0b383130d9a16bc13185190aae23fc20284b50eae1bbc39a8d950356240a2abc11b08ae0d246fc87550e0e)) (q (ReplayFast.packedGroup 6 0x1de62df85bb0b860e2426d47739f3e16ec2df93130712361202ec44300b91d962328f0a8bdb1fb42f6472b88ca4ae22dbc3011675062602a8188853f427414f8dcc865718ec17e86bb020a119412b93f50b6e08f498587110e1a1ba439587831e8201148ba8ce906c2137c19546e786061b9a3a9c05708ca04dc8ec83030c0e4d7c821474d86022d1a05ec023017a3442399ced50e651cde38f8e228e6705d412d88ff02de096c5fd8e5113e103be07789f48e3b4d7419147159e064cda0a3c0570c1e298c0768483028e2fcc3c28f668e1f18cc25084670d024ba4986895305da169c7c3855f02be1b222c3c22f044a161c0f446f19e0a18cc97483bd22a51b9e6d0823d1aad0ad62338bb480af0ad476a80568c5318cc8a9926b01fa12949748d3f1fa5184659e877b120105061ad8011028115e6282865700bd015e0068b3700ae059c314861100ae1da42bc862980ae059c02b846d001a1b9c62c86288dcf015c236800d0ed22e34314c9f305fe0db412b80e71b8629122bcc00d15be15e45554611801a316456f8d7b13e515c62138d2e87eb196495643a187220e8207bc43f0ea902b622d923080af003448080f7001a02b45c680571bbe2d12056c3f5015a0ad4006886910ce095c62b8a450ae203d42fdc2ed1c3d0fd607b80571bf21d543ab8da91b2a0fd424c800d18b22f6a19ec2d5067902b607b80ad00ad141632b8efb0b7e16ec34090cd15123b646db8e3f1ec649c207bc50501ee0ad402b800d1202003476b8c59062617ec08a86cd0b5e170c5a18df90eae1bbc3aa8707001a2aac59790090ec611146ec84810e6517ee00682570bf5182e32b811b062649cc3e245fba26a195c08d831324e6315c522821f831e47ec1648f0704d2203a07bc057001a0ad407b821f10d200341688c5910ce2a2207bc00d01ed177e4918e7f1439087e006821e8b5b0cbc19885ac8b83177c8b24579801a4d544f9450580ae14146fc87551a4603bc00689f28ae318cc94d4505801a2402056c00d015a2b7a272c3ff12310fd60068b44815b003448080ad16890e5e1768ceb1c890c46248868902ca02ec2e5851518750ad6006825b1679087e6ec890080af003459b40438c96139431686190085011e26591ce801b011c76a800c8087192c08a9204801b011c0ba8043008e015c44c84a108e20c7c12d900f0c0e18b43128619056a0c440068f0503960bc4068842504ae087a188cacd062203b449042b5826e0c0c3b282b5123d0c464908b8905ba127c17f8dc0856b0fd4565400d8c5a4f742508643022a00347828d3f22364cd4212939d239a4e843bc400d80160034004862d0942190c08a911b266a05043bc4085893a39f202bc04702ea011c021805706224dec0428add112e0ad49aa8aca856b33b438087a905f6459449093891599021644b808524860ad4581877315350ad667687010f524d546c88ad0810b04dc16e922d010a0ad43038765153a0e5c57c8c6f0ec50ad66a4915301ce0ccc15a4085a45a02143038765153a0e5c0818e4f08c6340c57a4085a45a127c16e81371a923734073814b010a2a741cb875315e90c4604b8046856b04dc16e849f02961bc437a80850e6e1e6c57c825f0ae628dc30883f90806170209ccd3b01a902161818c9a80af011c02b809726f5015e02384a108e2010c042813914322b7446489d11002200c7828d3f14122ed420c8a0f14260d2c02b4139810a011c021831f1e0a04e46bb82b482730c4409c89e4856b233415a8a1e82731064214842502710c465d48311119627540768dae86234b8c63642b593ae279c2148425141a235423185730c1502160238043010a096c50c857915b9025e3168d4901fa454c2388f05176a025a09cc9dd13c2289c4ef40858c5a352407e915308e24a1c7828bb51e11011e0218139062211ac25486251bf6438c7008e65065a00f4023864f1d4a39242728edf1f860ad2023cdfb01ce18942548047093202142a987690b1a15c42829353108a12122b8c13709320c0c6d9836d0cea3ad2282c58d1bf6039c54e882d1ae20b447a240859bf6039c2a987690b1a021416a8485101636bc3f84485a1c60cb498240858b1a37ec07389d70fde271c17e8f450c8a0b4494840479bf6039c2a987690b1a27bc8fc848505aa1414871832d1bf6039c23586251cca12a47008b01114235c4042849d1c7e011c5bb4485a1c60cb46fd80e708d6189473284a91c02209c54c8f45010a0b4471f8d711d7e12743c68ac0871701cc0ee43118272010c1c584851bf6039c188889904b62aa416a89cc86ef0ddc5794311871615c4871832d055a0c421fac2d507e915c66fd929d21c60cb401e816b0f0e1894254846b21521634327831f21e912160218139071612142c68dfb01ce15c487f86290bf62a52314c58d1bf6039c314813726a645ac6478aa88c532abc9aa8ae28bf70b541b645c195ea3cb457e45718b1a37ec07389f7139231cc4ec44858b1a37ec07384851c524d545534505826e4d64948448593c6273c6398a1687170c7c3b4817a856f192c40a885109ca2a1209cc04302720adc242850507161c549ad8b388a6f16bc9bb438b8aa60e2c2b88e7505fe14da2b8c38b063e1e543204505890a010c09c82b70aa60e2c31485050dce11548e48a6901ce15c416a82dd17262a6c87e8abc8a0b) (ReplayFast.packedGroup 6 0xbe438b870d11a20aea023c00d00ae011c02e82d105ba018482b818f020e1e1c3aa87591b521d2c8ba851d02aa2c0c12d93f506022b7457d91dd0b5e40ba0aac057001a1e1c3ac874b19d2181c3aa870d1cc2041407382f91c620aa2083c05705ba415c042800d17062bfc180810504b6041c3c186e1065645d47a087a30a3a01546f88c94820f1c346d482bb047a31d202ec00d00ba01966ec806506022b8a032c00d1bb20dc46d2405d810a015c083800d010a015c819806504f22cec1808de11cd6366c6d785551136227438b871b0cfe19f4074870d0e561d2c02e84df22e9019600680651bb205540df8301160506fe006805723564cec54e41558e660196042805700ca041e580879315fd0196042800d020e2b1c0328b82820f003404281471bc22b2204ac7870eb2003402b82f917cd018616a82dd001a021473a854f1725011e18f8317194e095c37c400d8732018400681bf026e1e1c3aa8d2305fe011c0aa406180c2095c12d8a4280c302540304047820227440234061837e00343c387551a4604dc12b87430a02018451f87f1087e2922030c399008e00343c382ff04ae1d546919147015e04dc3a187570dde291c4098a3f1022458452484d90b86123c1cd810722120182280c00d0f0e06fc12b87551a4633b402383990a021da451a450184ae224404282d8837f140404ac1bf0129135e03981de837f0e64089804713a20e6204ac891101d011e02381bf209d011e1cc804700e600343c387551a46135c17f9147015e04dc3a18095037e1d5c3778aa50fe2041c29b8aae812b0e6404a8047001a135c5e789cd01ce03c226bc4d7037f00343ca82ff1122226404a800d0f2a0bdc0df8609012a224418f854b0fee1412304c2d51835152e006879511220c044fb40479192011c280c257112226ea26bc8911391041e20d8e0901aa49847ca40f188da370a04ac00d0f0e1d54691809519da2a54006889126ba1e5204ac00d0f0e1d8438f889118261c72023c00d05fe1e52006c253010a29dc1cc80470a02249404a854b00e618249b88057026e18ec042800d05da063c8b79325035e21740838ceb1c3e135c82a906f01e22cac0688f951ead18269ad80851671152e04286e715b502561cc80470a0215e404a8303026e015c31d92910c12039c3038e2e812b0c0c9ad813700ae021444d889d158e2e4c9d593b50c121104073860708da02546e78b74808f011c1cc854b0ed215e60428cf88a97021460440478732246449185010c82275c2bc8046820f01cc8b781af031e077c9b891fb05da33ac117906f1aaa1304078921f0a95011e0428769154e0214089865700be4f9c2368dc301f20bfc07980e7225a12a43b48073026e015c54680471f521db41ab920d1aaa18a471e80d5093a1c6c1f98b73020e2db2023c0e700be00340238f65026e021412d8b7916e61d0c24e8d6e808f4c3c16580471a39275e2bc808514a915e61cc8113226a0c7c2bc4641810a0e6448c89230a02190423692251b86039c1298a91010a0bfc09b83230c521c5c24e8d2316521d0c9068b7a8c83021432049d58806041a491c501010a35ec56d49199232248c1cc8113124a27460398264924b0214933436f86de2fda491c9190732021402b850105fe248c57f825304ae18f40858ced14fa295c37d818f00e637c484081d6924702149168ada923701d492849198a02021459c8057010a47d45534501810a22444f740d98a0219fc06c48f1871202ec0db914491ab099c78c48d183522902467cfd3045d228645082d51193095c51248c391420b7412b8a4691431e1c3b0871f1c46095c519489798a60f722a6c4a71c2514e629c854c9123059c1cc4861810a29da422c31f05e2021467c8ca0904f373c69847b9884e16542f847538cee4b1a06cc23d0cfa03621ccc25307311cce38787868733236402b87330c760e643a9878727761d521ccc085063e05ec3a988ff0f0e1d546d480570e6618ec1808f3f0f2a31d49fa82571206238c2d788fb11a20bb42cb818f20de0e640bf473384b61cca188ce95062246ca399c733010a0c7c39bc15102f51cce39b8753118a1ccc76b89048e6723fc3c387610e3e1d643a5805708ba1ccc89986071d8a23b2399cb170e651cde39b8827120a231447f83130cae046c93987b904ae087c468483d84d2182c41ccd3502363c1c0ef4827920a045474a88c48ea7021447e4737976e021402b88fd1c321d8438f87339c4623b2387c7370ec11bc62c58ceb0a824cb2042c175010918a616a814b1cb238f2042c25b01090e5e75f8396810b209c76a80850ea605bc4f8408580ae209c2328733010a49ac0738ed50de218a450d82ff27011bc604287331daa1c3c5a046298de218a2387c6f10e1d0216042882d894234fa042c25b010a3b54554480f863e0c549ae8ca6810b096c0b782d5104e03b415a8ed5101e202c042480f82de209c02b84651daa1ccc23384a1097610644078add00d60bdc93489f0810b015c2328a1b165204dc042482784b63b5447f480f80ae18f42328b2d26fa2c62405c3010679200e23384a108661bcc69884f103b51556191855519d11e961fb87a48bfb1fb48504571814a15c22c7c5fd0b1d20069e58ee48fe3009c94b47ef84322ec23e2c29723291e5673480568f1311b4448441388263efa3c3ce1900ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e40768151056210320a3caaf02120cf40908179028e4dec5c18107067a04240bc85072711051e083833d021205e40768151170205dc1589381194211941758b8a8213041c19e83850212051c0068ab301da0c2c2064147801a0e640a383df25de2ada1efc677001a051c0818ed51c1a2ad20a3c0ed0732003476a92ef028e0f7c5b2440d820604dc6e0938108f63a7a1efc1030616383423d8dc0828f04841cc84a108e204dc9c4876305ee1bd43cd83df028d0e660068a9f01da3b541858103026e00346e0905f08f61c0467b87a90c761ae42d98b62870b042419e8107001a2d8455c838516d20e649778b6a8733003455c81370ec61bb46918121070a2da476a8b670dea1e6c250938905ee11c47fd8b5b07321a3c1efc60707be42a408b934a873315bc2b98b53015610321c2c0ed020604dc00681771bde42cc5b580930dc21b8c2528d230dde052c24e8b530b4210347fd8b5a8213041c19e800d01ca04245598aeb01da0e12084c00d073210fc08480e701da37ec55b4109826e00341c28aef094a458c9d28d3f08322b74572842515d22b9c24e8d870212052a21fc137001a37f454b830b27110e660068a9f001a03b41c28aed08ca4e121cbca8b1b750cf61cb833d0ac10e1609b83851eb21bb47384397810a0cf60bc833c870b0c246f24361801a2c2219ec175008d0c862d985b916ad0c462eb8fb685bb039c9624107904a041a16ac7a31be21d9a163c1dd0192313c11d8bde85532ce459d82c7166d098e0bb8b36847b19dc5a24107810a05bc083421f88c6087a11ccde9203d07661fc81d8843f16c41a58f7e841b407c56941778c1e03b437b87850dc63da20aac00d1095053e0068b10828f127c6b94107801a27a2077c00d153d03ae0068b0e81cb00345894085801a2c2a02bc00d1619011e47a800d828e021412980570f0e1d8438f804701ca299c76b8047001a0c7c10682f31bb208cc1208c5d21a63272072c0471032205c711825b05a208345448a7880af094c02b40958cb205da02bc7870eaa36a4023805714fe18ec180825b27ea31d453c8a750b5e08dc121817f017634ac5ea408584a6011c43040658c7a041425c40619cb611a49138396808f02140068121063e05ec12d800d008e0184072806500ae025407591b30f0e1d646f4846502360c4c32b927326e20bb45f6886523f605548b78a61059206bc68a8267251903ae04a806500c2039417680eb06423282075c7870eaa36a402b87771e9619d47124095810a0394131406580c2011c76b80650f0e1d643a58057008e039408d800d012a18ec8ba83010f0e1d546d480570f2a31d42ec8aa881cb01842cb80470236003402b80eb05da03943c387590c661d2c75d80ef0c7645d428e810705ee059406580b3018617c42e7822a820f015c3c387551b523d2c33a8e4481df01840758633008e3b5c438886f01de095c52440ef8bf6099c66740e580c2011c075808510b6217412b8a4114ca17ec8fd80a3027a392c07240eb80c2011c76b85970236003402b80650f0e1d543ac8da90e96025431d91750a3a03ac16a830127ea31d45358aa481d7377c0064095801a34646ec82f70f0e1d5c37787550e0e1264557900901da090411f8445029604d4240816507c202ec5994065808e018476b80850b6e2cec0068085067a2a9a030c061012a01943c387551a4603aa032c04702360254032806101de0bdc188874c81df00346ec825b17f5019608380610f0e1d54691806501d703bc006406580ca041c03087870eaa348c00680ef01d6310c0234107820e051e042800d0242154a083c10700cb03ac0328046820f018400682dd1bb20bdc023863f01d7018404a87870eb21d2c3aa8da900ae0034075863b22ea14743a691dd27ea16bc8178b3081d72d1c04ac061001a0b746ec8233047e09046598bdf2116318a030c061010a098a032c65723660c4c08d8e950b8649cc248838907ba0594061819b016647a2030c08500c2015c6048b390f262cea030c085001a048418f817b010a011c422885d10b6046c189865704ae087c520405d831e076a023c04700ba018434082ed1c490186023805d05da003402b80610f0e1d546d4809515c618ec180825b23ba3f1c9fa8add0b5e147456c859721ad0186023805d05da021412d8b350b2e3914342906f04ae063c520405d80ba0b542bc8a950f0e1d646f4874b0eaa1c34006805708ca18f408282f91d2e3d0415d851d00aa069c0ee88a080bb011c02e800d00c2376417b823f04723c445ef814f189d01860428adb001a015c0428e2305f247c4553405d801a019402e81bb001a021402b903300c2003402b8465010a041471182f90e2e1c6c8f885550e421c346d4874b1bd22b2407582bb1b223a5c7a0874709be0d840e3405d801a01746ec838504ae0c0451b405d801a021402b805d00c32c044058a9880bb041471182f90e2e47c43868ac90ece28a2023c1071cf601740068dd905ee041c030804704b62b740a3818f106220bc44b41bfa0c21c620aac05500c604a40808f06828f230c02e410780c2017408382d10129041e399805c80c301740068061152a051c5704061979e1cca02ec08515b602146048845001a021402b805d031e041431e8e2305f21c5c38d870d0e9637a415d91751e82069c28e805503b50176082863d1c46) (ReplayFast.packedGroup 6 0xf640fb829f094e2cfc77e8b1c850b0a7414d828f050907de16883d9026e0b9c19282bb093216a40fb86c70cae2b845d780930f3507de09b849905a212240fb8bab01260dea148c4a7052118d631a86f3102e219c89a82d1064a05b41ee89f308661bb45924433884e10ca40bd135247a1d5c4a1832502da200c4f687f5084e14f2401c103263a08fc73f46f38de6095459e46f388be05b437987879cfe040c3a6c23f1e611bce91e8757128627c44f6829f094e3bf44f546358c6a025c16888230ddb04dc30a86ed1a46417c11f8f328c6b1bcc04b8b21084e025c42d9135064a14f61ee8433894e16441a186350a7a418421946f3812e095459a4291868618d4219843b052246e2373c09714ed1b8604b88fc87b3025c59c437b9a16053204bc179012e1b842c6817507b20dec00682b505a205bc54f84e9093a2c3c00688f508ca03b49ec89e88dc30bc41bdc1750dc20dec6b4809686f70f641bd8ed5001a0ad45b18b51121a3c1420c86eb16b11b861bd83d9012e35a4006816f14050dee76a83d90cba3c1425082b503ee003469f837a8dab07ac1794691882e0e24238875c8baf4cd478843d982f23b5419ec74912f50aee86985d68393095c4a3409782f2072425682d1070a025c1ec41c987b211c415a833d094a05d40b791631a7e3a341f9841901a61b544cd88bf1282267c4d989a90206118c74481c9024e2544370862525de1bcc401870d12f249dc34881a70c720aea36ac97b07b20cf48b1841908e205bc2528e8d1a7e0ad416892ef0602366418086e70daa3d649bb874d15b91b9e49a8f5912e11b5649d8817126e3e0c496433d8daa1b9c16889991daa26543c382b506791cc67ac87308dcf3b543a446d58e8e266a2a7c677131113a60068b0687b305e425682d107b200b400682b51e0a12840fb8429085a0dee0698a83147246fc1bd43d9930e05e4274816f056a3c1420c8429085a0f644c7854f132a264436a898c87b305d416883d90de913a60ba816f05a21b9c4bd898b094a34fc458892f060613a2373c6e7133121862329268908b2814006893e8ad315a428d483188e219c23cad0ff0f2920be0068ad2905300344be454f8a9e2652412c00d13111b9e37388bc903321dc00687da8fb321d400687d8902f27e4006893290271184723481189a20f2a3cdc79b0299203e09b89e89017130484b432186424f4a3cacb13229e1e5219ec33d131d1f86184896a86f7454c0ef81d706f6143c690479ba1121bb23cad0f713b51e4e51692da867b28b419e478782de24c23c2c63d1db51df600689868eef0034497476785220b223a6c5b112e51d2612d871a8e8f00344c5433d8ae60cf2399c00d0a6d1c86006895e8e3b00344bf471b801a26121ecc00d063e24bc1ec84e88e2b04dc67b46f98cee18ec8c18e1a8def00344b546f5801a22c2373c00d137224fc0818ec88dc7040c22f8f30849332dc65f824918d11b2e9b88eb2844713e411185aa88a3112c22890dc8d632d8c00689b0886f0cbc19884368d1300345aa435587d233241aa8fee89eb13d4365467f8b3a3082027c1d109e6444c287910300a2013a33ec1eb03c9190622d87e08c7f124c04685ce8c6f00c48d3462989121ac230cc00d169d122e2458fb08c13369c24686868bf7293c006894c8bb32d7400689aa809f013c61741f983f232f22ebd3090d9107e663481f9185516de8d3938f182901ee008800900f5144630c8d6487cb14242888670814302845eb823117a1028611a83e4813f0b644a74003813e000c050457983e632e22b4c6891baa42440d783148a37112c226851b1fdd15861ae8346874b00ac1d28fe10141026e1b183a509c2026a2aac4f71f01154e322917c8a9f4a844cd42fd92f6262c17e896a8a0f141c4bd454b92f614de180898a8a0f0be44b54505894a4682280c569217113a64c5898712fa2fbc2419178893741244c543d9a4f625ea19ec49b25b50aa64fd8573140908462b5877c83ef0a7414d9292828f1aec31d8b0e820f0e442d883f90e921cec3d0934f07b100b608381eb067a04841c280290d1607dc108816b07024a7425484c31052051c6e98035073e1344067930301be30cc64982a90786350465d8699005a13a466342a983d6330c2f38bea842307dc0148385067a041c2618ac9098600345598027158637ec562863b02da237c4e741f780520e1419e8121020e07ac0768bfd02d612a40a38035019e179c602414783d62f1c0fb81eb19861aa4108814683ef474c61981f70a01062e0f586af1a261eba014c0291ee200a41c28107001a130c5594029870a0cf4090810703d603b45fe8029031614146198c11040a374c01a8cc3094e1e349818e548317041c19e838509860aa2014c107067a04841c280ed17fa07ac2e98505186630440c582051ba6330c1cf84a7084e0f0c1dd8cc1197630b40148ba28a0b05ac0f591d319c207949f44501825631c2261c1eb0e2a119c2508f05176a10b406883d087bf19dc26192c6870b0f7c0ce8385020d0f7e1ef8106891f15d433b848f0d250f460f583d08973445c602448f92b61e4221fc30b1e921492206c677258e0fb43c843d1975a414492b83d087bf07ac177439988ee189431b8cfd01150e160f582f4828f41346194107820e04269dc8a76820f041c7b88108820f041c19e8109028e)) (q (ReplayFast.packedGroup 6 0x11f423d8d8e82e32dac00689b880b705c402d814f00b62622149d16b15c105c602d8b3f00b60b9c12a8a7c80b70a740b8805b06820c4414986b11e7e0c04586434d801a24ea188c341053a05c433b805b092e0b44173831114f22cf41478e370af60ca45914341853a0d0402bc05713090d0614e8171130a23fc0b68f3513e10a4e1688e490c0e0a4c6c982f71abd0c461928e490526357a14ec29d079e016a14ec25b02e20a740b98171053a2c3c0b88677092e0b441478e370ae60ca4583429d84b619dc24b82d106220b9c14e828f0aea15cc46c8a73053e129c77e8a70862319dc24b82d1161e0a3c2b988f5160e0a7c2538efd16090a761bd890082e305c40028b4082e300143a3800502460a741a082d102e20c421a0c00516250a7614e817316250a76091898b120a2d1453f8df90eae250c594829f094e3bf458f412385ce2c4a02dc05b02461c6c006896b0cee0b442e04123800a1d1c02dc00500b60a7417382d102460c441a089f115ba3b344c2434185ce125c168834112d6255449785750e610d061738033069a299c1a088ec869b0d343a987910f32348c6e48e771bf223121a6cecd13890c4624b898b168227dc53f8137069a2ca4227831082470b9c168817107be2b74743812287bf0b9c24b82d107be25ac247895487bf0b9c1ef8a670ea61e646e481671bf223b21efc2e700660f7c74388d882e3125c4c58b4114fe15d40b389051bf21d5c3778d9512861a4c3478b2902e239c214ec005053a016a227cd9f0eae1bbc323429d962600cc5698e8711e905c630382dc80b7125c00282d100b60a7417384910cee14040b8844f15b905c600284910a0211740b889f122d626120b8c005092214040b8902b0a3f05cc4624501930e2b7c76689f289232d040b8831182e6241214ec05b000a2c4c33b829d15a611744f4916b12f50a76576899714060c24643405b800a016c14e8b3d15ba0c440b488fe86232614431800510be17e45a0429d85ce125c1688171062219dc248829d02d22362248c98714f60f7c56f431182d224120b8c2e7092e0b440b8867706f60c44227c29d14cd0c4633b845f05ce125c1688645089e15d496d87910f321e5c6d48dc90e961ad418884b0889f125c168828f1c1e15cc538829f14e50dee4c38a7b068337e43a0875282e30b9c5718b45131629fc31e8df91c1e1d5c58f8943053e2ca202dc05b02ce23d202dcad3000a016c3588b67110221fc2fc899480b72c4c3228677092e0b445878e0f051e2c142b9829f160d001602d800d008a0014019805b02e20c7c06b41bf8a8a06fa0b8c167000a016c00682d10f9e26243e988b1092e117c25987610e3e05c4189834103ef096c4c24171801a0c7c2838322800b016c0068005130d016e0b881f70066016a1b9c6570a5635fc02f436f88d632421a6c5750132101471c41bf9ef64e7c7d1861b0c5644d43bc81be84af18b42358d0883c33444059802283b7095458641bf8ad23e7202dc1711ad2016a0b8c2f3000a0b9c6b48b0e82770dcc0f0812482330034022c097130500160228097000a00344c140458cba07dc00280971615001602280051049011632e81f71622001602280050cba07dc91e87610e3e04641688e23001a25ac12b811313a2251a08cc00d256a24ba022d23d0ec21c7c002800d0cba0dec4aa82d11c4600343e987cf12d6095c1898657128e096c0c78985107a3de2002c65d03ee25ec91e87570dde0b44002865d03ee27a41a680e701ae011456981130eb21cb422e8d0d160a03a451c85270226195c236912d1d96352c1a4805505260dba074c0f115a5035e04b817a808b48f43aa8d231d8e27a2002c65d03ee25ec32e81f706f629bc425884f02ce23d40028ad30626046c61d86570ece0114026c4971472324437284691609011632b8313031e34d441c8f7904ce09a46aa91b31d2a3f74845911f091246c411440058cba07dc1bd8a6f02ce23d46fc87591bd21d2c3aa870d10922134156863d210e3edc7a081052642181c28e8055004a03a40df818f03b6069c3c282b905ee035c384804d02761cac0228004809b063c0ed8df90eae3654377849705a205c408c9233009906fe22e8a3d147105c624b82d1037e0594227845502e21b1a0dfc2d1092206fa08cc6ef029a024c0c781db0452147c08c8ec1089e14040b2451f892204fc38c85cf235d10ce21393c486f707ac0fb82f28653181c2a641f782e6016e0fb805b05230b9c4aa405b80b607dc77f405b83ee22c40fb898903ee025c4c18987247a1d54691870d0e0e016c4c2829112d60c143c2823b25790a4604b89830fa61f3c1878329219616bc2e1898120e20a444bf405b812e260c91e87591bd21d2c3ab8d950eaa125c3e687d105a215d4147868f0cea19e433d881d0c1a0bdc02d8d5d12d5016e8b48fb724223d04990872b0a3e009402286d900b507de17381f711b207dc1bd82e702da27121bdc1f702060a6c22f874d1cfd0a6e17386e683ef07dc48181f705360dec0b688c486f70dec37043d99c3a23b21bdc137226a127c168832512021edc91e83dd0eaa1d5c69186ef128638740a688f911da024c21385910cae18a4363429d8aea0a3a14dc1f704aa23fa147d2b7247907de31a816d13ea18d40fb82d1064a44d4147843310d60f72147c6ed164d07de0b689f51686) (ReplayFast.packedGroup 6 0x2c4a0a4c0ab057501360a485d702da0034537814f0c1a37e43ab804d05360034588800d03c10a6e0068df90eb237a43a5875501d62b4c6b18765160901360b6860d029e052414d800d1bf21d5c0268b11001a29bc0f0c943160d01360f0800d009a2c420f0d30921a63dd2026d135001a29bc1898657023603ac0f0804d187507869398005012a0b241348d350f62099c2688b1a829f35a40a4c14f05ce183414d816d001a37e43aa87571b52186c424884d109e212c5898b0f0bf22b4c08d9371029212f458241498c66046c31d816d001a212c42786ef053629bc00284991ebe2c243108b070916026420080e701fa03d40a483ad09060ccc7a593cd05ee113469a81e08c4312a42ca901d0686103c5dc86ae8c3718340a782e7053600340b6849910922134427884b16262c3c51c85f90dca2b4c582811b26e212f672d8469244e3afc759844685cf183414d800d02da00146fc87550e1a0b9c74d86270d5228e4427884b16264e6456984bd0d950b9e306845f053600340b682e70a8a095c5698b131da22c42173c16d001a18346fc87550e1a0f3c51c8ad327322c4a14dc00d02da2c34006816d0535071e3138d470c9e017c25490e322da095c17383430a663afc0e34615801a0b94588460d82da011a2eccb130baf1a041ef45c184b228e21b7c64f06de0b320a7c16d029e05b40068a6f000a0b94650426984d228ea0cdc0050982066c2c9c59320dd164688591130bdd15a651e8f408aab37e422f863d210e153630385378eb21d2c7db851d065114ae1fc93c08643174c1904277800a09da288c43721490e1600283848987025c261450188ea246a248c00523a1123e002919c89170014789447d800a0c9a157c769055d113e3248510888f0014722440b812e41aa1efc0051c490a9e00282a68557001415542a5800a0a9217ac00505e90bbe00282ee85e3001417843c1878615521a0c09726190cae0028d26865300147ed4315800a1882179c25b06550bb60028be6838f001493c41c5838a071a08ec30f02390ba624a844685cf11ac1e042dd88e2188a019c03316890aee2cf822e80c34dc4030403395c645a45244005812e00cc4c18097006600141748084853f023460b429da2820c5415d4033800a00cc00682ed04a62552148c3fb130100ce00282e9006625ea142c3f7171d076e1d0824d227500ce00287690066001417480d6806700143b48032808b0a442038b048067001417482ed14de0b440ed884b11ea37e43ab87590dde37a414e8b0f00662c4c3408ed715a618c49909087160e039c30386150efe12a49749293026a350c3a882028067001417481db11ea0014174829d161e18ec6fc87570dde1d54424884d09320bb453782d10bf22b4c08d8033160e026430a8285026a120c17b920f008a0592019c00505d2212414e8b0f109a17e4569863b109e212c2558595053e2c147b08b09006603d446a429d800a0ba41e78ad31d12398214dc25514dd076e00282e905da076c537429187fe1014584840b160d0a3e34085d6808b02ec584403387261044346908509a100160198097167201140198005168d0536181829c808b05340198b1102e60112142c7550eae36a437793690d6d0116022814d801a00cc4c4404580662c44019816d131227d479a8902806701140198005012e2cea022c045029905862cc80ab084e122a022c17302da01140198005012e0ac44c18677012e23f459b89ef0c76040c38a414d80660d02091c7dd001a21f202dcaeb001a25d2022c05b0066011202dc03300b60a6c1a0405b80b600cc04b83cf1be9016e0f582f30066025c4114033800a00cc3a3800500662c4c0b9805a81ef25040068a0680b700cc1ef8005120a27dc02d80bf863e4ad202dc033000a0f7c4fb80bf168a48f43ac8de90eae1bbc081849700b60b440918a7f131604dc98e8e7f1286053405782f71652024c21380d500aa3d045718285062102fe019800507be27dc24b845f00b60014168898b079e2b8c3168f7b0cd629242a18b1f27b2058416e8b2880670f7c24b82d10066003434a892e80670f7c14880bf07be03dc33b849705a200cc2718987051e38dc2bd832912fd03de33b82d101ee00cc4f940f7892e0a3c71b857b065227b205fc3df017e00344978497116203dc6cf4291852227a4271897a85230b9c23e8290817f0f7c22780bf125e4d0c4c3444f87be025c227817b05ce11f627189c4889f0f7c05f805b081a37e43ab8943089e138c4f6444f884e0b4424b8df90eae365496d856f0eaa36a433b85f30b5e3d547bb86b8817f113c05f829112f502fe22783df00b602fc27189e8889f07ac1ef805b012e11ac31683cf1ef619ac16c88011515103627188c487bf0f7c002874707be00140b68b1287bf059c1ef800d000a0b44458853726710f7e0b3816d11ea0f7c0b68b0f0cee125c02d82d112f637e414787550ade36a47aa85af0be6106c8588b0887bf05b40b388f508be0f3c7688ad2817f0b9c1e7862d08d63dec3358801017d06ce0d984fc862307ac10187511879080e10186a480b7025c02d8b3900b6001404b8b3b00b60c441a0437b93fe003449c431180b6025c59a82e70622016c04b898314ee10344f74341812e0214022431182da016c18880971326096c2ec4311812e016c0b68084853b1c5c60c8d231b52))) (q (q (ReplayFast.packedGroup 6 0x9941f180ca856f04ec09b8071056e1dbc17342b795560f8c480407182e601c2142c405098e461a038c137027601c41ad890124ba23b2038c48f00e100ce0198b408473126473c413b802204ec4fa813702760a4c6b4864305ee04548db864b002a21b44358b2715c2042c67286410df62c746f882b7191a2cfc5238405035239b45d2413b852635a42358015002204ec4f687f50fee0ca411c8a2113e215cc658413b852635a432182f7022a3e743258015026e37dc09d91351f6a0a148a682391b5a17a442b8caa850b23e414288fa82770a4c6b481150c860bdc8db801502e604ea1cbc405188e1d6c8c3413b826e37dc09d88ed072e10148a58ce487b341f40b98902875b0044824439795460f8c47c4265826e2aac1328840865311ac00889c9118a0e6c6ac88548473010c893404d861e190a00fc427000a02ac1d992450b320a1c8aa804d031e17dc3f5833b1c5900560b98015002238643aa8d23003e0ca44fa81370206402455682391b52123c8c88b468653007c00a8803235638643ac8de90e96117400889c9072e27646b1863d1dea3d047db89eb0c0e016428e832913750e5e8d580111392386408fc7551b52123c4ab89f6803f00540088e190eaa348c4628903026e0f6400f876f023d007e247801e86b739fc17b847c86af0d5c48242e7823e46ac1d68aae823f241472688e280e3001400f8ff91cfd007e0388904802b05cc00884ad05ce10cc00a87b3168621a4433890113e6109c73f83e305ee14f455540158c9635a489a81151f6a46dc00a8789224e453497c91a7072d005640a85bf0c961e34253844d002a007c94e811f213a0d6c339444d902a11ac02190a9254510ce0b982e70866240422f80110f0e27ca219c1731ad2190c17b8115236e12641cd81371cfe04ec47188ed12060b8c672836d1a46039c3aa909d095e23da1cdc011118a272483b89d885cf0a4c5a2839b052705cc14982e7026e2d1c4828e7f07c60bdc23e8aae852705cc21984e31206117c0818293079e4024556443388d600444fa88c508be37e43ac8de90866272442a938b0c0e360c4ec4433879e11f49e389d887370e6c2718b42881b0b941f8c45f1b1504ee47f813b15510f8e74c8df8875b138c556439b802227ca1bbc01111890d5e24c900111d90b9e00889f685773874479429ba2d2270a132cd23280909164888641122d08e670e8ae080e30044206406788da099403880668023059c008420d8a3a3f1a0f0c7731d05071e07d862d27ae4ebc69882aa830f0d5c22b86c307e1059620283ff10f201045a54161830e0604152414b8c9a3bb20a3ccf504e9039660285e71821032e480927f11d9011622e8e190c0e1a7a008c0cb0022310c02280cb82da004400680ef008e117c6fc875904722b4a022c60d1bf21d5c37787551b521c1c08d816d008a004424c800d01ca058406580ed038e2c3c31d900923321114303814703c22c220a3c4a90176106c0a385af02fe0fbc84f8d05091a0e6c22582f7000e4f347a5800b1f86236c7384147893200340a3814b05ee0b446f9816483c316e47b08f89160a373458341c781da1264006864f0c4a3dec76f8a39160a01640f6416182da183400680cb162246ac42a8b0f0c0e184a065c16d002203ba022c60d08be05b40088df90eb237a402280cb001a2ad480f8adc81970114306816d002237e43ac8de908be003410680ca808b05b40068b0d02da0034589801102da18340b08df90eb21d2c3ab86ef0eaa36a422f800d153e03b42d98045161e18ec7a986630cea39c430384a91d6901162d9800d008a03b408d8df90eae1bbc3aa8da90e0e004424c864f038e2c2405d814b05a20b7c537920d08d618946fd90e309521db485380df1a6230720a5c14b1ce204d478a86b8838f16cc24c92df047e4b647864161801a2c3408d800d16260bc46fc87551b52003454f8045162216cc8d582e31ed633145878cc10c720f8c3394145880e148481b40cb9bf21d546d480cb152904ee6fc87570dde1d8c59f40cb9b222aba04ac59701561822030c00d14710136235816108661e34253883b1a1e389a008c04d02da0034008806111ea2b4c587845f1bf2041431e90870eaa1d6473086070e1a1d2c6f480e71f6e3d0428e8055054e098415c8e53034e017451c4061827605b4065800d11ea0044587811b009a02542cb800d1bf21d64425884f000a111c0308685160a41bc7458144812b00345878b130c7637e43aa8da91096213c9b8800509322c343198f0d10561aa417b8a39012a33aa09dced7019718340b6800d109e01340e3813b019505160c78a38819705b4006884b109e00146508b0d1fba02cc06580b7018601147258bcb028a2ffa0e3c01102da00345878b111bf21d546d48957162504ee32b811b062649cc0cd881e802301340b68011027618340068ad322b62c346fc87551b5236442ec414f9a62233a09dc011009a456c08d864f21c6095c0e384f106ed0046026816d001a18346fc87591bd200441e78b110c5a11ac569810508be09147688a3916262144094805916090046306816d001a0f3c586816d009a053c325800d15a60414425884f1bf21d646f4872d08be18b423581e1031e4d9433782ab160a147407e84070276015480881d7002201449b941e1801a17020a7c00d15a637e43aa8da91b22) (ReplayFast.packedGroup 6 0x5cc04f82eb022e08f446e8263117626c4966893c84c7045c04f82eb047a23740b988b1268224ba11ec98702da05cc08b8145828a24bc3f09176828b4a0c453411782e6027c17581451de623743f489b30fce22fc4db894109523bf44cf846908aa1e2c08b89471eca269424a823c822f09e41458fdf0c6e0bdc3038639214e42a408b82c8828b261404f863102e6027c0a288b1130e098c2548efd12f9098e0b9809f0d0209e4175826300ee4c9425493f308d21a0c8d086ab20fe1bc421885f884c731046578523128d05160b9809f117e26dc4bc814520ce419471d84a908d22694780918e828b26cc4bc8941136e267c085906508ba051470884950f06269471a920d1351027e04f816d04c605cc03885de813f098c04f8097070a260a132c2651161098e131809f012e2ce430d8263813e00143b7809f064a098a1cbc49f072d126e3038d64872f23f498389ee84c705cc04f8005012e0e5c1318982872f027c04b8071097a027c002868c861f13f48828a828397129c888409f82da027a093c1371f0a417a04fc30f02f22ce41878179024e05cc29e830f02f227bc04f830f039605e4093921502e635a419382f707b223f49838aa6861f01c4093c179130605cc09385de84cb126c13241279312027c6b4809f022a3e742d78327061e192c0e5817312d622c422f92310eb237a44c2846b0c0219c4093851d072e258a0e5c1790b3e2ce404f81cb0a9a167c6b4817902e614f629e8b3a8b3f01c42a6c179130605cc2ef81cb1ad2027a0e5c179013e072c2a68983039605e404f854d02e6177a227c3ed2501072e0e580ab02e6027c32581150d8a446c64683b308d64f6c2278d650ce2167c873822a8397027c0b993db039605e42a689830bbf08f424b8988847b22c4497845f09661d5411e898a8397129c23580ab0766192c08a8e83089e19c40e58d8d0291153614983e284cb117c4c48265131514f633b88fd13de1dec59a4265a10625aa11ec3ed1309027e04f82650a7a05cc5a189f3047a18445a2453d82f2099404f8173064e0bdc0388b3900e223f459d844d9e4e1e9c4f786ff20bd0b5650b855513cd09964c381791306027c19382f702e61a3c173409f84ca05e429e809e84cb46741328179013e11342a68adb05aa27ba2a6c44d1ded0b5609b830505aa3872226c17900e2027e4c38983064e0c3c1328173013e22f44bb844d127d027e04f896a889b0c1422e82ed0df61d646ed8ce4813f48f424b854d013e45a44c2426584ca05e4346898307b23282132c32705ee05e40b98265089a261c34f85df16fd113613281790ede19ec59b426582f2099422686948d3f01c40144695864e0bdc0bc81730d2a26e449f89ad22ee22f234ac32705ee05e44c1868f9e7e262a132c17902e61dbc33d88fd04ca260a346c07112bd19ee03884bc84cb05dc1328a148cf33bcc5a246739d7e42b2337cef3131519362368d392176469c8884647a1764254117463788ca397231ac63b08ba40dc23d8eac8c634cc44c54623a78e0c9a093c1051942470c093462191823bd44e3461b80e22622108c21103d1180613893110c0219b2306cc1d04de1d7a304c53325c117e665091c317f1179e4f788fd026e119467d4277855609dc303801320222b6c47e80551e9d0b5617686fa84c70b5413145878b0e261a152c2ab01be0a922a6c7590e9625ac4c388b108ba18f42a645378c7a1d648018536856f12f44af416982d20ada2c3c92f0b0e262a2a6c54d1de917663358b910c6e300a192c005064a190a2dbc5b720dd17066918c248b2727bc1828ada8b0f0c2c4c589831e7e26222b4cbc100e2027a1c2c2d1070914f60388b368a3f162c6758de725ed130626081930b2513c659c89ef166e4f4447e44c793de2cdc47e846524d20bdc46b91c4897b260c4c3896b24fe26221abc8fd1202231422e835689172d144f9890125962b7a22ac45d1b921ba4861926521922692145cec3231232843c5828b242d113603883e288732cdc56d932913dd10ce0388b38833300140048199014e161a06dc46b095218948718dfb0d064fb406d414b85d61a2c9ef846b095218948718dfb0d06036e35490a7253a00f467585a11fa6036c0a5426391fa098c55342b7930e22c44c582b712bd0f8e01683d996720b561718aa6856712640f6414f807a053a13ecd7d054506a619481a91282229c1ec893e835306a44bb89b9259622f20d4c1a9092e0b5418588af1d860a543d38f3900aa01646a6897312de2b742a190b6835325e445f896903520c149618ca11d8609f438882b287b324b41add399060e40b47c942d582160b5470342e7936a26e4173893e86532544454892725962512014c2e300510ade31d82b685cf4d0445e42b7a496496a0bbc2e302ed09969e8846520d22bfa0e3c4991c3212d4132891c819703ec236862d038e032c90e84551a89032e15580cb054d0a5622f81031dc2367a132c4051229047e14a88270871032e14a937880e3005400889f500e20f64556407182e600544818011002a0d6c4fa401580e204ec00889f3002a00444e48e4d24fe27dc3b789d8802b0044038813b13e600544f6923d0eae250c4e280cb0a3e276491e87591bd21d2c22e84ad1f6e3d0428e8055225215a416c40cb80e2004409d89f30022047c91e407182e601c409b813b056e)) (q (ReplayFast.packedGroup 6 0x22c2026c04d0c3501b606980c7086e01b202cc46d01790136026800511ba0134247809e809b1dbc026868b00e205a4026868b00e21dbc02c411d85c2257a044c0892125045e7818427240217dc29d8fec81fb0a5c08f40dd9e063d4204fc09f009a1a2c02cc4ad0b0d0136019809f12aa193c0268d65079e00cc2358fab18b61a2c17a84b90621013e22f845b116901360b6868b009e01340388058817b03e4911409f8d1601c202cc173009e00cc3098607013e02f406e88b912ce01644d940dd892e15d406e82e1075603f43cc9345117d03f624b879281bb045c4b440bd91562564966895c813f24a44958941114e0166170867707e1013e235864f0c5a095c0b08059061a046c9ea934b059a115c133805106de013c28c82ab01fa02f202cc68b00e21e046b485de806700cc0bc80dd00b204741e7817900660474511809f02da0ac40b988fd0252113459b411d80b211f40b6831d00b235a40b6811c825305e459d411d806605e408e809f00b22cdc2c9812108720b640c7827701ce179c56d411d80663bda04fc179130600ce0b68033004e01c404f40db9196490c122409f813e00cc0138988813f016404f83cf0066009c0388059000a05cc4b5811d1162036c4c5411d80b235a404f40db88be188a04fc09f0066009c30d409f8066009c038809f130e036c1318f3e81b700cc0138a2300e2262a04fc1730066009c0388059000a0c9c17b896b130e48f43ac82ed1161016604f8179154e05b404f81790066009c02c83e31a9d01660b9809f00b205e40198027226a288c06d85451ef64e7c02140db89e212f204fc033004e01c44af809f0066016406d846b1f55036e06d8033004e01c40b9816d04c9036e0198059013e15149cf913500863dea04fc033004e01c477f8033004e01c404f81731316261c18582b2813f00cc013807102f2288c25e405980b200cc04f8a2301b605e40e040db80b2353a04fc17300b205e406d896511ce28a454c809f15924e6418387110dfe417c0b689ce813f01640bc80db0066027c4b2802707b20c9465040db80b200cc0bc802701b62ce206ec033004e2ce206dc16d02e601640bc859313060b8c1cb40598066009c038816d0066009c4c489470066027c06d901b02e624bc24b88b1052a01644be40db8066009c04f817301ba0ca406d81a881bb00cc04f881502f205b4013811d1b76442c2ec85e50b76192c24d80dd064a16da04fc129028a027c0bc80330383009c1f141458252027c0bc8033004e05b408e84390ad104a604f8033004e01c204fc179013e260a06ecc4d037a07040e18c27173e4c5c656409f82da00cc013809f02e60b9c4c38947247a1d546d480dd12d224ac8c888ac81bb48f43ac8de90e961174905860f117e3d9c15181cd0251027e08e809e81b70c3c10a822118c616441188c4e813f00cc01382b68067027c019828b013e00cc0b9937a806705e40198b3701ba05e4019814501b62cd20a2c09f05d623740bc803313dd036e06d80dd013e3bcc0bc80331675036e31d8179006605cc06d88df11f9037604f80dd05d60c9c0b6831c81bb0a6c0bc8033166e05cc04f82eb01ba237477980db02f200cc47e89ef154e0ac443040dd82e605e40198aa701b6027c0bc803302da131a06dc179130600ce019809f05d6036c46e92f113e6027c01980db01ba051413c8769038d09e69788678828b09e404f92f101b5037604f80db25e203740198aaa81b700cc06e809f028a004406d87690bae122c145c63302c212a4175916721c611ac2ce832d17e1036e00882eb02e60c9c06d82f711d239fc4e94145828a3bfa13cc033130d05160a28173047b22c4965896a828b0a2c14d898a8067051404f82eb0066237415d863b04f208f41648df90eaa4a3c4f842c9847a05cc04f82eb00662374462423d84f20aec0a2817308ba385c8bb823c8577027c17580331de623744fb8279028a027c0198ef302e639fc4824279813e0bac7fc4145813e0bac01988dd125e09e40a28173056745dc4584279828a027c175803311ba098e185892e828b027c337803384c605cc159814500660eb424c80110cba12b4867875906ae0bb473f89d88067004470c87551a4609e409b82bb00661554571403389321974019414582e60acc0b6814513150ace131829b8bae027a131c45d01ba027c254817305360a2c00889c91c3234041318758853705cc04f84a901ba0bac99888d70d020bdc355860712be38643aa87591a461d2c31081371cfe3394470428b81ba257a13cc499095a286c4f388cd05aa0a6a131c8eb153a2b3477e8f0108d22afa08bd2cd115903b65678acd157e4c6432f40dd813e045c008817301da037414592f113e5037608b80ed02e60374359809f0022098c0e3d2f1167a4b340e3426384f24dec24540ed82e6037404f811704c61acc2548499002209e41bb80ed1bf246643aa87570eb20acc81889f10c0e36a437780550a3a14842d989eb1ea611a47748483215217343688c8a851709e41cd426381ba11740b9811720fa385c11ed2e511fd071e24c891d07da1d540e384b5241a139206ec11702e6027c008823d05d61a0c25482791de61a0440d91a11ffa41fc2ce85f9253a05ac99586730cfe305c2e380dc847b0044482907d13ed052e24c907d206a248432f8912822f09e404f81730296) (ReplayFast.packedGroup 6 0x49640ab82ff1115007619783890662375c478800f004e070200bc00f004e405c40c400f839a213c00b800f0066005426984c50b5635d400e889f0fba22542bd8099179900761968097266e058200bc033021e0592007c1e508ba003c010801d002e013403887e510860044710880680e301340f2845d0066005426984c500e21f2c11681650b561f6c0e387df21861d643a592550f92001436741c78712106c0e3416587120cb419884d3098a0592116c0db07120cb419884d3065e13146ba9149094e2ef467187ab0f8616949658dd70fd10596253816484570c0479341e581b621a20e6c00d0fa5071e1968bc883831fec00687c2829b1f4c006884e821f0344061843681b7043c019801d01b6134c262814d0b4e35d40e3414d821e00cc06d8389065a134c26684c5082210dc3f685c9029a169406183ca829b12ac7fe410f81b60e240878411029a458c251414d8712043c20887ed01b6134c26684370b9202bc1978bbd0246053444187d50ff607348ae9137020221cc2038f2e829b036c98a410f865a438c0e0814d021e048c44587d5110e004427187fa8383053406d810f098a134c2d1812327c20e2400687df0fb61fa43f284050ae63bac33b84150fae116c2578c310eae1f2c6ca879f0c25043e06d814d038244bc08793150246220c43b87d5110e1fec1428834839b048c3fd87bd0dc61f520e0c0db029a048c0bd80110faa096c3ef414d81b60e2426984c5012e10648b184370fda168c061908b02a9036e76a913511e207340f280db024207040a6887d0ff61f54185810309c608aa0e0c0db0242073489a888b029b00cc01382c527b6070206dc1cd226a036c3e081731115036e0e6832f071244d4478841b0662036c3df87ff10fa44bc1858027107e053444f87dd021619dc09b86bc81b7073489a88f1202608b43d687ab0f7a013418584e3004e4f6c06d422d83ca073489a88f1225e05cc11641c18066134c2628d750b560702116c7fb0faa20d418584e3021608ae4438641202e21da0f2c1cd226a23c48098873111a1ff44498027111e138c3eb41cda02600343eb800d226a1fa40e6800d063e44d4478812308b61eac89793e30f8640043e541cd863e0794091800d226a23c40e687c283cb003489a87e8839b117c1818ec3103a1e9c35c85af0fda16b41f980af26ae12da0e3c1e5038300cc00a800f098a05545d58005034906be01982f482cb4b741e4840f0b490586269801d03ca05020aacb1b045600520a6c83f0c8a228a0a0c22d03f6005209dc45d1fc904260a68664802b04244aa800d14de050409d846b002a0cb41498625095205540028ea322ce13ec6f981610abe379a0aac955001a29bc0a0813b0526297c1cc937a8277163409d401592aa4ee40a090e3002a29f20a0d3b914ee255400889c512aa0034537804d14ce25542b68a7a826b1da403840158d160034537801514ed04a695f87451c55027e9f481ef0412320a024cef3009205543e7408780c2251a02fc05f00f20fe434489a680f32d3400689a280bf0ffc0b2840500b300344d04049a7ce023c0d786811de612a4236912d0cae3a5477d81c11a1e17140248c1f0281012634086571df64f9c236912d011e3bcc0d781c10b8a3a5404f81c700be012412d8993132e24c44c8845d07fe4aca024c6810952195c77d93e708da44b40478ef3035e254c0e0855b0d4e181c6878135039a171416886c705ee3a5404f81c700be044c02c8539192201e4006804916be29345aa921701623f343c140498ed212a4326800d08da0db4073843500920dd40b28be30252292a03cc00d13fe27f450189bd09320ffc22e92a680b3003432b835309523bec9f3846d225a023c7798681035e254c0e08d0f026a17140e682d10b5e3a5404f81c700b20d24078807901ce4cac043910f01aa01041f9823913fe27f44fd8a031f123e3470c4239801a1b1c17b836d169a2e3c5aa41c18b960d3c0e041cd89521ab43418fe6838f1a0425480970d5a1a0c4a98fe71df5017e9f3808f00bd0706236895309b61a0c30e82ef177e3f5202fc1af00be00347798b0c80bf4f9c04786570226017c4c281af8d023bcc76b828f151216ec17785971c7d06a63be8b0e831300340088b0a82d30b7c169897a829f26f40068926828b176c66b85e119a5023e089846d0a2e023c32c811309961da416591cf1c5e1a8434d8275003211b42548435099201649138f2b1c063c841dc8145029e370c326414f8992479a0a2c4a9055e1c8c1019246811f196426584c900b2044c2368769011e0abc28b82cb244e3cac22b924706b22fd426784cd08da12a482887af0782444421a869901e6382a047c08f099241bc23681130a2e3cac3b484a907161932047c46d02261da4254808f0c9a06bc795838a811f023c2d08659099e133402c811308da12a491384571e420d640798d54811f168402c84a9044a051434c808e828b1684089846d095238bc8889227029d023e236811307ea023c32c84cf099a489c22b84931e420d640468e4080b3044c2548058825306245d3411f928e02f6008802c813f1894724404d809a3bcc0b6809f25e2009c0b9819d064e0bdc05e811f13ee39fc05e411f9bf239fc3aa89f113e636a48ea409f82e60134013816d1de6027a05ec8c5047223fc9728904813f26144c5892f259a)))) (q (q (q (ReplayFast.packedGroup 6 0xfe2138089030202dc15780b3004600fc14383cb061e0014059833e811302cc05b842703020b340448023007e0732044c181059a109c06085f10a5e13cc044836d072a07cc00581a50156058c1de8033091a3c4430e86af0ad60b4405e854b18be08dc6514089816e02cc166818f032a0604011813d01120014061815481830eb416680bb016602dc21381810612045c002818f032e0654188802302aa03040c985d103e608e4119929f04d60a8430241938a5e479208bc427059a1fac16684270612045c0c980bb030217440b1829a877b0cbc1d9c03305e10eb616684ea86db109c19a8357078d0c2605980b70aca158c16c42cd859a11ac1844135826a25ea184c0b305ce04ac2ca836d207a0c221b6c595016602dc0c0819500460a841b683c301ea10ea1b6c0b3000a0b9c19fc12b03e10a8615087c51e310b3605b82cd01660b9c2c2867d084e165419f82d907760c2219fc0b305ce161433e8595078a0c260b686d503e10b6683a818100460abc16c42cd85ce13e42138309034a001419f82cd03e10c262468489006e0b6601f83c881fb060412280fd1e310b361e183c5249d04d616d89888197495c16c4045930a015c166801113e2015c019804505be2aa417282cd009a2b7409a87691712032c1b6413580ae0b340268add16824b2c47f404580ae0b340268add075a011409a9005124104d618492cb1d9a40ac84d891f1d122472022c0451552015c09a82cc86db40ac5c2404580ae0b3400889f100ae0b340268add20fa01141b6817312410db683e8ecd02e6247a022c057059a013456e907d06da37ec022902b02e62472022c057059a37ec0268add20fa24845c380451c5d0db602b82cd009a2b7407383ad06da0c245a043ad80ae0b3400889f083d718ec22e9284833b07ac0ce408983d6022200ac6470029045e0f5811681bb07ac06e43ab898200521cdcc9f002906660cc80148733345c00a40cb83d6032a19ac3350029007e00f8014806700cc00a419b8336005214ec1eb053903960f580e48293052400a4095812a005202ec05d00290e5e2488014871707ac94a407f83d601fa067c1eb019d006e0f5801a871307ac34b438583d63b721c1c1eb1f710dde906801486e72f1400a436f83d6445a095c1eb02550a1e143801486b307ac7c3435783d63c0a1aace9300290cfe0f5930886634c8c00a432fa46a0052196c40b00290ca68f78014864b07ac8d4431d83d61d4218ac1eb1011074e0f581d2862307ac692430f83d63e9a186c1eb21310c0e82a801485eb07ac69642ef83d634aa176c1eb1a250bae2c580148443088400a4191832200520d2c1eb0349086610c80148437086c00a4215842a00520c7c18f002906860f581a085cf166400a42e183d616a216cc1eb0b5508be1178014845308a400a419383260052112c22500290b560f582f485a707ac17740a381460052053c0a700290b2e2d0801482973c142508467012e37ec31290e30d060b4c0a586a9007a1a141de8fd305960cfa007c00f00290b4e04b84fb0c5e454a139c3d104e60052055c0ab00290b360bc8b34833b493c06e403b806600ec3198c5a807700cc0ce84f9034234b401d877e833b06743544205997a0814615400f801e19ca165c00f0a3d019e00780668593003c1b94149801e0522162c00f06a90aee007851a856f003c86342b3801e302a158c00f0c15010e0078042855f003c26842ab801e2ee214dc00f07b90a5e0078d28852b003c7d44293801e486a147c00f1e5101a600780688517003c9204285801e45ca13cc00f1ed909de007854084cf003c75f4265801e1d72131c00f1b7109160078e4a847b003c18a4239801e38ca119c00f1ba908b60078d10844f003c67841f3801e136a011c00f004507960f38b98839b003c408411d85ca04720e3c0ff007a4f320e0c08b04de0a320dbc9fb001a24d20d7c1af05e1059666f808a82c3329c1198c6282af00cc0ce82f4829b262c11e892e8297025c6de41238b2e0052087c49708ba1be200ec01d001a1f3a00ec01d109503b60c281810766414400a40db844e1ebc00a401d81b6067400e40db835e00760c2818100390266244908c80e3318c0f98cb0804300cc3a8401d8066301400a4017801e1aa427a84a508e22fc2007c7d3001e12a40a68ffd03ca0cb400e845d009a01c42369111086a181c07380171c2e00843ac925f108d005e00784a9065a01c48888607003a1264008814d1ffa005c0f280db101a201431d934d20721ff41f9838280e30074008814d009a003c0f2832d00e2039c3bf860701321fcc84387ac81330264007832d00e2039c3bf8633029a007402681e508ba45ac3da907d10410266007832d00e2039c3bf86330c0e4fcc00e84990022053402684a91ffa005c0f280db101a052c0764071801e4fcc0a6801d009a079422e84a91ffa005c0388e1700421d644528893108e1f043a5921080e30074008814d009a1fcc73087ac8043053400e804d03ca11740198015001e0e2419690ed22d6024c04c8cb5106d0076007814d1f82217200bc00f095207941c4832d06620cbc90c80271bae144c09185af08ba005c24a801d0e6e12cc2368755086a36a409684570c72008424181370d6a1fa2010c389001e4864013812303ca117400b8495003a12cc3aa8d23036e02bc19783311bae) (ReplayFast.packedGroup 6 0x34cc2ff827104ea0384047809702f6030461184ef000a34cc01786a30bfe09d4070800b00321a6c1088e030452038c07f8469053210d479585391e1208742f981f91fe503fe2a8837f0a121fac1da80fe81c700bc06084ef000a34cc35185ff184609d400c82110452038c00285ff04e2075c15e80c3028d023e351808f276211b409980f104f50236040808c81ff124c264850d27860e72046c08d0451038e00c80e3042203fa107c235046e2f720fdc56b03f5082e1228aa884132f0c1058cb0840b1a8c34d856b0c7d02360468d1a84032934006894a83d311dc304400f894a11c404b8609002e185c00741e185ee1b34550418d840a08241008c3682530c2c09441718c9e20c20aac48d21c208ca095c4730cd2467c13141158352251c293897c80f7025c282401588e201ec5da812b1442063404b84a11e0a18b469f817503c2106408a84c302e205547ce80150ace37120f0c471038f034425d412b88e22ed40c6801d00f6192c04b8681094a0b747cf861723420d641f2800e81431cfc1f0407b82f211c4095820f102a16ec32181e1082e025c0ba842d02de088c7d58213038e028414e81e9014601ec06a41c781861f1c85c81c6841f025c2118691041e18b41648222841f06140c0802101b50786107800d08e2093400e824503c20b8c16f803316210936107800d0d22093454981791109093634582e50066060a111c64b0499083e238820f04ca07840bc89990d22088a132d3a50fc50936216816f1ee63cda111c01d03c2163a107c68b08e205e40c182650b1e09140fec2e312f504ae3258dac80ff1c84472402182ae00cc010807e80130024095407f83e200cc0ab81fd042e00dc68f807f041e009c111855b194203442fa81d103de31145ec824d1909083e01981fd207a13e417083890066006c13383de83fb079c0198157180907e615f865a83eb07e40fa81fd041e303a0facc7d03ea30da142c72112c109ae1358c0484db17ac0da42458e422a7c0198089048a0e0c135c09f207a07c2122c033011216f4019808901b606d40688083061908f622f937f257507362ab848d0b86106c6eb85ed08a20732117c39107ee0bfc058811902b247ac22292d2845b01544094225867637342948e5b0c3a0e540f94221892a4cfa0cac2a5032902562138094838f4c6c0e3421b820a3ada0fdcbab0451074e0c58330836706ec0d941cd858a0ada0e3c1f1044904a605885b9025106d65d6822e834b069c02a805c82e3128404b9121231647346988bad002900a60b880291335065e0068196805300340148ab881d700cc07541a1879a0bbc0fd41978052272a0cac4530c1a09b460e419385960f2a0b4c04310a1057e0b4808482bb2bac008896c827f13bc6a841358d160eca08ccd230eaa1bf439f90c5087a3c6a08bc137093202241688d8080c3018402f40ff819a08a207ec62505e1037e1b184e1074903067918088805f00bc09183b280bf249c0548948805f06bc10d82210112001404b80330d421a74165828d0116473c13784cb0ca63594017811301be115c02493cd1faa0304769837500be32aa06fc131051900be04486a101160a3406f8005038e0e0407f8469005e47f40ef81b515010306091804480b3174c20283ff00b20302077c097137e02a452640c1a3360ffc5a540b789aa07ca054c0a9001a25ac06080b7063e012417840c18232003416880c0816f0bfc006811911620b4422f8103204902a6054800d05a202dc060c109131502de054810b001a025c1688553135d02ce07980228153003404b898301520034168922b130d02a618f858d05e1024639c848d0aad02260ab8005010b03bc4af406d8c2a04d2029c0851305013e0b7801f008a096c027816d1615013e0b6801112f500fe02784b6803f109c01f805305ce02ac06a806d00a60a1c00f8d3880db07542fb4053884e014c2ca806d240218a4223835680db014c0c084270b2a00fc04480cd00da02a427f80b30122099a059c05301520d5c2ca84468153109c0298595007e022403680cd095640741e38099072a02a43579263000a069425f84f30ba21ee2054c181070a0a4c048c52f03261ee2036c4ab05ea068419580992319014e0b6805300c7004400686be80a700fc054806d26c602442138181026a145436a808900a6152c05b8317057a018c2c280b3064a06b411e406380da4d8c03140b78a2231943978578815300fc36a806d026a4d8c0504091814a04fc048406d82da00fc03680a9014a0b5409a828906f102a6213803f01aa074c2fa4089806e00c406a406d8c2a00440068427007e0b54224816f16aa2f8466083d51989014e01f806d014a05b436a80530512022430a837881131b5409a837880a701b4029816d014a16ec33e80638daa027a029c0a9014a060427c83c50776014c2df829b04663e5a029c18101660a3c213808900a60a142fa4053807e109c16c80631f32014a044c42703a217d2036c42700da0bbc253831d079901b62138181007e05b436a80d503a600c40aa84f901660c940e7807700c601b40af80910046129c04483b7048a454478c40898302008c16c80fd0d820aea036c06319ea08b4036815d012100fe2538089007e002c05980b7066a0a1c05583951a72001485c8154816f022401f800b0166109c0d084f30bed02ce27c81a105cd)) (q (ReplayFast.packedGroup 6 0xe11c8efa800300d40b08001006a318c11a816317bd000606e8033016e000449780dd00660004054897a80030374019809700a6003406e803313d2000c00081af08ba0b4462a80e701ba00cc04b87371c321d643a5800d000a38bc25486070c9a3b14074400381ba03aa000c00d01ba00cc587800101ba002a000c0dd005e00cc00180350112025c6588ba118c630a410381df0ab2139c66e814f009e080438187051c3241f409a86db0da61d6402f80010b0215f423684a913a9000e00180cd1785000e0018093006a080c0018093006a0312001c093000a00c498b8081005e01840d191a71a72137405e802b00fa0274001407d80fa3354666809b01a63342001c559005e000c36e86df0e4a1b4c2bf80c9011900ae05e8031000a01840d184dd1a72024c040802f262e031c015809d81a62f22015c07d005e0234015809d0dba1c9419c40c98bba34dc66c40c78126001498b8031010200cc01780611a72003406985f707962f245a740bd8062001403081a3097e34e40498081262e00d405e80c701922f6411d8c611889031e01a8c81005e320c2ee8c790066024c63f85f70796186406f4061806a073c0308c450476031c5ec40bd806a024c0188081005e320c1cf83a7075231fc1be8c7881030014192820880c308c40e78235018e2f4a01ac0d901ae018405e80350102037410a800b180643cc07140d981ae018406e82151505035e01a808101ba085400580d680c303740198061017a0014168811e817b06bc05e85cf0ad61a0414f40d7806a037410a84d6817b06bc340920301ba1b1432a8035010208540178033001606cc2f780e1232617ea01ac0dd035e08540178033012e035c01a8681017a3e7400581890bde03844c240bd81ba06bc06b8005006a310c06c82150112173c0b58205050100d606e803301ae001404b82d10ad602f42a5803500a622c406e81af005e08641688dc717d212541f986870e3900d606e80330069038e06e802f0bde038402240d781ba00cc06b40d981ba0854002931101b1038666d8cd70baa335206ec15705a503660448005038102de04b808102f5023e0fe8b10801f025c0b88c3f001d02060b980fd0101023666685dd1995022e3ca818905f902060408e4908ee00140448ea10cd635fc324808b27f60592045c089000a04cc98b82710501020623b80890102022c3358d7f02660754146408b82e603f2040c0810c4a06ba040c66b0a920074040864903d206bc29f829704ce3f52040c1af08ee19b421890e280d300cc1728026804b00940e2405f938202a4528404f81de017c0a780a9022e234a026c45d247a38dc3aa87590ec211fc383874b0e3e198c3b88322806b0b4400280bd12f5001e38986d7000e25fc24a802712f6262c32282ad05fa1f343e88285009a06a401a898922ca4d2470a87a71162116c6e4897d044203ec2108044809b191422e8fc70ed6433c76284df0eaa36a435b80d90d7500d66fd876901ce0b3c4584007804e25ec4c58645055a0bf40038985009a01a4458814d06e2013c168825d059600d2034c98b004e001c4c2897b0f9e01044be806908f6368c3d38dc9245101a622d8007130a101c013898b0c8a0ab417e9007200216bc2d8892f0a062602026c7cf1312153c9a484970f3a22c4020897c800f009c4c58645055a0bf43e7800713124d24458804110b225f201ac0ab0369009e0198035004e01a201ac03502f2260c4c48497130e06bc0b988b1009a25ac2328033194204741288d9f0a6e251a01ac033006a01a612a898480a31654010403582f200d44c487cf02e6055c19382f71162260c026845f12d6420c918898b0eaa05b4691892f039a4ccc4c040358f9e1212003c42313061f3c2538027084e00d44be8051048e3d14003898b0352112c236863b0e6e24bc5de8f6113010146013897b0b2a0b4c0548335015624bc00f81fa800f02543e782470846009c2ca84a70ae2001c31987690e6e24bc027818a800f009c3e7824713161654213803512fa01441a2834312f6129c2b88423130603740af81a102120ee4497828f1f663cac13c813d031a001c1484051884e108c4c184a7050e33fc1e3819d05a6260417783fb03e900d62348225067614b4975401991660044485400b803a025c019800b011600640bd803500a204b4098843101e603e4795813f1aa610ac0344051835e022c34d802f0d46023201ac1af01161a6c351802f011a025c01981af0016022c00c817b025e075c2878131025a1a6c35184ef003a4cac30e80b303e611e40288d0f266a115c364865a8033002c0d7808b0d361a8c00e80e1006a02041478019037610c421780b7011e3cac1ae8cf28033007400580e1035e022c351869b010200d414784ef00321874218842f1852038c7958a83037a07cc6ad8c4e81c3002c045802f01c210c46148c4f0cc232a40de817c81c3002c0d7808b09de007428780e10376187421881f301c6202c1ae808e81c702dc00540e1800a440c0b38380818b00bc114408b801606bc044808b000a00bc30140c1901e25ea059c0f9016502de0178c29196232a40be839f0cc20e8c3f78cab18c617a4062820e811f30a419b8ca880170224005828c8033354c1bf850d0a1634f2005c4ef000a00740608d330bfe1a8c34d82710016363405b9202801700cc06084ef000a) (ReplayFast.packedGroup 6 0x261c985c300c6044407e80ad0eae3824225838f090e1cd4088849701fa053c2b589430802002404f81e30015030608884970616054406090f8823b101c11641119312003408e402f803e170c0178738804b096c22f82f9020a2eec7e382f309be1e8c3d38de91be237247a090b30f0a12dc1b48024817318940028123009e066c05c81110009066e81e8e9b1a3d05562e190af0336106c2f984ed02a907867a380fc8353077c1038086827b24b4006813c828b06a41728144804f3294013827f1911016602c81ff00f1058e0b1800d134d076e0f3805e8033006409841c384ce397a065c04f042e01c201dc4890aba099c06540338076070c01941d5885603f20e9c14d21823f7a0e7c34f01f906c66bc900b064505ae0b5800d126d036602b8031023900860a88057036203f41fd814f084e03641728020836306c40a741c78eaa1d5c0e2c70707ee02c48388f1b1f160f5a0d8c135095a06bc00e8040825703ec76540eb8a8621443258473036203ac315812b09920aca0a4c8ff038a05244308633041503be2508d3f01dd07161a6813e82c322dc0068160811326a400681708007000c044408b8006022a0e0c00306c1030600180c08033000c00c41bf8006078203fc00300fd0576001815c832f000c0cb4029800600a20dbc003036d06f6001837a80af000c02b41898006062202cc00300b10216001808480db000c0364079800601e20ddc003037d016e001805a836b000c27441b3800620ba023c003008d03de00180f6835f000c39b41a9800621120d3c0030641069600187d88347000c154400b8006002a0d0c0031541067e0019334833b000c8b8419b80061c9a0ccc0031499065600187f8831b000c43d418b80061eea0c1c00315e105fe001883282fb000c5a9417b80062d2a0bcc00315cd05ce0018ab082e3000c5ad416d800624220b5c00313f905960018ae882c7000c5aa41618006241a0afc0031215056600188ee82af000c487415380062b4a0a7c003160d053600188f48293000c4ca4147800622220a2c0031261050600189fe827f000c500413d8006276a09ac00313d104c600188c6825f000c18c412d80062ae2094c00316c1047e0018b12823b000c5884111863a048a033c11100cd046e14190ea822b000c4cd801116c103e600183611301037617f80b107fe16d47e581590e8647ac222848125a502860948483014102f609b84991f96054c2208445202a12c2050c0b10252149421f847f0dfa110c050406f88d201bc7ad40a989123a52031c00312f5014e1fe834b0a4211843a782550b6a1cf4383872d0eea0dac2f183330ade0e6a01fc3130236063c0ef8269056100c600e80a8803f007c018800d131200fc4c087f103ed00fe0018031022e00340b388b101fa007c4c4816f00a611841fd803f0eaa1d64386870700c62614290928b2061018e00180971dae141c4bf896b03b61e12018c00300c625ea00fc003003e05bc029401f8006004419e8003002225ec00f80f9062603744b58031130205fc05d856b001100c6001897b092e03f438790da803f003407c80dd01fa2a1c4c083fb022e03f423090b50eaa1c1c00680f901ba00c41ed897f01b2109c00f831d06de30e2018c34b017a109c4bf83a11d9e093c125803081bb125c07e85af0b8626041fd834b21b61d543ab87071b2a3b3c1f3897f08fe0364213801f0d264d8c2b780dc81f3000c07e8117001a0b5c14282db092e197408e82f7062625ac31e819901b2066c4bf83470802160c0cf922f0eaa1d6428e81150c0e1c346f48bf701f222c208ec0fd001a0b6c24b811f1302436c3aa8707023a03644bf82430741047e001868b0306003416b828505b6066405d841b0a21047624b80fd13020d2c86d87550e0e3e2406c897e822f04340218748821b000c0d440ff85ae371a07ec82901f9005e313801681df119c2508ed5056a078c07740fd80062c1207cc785034a3d02077c4670942071c05b40878006021a021c01d08d6192c021866c81db000c0bd40eb90a216fc2dd826281d3000c4c7801100f100ae0018b49080a101c015405d834e0172072c00300a5038e18d800382f2000a027c04f1ddd038618e80b88003000413640df8002065206ec00103e9036e000830281b300041b940d780020cba069c0010651005e0008016819f000407640c980020eaa063c001073103160008148812b000404a40bd8002092205cc00103e102de000827281530004123409f80020d5204ec00103a5026e00081b4812f000494f409380021aba047c0010d5901a60008cbe80a3000406d403b80023262019c001189100c60008c64804f000464b402180023302001c001000600cc04f836f0411000e0008003004e32840348432801300041bc400380020084255803301ca000c067800904d5000e00080210066166c2c48051063a07c41df83bb1942000401981f1095603940c0808d007600c40478093028a000c02240938076145406681dc811f132c13b850d0a120fa458a408d800212ac133808d0c3e1aaa046c00104ce089c385405f8002301402f4089801a00445aa408187264b4203ec10d004501860008ca080bf000416580ab0281013e00085bc806b00c401a836503de2e6a01ac1ef18f100c60f78c7e805f12347ba402b801a2672005c0b90b1e023a002c0010d51))) (q (q (ReplayFast.packedGroup 6 0x19dc083852b02860ec2009c00d023d000e0da8003002601141e9800d034e17342128d0319a60ff407e40138006015c0ba825502de003409a8015021a06d41e980b10026014c07e4013801a004c799814c802702ac237841d002a043400686fb0e96004c8f981d3010d004e00086572412012c957400580be06da001c423036900060028175009e00040728011003e001402e808700e600ec00b800d032a0234086805b010209140c781392022028c009400181ca004400f800500ba021c039803b002e00340ca8499011a000c1f98427096a06dc3ab93bd07221cd407b8043010209140c781df013e404400080830027004c033405d803e02340728499002e0014027810d08ba12cc3ac874b1f4a3a5c07e851d00ea14041c68b9080b7007c04680e509320044001904701ee36ac02d404f802e007c00680e50022065424c808d0006001402180f70c8a4ef47af81b7008203f200fc01f009e039202dc5b9274d013e1828137000602c4085815b002e00140068fa1263a046402f80fd021a01d4021841f02f9007e00b813700060014006817f00b6126402f81830086043470c87550eae07140bc80970082002200bc01700ad000e00b8057003e03f4006804f00ba01e40b1800302ca02240b5916b09c6117403ec08f022101e6002800d00fa04dc048805b0306126427181110172043403c90ce812337fc04393270586043203ec005001a023403e814101ee411c161810d041a0b0203ec167000901760278005003e03f402e80910e72121c03e8189011a0434006814108ba38640408759048a1d2c9d48ec4811b00340ae813c80fb00146ff808718ce02bc048810d082611d40068137264e05fc02d931d02023b4c328828b05810176027800d02c6000c0b2816b00863b1c936810c809f486407c401f809e017400b807d003e118422d810d00862cd200fc0e5001a054c24c805d06ba007c25987551a463b1c01c4081821a49fc018811080fb0d7400f800d0252060c07b845b1c41007e006801f02290176027805d0312005c359804500fa04f40de8645060e126422d8081003602e4091810d011a06dc20090070b5e435c28e8634811b006c1bb4081827a06f4768811080fb039409b845b1c2e01e62e0875480bb00340b1800302ca116c8b5816a800b00140b78189000b005c002805d00e30054037ced50089017e2dc80a080bb001400b800d00ba044402f88ff02b200640af818b1d9a3b1c0ab8d230eaa05a405680fc80bf044400b800d00be2cd40c6805b02823b349c68ec70252091437d81bb1bd20664075821b01f9017e08880171bf21d646f4805700be068473f405f88be127c006813d032a3b449c580f7048a07340dd816902d60784043405d8172015a002c05f035e017c02e801b021a005c006813d027e06f40988123000a421a02fc00d026a0174252801b021a005c006813700be2b740ac832d01a6040c33a8409033a33dc0c1405f80ba005c1828ed5021a0034022814906810176088849f021a005c0068057009e06bc00c8177027a06f422f81051bd6091431e8df9210e039c3aa87590c0e1c343a58de91f6e3d0428e805500760a9c13080599ca60ae402e8086809f005c01bced500ad00ae0c781de802f00dc01581b3001a016407e805f00e2043400a806f002e40340ab401782160054823800d08c6417c02786fd0e0237a439f87a9203e1d3c6c8812d02e2051c00b862d275a1064088915301ce00f407a849f024e049414a92c080df005423384a1095a174c0068195026203dc0a58d9102221e840cb835b0cee1cd46ca862d275a021c963821f22a600f407a818f02d60ccc20c82950bfa01bc3c78081018901c602c80fd036618f401b80391d8e1bec3a58e1080df174c00681b7034602dc20183ae80bf05d40154059905a00aa027c6fb0f463b1c6c880f6806f05bc01540058c0e0012015c1890366003401b8039060a013c07284991bda00d473f80fd1d8e348c3aa82211c3212d470b816102f6069408683f3005611641a7806f0c96115c1a9807c809f06cc01c8305001a00740728ded1cfe03f4020814c8077006c006814500c100e60068134806f06cc01b81bd01ee36443d38dc9007208840db4039801a06f46c887a71b9237e40988499095e03f40ca8040806f06cc01b900d060a003409481471bda39fc07e804102ad00de006900d025205f47638db5044100d61ff85b5016202f200dc07100b2006c1e080fd019a03440f3803500c1006e02c801b006e14c429a852d1a3e076c18a403780b2006c276803700be00e4046903c807300dc0ed8058806f00ec01b80388077016400d84ed04ce0604027403989520e2a00dc05900e20344066807907820f0c01c84f718960d4400d8469095200ec1c5407980e2033403080d103de0e1c07e805900f20294065836503ce31ea065c1e718ed0296066806103de079203cc0cd00c207bc068838701fa01e41b1836903ce2e5203cc0cd01a2079c5cb407181c2016610480710952032c0528078805700ac8918058806f00dc027408f8172043203cc2ed011d017e0c0818500bd00ae07e802b080601e2060c49701fd002607e8111015a1d543838009022203e42e980b10742008403140098182047c00484d90186033c0aa40098b86018c08880fd015a1d546918151091a002405781bf228d) (ReplayFast.packedGroup 6 0x12a404e4005800a003200bc085001a00040728007003e0302009c04703aa003400080e5000e009c07c801900121ccc0d585b9002e008c3d38dc92576044401480128033001c00080e5004e03e400c80af001a000c0088121017e094c00791b30b5e0ba400b82e70052026474a402780020034001801101ca001c0908027005e0112013c1cf0032003400080e5000e00243998027002e3c7c2d780230f4e372495d811100524072013c0af001a001c00080e508be125425987551a0e02ec0074019801a001c00080e508be006407c81cf07de0fac2d785c3072600243998017092a12cc3aa8da9004731d496a807c804302e40884019800200340018011000e039409080ed0032009406a80ab002e06ac7ee80088033003400c80048027006c0558040800300dc000825b00c5001e0038012803f1d240218732802b003400a8003079e004200ac01500123b5402b801d007604447828419084a03e40ec8016800f001c0ba800100c6000c00880270002018c002801f000e009401a819102ea000403180030022039400e846d1d9603cc0b3800f0042005c253802301f2037402b842701ad008e208829501a9008600381750002018c001801108da059c0078ecb01e6007c01280350322021408980e5003a08bc07c80490012038c8ef81ad004602d406a841b0042113c02b404985fe01240889185022d007e01a800100c61d240038025014605d400080630006004400e801f03ba06b423680b31d95007e0ba80e5000e00940558017092a028c000806300060044089801d0a3a07442a2801f021a10042c187550eb240dc383846d0c72110c31d93951d964784333800901f202cc0618487030d00d60038025010a05d4000806300060044072801d03ae06a40d6851d006a02ac05380a3002e008c06f8607008e151400f810d04fa160a023c0010e92018a01ac00100c6001c01280c7013603542f58748804f11b40954025806a0182003c007001b0004031400780e6001600681c88007000c156800500261da404280070b1a37ec312808b04de059c0978026800f001400980e5021a0d7c0b3800e800b000c0728749017200c408680250011000e00180e50222002c002800700261d2495d823d0eaa039c3868043021a04ec30382a704c20192022c0bf001d001e0728111000a000c005803501f6059c00790e9021a010c3168057072e097c0434005801245943d4800d25c6001a001c04502ce004c072810508be1d241b88009008600c408681110c7a4aec11e8005000649fc09d87550eb2039c02a80850c0e1c343a58de9054e3a5c130851d00b1011600780e5008a0424004404581ca48ac08692d70026042c17d80430b1a015c0888497204e06c46f1845b0c0e15cc00b8029039500ce01981c28083006c0c9403b890a052a01cc01b01b500d600d806c8067006c165402d8036048a014c33b01f9008620a80fc803f151c07e401980ee03f200bc71d029d004e37a814c80231bdc0a9400f8eee04d2004c747023d001695d845f020a3b82001c2db00c100060068001000a04d2000c00301ca003c00486b309c60c2c088801b0002043470c875507da410402285af02460d9a000c00909c6044435980010022044c007864f01720114227876d01f9002600f8499003203f422d84b30eb21cb4009801700020044006846d0f0203ec896810d1d960d24004811d00ad007e00980110002007c021801901fa116c00b802101ce002c62a402188ee044c099807300ae0964043401f802e002c00c80fd08b6315407380010026195c00b80110226003423680f11922021c004837f00650066009800f0002004408984750cae3b4a00bc01300020124008c01100060392008c0471cfe08fc37140038006003c23384a5083212ea001c0ef0222000c006801702ea00440b9816d27a24e24086830b002a05c2008c175002e0444256921900ae006400a801102190066088800d005a0b8c014885300fd005e00280388023003404293d10299003e00181c0800b05bc0c44003802e0044006800300ae00d409a4003800603940028019001e003400881348033174c006868b01b1003e05881370ba6000400681110012406c08680211c320fdc3aa8f8b0e5100160068005002e00440078019001203da007c0170932001407e90db0eaa36a438383fb0b724bfc1f3847f047e046a002c017001e044405c810d003218ec00284990b720fdc8d6823f25bd001600880050036025200cc0030172043400d800d022a04a407b849908ba04dc70b87550eae071404a817c801f000c006849f001e0454094814701ee04dc05886e302ae01040be83f7038e12d2007c00f002f000c072400f8cee16e4001800d0022138c3d28195001e010419d8dcd00320a1c303840c801f003407481b68007005c088800f021a000c41680fd1daa06e402b4017802e021c01d8259003d00ee76a8017010e09640224017802e01bc00fc4a50036034c02b401780360f4c00085d3002e1a0403d806b1dae0bac0cf85cb1b1a14541638f04802f005c001800d02ea05bc0ab86eb01ed005e006816f00be04d2007c0030722127400080710b6a0fe400b842901fa3ebc39d87350aee0964043801f144e044400e800e803f00540094017801a00548b1811100e216d41e985d30b9a000c1fc8069023e15cc1fc8391093a)) (q (ReplayFast.packedGroup 3 0x1c290903101ce4a22005c01f021a0004072800b0062002431d84a9005a006c0068005002600741808f61019207ac07c860708360aac049400b803e0434003800d0032021400080030022039409081110016030405f810f0c1e003c1208009009a00bc07c401f8032005c0104019800a0004006800300220064086854504ad0066000800d000a001c072845f0032044424b92310eb21d2c6f4801f0c0e008c02a81ed01ce094c1cb4023800e0004072845f0032044491887551b52003409080bf001e00140018011004a00fc1158008803f3d9c1518d610a3a0154012802a8033001400d818f007200b402880830c66) (ReplayFast.packedGroup 2 0x1c090800101ca003400180110026002c02b92290eb21d2c002810d1c2202fc31d800f1dfa02a40044005800a044400a8016800b00140098001001a000c008801d00320434327846b1bf6438c3128d09215600f42b085330065006600080e50026002c02b92290eb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27953 : (runProg 6 (evenMask 217) (s27953,get4 s27953 0) p27953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h28 h29 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u42 := (R u106 Z2155 106)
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
  have good : Claims4 f s27953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4237,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1106 24),Z5273,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2060,Z7398,Z2060,Z2060⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z225 65),Z4575,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1315,Z5473,Z1315,Z1315⟩,⟨(R u45 Z2310 45),(R (R Z7626 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z512,(R (R Z5009 u29 29) u93 93),Z512,Z512⟩,⟨(R u23 Z1581 23),Z5701,(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u49 Z2576 49),Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,Z5867,Z1879,Z1879⟩,Z2759,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z5316 u29 29) u93 93),Z1139,Z1139⟩,⟨(R u72 Z2088 72),(R (R Z7445 u28 28) u92 92),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u106 Z2982 106)⟩,⟨⟨(R Z273 u8 8),Z4706,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1353,(R (R Z5599 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R (R Z7740 u28 28) u64 64) u92 92) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3202⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u24 Z1627 24),(R (R Z5727 u29 29) u93 93),(R u24 Z1627 24),(R u24 Z1627 24)⟩,Z2645,Z3620⟩,⟨⟨Z932,(R Z5165 u78 78),Z932,Z932⟩,⟨Z1953,(R (R (R (R Z6847 u28 28) u64 64) u92 92) u128 128),Z1953,Z1953⟩,Z2780,Z3882⟩⟩,⟨⟨⟨Z87,Z4506,Z87,Z87⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z5368 u29 29) u93 93),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u43 Z2214 43),(R (R Z7491 u28 28) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u72 Z380 72),Z4924,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1403,Z5627,Z1403,Z1403⟩,⟨(R u113 Z2507 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5072 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u106 Z1772 106),(R (R Z5749 u29 29) u93 93),(R u106 Z1772 106),(R u106 Z1772 106)⟩,Z2670,Z3686⟩,⟨⟨(R u24 Z995 24),Z5206,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1986,(R (R Z6997 u28 28) u92 92),Z1986,Z1986⟩,Z2819,Z4120⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4538 u29 29) u93 93),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R u43 Z2250 43),(R (R Z7593 u28 28) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4979,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1537,(R (R Z5661 u29 29) u93 93),Z1537,Z1537⟩,(R u49 Z2525 49),Z3432⟩,⟨⟨(R u80 Z756 80),(R Z5117 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1847,Z5782,Z1847,Z1847⟩,(R u113 Z2714 113),Z3764⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5251,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2022 u47 47),(R (R Z7144 u64 64) u128 128),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u24 Z2859 24),(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1110 24),Z5281,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2075 u8 8),(R (R Z7410 u64 64) u128 128),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2950⟩,⟨⟨(R u65 Z232 65),Z4586,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1325,Z5483,Z1325,Z1325⟩,⟨(R u109 Z2316 109),(R (R Z7689 u28 28) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z530 43),Z5014,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1591,(R (R Z5710 u29 29) u93 93),Z1591,Z1591⟩,(R u113 Z2602 113),Z3560⟩,⟨⟨Z883,(R (R (R Z5146 u29 29) u78 78) u93 93),Z883,Z883⟩,⟨Z1887,Z5871,Z1887,Z1887⟩,Z2768,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),Z5347,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2093 72),(R (R (R (R Z7452 u28 28) u64 64) u92 92) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u72 Z286 72),(R Z4905 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1358,(R (R Z5604 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R (R Z7753 u28 28) u64 64) u92 92) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5058 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5731 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2651,Z3641⟩,⟨⟨(R u23 Z941 23),(R Z5177 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1962,(R (R Z6877 u64 64) u128 128),Z1962,Z1962⟩,Z2784,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4513 u29 29) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1163 23),(R (R Z5372 u29 29) u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7522 u28 28) u92 92),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u72 Z386 72),Z4933,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1409 u92 92),Z5646,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z5078 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1784,Z5753,Z1784,Z1784⟩,Z2674,Z3719⟩,⟨⟨(R u24 Z1002 24),(R (R Z5236 u29 29) u93 93),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1991,(R (R Z7021 u64 64) u128 128),Z1991,Z1991⟩,(R Z2835 u87 87),(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z4544 u29 29) u93 93),Z176,Z176⟩,⟨Z1284,Z5449,Z1284,Z1284⟩,⟨(R u107 (R u106 Z2270 106) 107),Z7599,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z460,Z4988,Z460,Z460⟩,⟨Z1558,Z5665,Z1558,Z1558⟩,(R u49 Z2530 49),Z3437⟩,⟨⟨(R u80 Z809 80),(R Z5126 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1856,Z5787,Z1856,Z1856⟩,(R u113 Z2725 113),Z3774⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5258 u29 29) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z2043 u111 111),Z7193,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2872,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4270 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5291,Z1114,Z1114⟩,⟨(R u72 Z2079 72),Z7418,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2961⟩,⟨⟨Z244,Z4618,Z244,Z244⟩,⟨Z1339,Z5502,Z1339,Z1339⟩,⟨(R u109 Z2327 109),Z7703,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u107 Z547 107),Z5027,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,(R (R Z5715 u29 29) u93 93),Z1608,Z1608⟩,(R u113 Z2612 113),Z3578⟩,⟨⟨Z921,(R Z5150 u78 78),Z921,Z921⟩,⟨(R u45 Z1892 45),(R (R Z6796 u28 28) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2772,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4472 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5351,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u106 Z2201 106),Z7459,(R u106 Z2201 106),(R u106 Z2201 106)⟩,Z2990⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1372,Z5610,Z1372,Z1372⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R (R Z7765 u28 28) u64 64) u92 92) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u80 Z604 80),(R Z5063 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5736 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2662,Z3660⟩,⟨⟨(R Z983 u87 87),(R Z5187 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1967,(R (R Z6945 u64 64) u128 128),Z1967,Z1967⟩,Z2795,Z4064⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4518 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),Z5380,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u107 Z2238 107),(R (R Z7538 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4941 u29 29) u93 93),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1519,Z5652,Z1519,Z1519⟩,⟨(R u113 Z2515 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩,⟨⟨Z724,(R Z5087 u78 78),Z724,Z724⟩,⟨(R u107 Z1818 107),Z5765,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2678,Z3739⟩,⟨⟨Z1019,Z5243,Z1019,Z1019⟩,⟨Z1995,Z7086,Z1995,Z1995⟩,(R Z2839 u87 87),(R (R (R Z4147 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨Z181,(R (R Z4552 u29 29) u93 93),Z181,Z181⟩,⟨(R Z1302 u93 93),(R (R Z5455 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2274 107),(R (R Z7604 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z488,Z5000,Z488,Z488⟩,⟨(R (R Z1568 u78 78) u93 93),Z5671,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u113 Z2551 113),Z3455⟩,⟨⟨(R u80 Z813 80),(R Z5130 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1862,Z5812,Z1862,Z1862⟩,Z2742,Z3817⟩,⟨⟨(R u24 Z1098 24),(R (R Z5264 u29 29) u93 93),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2048 u111 111),Z7246,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2889 u88 88),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4328 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z5308,Z1129,Z1129⟩,⟨(R u72 Z2084 72),Z7435,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u106 Z2975 106)⟩,⟨⟨Z267,Z4695,Z267,Z267⟩,⟨Z1343,Z5593,Z1343,Z1343⟩,⟨(R u45 Z2333 45),(R (R Z7736 u28 28) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3189⟩,⟨⟨(R u107 Z556 107),Z5039,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u93 93),(R (R Z5721 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2617 113),Z3615⟩,⟨⟨Z926,(R Z5155 u78 78),Z926,Z926⟩,⟨(R u109 Z1930 109),Z6813,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2776,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z5363 u29 29) u93 93),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (R Z7478 u64 64) u128 128),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,Z2999⟩,⟨⟨(R u72 Z333 72),(R Z4917 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1384 u28 28),Z5616,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u80 Z2479 80),Z7772,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u45 Z625 45),(R Z5068 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1756 u42 42),(R (R Z5745 u29 29) u93 93),(R Z1756 u42 42),(R Z1756 u42 42)⟩,Z2666,Z3680⟩,⟨⟨(R Z988 u87 87),(R Z5192 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1976,Z6967,Z1976,Z1976⟩,(R u23 Z2807 23),(R (R Z4080 u29 29) u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z4528 u29 29) u93 93),Z161,Z161⟩,⟨(R u24 (R u23 Z1208 23) 24),Z5411,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨Z2242,(R (R Z7560 u64 64) u128 128),Z2242,Z2242⟩,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z420 1),(R (R Z4955 u29 29) u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1533,(R (R Z5656 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u113 Z2519 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3351⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5098 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1830 107),Z5771,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2688 49),Z3760⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5247 u29 29) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2017 u47 47),(R (R Z7106 u64 64) u128 128),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u24 Z2847 24),(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z187,Z4562,Z187,Z187⟩,⟨Z1307,(R (R Z5460 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u106 Z500 106),(R (R Z5004 u29 29) u93 93),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u23 Z1577 23),Z5686,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2555 113),Z3462⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5137 u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1867,Z5843,Z1867,Z1867⟩,Z2751,Z3830⟩,⟨⟨Z1102,Z5268,Z1102,Z1102⟩,⟨Z2052,(R (R (R (R Z7256 u28 28) u64 64) u92 92) u128 128),Z2052,Z2052⟩,(R u49 Z2902 49),Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4239,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1107 24),Z5274,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2061,(R (R Z7401 u28 28) u92 92),Z2061,Z2061⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z226 65),Z4576,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5474,Z1316,Z1316⟩,⟨(R u45 Z2311 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z519 43),(R (R Z5010 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,Z5707,Z1582,Z1582⟩,(R u49 Z2578 49),Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z5868,Z1884,Z1884⟩,Z2762,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4426 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨Z2089,(R (R Z7448 u28 28) u92 92),Z2089,Z2089⟩,Z2983⟩,⟨⟨(R u72 Z276 72),Z4708,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1354 u92 92),(R (R Z5600 u29 29) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2357 109),(R (R Z7745 u28 28) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3203⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5054,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5728 u29 29) u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2646,Z3633⟩,⟨⟨Z933,(R Z5167 u78 78),Z933,Z933⟩,⟨Z1955,(R (R Z6855 u64 64) u128 128),Z1955,Z1955⟩,Z2781,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4508,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R Z5369 u29 29) u93 93),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u43 Z2222 43),Z7492,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4925,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1404,Z5643,Z1404,Z1404⟩,⟨(R u113 Z2508 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3255⟩,⟨⟨Z679,(R Z5075 u78 78),Z679,Z679⟩,⟨(R u106 Z1774 106),(R (R Z5750 u29 29) u93 93),(R u106 Z1774 106),(R u106 Z1774 106)⟩,Z2671,Z3688⟩,⟨⟨(R u24 Z996 24),Z5207,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1988,(R (R (R (R Z7000 u28 28) u64 64) u92 92) u128 128),Z1988,Z1988⟩,Z2821,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4539 u29 29) u93 93),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1257,Z5440,Z1257,Z1257⟩,⟨(R u43 Z2251 43),(R (R (R (R Z7596 u28 28) u64 64) u92 92) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z4980 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1538,(R (R Z5662 u29 29) u93 93),Z1538,Z1538⟩,(R u49 Z2526 49),Z3433⟩,⟨⟨(R u80 Z758 80),(R Z5119 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1849,Z5783,Z1849,Z1849⟩,(R u113 Z2718 113),Z3765⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5253,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2028,(R (R Z7162 u64 64) u128 128),Z2028,Z2028⟩,(R Z2861 u64 64),(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4250,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1111 24),Z5283,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2076,(R (R Z7413 u28 28) u92 92),Z2076,Z2076⟩,Z2953⟩,⟨⟨(R u65 Z233 65),Z4588,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1326,Z5489,Z1326,Z1326⟩,⟨(R u109 Z2317 109),(R (R Z7694 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3158⟩,⟨⟨(R u43 Z531 43),Z5016,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1592 23),(R (R Z5712 u29 29) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2603 113),Z3561⟩,⟨⟨Z901,(R (R (R Z5147 u29 29) u78 78) u93 93),Z901,Z901⟩,⟨Z1888,Z5872,Z1888,Z1888⟩,Z2769,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z5348,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2094 72),Z7455,(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2987⟩,⟨⟨(R u72 Z289 72),(R Z4906 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1359 u92 92),(R (R Z5605 u29 29) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2363 109),(R (R (R (R Z7758 u28 28) u64 64) u92 92) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5060 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5733 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2659,Z3649⟩,⟨⟨(R u23 Z954 23),(R Z5183 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1964,Z6933,Z1964,Z1964⟩,Z2785,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4514 u29 29) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1164 23),Z5375,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2228 107),(R (R Z7526 u28 28) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4935,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1410 u92 92),Z5648,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z5083 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u43 Z1789 43),Z5761,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2675,Z3722⟩,⟨⟨Z1005,Z5237,Z1005,Z1005⟩,⟨Z1992,(R (R Z7026 u64 64) u128 128),Z1992,Z1992⟩,(R Z2836 u87 87),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4546 u29 29) u93 93),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1290,Z5451,Z1290,Z1290⟩,⟨(R u107 (R u106 Z2271 106) 107),Z7600,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z470,Z4990,Z470,Z470⟩,⟨Z1560,Z5667,Z1560,Z1560⟩,(R u49 Z2532 49),Z3439⟩,⟨⟨(R u80 Z810 80),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1858,Z5788,Z1858,Z1858⟩,(R u113 Z2726 113),Z3794⟩,⟨⟨Z1095,(R (R Z5259 u29 29) u93 93),Z1095,Z1095⟩,⟨(R Z2044 u111 111),Z7200,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2878,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4272 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,Z5294,Z1115,Z1115⟩,⟨Z2081,Z7419,Z2081,Z2081⟩,Z2964⟩,⟨⟨Z247,Z4620,Z247,Z247⟩,⟨Z1340,Z5507,Z1340,Z1340⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7704 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u107 Z548 107),Z5028,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1617,(R (R Z5716 u29 29) u93 93),Z1617,Z1617⟩,(R u113 Z2613 113),Z3579⟩,⟨⟨Z922,(R Z5152 u78 78),Z922,Z922⟩,⟨(R u109 Z1918 109),Z6809,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2773,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4474,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z5352 u29 29) u93 93),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R (R Z7460 u64 64) u128 128),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u72 Z328 72),(R Z4911 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1381 u28 28),Z5612,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R (R Z7767 u28 28) u64 64) u92 92) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3211⟩,⟨⟨(R Z615 u92 92),(R Z5064 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1731,(R (R Z5737 u29 29) u93 93),Z1731,Z1731⟩,Z2663,Z3671⟩,⟨⟨(R Z984 u87 87),(R Z5189 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1969,Z6946,Z1969,Z1969⟩,(R u23 Z2796 23),Z4070⟩⟩,⟨⟨⟨Z139,(R (R Z4520 u29 29) u93 93),Z139,Z139⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5402,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u107 Z2239 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4942,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1530,(R (R Z5653 u29 29) u93 93),Z1530,Z1530⟩,⟨(R u113 Z2516 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5090 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u107 Z1819 107),Z5767,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2679,Z3756⟩,⟨⟨Z1025,Z5244,Z1025,Z1025⟩,⟨Z1996,(R (R Z7094 u64 64) u128 128),Z1996,Z1996⟩,Z2840,(R (R (R Z4148 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4556,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1304,(R (R Z5456 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u107 Z2276 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u106 Z489 106),Z5001,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5678,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u113 Z2552 113),Z3456⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5131 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1863,Z5828,Z1863,Z1863⟩,Z2748,Z3823⟩,⟨⟨(R u24 Z1099 24),(R (R Z5265 u29 29) u93 93),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2049,(R (R Z7248 u28 28) u92 92),Z2049,Z2049⟩,(R (R Z2890 u88 88) u128 128),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1130,Z5309,Z1130,Z1130⟩,⟨(R u72 Z2085 72),Z7442,(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2976⟩,⟨⟨(R Z269 u8 8),Z4701,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1350,Z5596,Z1350,Z1350⟩,⟨(R u45 Z2337 45),(R (R Z7737 u28 28) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3191⟩,⟨⟨(R u107 Z557 107),Z5050,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5722 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2626,Z3616⟩,⟨⟨Z927,(R Z5156 u78 78),Z927,Z927⟩,⟨(R u109 Z1931 109),(R (R Z6817 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2777,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4494,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R Z5364 u29 29) u93 93),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R Z7482 u64 64) u128 128),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u72 Z335 72),(R Z4918 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1385 u28 28),Z5621,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7781 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u45 Z627 45),(R Z5069 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u106 Z1768 106),(R (R Z5746 u29 29) u93 93),(R u106 Z1768 106),(R u106 Z1768 106)⟩,Z2667,Z3682⟩,⟨⟨Z989,(R (R Z5197 u29 29) u93 93),Z989,Z989⟩,⟨Z1979,Z6968,Z1979,Z1979⟩,Z2815,Z4082⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4534 u29 29) u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5413,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2247 43),(R (R Z7578 u28 28) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3047⟩,⟨⟨(R u65 Z434 65),Z4961,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,(R (R Z5658 u29 29) u93 93),Z1534,Z1534⟩,⟨(R u113 Z2521 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3357⟩,⟨⟨(R Z750 u47 47),(R Z5099 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,(R u113 Z2708 113),Z3761⟩,⟨⟨(R Z1038 u88 88),Z5248,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2018 u47 47),(R (R Z7129 u28 28) u92 92),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u24 Z2850 24),(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z191,Z4570,Z191,Z191⟩,⟨Z1312,(R (R Z5461 u29 29) u93 93),Z1312,Z1312⟩,⟨(R u45 Z2300 45),Z7618,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u106 Z501 106),(R (R Z5005 u29 29) u93 93),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1578,Z5691,Z1578,Z1578⟩,(R u113 Z2556 113),Z3463⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1875,Z5846,Z1875,Z1875⟩,Z2754,Z3831⟩,⟨⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z2054,Z7263,Z2054,Z2054⟩,(R u113 Z2921 113),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),Z5275,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2063,Z7402,Z2063,Z2063⟩,(R Z2942 u105 105)⟩,⟨⟨(R u65 Z227 65),Z4582,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z5476,Z1317,Z1317⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7631 u64 64) u128 128),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z522 43),(R (R Z5011 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1589 23),(R (R Z5708 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2579 49),Z3496⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,Z5869,Z1885,Z1885⟩,Z2763,Z3859⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4428 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),(R (R Z5341 u29 29) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2090 72),(R (R Z7449 u28 28) u92 92),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u72 Z277 72),Z4720,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1355 u92 92),(R (R Z5601 u29 29) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z7746 u28 28) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3204⟩,⟨⟨(R Z587 u16 16),Z5056,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u80 Z1654 80),(R (R Z5729 u29 29) u93 93),(R u80 Z1654 80),(R u80 Z1654 80)⟩,Z2647,Z3635⟩,⟨⟨Z934,(R Z5171 u78 78),Z934,Z934⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,Z2782,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1160 23),(R (R Z5370 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2223 43),(R (R Z7500 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u72 Z383 72),(R (R Z4926 u29 29) u93 93),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1407 u92 92),Z5644,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2509 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z688,(R Z5076 u78 78),Z688,Z688⟩,⟨(R u106 Z1775 106),(R (R Z5751 u29 29) u93 93),(R u106 Z1775 106),(R u106 Z1775 106)⟩,Z2672,Z3690⟩,⟨⟨Z999,(R (R Z5211 u29 29) u93 93),Z999,Z999⟩,⟨Z1989,Z7005,Z1989,Z1989⟩,Z2827,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4540 u29 29) u93 93),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1279 u29 29),Z5442,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2252 43),Z7597,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z455 u105 105),Z4981,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1539,Z5663,Z1539,Z1539⟩,(R u49 Z2527 49),Z3434⟩,⟨⟨(R Z776 u111 111),(R Z5122 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1850,Z5784,Z1850,Z1850⟩,(R u113 Z2719 113),Z3771⟩,⟨⟨(R Z1091 u87 87),Z5256,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2032,Z7191,Z2032,Z2032⟩,Z2867,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4252,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,Z5284,Z1112,Z1112⟩,⟨Z2077,Z7414,Z2077,Z2077⟩,Z2957⟩,⟨⟨(R u65 Z237 65),Z4604,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1327,Z5499,Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R (R Z7695 u28 28) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z542 107),Z5018,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1604,(R (R Z5713 u29 29) u93 93),Z1604,Z1604⟩,(R u113 Z2604 113),Z3572⟩,⟨⟨Z906,(R Z5148 u78 78),Z906,Z906⟩,⟨Z1889,(R (R Z6754 u28 28) u92 92),Z1889,Z1889⟩,Z2770,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4466,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,Z5349,Z1146,Z1146⟩,⟨(R u72 Z2095 72),Z7456,(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R u106 Z2988 106)⟩,⟨⟨(R Z298 u78 78),(R Z4908 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,(R (R Z5606 u29 29) u93 93),Z1360,Z1360⟩,⟨Z2435,(R (R Z7761 u28 28) u92 92),Z2435,Z2435⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 Z592 80),(R Z5061 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5734 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2660,Z3654⟩,⟨⟨Z970,(R Z5185 u78 78),Z970,Z970⟩,⟨Z1965,Z6937,Z1965,Z1965⟩,Z2786,Z4056⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4515 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1167 23),Z5377,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2229 107),(R (R Z7529 u28 28) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4936,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1411 u92 92),Z5649,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z695 u16 16),(R Z5084 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1807,Z5763,Z1807,Z1807⟩,Z2676,Z3733⟩,⟨⟨(R u24 Z1008 24),Z5239,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1993,(R (R Z7033 u64 64) u128 128),Z1993,Z1993⟩,(R Z2837 u87 87),(R (R (R Z4145 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4548 u29 29) u93 93),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1296,Z5453,Z1296,Z1296⟩,⟨(R u107 (R u106 Z2272 106) 107),Z7601,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z471,(R (R Z4991 u29 29) u93 93),Z471,Z471⟩,⟨Z1563,Z5669,Z1563,Z1563⟩,(R u113 Z2549 113),Z3451⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5128 u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1859,Z5791,Z1859,Z1859⟩,Z2731,Z3799⟩,⟨⟨(R u24 Z1096 24),(R (R Z5260 u29 29) u93 93),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2046 u111 111),(R (R Z7238 u28 28) u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2887 u128 128),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1126,Z5305,Z1126,Z1126⟩,⟨(R u72 Z2082 72),(R (R Z7422 u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z2971 u42 42)⟩,⟨⟨Z256,Z4632,Z256,Z256⟩,⟨Z1341,(R (R Z5587 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u45 Z2331 45),(R (R Z7732 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨(R u107 Z551 107),Z5033,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5718 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u113 Z2614 113),Z3613⟩,⟨⟨Z923,(R Z5153 u78 78),Z923,Z923⟩,⟨(R u109 Z1924 109),Z6811,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2774,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4476,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5361,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u106 (R Z2203 u105 105) 106),Z7474,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u72 Z330 72),(R Z4912 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1382 u28 28),Z5613,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R (R Z7768 u28 28) u64 64) u92 92) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z618,(R Z5065 u78 78),Z618,Z618⟩,⟨Z1754,(R (R Z5743 u29 29) u93 93),Z1754,Z1754⟩,Z2664,Z3672⟩,⟨⟨(R Z985 u87 87),(R Z5190 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1973,(R (R Z6961 u28 28) u92 92),Z1973,Z1973⟩,(R u23 Z2797 23),Z4076⟩⟩,⟨⟨⟨Z141,(R (R Z4524 u29 29) u93 93),Z141,Z141⟩,⟨(R u24 (R u23 Z1205 23) 24),Z5408,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2240 107),Z7552,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4950,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1531,(R (R Z5654 u29 29) u93 93),Z1531,Z1531⟩,⟨(R u113 Z2517 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3337⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u107 Z1827 107),Z5769,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2680,Z3758⟩,⟨⟨Z1031,Z5245,Z1031,Z1031⟩,⟨Z2006,(R (R Z7097 u28 28) u92 92),Z2006,Z2006⟩,(R u24 Z2844 24),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4558,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1305 u93 93),(R (R Z5457 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2277 107),Z7612,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3105⟩,⟨⟨(R u106 Z495 106),(R (R Z5002 u29 29) u93 93),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5679,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u113 Z2553 113),Z3458⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5133 u78 78),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1864,Z5830,Z1864,Z1864⟩,Z2749,Z3826⟩,⟨⟨Z1100,(R (R Z5266 u29 29) u93 93),Z1100,Z1100⟩,⟨Z2050,(R (R Z7249 u28 28) u92 92),Z2050,Z2050⟩,(R (R Z2891 u88 88) u128 128),(R (R Z4210 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,Z5310,Z1131,Z1131⟩,⟨Z2086,(R (R Z7443 u64 64) u128 128),Z2086,Z2086⟩,(R u106 Z2978 106)⟩,⟨⟨(R Z270 u8 8),Z4703,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1351,Z5597,Z1351,Z1351⟩,⟨(R u45 Z2338 45),(R (R Z7738 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3193⟩,⟨⟨(R u107 Z558 107),Z5051,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5723 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2628,Z3618⟩,⟨⟨Z930,(R Z5157 u78 78),Z930,Z930⟩,⟨Z1939,(R (R Z6843 u28 28) u92 92),Z1939,Z1939⟩,Z2778,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R (R Z5365 u29 29) u93 93),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u43 Z2212 43),(R (R Z7485 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z341,(R Z4919 u78 78),Z341,Z341⟩,⟨Z1397,Z5623,Z1397,Z1397⟩,⟨(R u49 Z2505 49),Z7783,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u109 Z657 109),(R Z5070 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R (R Z5747 u29 29) u93 93),Z1770,Z1770⟩,Z2668,Z3683⟩,⟨⟨(R u24 Z990 24),Z5198,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1981,(R (R Z6970 u64 64) u128 128),Z1981,Z1981⟩,Z2816,Z4084⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4536 u29 29) u93 93),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 Z1216 24),Z5417,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u43 Z2248 43),(R (R Z7588 u28 28) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3052⟩,⟨⟨(R u65 Z437 65),Z4963,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,(R (R Z5659 u29 29) u93 93),Z1535,Z1535⟩,Z2522,Z3375⟩,⟨⟨(R u80 Z751 80),(R Z5101 u78 78),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1837,Z5779,Z1837,Z1837⟩,(R u113 Z2712 113),Z3762⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5249,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2020 u47 47),(R (R Z7134 u28 28) u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u24 Z2853 24),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1313,(R (R Z5462 u29 29) u93 93),Z1313,Z1313⟩,⟨(R u45 Z2301 45),Z7619,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u106 Z505 106),(R (R Z5007 u29 29) u93 93),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1579,Z5692,Z1579,Z1579⟩,(R u113 Z2557 113),Z3464⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,Z5864,Z1876,Z1876⟩,Z2756,Z3843⟩,⟨⟨Z1104,Z5270,Z1104,Z1104⟩,⟨Z2055,(R (R Z7264 u64 64) u128 128),Z2055,Z2055⟩,(R u113 Z2924 113),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1109 24),Z5276,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2066,Z7405,Z2066,Z2066⟩,Z2946⟩,⟨⟨(R u65 Z231 65),Z4584,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1324,Z5481,Z1324,Z1324⟩,⟨(R u109 Z2315 109),(R (R Z7688 u28 28) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z525 43),Z5013,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1590 23),(R (R Z5709 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2591 49),Z3559⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z5870,Z1886,Z1886⟩,Z2764,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5342,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2091 72),(R (R Z7451 u28 28) u92 92),(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2985⟩,⟨⟨(R u72 Z285 72),(R Z4904 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1356 u92 92),(R (R Z5603 u29 29) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R (R Z7747 u28 28) u64 64) u92 92) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5057 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5730 u29 29) u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,Z2648,Z3637⟩,⟨⟨Z936,(R Z5173 u78 78),Z936,Z936⟩,⟨Z1959,(R (R Z6873 u64 64) u128 128),Z1959,Z1959⟩,Z2783,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1161 23),(R (R Z5371 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2224 43),(R (R Z7512 u28 28) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4927,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1408 u92 92),Z5645,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2510 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5077 u29 29) u78 78) u93 93),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1780,(R (R Z5752 u29 29) u93 93),Z1780,Z1780⟩,Z2673,Z3716⟩,⟨⟨(R u24 Z1001 24),Z5235,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1990,(R (R Z7008 u64 64) u128 128),Z1990,Z1990⟩,Z2830,(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z4542 u29 29) u93 93),Z175,Z175⟩,⟨Z1283,(R (R Z5443 u29 29) u93 93),Z1283,Z1283⟩,⟨(R u107 (R u106 Z2269 106) 107),Z7598,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z459,Z4986,Z459,Z459⟩,⟨Z1556,Z5664,Z1556,Z1556⟩,(R u49 Z2529 49),Z3436⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5123 u78 78),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,(R u113 Z2720 113),Z3773⟩,⟨⟨(R Z1093 u93 93),Z5257,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2038,(R (R Z7192 u28 28) u92 92),Z2038,Z2038⟩,Z2869,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,Z5288,Z1113,Z1113⟩,⟨Z2078,Z7417,Z2078,Z2078⟩,Z2959⟩,⟨⟨(R u65 Z239 65),Z4616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1338,Z5500,Z1338,Z1338⟩,⟨(R u109 Z2326 109),(R (R (R (R Z7696 u28 28) u64 64) u92 92) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z545 107),Z5020,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1605,(R (R Z5714 u29 29) u93 93),Z1605,Z1605⟩,(R u113 Z2605 113),Z3575⟩,⟨⟨Z920,(R Z5149 u78 78),Z920,Z920⟩,⟨Z1890,(R (R Z6792 u64 64) u128 128),Z1890,Z1890⟩,Z2771,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4470 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),Z5350,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2197 106),Z7457,(R u106 Z2197 106),(R u106 Z2197 106)⟩,(R u106 Z2989 106)⟩,⟨⟨Z300,(R Z4909 u78 78),Z300,Z300⟩,⟨Z1371,(R (R Z5607 u29 29) u93 93),Z1371,Z1371⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R (R Z7762 u28 28) u64 64) u92 92) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3209⟩,⟨⟨(R u80 Z602 80),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5735 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2661,Z3656⟩,⟨⟨Z971,(R Z5186 u78 78),Z971,Z971⟩,⟨Z1966,Z6942,Z1966,Z1966⟩,Z2787,Z4062⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4516 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1168 23),Z5378,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7530 u28 28) u64 64) u92 92) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u72 Z392 72),Z4939,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1412,Z5651,Z1412,Z1412⟩,⟨(R u113 Z2514 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3324⟩,⟨⟨(R Z697 u16 16),(R Z5086 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1815 107),Z5764,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2677,Z3735⟩,⟨⟨Z1018,Z5242,Z1018,Z1018⟩,⟨Z1994,Z7069,Z1994,Z1994⟩,(R Z2838 u87 87),(R (R (R Z4146 u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4550 u29 29) u93 93),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1301 u93 93),(R (R Z5454 u29 29) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2273 107),Z7602,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z476,Z4992,Z476,Z476⟩,⟨(R (R Z1566 u78 78) u93 93),Z5670,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u113 Z2550 113),Z3452⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5129 u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1861,Z5810,Z1861,Z1861⟩,Z2734,Z3810⟩,⟨⟨(R u24 Z1097 24),(R (R Z5263 u29 29) u93 93),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R Z2047 u111 111),Z7239,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2888 u88 88) u128 128),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4326 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z5306,Z1127,Z1127⟩,⟨Z2083,(R (R Z7434 u28 28) u92 92),Z2083,Z2083⟩,Z2973⟩,⟨⟨Z265,Z4693,Z265,Z265⟩,⟨Z1342,Z5588,Z1342,Z1342⟩,⟨(R u45 Z2332 45),(R (R Z7733 u28 28) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5034,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5720 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u113 Z2616 113),Z3614⟩,⟨⟨Z924,(R Z5154 u78 78),Z924,Z924⟩,⟨(R u109 Z1925 109),Z6812,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2775,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4484,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5362,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u106 (R Z2204 u105 105) 106),Z7475,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,Z2994⟩,⟨⟨(R u72 Z331 72),(R Z4913 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1383 u28 28),Z5615,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7770,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z5066 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1755 u42 42),(R (R Z5744 u29 29) u93 93),(R Z1755 u42 42),(R Z1755 u42 42)⟩,Z2665,Z3675⟩,⟨⟨Z986,(R Z5191 u78 78),Z986,Z986⟩,⟨Z1975,Z6962,Z1975,Z1975⟩,(R u23 Z2805 23),(R (R Z4078 u29 29) u93 93)⟩⟩,⟨⟨⟨Z150,(R (R Z4526 u29 29) u93 93),Z150,Z150⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5410,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7556 u64 64) u128 128),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u1 Z414 1),Z4954,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1532,(R (R Z5655 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u113 Z2518 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3339⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5097 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1828 107),Z5770,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2687 49),Z3759⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5246,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2008,Z7098,Z2008,Z2008⟩,Z2846,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4560,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1306 u93 93),(R (R Z5459 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2278 107),Z7613,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z499,(R (R Z5003 u29 29) u93 93),Z499,Z499⟩,⟨Z1572,Z5682,Z1572,Z1572⟩,(R u113 Z2554 113),Z3460⟩,⟨⟨(R u80 Z822 80),(R Z5136 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1866,Z5831,Z1866,Z1866⟩,Z2750,Z3829⟩,⟨⟨Z1101,(R (R Z5267 u29 29) u93 93),Z1101,Z1101⟩,⟨Z2051,(R (R Z7255 u28 28) u92 92),Z2051,Z2051⟩,(R (R Z2892 u88 88) u128 128),(R (R Z4212 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4422,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z5312,Z1138,Z1138⟩,⟨Z2087,(R (R Z7444 u28 28) u92 92),Z2087,Z2087⟩,Z2979⟩,⟨⟨(R Z271 u8 8),Z4704,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1352,(R (R Z5598 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u45 Z2339 45),(R (R Z7739 u28 28) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3201⟩,⟨⟨Z559,Z5052,Z559,Z559⟩,⟨Z1625,(R (R Z5724 u29 29) u93 93),Z1625,Z1625⟩,Z2633,Z3619⟩,⟨⟨Z931,(R Z5164 u78 78),Z931,Z931⟩,⟨Z1943,(R (R Z6846 u28 28) u92 92),Z1943,Z1943⟩,Z2779,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R Z5366 u29 29) u93 93),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u43 Z2213 43),(R (R Z7488 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z352 u87 87),(R Z4920 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1399,Z5624,Z1399,Z1399⟩,⟨(R u113 Z2506 113),Z7784,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3248⟩,⟨⟨(R u109 Z659 109),(R Z5071 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u106 Z1771 106),(R (R Z5748 u29 29) u93 93),(R u106 Z1771 106),(R u106 Z1771 106)⟩,Z2669,Z3684⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨Z1985,(R (R Z6992 u28 28) u92 92),Z1985,Z1985⟩,Z2818,Z4104⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4537 u29 29) u93 93),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1219 24),(R (R Z5432 u29 29) u93 93),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u43 Z2249 43),(R (R Z7589 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4965,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,(R (R Z5660 u29 29) u93 93),Z1536,Z1536⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R u80 Z753 80),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1843,Z5780,Z1843,Z1843⟩,(R u113 Z2713 113),Z3763⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5250,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2021 u47 47),(R (R (R (R Z7136 u28 28) u64 64) u92 92) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u24 Z2856 24),(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4573,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1314,(R (R Z5463 u29 29) u93 93),Z1314,Z1314⟩,⟨(R u45 Z2309 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z506 u78 78),(R (R Z5008 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u23 Z1580 23),Z5700,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2558 113),Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,Z5866,Z1877,Z1877⟩,Z2757,Z3847⟩,⟨⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z2057,(R (R Z7282 u64 64) u128 128),Z2057,Z2057⟩,(R u113 Z2928 113),Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27953 ok27953)
