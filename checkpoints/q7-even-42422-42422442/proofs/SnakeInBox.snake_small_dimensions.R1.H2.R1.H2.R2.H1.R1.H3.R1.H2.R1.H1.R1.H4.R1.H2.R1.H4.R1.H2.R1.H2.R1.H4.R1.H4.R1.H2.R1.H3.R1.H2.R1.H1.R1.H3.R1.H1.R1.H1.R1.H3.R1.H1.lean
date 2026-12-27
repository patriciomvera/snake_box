import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1098976173398360114) (lf 57349)) (node (lf 1384489) (lf 131956429054048) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404162) (lf 9371873823335123632168) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 1044957720908464176) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (node (lf 846773498378748044) (lf 1116976278525280280) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912858267791) (lf 139654083887150) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324303) (lf 7674728314962298044424) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 82814444134824463330082835) (lf 878307491057238046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322663) (lf 954865381221548060) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 7822284278442500816950) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 7674701296663068655630) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478020865789331144716) (lf 1966275) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823350956079) (lf 7822257243650597011486) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827023) (lf 1080980472223924296) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8560081973902582349860) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3457353) (lf 8707718990081450033212) (lf 1597579)) (node (lf 57727112224777) (lf 1116976278524887064) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 14227767342) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 6936615357632695353352) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80396297311661228071944203) (lf 3506559) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 25841409253391) (lf 900806791724777500) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 123157785346106) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796814) (lf 846764700271607820) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 116558434312338) (lf 819747502097350696) (lf 116558434312338) (lf 116558434312338)) (node (lf 66524279021593) (lf 113254932774940) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 9150449853951027707962) (lf 16711885013) (lf 16711885013)) (node (lf 136905574121688) (lf 936830091722686484) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 105014032031887) (lf 1116999922186387510) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117047) (lf 9150512888952648220702) (lf 140200686117047) (lf 140200686117047)) (node (lf 843843) (lf 9371954912317672259668) (lf 843843) (lf 843843)) (node (lf 3375385) (lf 6936741474914936373286) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957412) (lf 837753097467314200) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119311039013001) (lf 131953878057006) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052579047833768) (lf 747672308692598792) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9463480452) (lf 107212584878104) (lf 9463480452) (lf 9463480452)) (node (lf 1369129474381430824) (lf 102258474074140) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 679955) (lf 16107765832) (lf 679955) (lf 679955)) (node (lf 8892402629997261095088) (lf 8560136003903971360780) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159239) (lf 107215269134382) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 92369580261406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 9371900854828492554298) (lf 614427) (lf 614427)) (node (lf 16443613405) (lf 801734202898137130) (lf 16443613405) (lf 16443613405))) (node (node (lf 303139) (lf 954868685058244672) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 131952669999144) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 882782498349154316) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 8560136018197622521894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 12685025451) (lf 16107372568) (lf 12685025451) (lf 12685025451)) (node (lf 44535388872717) (lf 113254932774958) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 6936777487219280986120) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457229) (lf 107215269134364) (lf 3288457229) (lf 3288457229)) (node (lf 1089971177395601554) (lf 14227767324) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 136353669906516) (lf 729159) (lf 729159)) (node (lf 16712114405) (lf 6567806580245934718990) (lf 16712114405) (lf 16712114405))) (node (node (lf 972865490711134344) (lf 12886237248) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1423172670715281436) (lf 105563719991326) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9224371956932425629850) (lf 9150512907644345892928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678942) (lf 1062952876890751036) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 113262784528460) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 864783492532666408) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1044957720103157796) (lf 15638241445) (lf 15638241445)) (node (lf 3178801) (lf 8707709972986590625834) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 8707718984583891894322) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 136355549307000) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 1080987067146305576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1044957721713770556) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111943) (lf 3178869) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877562298508) (lf 8265096191712208519192) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405532684431) (lf 12214435894) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503516619794991923246) (lf 8781587002582412951560) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 954870333990141982) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 927847081589604380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 9371846809433940754486) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 792721505279934484) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038557708) (lf 17046986878) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823216705591) (lf 7600923336363444011038) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 9372062992111659581512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 8707664933691781955620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3440973) (lf 8781532987974186729532) (lf 1089541)) (node (lf 57728185999369) (lf 1080950782188306456) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 17046683694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 8559955857719852957704) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3342721) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 1116979577059786780) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 109964048269376) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 1044923083876270092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 900827139132686376) (lf 1237015) (lf 1237015)) (node (lf 11511308769138242289688) (lf 139646433067036) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101272217) (lf 8265042167208377647162) (lf 15101272217) (lf 15101272217)) (node (lf 8255332411) (lf 747687708834709540) (lf 8255332411) (lf 8255332411))) (node (node (lf 8191210140627843104910) (lf 900827140340645946) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866527) (lf 9371900839435329765406) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 1117024664016584800) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 8560081975002093977638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915941000) (lf 954846689523777560) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560226109437932765320) (lf 927847081589604398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 6494019600652427411464) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723143) (lf 131954482806808) (lf 5301723143) (lf 5301723143)) (node (lf 132504104607913) (lf 113254932529180) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728659) (lf 14227767372) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 666610813934665742) (lf 1990771) (lf 1990771))) (node (node (lf 10330573011789929414664) (lf 123156241842222) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648923) (lf 9150341752166807830558) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 1144046259230720058) (lf 1810643) (lf 1810643)) (node (lf 137455329968316) (lf 846773497706807344) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1351843) (lf 131954483134528) (lf 1351843) (lf 1351843)) (node (lf 4362575921) (lf 105564391079976) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 950356287928270862) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 801734195918815274) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 11476967565) (lf 8264961083723387158552) (lf 11476967565) (lf 11476967565)) (node (lf 100344237589254090412032012) (lf 1008919572671741998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 200118431989860) (lf 936823494652919816) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 5436219407) (lf 113260637044764) (lf 5436219407) (lf 5436219407)) (node (lf 34638441930803) (lf 17046683676) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 139653010145376) (lf 974871) (lf 974871)) (node (lf 1117027414004498644) (lf 7674638246268285353998) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378259) (lf 1335372) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 116558836432926) (lf 12953559227) (lf 12953559227)) (node (lf 6510321693) (lf 1080987068756918336) (lf 6510321693) (lf 6510321693)) (node (lf 8523817057) (lf 1099005863165591656) (lf 8523817057) (lf 8523817057))) (node (node (lf 88858040197222780681601030) (lf 16107724876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 1080969474959999016) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 950357389318963242) (lf 16443547845) (lf 16443547845)) (node (lf 3227955) (lf 846773490995888176) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 936852081955274808) (lf 1335429)) (node (lf 31338833174537) (lf 1144050657881211000) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 1144046258022760488) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 1071979320820219984) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189349391) (lf 9150593950447406153752) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 16107618358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 6936615359831718608908) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509587) (lf 1116982328389730334) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 1116998268757737500) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 7822347328837284118582) (lf 6510288969) (lf 6510288969)) (node (lf 8121032761) (lf 1044923084413141012) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960982613777399822) (lf 900827140072210486) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638307647519) (lf 1080973872335487006) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764448) (lf 131956428505164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 1044925280483213348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 8707908141265799938108) (lf 4630585349)) (node (lf 97318121824393) (lf 7379454317788934766616) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 1008906378532012078) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 936836692550746120) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 878288798956634136) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585039) (lf 92364077334556) (lf 61027123585039) (lf 61027123585039)) (node (lf 132506252353737) (lf 123158187999296) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 6936741460621285212172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 131954482937896) (lf 3691241495) (lf 3691241495)) (node (lf 67624193466427) (lf 1117009263874179100) (lf 67624193466427) (lf 67624193466427)) (node (lf 9150593986187708924056) (lf 1008908577555447866) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056427) (lf 846766900637040676) (lf 2056427) (lf 2056427))) (node (node (lf 123705863954585) (lf 1008913531397734458) (lf 123705863954585) (lf 123705863954585)) (node (lf 9371810785588751548574) (lf 1144046257351671838) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876131) (lf 950352988990685192) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 8560090982201348735014) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 100065759117336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302231115) (lf 1116998268757737518) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 7674611221371986198536) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 107212987154460) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289668611578869858322) (lf 136347495284764) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762089264516544363790356) (lf 17046683724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 846764700405825550) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 136350381572142) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7010609527555859234970) (lf 864777994169073694) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 1080973874617188416) (lf 1827019) (lf 1827019)) (node (lf 134156258083004) (lf 855781796473192498) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1351717) (lf 927851487487967304) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 123156577386536) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693637) (lf 116008409301012) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 8707664936990316838954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879620749) (lf 9150422813661565763608) (lf 11879620749) (lf 11879620749)) (node (lf 100949364644900102929465414) (lf 1008922871206674478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 200118431940684) (lf 7010609499510527197192) (lf 200118431940684) (lf 200118431940684))) (node (node (lf 5436219401) (lf 16107724828) (lf 5436219401) (lf 5436219401)) (node (lf 93696104703966975552176150) (lf 100060658843676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777863) (lf 7084387493895012302902) (lf 1777863) (lf 1777863)) (node (lf 8523800679) (lf 855761998687174670) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 14228676692) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 139648580960286) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1144046259633373248) (lf 15101305045) (lf 15101305045)) (node (lf 211114689232960) (lf 6936723459416915230756) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 100616656707719) (lf 139651063988300) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336097181701) (lf 8265042157312772997160) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 950367284923760682) (lf 7449944167) (lf 7449944167)) (node (lf 3277113) (lf 7010609521500759752752) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1062953972912341048) (lf 1335431)) (node (lf 26940786647049) (lf 900803493189877784) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 12885426222) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757367775272) (lf 6936606350433440595976) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 900812294652502148) (lf 3416479) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026184060967) (lf 9372062965723380514840) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 109963645616186) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 7231790286609372577804) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981046451145187332) (lf 92369915854888) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 954873077803057180) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 9371954895824997842998) (lf 5973286937) (lf 5973286937)) (node (lf 136905708437736) (lf 792714902036152340) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 105014166282395) (lf 1008913531129298998) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691405495) (lf 1116979577060163614) (lf 106115691405495) (lf 106115691405495)) (node (lf 876645) (lf 1080980472626577486) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 8560136017098110894116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 1080956279746527256) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 102259682132014) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 738665109437841416) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5167489035) (lf 878301993096364056) (lf 5167489035) (lf 5167489035)) (node (lf 35737416622121) (lf 1116985074618007580) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670280) (lf 13422395464) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 855760899175546892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546515) (lf 107214597963822) (lf 10671546515) (lf 10671546515)) (node (lf 67624059232299) (lf 1144037459110920220) (lf 67624059232299) (lf 67624059232299)) (node (lf 761883) (lf 7822347331036307374138) (lf 761883) (lf 761883)) (node (lf 17114816699) (lf 91270202982438) (lf 17114816699) (lf 17114816699))) (node (node (lf 123156108132504) (lf 1144016570873266234) (lf 123156108132504) (lf 123156108132504)) (node (lf 1581121) (lf 900812289283047464) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 87970326142988) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 1044926379994841126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 10201169944) (lf 12550758539) (lf 12550758539)) (node (lf 1053955576127045770) (lf 954873077803057198) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846282987) (lf 7010555456314998652936) (lf 16846282987) (lf 16846282987))) (node (node (lf 113260302033034) (lf 1597468) (lf 113260302033034) (lf 113260302033034)) (node (lf 102816619585683) (lf 12885426204) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 136353267253326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675405039932162148) (lf 6936714440123032567822) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 119307817394313) (lf 12215148598) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224218816401005428890) (lf 1116979577059917854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 131954280857664) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 134151156957240) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1315106069256880132) (lf 1117002666804314147) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115624304800) (lf 7084387486198430908456) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 950352990869733412) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 7010609518202224869418) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677795333) (lf 3244397) (lf 1677795333) (lf 1677795333)) (node (lf 15906250893) (lf 8265042148516679974936) (lf 15906250893) (lf 15906250893)) (node (lf 100949364644899552838074382) (lf 131956428505134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 8707709954294892953608) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225023082331209736) (lf 10940039198) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135802505322675) (lf 1144014369366392860) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 8264979114614571089974) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 7674692289463813898254) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 15033983072) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211759) (lf 9371765731446508404766) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 1117002666804346952) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 6936741473815424745508) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981128999074) (lf 131955624009812) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 1116985074618302504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1062965521945559082) (lf 6912794663) (lf 6912794663)) (node (lf 3195197) (lf 8707709976285125509168) (lf 3195197) (lf 3195197)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 7010609522600271380530) (lf 90119)) (node (lf 26940786663461) (lf 131956429316192) (lf 26940786663461) (lf 26940786663461)) (node (lf 954873085387358340) (lf 1080980470076440616) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 116011093688376) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965000868) (lf 1143997876692156440) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405666967695) (lf 1144050653250650158) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291535) (lf 8560172030501967134728) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 1116994970222805020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 9371810780636921724982) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 8781505941087655018510) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164980977407000588) (lf 16644333688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 1080966175753977886) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 9150539933640156676168) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 801730897383931940) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3539273) (lf 8781505966376422457404) (lf 1335443)) (node (lf 31339370061833) (lf 86871619387416) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 15033172014) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 7674485120582419595272) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 86866519113756) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 16107651130) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374734) (lf 855771899526365196) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954846693886673028) (lf 878301994170105896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511056563710617518104) (lf 123151745384476) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14564368537) (lf 9371810782835944980538) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 1044916484390191124) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 1144021519950659638) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 9371873817837565493278) (lf 140200686117023) (lf 140200686117023)) (node (lf 942187) (lf 1117024663211278420) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 792724797640802342) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 900803493190025240) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 1116994970222805038) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052578913616040) (lf 6936723444023752441864) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 954852741401444376) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 105557411610652) (lf 12953460905) (lf 12953460905)) (node (lf 1745107) (lf 136352864600136) (lf 1745107) (lf 1745107)) (node (lf 1085498367919390896) (lf 8707709956493916209164) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 109964249595950) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 7084306415907579953182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 1080987068354265146) (lf 1007643) (lf 1007643)) (node (lf 16443613373) (lf 846770199171924010) (lf 16443613373) (lf 16443613373))) (node (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 4362592305) (lf 1144006672784932904) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 1062926485121818636) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 8707709970787567370278) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 11879669901) (lf 136349643374616) (lf 11879669901) (lf 11879669901)) (node (lf 59928820162573) (lf 16106749998) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 7674647250169005228040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940877) (lf 109964249595932) (lf 5435940877) (lf 5435940877)) (node (lf 1089973376418857106) (lf 15033171996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 139652204838996) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 6936741461720796839950) (lf 16712114389) (lf 16712114389))) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 173727132655674) (lf 109961766567966) (lf 173727132655674) (lf 173727132655674)) (node (lf 1810525) (lf 1080980471687053376) (lf 1810525) (lf 1810525)) (node (lf 1148555360443547838) (lf 1071960076145508412) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 30239724216359) (lf 116559171977292) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 7600923341861002149928) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 950352991003951142) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 8781496949281563050026) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 9003056040948131495986) (lf 1106053)) (node (lf 31339370061863) (lf 136355549569144) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302198343) (lf 9150593959243499175976) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1062965523153518652) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325701) (lf 3195253) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877964951692) (lf 1080980469002698776) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781650092566125297862) (lf 113261912113206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538449985582) (lf 9002947931467330224136) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 954868679756480540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 954863182198439990) (lf 5973385289) (lf 5973385289)) (node (lf 8121131113) (lf 87970862792724) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 1080969474288910366) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709890896033) (lf 131955220398156) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293449) (lf 846766893926121508) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3457357) (lf 8560226102284798001212) (lf 872488965)) (node (lf 97318121824421) (lf 9371657641756916432920) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 837769590141796398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 87970057486344) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 107215269134371) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 92362064068636) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 12885524544) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 6936714439023520940044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910035) (lf 107213658619944) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 1117005965339246620) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9150485882748046737466) (lf 16711885001) (lf 16711885001)) (node (lf 8255266875) (lf 792723705108496420) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140627843072142) (lf 107214866579514) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551833759) (lf 1080987066475216926) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925349) (lf 1144046261780856928) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 801731996895559718) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 131951596257304) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 954868679756480558) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 765686707202113544) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154370575) (lf 1116982327987077144) (lf 3154370575) (lf 3154370575)) (node (lf 131954281685160) (lf 116553870065692) (lf 131954281685160) (lf 131954281685160)) (node (lf 1744981) (lf 15033172044) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 6936642382528994508814) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 123158389325870) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 10603577374) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 9372062984415078187066) (lf 1810635) (lf 1810635)) (node (lf 137455329837244) (lf 855780696961564720) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1368227) (lf 1116999922857476160) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 11274911784) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 950362884998135822) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 6936777505910978658346) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 15906201765) (lf 7379535382582227583000) (lf 15906201765) (lf 15906201765)) (node (lf 100344827939109294114947084) (lf 131955220398126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194860933196) (lf 1044909887320424456) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3288440841) (lf 116559171977244) (lf 3288440841) (lf 3288440841)) (node (lf 31339772796967) (lf 837769590141796380) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 16644964472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 6936777490517815869454) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 1597516) (lf 1946378251) (lf 1946378251)) (node (lf 1548475) (lf 123155906297886) (lf 1548475) (lf 1548475)) (node (lf 6241820749) (lf 9150593972437638709312) (lf 6241820749) (lf 6241820749)) (node (lf 8523817025) (lf 6494001601647080685604) (lf 8523817025) (lf 8523817025))) (node (node (lf 88859811120685952419553314) (lf 136347495530531) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 9150449844055423057960) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 116009885696042) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 855780690384846896) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1044938474622779448) (lf 1597573)) (node (lf 57728185999399) (lf 83565970948120) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 9372062974519473537064) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004648) (lf 5239505895649074839560) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060971) (lf 9371954879332323426328) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092016033906830) (lf 136351656640566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 7674485122781442850828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 1116999920575774750) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 1144019866924613660) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967257) (lf 8265096208204882935862) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 1062937482922655764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 107214598144054) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216672815) (lf 9150485867354883948574) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714698912) (lf 136355548954700) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375377) (lf 7010609514903689986084) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 8781695117560772362300) (lf 1409392645)) (node (lf 128104984289447) (lf 756688305382555672) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 1116992771199516718) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 1044923083607834632) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 107212584632344) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 954855485616750620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123159329751240) (lf 16107700288) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507191877809) (lf 792710503989641228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671562903) (lf 1116985077504344104) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487979) (lf 1144030862041055260) (lf 33539064487979) (lf 33539064487979)) (node (lf 761939) (lf 131953878204474) (lf 761939) (lf 761939)) (node (lf 2056379) (lf 1044925284241702948) (lf 2056379) (lf 2056379))) (node (node (lf 123708011454623) (lf 131954483085370) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019871287689374) (lf 9372062969021915398174) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925351) (lf 950362884595482632) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 846767993437749286) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380318601250) (lf 102264782405656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302214667) (lf 1144019866924613678) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 8781415865796572561416) (lf 16846266603) (lf 16846266603))) (node (node (lf 86871016292486) (lf 107213658325020) (lf 86871016292486) (lf 86871016292486)) (node (lf 11289920815357227327522) (lf 139646432821276) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762974726248130400632852) (lf 116562057658446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 936836692953399310) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954929301) (lf 136352529055790) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150620029098) (lf 954849988058660894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 9150485886046581620800) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1044932980823097394) (lf 2089087) (lf 2089087))) (node (node (lf 1315073083908046852) (lf 954873085252239432) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 106115691323553) (lf 16107503656) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 950363984912433172) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 846770192461004842) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 15906250917) (lf 1080969473886257176) (lf 15906250917) (lf 15906250917)) (node (lf 100948774286038799349235726) (lf 131955623100462) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177963) (lf 7231970428395444469768) (lf 16175177963) (lf 16175177963))) (node (node (lf 1225023080049508360) (lf 136352529055772) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407757334) (lf 927841584031383580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 7379535399074901999670) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 1044913185855307790) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 15033172003) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244527) (lf 6863008537417445982238) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843421) (lf 9372062987713613070400) (lf 1843421) (lf 1843421)) (node (lf 211114286383168) (lf 7674593222366639472676) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 127005875314855) (lf 954876381639639118) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 1080973873006575656) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 950373881993625642) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 7231970450385677025328) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 7231979464182001549372) (lf 1597575)) (node (lf 57727649128485) (lf 83567984214040) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 13422362670) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 7231754255613330292744) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 61027123601455) (lf 756691601501437980) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465229) (lf 12482871354) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452495) (lf 7674512144379207122956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235077) (lf 107213658374184) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953443865) (lf 131954817695772) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 864793388137316410) (lf 8120901657) (lf 8120901657)) (node (lf 136905708437720) (lf 6936768486617095995412) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521357582479) (lf 131953610481718) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405471) (lf 1144001175227039774) (lf 106115691405471) (lf 106115691405471)) (node (lf 942181) (lf 9150539936938691559502) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 8707709969688055742500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 9150341748868272947224) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 927843783054671918) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063144) (lf 6936714436824497684488) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1946263557) (lf 878304192119652376) (lf 1946263557) (lf 1946263557)) (node (lf 3288719401) (lf 1144006672784883740) (lf 3288719401) (lf 3288719401)) (node (lf 131956429430984) (lf 113263120072776) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789224625) (lf 7010609501709550452748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 102265520603182) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 136355548954652) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 8265096210403906191418) (lf 680011) (lf 680011)) (node (lf 16846315707) (lf 846768000148668454) (lf 16846315707) (lf 16846315707))) (node (node (lf 1008911880453079192) (lf 1144021520219095098) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356260921) (lf 92364077383720) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 122606285062156) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 7010609516003201613862) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 15772115115) (lf 113259898847256) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921869) (lf 131954817695790) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 7674638242969750470664) (lf 16040943819) (lf 16040943819))) (node (node (lf 113260302033030) (lf 100066497314844) (lf 113260302033030) (lf 113260302033030)) (node (lf 133603213631667) (lf 13422362652) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 139651802185806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675405039932047444) (lf 747675607227482126) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 720660063086346376) (lf 12483584058) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 1144001175226794014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 1116998268757835840) (lf 2056395) (lf 2056395)) (node (lf 140204578889919) (lf 882808891795603516) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11342749829) (lf 1117002666804314179) (lf 11342749829) (lf 11342749829)) (node (lf 106115624206496) (lf 8264979106917989695528) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906709733) (lf 1004399484933111844) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 7231970447087142141994) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751668233) (lf 3260781) (lf 2751668233) (lf 2751668233)) (node (lf 12684927117) (lf 9150485864056349065240) (lf 12684927117) (lf 12684927117)) (node (lf 131405666967755) (lf 1117015860944044078) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974509) (lf 8781496930589865377800) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 864793387331960860) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 9150422830154240180278) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 8560136005003482988558) (lf 16712130743) (lf 16712130743))) (node (node (lf 837756402512576650) (lf 1966115) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211743) (lf 7379535385880762466334) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 1144024264971223112) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 792723698129174564) (lf 3227907) (lf 3227907))) (node (node (lf 1035920284480454790) (lf 1117009266760155220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943859833552900) (lf 1144006672785178664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1071972721200316458) (lf 16040927463) (lf 16040927463)) (node (lf 3244349) (lf 8781496952580097933360) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 8560136024794692288562) (lf 155655)) (node (lf 31338833174565) (lf 1117015865977405536) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 9150539916047970631720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 127558314950712) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325703) (lf 3342703) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062946280492531852) (lf 7822347312344609701912) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 113813078204559) (lf 102266795671606) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 8560226073697495678984) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403094675) (lf 107212987531294) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 900825483422728220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 7600959378354602573878) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 7674728318260832927758) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606868) (lf 16644595832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576148527) (lf 9150422816960100646942) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826975) (lf 9371900862525073948744) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 6936777502612443775012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3375437) (lf 7674728343549600366652) (lf 1597587)) (node (lf 57728186064937) (lf 7822131139562495524888) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877828) (lf 1966126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 7010429355525432049672) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403029131) (lf 3178881) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 927828389891653660) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436448841) (lf 136351925076026) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788341966) (lf 882793497290637324) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 116558232961156) (lf 837761900606865448) (lf 116558232961156) (lf 116558232961156)) (node (lf 11511308769138242404392) (lf 16106749980) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101272265) (lf 900822185156345914) (lf 15101272265) (lf 15101272265)) (node (lf 8523833451) (lf 1062930883168108564) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191075032088930599054) (lf 864793393975787578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 1080980469405351966) (lf 105015911309471) (lf 105015911309471)) (node (lf 942115) (lf 1144046260975550548) (lf 942115) (lf 942115)) (node (lf 3424537) (lf 6936768496512700645414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 83567984361496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 1144016568389681198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 954870333587488792) (lf 5301723147) (lf 5301723147)) (node (lf 16174686377) (lf 109955994992668) (lf 16174686377) (lf 16174686377)) (node (lf 1728707) (lf 139651399532616) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 8781496932788888633356) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 31337759285257) (lf 13086851118) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559987) (lf 7822176178857304195102) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 9371954898024021098554) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443482301) (lf 1071950180540858410) (lf 16443482301) (lf 16443482301))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 35738222010417) (lf 100066832859176) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 122606285078542) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 8781496947082539794470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 15906250923) (lf 139648178307096) (lf 15906250923) (lf 15906250923)) (node (lf 51132458639373) (lf 136347495530542) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 846751500763332616) (lf 1941613) (lf 1941613))) (node (node (lf 3288457225) (lf 10939367452) (lf 3288457225) (lf 3288457225)) (node (lf 8929061901273685835922) (lf 1966108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680007) (lf 16107962464) (lf 680007) (lf 680007)) (node (lf 136905641205973) (lf 6936768483318561112078) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 173727132655644) (lf 10603823134) (lf 173727132655644) (lf 173727132655644)) (node (lf 6510321749) (lf 9150539929242110165056) (lf 6510321749) (lf 6510321749)) (node (lf 1148555359906676926) (lf 936856485370658884) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540203047) (lf 116561319460940) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 950362886608748582) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 8560145027595900534826) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 855787287454646328) (lf 1138821)) (node (lf 26940786663433) (lf 139654084190334) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302181895) (lf 9371954888128416448552) (lf 5302181895) (lf 5302181895)) (node (lf 9076870068535266164902) (lf 1062972120223285308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 3228021) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 9150539907251877609496) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 116560447045686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538181550126) (lf 5460875833932270125068) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1008911876090232860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1008906378532192310) (lf 8120901717) (lf 8120901717)) (node (lf 8121131065) (lf 846764700808478740) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960965571011592206) (lf 878304194132918326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705583) (lf 9150449838557864919070) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1117005965339246668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3358987) (lf 855774093315080228) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 8707800054874742849596) (lf 1409359877)) (node (lf 92919941079177) (lf 756688303369289752) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 900819985864507438) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 846764700003172360) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 136352529055779) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585063) (lf 11274616860) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595529) (lf 113262583201856) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 747674507715854348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080579607) (lf 1008913530189774888) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399027) (lf 1008922871206674460) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 9371846811632964010042) (lf 14564270233) (lf 14564270233)) (node (lf 2089211) (lf 801730904363253796) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 954865386523361338) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144299327646) (lf 9371954882630858309662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 1144050660901109880) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 6936777503711955402790) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 1116976278525034520) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769480) (lf 1008911876090232878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 6936741458422261956616) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301854223) (lf 1116999920173121560) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 123151745138716) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1966156) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 747685508603494414) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 16107462702) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911211163) (lf 819741997224280094) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 900825483691229248) (lf 2056413) (lf 2056413)) (node (lf 137454792966332) (lf 1044931881311469616) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 1400995) (lf 1144021520621748288) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 113260972589096) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1004417075643023374) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 7010564482205951082538) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 15906201741) (lf 837753098675372056) (lf 15906201741) (lf 15906201741)) (node (lf 100344827939109294114897932) (lf 1117005965339246638) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 200118431989836) (lf 1062924286098341896) (lf 200118431989836) (lf 200118431989836))) (node (node (lf 5435924489) (lf 116561319460892) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930791) (lf 864791188308672540) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 17047617662) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 7010564466812788293646) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959660571) (lf 13826023502) (lf 3959660571) (lf 3959660571)) (node (lf 1581245) (lf 16107421726) (lf 1581245) (lf 1581245)) (node (lf 6241820701) (lf 9371954901322555981888) (lf 6241820701) (lf 6241820701)) (node (lf 8523620417) (lf 6567788577942053109796) (lf 8523620417) (lf 8523620417))) (node (node (lf 88859811084653856798556166) (lf 136347495530563) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 9371810772940340330536) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 950362886877184042) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 936845484885475376) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1062952873400696888) (lf 1138823)) (node (lf 57727112241161) (lf 10200776728) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 12214255662) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 720652915320127496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994343) (lf 1117024659184746520) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 139650191573046) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 8781289767206029213708) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190509573) (lf 1144003926154002462) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772715033) (lf 109956263641116) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 9150539923744552026166) (lf 6510288921) (lf 6510288921)) (node (lf 136905641238745) (lf 747678905762365460) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572064459407374) (lf 954863187500105782) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 9371846796239801221150) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976446263456) (lf 139654083887180) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408145) (lf 7231970443788607258660) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 8781713131959281877052) (lf 2483134469)) (node (lf 128104447402121) (lf 7600815246673852039192) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 864793387331960878) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 10939990040) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 1008898681950502940) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131955422773448) (lf 136352327729216) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507057856721) (lf 6936768482219049484300) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893319) (lf 1335342) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 131956428505116) (lf 33539064487963) (lf 33539064487963)) (node (lf 761931) (lf 1116994970222952506) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 765703206855852070) (lf 17114816755) (lf 17114816755))) (node (node (lf 123708011454617) (lf 1116994973108994106) (lf 123708011454617) (lf 123708011454617)) (node (lf 1144019871287656606) (lf 11274666024) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990887) (lf 1004406080123928584) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 855775192826708006) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 105563317338136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772278987) (lf 109956263641134) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 792708304966385672) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 1335324) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289920813158002606098) (lf 12214255644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 123159127523406) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1071944681774759950) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520954929289) (lf 139648916504622) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227824150620029082) (lf 1008893184392413214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 927847081589702720) (lf 1728715) (lf 1728715)) (node (lf 8523833455) (lf 103364830920760) (lf 8523833455) (lf 8523833455))) (node (node (lf 1315106069458231330) (lf 1008916280780783688) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115557105825) (lf 136350717116456) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564549) (lf 116009886548010) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 855777391849963562) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677795335) (lf 3178861) (lf 1677795335) (lf 1677795335)) (node (lf 12685025421) (lf 9150449835259330035736) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929465358) (lf 1117009263874179118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941739) (lf 7674692286165279014920) (lf 1941739) (lf 1941739))) (node (node (lf 1225023082331226124) (lf 139651063988252) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015642841255) (lf 954863182198259740) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 7600896327959819272246) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 7010609502809062080526) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550660251) (lf 15033720928) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 8264961087021922041886) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810645) (lf 1008916274136842312) (lf 1810645) (lf 1810645)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 127005875298439) (lf 1117005968225271886) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 1008898681950797864) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 1004417077522071594) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 7674692308155511570480) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 7674701321951836094524) (lf 1204363)) (node (lf 31338833158153) (lf 954846689523630104) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 622638) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 7674476113383164837896) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060943) (lf 86864505847836) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 113262180548666) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 801728703997820940) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83572884127876) (lf 11275624488) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023593) (lf 1117002666804314140) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 8265006138411358617658) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521933528) (lf 846758097833099284) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282391) (lf 131954483052598) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117051) (lf 7822347315643144585246) (lf 140200686117051) (lf 140200686117051)) (node (lf 876647) (lf 9372062995410194464846) (lf 876647) (lf 876647)) (node (lf 3391763) (lf 8781496945983028166692) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 9371702677753190219800) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 954865381221548078) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 8560027915313891016712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167620109) (lf 878307490654584856) (lf 5167620109) (lf 5167620109)) (node (lf 4362477615) (lf 376860) (lf 4362477615) (lf 4362477615)) (node (lf 696403) (lf 116561655005256) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 7231970430594467725324) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546503) (lf 107214866432046) (lf 10671546503) (lf 10671546503)) (node (lf 94902964506261946789871642) (lf 139654083887132) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 679963) (lf 1080980471284400186) (lf 679963) (lf 679963)) (node (lf 16846250171) (lf 1044926383753330726) (lf 16846250171) (lf 16846250171))) (node (node (lf 123158188531870) (lf 900827140743299136) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362592317) (lf 954855485616799784) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 950352989259120652) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 7231970444888118886438) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 116558433779736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 1117002666804314158) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 8560081958509419560968) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 107214597963804) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 837769598262853778) (lf 622620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 123159530176596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 6936723447322287325198) (lf 16712114419) (lf 16712114419))) (node (node (lf 972865490711134356) (lf 13087752250) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1144019866924712000) (lf 1663131) (lf 1663131)) (node (lf 140204578824383) (lf 936852087324147772) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15369314469) (lf 1117002671837872200) (lf 15369314469) (lf 15369314469)) (node (lf 106115489988768) (lf 1080966176425066536) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443580645) (lf 122606552809508) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 7674692304856976687146) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4899151881) (lf 3342701) (lf 4899151881) (lf 4899151881)) (node (lf 15906349221) (lf 9371846792941266337816) (lf 15906349221) (lf 15906349221)) (node (lf 114912858300559) (lf 1144037459110920238) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941733) (lf 7674701293364533772296) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 819744752982736926) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 900822184887795740) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023647) (lf 9371783759039157452854) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 8707709957593427836942) (lf 17114783987) (lf 17114783987))) (node (node (lf 33537051025429) (lf 1966243) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823350956087) (lf 837756397210255390) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 7822347338732888768584) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 6936768495413189017636) (lf 3252619) (lf 3252619))) (node (node (lf 8486322021408760414342) (lf 1117009268907638868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 7822347321140702724136) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 1098994318964588586) (lf 16577798375) (lf 16577798375)) (node (lf 3277117) (lf 855781789896474674) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 8560145031993947045938) (lf 155659)) (node (lf 22542605918217) (lf 1144037463741677664) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9371900844932887904296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1044951124644003900) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877965000844) (lf 9371873814539030609944) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405532717199) (lf 105565330604086) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182190) (lf 8707800026287440527368) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12013707411) (lf 954852741804097566) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 105558217064476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 7822320307239519846454) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 8781587005880947834894) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020038606860) (lf 17046683683) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638576148511) (lf 9371783745845017919518) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 9371954905720602493000) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7010564478907416199204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 8707746011679214305340) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 8264852997332330070040) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 16643981358) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803301) (lf 7674512142180183867400) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3211649) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585067) (lf 954849988058529820) (lf 61027123585067) (lf 61027123585067)) (node (lf 6510223437) (lf 139650460008506) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983758) (lf 936836692819181580) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 116558434312324) (lf 878307491728326696) (lf 116558434312324) (lf 116558434312324)) (node (lf 11511308765289750265880) (lf 136347495530524) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711950553) (lf 7822320309438543102010) (lf 16711950553) (lf 16711950553)) (node (lf 8523833403) (lf 7674728321559367811092) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 878307492936286266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866551) (lf 9150539910550412492830) (lf 140200551866551) (lf 140200551866551)) (node (lf 106994141370981130044981282) (lf 9372062998708729348180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 7674638259462424887334) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957384) (lf 927825091356901400) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 105558217064494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239495) (lf 1008913529116033048) (lf 3154239495) (lf 3154239495)) (node (lf 16174817457) (lf 5100650524) (lf 16174817457) (lf 16174817457)) (node (lf 1990867) (lf 13825065036) (lf 1990867) (lf 1990867)) (node (lf 1085497268139327664) (lf 7674728317161321299980) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10330428896601853558792) (lf 116561319460910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559963) (lf 1080956280149180446) (lf 105016045559963) (lf 105016045559963)) (node (lf 1827037) (lf 1117024661466447930) (lf 1827037) (lf 1827037)) (node (lf 137455329968348) (lf 96767761121328) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 417827) (lf 131954281570368) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 102265856147496) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 950352989393338382) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 6936768498711723900970) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (node (lf 12684976293) (lf 6863008534118911098904) (lf 12684976293) (lf 12684976293)) (node (lf 59928551661581) (lf 954876376337989678) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 882780298319167496) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 5435940873) (lf 13086851100) (lf 5435940873) (lf 5435940873)) (node (lf 1499191) (lf 16643981340) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 136354475212896) (lf 581655) (lf 581655)) (node (lf 16443547861) (lf 7010555459613533536270) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080612379) (lf 13423370312) (lf 2080612379) (lf 2080612379)) (node (lf 12953559227) (lf 113260301500446) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 9371900858127027437632) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 1044942876427747396) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 56628540137479) (lf 123158389325900) (lf 56628540137479) (lf 56628540137479)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 950356289807319082) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 6936777509209513541680) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 882808885621522488) (lf 1204357)) (node (lf 57727649128487) (lf 139654084452478) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 1117024660258488360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1071972722408276028) (lf 1908841) (lf 1908841))) (node (node (lf 756688309476966532) (lf 3277173) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994347) (lf 9371900836136794882072) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297806) (lf 123157516910646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 639588116658765836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074131) (lf 131954482855966) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 131954280759324) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 1144014369366573110) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 882793497827508244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 878307492667850806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 7822320294045380313118) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 1117009263874179148) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 936838887815708708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 8781587031169715273788) (lf 2483101701)) (node (lf 128104447402149) (lf 92369177608216) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 954863182198259758) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 882793497022201864) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 107212584484888) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 864783491727163420) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353743) (lf 116561118134336) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 6936723446222775697420) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 131952670957608) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399019) (lf 131955623100444) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 927843783054819386) (lf 16711884953) (lf 16711884953)) (node (lf 2056435) (lf 90170691354660) (lf 2056435) (lf 2056435))) (node (node (lf 106113677910169) (lf 954870335869190202) (lf 106113677910169) (lf 106113677910169)) (node (lf 1144019871287689398) (lf 1117024659587399710) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876163) (lf 630578720192692232) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 7010564480006927826982) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861259) (lf 1143997876691910680) (lf 58827831861259) (lf 58827831861259)) (node (lf 8560262142083443753096) (lf 131954280759342) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 7010528434717234380808) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 1144021517937393688) (lf 5301985295) (lf 5301985295)) (node (lf 63225610002451) (lf 16106504220) (lf 63225610002451) (lf 63225610002451)) (node (lf 102762974726248130400632900) (lf 16643981388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 765699907113009166) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 16107724846) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 837756396002197534) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 7822320312737077985344) (lf 1810587) (lf 1810587)) (node (lf 1126034063100707004) (lf 1062946279820984368) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1466531) (lf 109964249628744) (lf 1466531) (lf 1466531)) (node (lf 106115691421873) (lf 116559507521576) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852630117) (lf 950352989795991572) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 8560090984400371990570) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 13356032135) (lf 13356032135)) (node (lf 12685025445) (lf 7600896311467144855576) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 1144027563506122798) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933196) (lf 1071931485487300616) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 5436219405) (lf 123158389325852) (lf 5436219405) (lf 5436219405)) (node (lf 93696104730989123407855638) (lf 900819985864507420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827033) (lf 139654620758136) (lf 1827033) (lf 1827033)) (node (lf 8121147447) (lf 846754799298215950) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 14228414548) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 136350046027806) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1117024661869101120) (lf 6241755165) (lf 6241755165)) (node (lf 8120967233) (lf 747687701855387684) (lf 8120967233) (lf 8120967233))) (node (node (lf 88859811120682653817520134) (lf 136352529055820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505183301) (lf 7822320299542938452008) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 950363986388828202) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 1044931877552980016) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1071960072789655608) (lf 1204359)) (node (lf 31339370061861) (lf 819738698689249304) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503843527) (lf 12482723886) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 630578718380752904) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189316623) (lf 1144046256949018648) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 105565599039546) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 720657313635139596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182728842672787832836) (lf 1144021518340046878) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 927851479636181020) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 9371900852629469298742) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 6936723450620822208532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521357615247) (lf 954870335600754742) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 131951999156254) (lf 69823216607263) (lf 69823216607263)) (node (lf 843877) (lf 1144050653250650188) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 7674692301558441803812) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 7822176175558769311768) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 900822184887795758) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 6493992579054663139336) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1946263563) (lf 13087473688) (lf 1946263563) (lf 1946263563)) (node (lf 1450033) (lf 131952669949980) (lf 1450033) (lf 1450033)) (node (lf 131956429430990) (lf 139650862661696) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057856689) (lf 846753699786588172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282175639) (lf 1597486) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 1117015860944044060) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007709) (lf 1144016568389828666) (lf 1007709) (lf 1007709)) (node (lf 17114816747) (lf 801732003874881574) (lf 17114816747) (lf 17114816747))) (node (node (lf 105563922088088) (lf 1116999922454822970) (lf 105563922088088) (lf 105563922088088)) (node (lf 1144019321196298398) (lf 864783491727212584) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892547) (lf 1004417075240370184) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 936839987327336486) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 109961363914776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772246155) (lf 927851479636181038) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 6936768480020026228744) (lf 15906726059) (lf 15906726059))) (node (node (lf 113259295359110) (lf 548892) (lf 113259295359110) (lf 113259295359110)) (node (lf 11289920815357025861650) (lf 12482723868) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 16107814990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 6567779558648170446862) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 139651063988270) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 131951998910494) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 1008911876090331200) (lf 2056403) (lf 2056403)) (node (lf 8523735103) (lf 127554087092280) (lf 8523735103) (lf 8523735103))) (node (node (lf 10773348921001831055364) (lf 131954818703432) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115624304816) (lf 139649252048936) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564517) (lf 10738098232) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1044928579018096682) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4899020807) (lf 3195245) (lf 4899020807) (lf 4899020807)) (node (lf 15906349233) (lf 7822320290746845429784) (lf 15906349233) (lf 15906349233)) (node (lf 100949364644900102929432590) (lf 1144030862041055278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 8560136001704948105224) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225023082331226120) (lf 107212987285534) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015642841239) (lf 1116992771199516700) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 7822257256844736544822) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 7231970431693979353102) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 15033172035) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 9150404802561591132190) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 131954817728584) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 6567806592340562624548) (lf 3187075) (lf 3187075))) (node (node (lf 819747502366670982) (lf 1008922877850550356) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681079912863791333380) (lf 131952670244904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 1044951123436044330) (lf 7449927719) (lf 7449927719)) (node (lf 3178813) (lf 8560136023695180660784) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 8560145037491505184828) (lf 1335435)) (node (lf 57728185999397) (lf 131951596109848) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 13825065006) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 639585917635510280) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743847) (lf 10603446300) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465225) (lf 116560715481146) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374758) (lf 87970325921804) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954846693886673028) (lf 11274838056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023577) (lf 1144024264971190300) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 1080969476167958586) (lf 14564368585) (lf 14564368585)) (node (lf 136905708339416) (lf 882786895388934164) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 105014166282383) (lf 1116992774085738550) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691372703) (lf 1080977170870419486) (lf 106115691372703) (lf 106115691372703)) (node (lf 942183) (lf 9150593983432754987092) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 6567806593440074252326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 10200924184) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668971721) (lf 1008908577555300398) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150634525732254580904) (lf 6494001586253917896712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797112474035109892) (lf 900827138058944536) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362477609) (lf 100059182383132) (lf 4362477609) (lf 4362477609)) (node (lf 942163) (lf 123158724870216) (lf 942163) (lf 942163)) (node (lf 1085498367919587504) (lf 7674692288364302270476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282224791) (lf 105564055535662) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665770) (lf 1144050653250650140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007691) (lf 9150539925943575281722) (lf 1007691) (lf 1007691)) (node (lf 16846332141) (lf 1071947981517602854) (lf 16846332141) (lf 16846332141))) (node (node (lf 123158188531864) (lf 107215269232704) (lf 123158188531864) (lf 123158188531864)) (node (lf 35738356228145) (lf 1008898681950552104) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 950362884863918092) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 7674692302657953431590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 11879669925) (lf 123155503644696) (lf 11879669925) (lf 11879669925)) (node (lf 59928820162629) (lf 1144024264971190318) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 8781442887394336833544) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739465) (lf 107214866432028) (lf 1006739465) (lf 1006739465)) (node (lf 1089973376620322978) (lf 13825064988) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729171) (lf 16107864148) (lf 729171) (lf 729171)) (node (lf 16443662549) (lf 7010510423617259749390) (lf 16443662549) (lf 16443662549))) (node (node (lf 972861642219094152) (lf 12885426211) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026781) (lf 102265185058846) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056347) (lf 7822347334334842257472) (lf 2056347) (lf 2056347)) (node (lf 140204310388927) (lf 1044938478381236284) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026913085091496068) (lf 1144024269602144328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1597507) (lf 9150422822457658785832) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 950362886474530852) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 8560136020396645777450) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899282953) (lf 3162479) (lf 4899282953) (lf 4899282953)) (node (lf 15906152589) (lf 131951596503064) (lf 15906152589) (lf 15906152589)) (node (lf 131405666967751) (lf 136355548954670) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 878301993499017246) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 102259682131996) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 864791189114060854) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 8781496933888400261134) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 1966147) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356146207) (lf 7600896314765679738910) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843423) (lf 1080977173688991816) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 7674638258362913259556) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 1144030866671910996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 1080977171541508136) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 122607358115888) (lf 15638257863) (lf 15638257863)) (node (lf 3326269) (lf 1044932977064607794) (lf 3326269) (lf 3326269)))))))
set_option maxRecDepth 524288 in
private def p33691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166c722806906c202fc72d8e6904ce39d41e2826b045e36dc0ee81db04d2422c43d86c119663a24612829b1cfa223412e85c5069e0e6c30580dd0916152c3a6488d8b6a16ec0ff839904b921ee03486070cba1a940ff887b0b8a0b6c446508b9c3a3a1c1f28e8108ce25aa446c5c10e76009c0bb835490f701a430381ff21161a922cdc0bf1cb639a41338e75078a09ac74381c9111a1a9419590c1052a39f41a58e6306c61fdc3fe87770efe1f9c43d8e8b0b36168c33450c19cd20d840ee826b04ce39d405f81e1048e223432e85fb1cb60f140e48937183217148608e6305d630541cc86ff060943061a582db1cfa0bb460a4e8b83860bac169488d817e396c74482990d8630923fdc8910ff51ea684f8e808f1f068c0694787912221e23a8c8950fcd1d260a786db8f0e1ea21b0c3611cd1173e3a4854d0ea10d861b08e8b0b9e17542f68e808b9f173c2f381c903be430470e80bf1cb61e3c73a83c506c23a2c028804d1d02389c0bf84cd06ca1fec3be888d0e1a1b6a2e7c5ed0b9d42d603785048b9f02fc72d878f1cea0f141b08e8b1d0e42d48608e1d03923a042e78e27009a077a861c5fb0c79421e2fd863a911f220c44745cf88ce00dc1f085cf02fe13341b283fb210e1fea860c1c9009209fc85a81dea14342841b150bf87ca102285ec669058242e443b50b5817e396c2f08e85044a1b1c5e9478f86c23a2c2f68e810baa1e3c2f38e8704f638741338e51216a421632481c5013a119c842478f86c23a2c2f68e810baa0f840e481df04ce09ec13e8029009a394485a8e1d1d0e389c0e2809d0c92119c266825507f61f5c44a880c86c30d843c782671ce942ee03481faa173225c3f150b783ee07e400a85b304b91e3e1b082690bd609ac0e481df1c3a3a1c028804d1d02389c233878e86c317ac05f81c906c242dc72883611d0e192485a81c504f617b470e8e81013a119c2e89085a10a095285bc2870092077a1b0ce510bd6072413e8e7506c20cac1998e632126003c0ef50b59ca202fc72d8643052242d40348e2286c309fc70e827d1cea39440e285eb017e396c0e481df0016013471390b507920d8285ace51017e396c0e48643052607ec3038e8890fb041c84947858f0a21f2859c8950f9d17b60e480510bda077a337c4670cdd1f4e3be87d290cf169c3c28866a1630f9c03584890c0a1062329c6530caa1582857c3c5058142b67288e5b0c860a3c17a8e7ca1570b04854c7cf112a1f820a0c5c5004e07d42e280270e0a05041854253a152094c70e864904fe3a1a854c09d04a1429e3e890a5912e1f62851c0fd05a10d860bf809d06c20944850c88b0fed427e1f280510bda101284ec3e500a217b4203509b87ca01442f68408911722543eb4791800a0b5205fc1c904e609bc138825f1d0e39d470e8e510c92027405f87911d0217b40ef8201045608e41618e451cd23a142f9909b1c4e427409285c907ca132c26a8e8b0e1e1b6c445877910d6185c20d8404a13b071407d81071cc60ccc17582570fb622443f482d0a1370f9470e8e75021a05fc20284090a3e1134280906f157a0a8414f8e311c4639f40cf81b6a13315d426d5097833a06f2843c89110211e461388e1d006e09cc74384670ba20f841378e7504be394405f809d0c9207140e4879103be16b42f58e8b0cde21d443c87770efa1f5c408825707f60cac19984cd1cc6421c713479184e238741398e8708ce1744137825f1ca219240e4822b0472391474285f30f221ddc84ac8750cdd1e467438e1d08ce17441f0809d0c92071473a87d710c6095c2d3832b06661b2473182e3020e389c3c7c17f15b902fe04e8649038a0724007802900a201347408e2707c21744233817f017e1e3c3c887770efa1f5c408825707f60cac19984cd1cc63a2c849c6cf05c542463888e68a11f21e4846c8910f8d422e1d280d2a113174c01c81d8a10f041c17150858cd61f5c44a8874a1070384711508188ce356a73fc1c500b60a840f64e5f8f26396644e87b69ca717943a340d981b2005406d4d8b8d9e1ba26bfcd8b1aee126c6bf4d8b894a127c6c54e4f80b217cc0f64e499c92393c72c82a71cbd393e149828f1cfd39267248e530536393a83fc6390472176c144507d89de13b405580af0ac141ee056865704b916362bf858d0ec2156c2454821910e2082321ce451cb60a3472846418c8616a43205079857a292a82fc57f098614742824e3d841e080c71e443b8b02417a216c43b085a141283bc65d0d4141d61ac844f8e7a1cec2e24173a0aa06b40b980268893113c2788448a0e70f9426a85e9081141c632d86590ac141be296815ea0db215c30dc8991075186630d85970c3141ae2b684d1030641a641e88930f5d419e2b481830b1241963d6889910ad418e2288468a0c3160c282875b0ac1417e2088490a0bb1ce43b2505b8e721b4c17146a58cba0972351c6a50b661a8a82cc14f11431edc44e87a08f7f1c0c1d943538a5e05820b1c7bf10be22820adc16309ea056a1a8c3530abe0d4282bc6490cd1415609c81710359414e2ee8638a0a315f40b39044a09f19d433e85c4a09b05d40d3504b89fe13cc824c08d0895411e4c289830b8941161bd9040a087298c65a831119254106098818ea07f159c2538468a07b02940548560a077041c17050398382075a81bc0470181) (ReplayFast.packedGroup 6 0x1eb2713c5730b21388e3db889d100536de09b8703060d2f1e0b3905110fb0614437c7b7113a1eaa436c5210e35205628a858883af00f40eb47fd8c16182428247fb8cba1a7a3fbc7390fdf1c0c3b145bf8b7e16cc03181fa8fd3176c31d47c78f8e224443c86688fcf42e43e240fb8c0203ea3edc7e305811f6638886128faf02c42b0424d839e09323e7c7fb0f8d1ea6295850485fb14bc0af424f839e1b4417e824f03f91dfe0e7887c8efb1934154809f04a9166630082332175102602d82a1038216640f685970b3a075420487188b3307043e787d1112a225c3e187d903aa166438c458d89e213cc2c6477991061ff23bbc10705bb073c16e47218bf61a7a38cc09f05420952171c1cf05c51b060cf83ac8b4715c426d440991161f0a1dfc00b01a50d864298814851f42cc3e142679116095212bcbc9178e0d7c556425387c213341fc4251839e16cc2dd81ff049f005c172424d802a00740ff85b505c907c6323866883cf147c28240db8d5218f205fc04f20e500ce05f8e5b06c208041338e51038a39a40f880db1cea0f140198e7d065e16841294033817e396c1b08e6901b639d41e281f1040216840f8803304ce39440e281c903ce094c731832b05ea0b7416f80170b6a07fa06dc1f106c2076c0ee8033045e3a1473482671ca2071410080bf1cb609f413d8e871c3a422c32485c9013a421412a8e810fae1ddc3f082c1077e038473e8e311c46427c204819f00d2147c61280db089a122436041f186c200cc1178e851cd2099c7288201017e093c17390ad1cc61c640f88333049a39d413e827b1d0e38742e48251064a1fbc3f887790efe21dc437866b0c32119c20d87a884a30d84019822f21223a120f8c719017e099c12790ad1cc6394417381c503e2168c32482d31d0e1f9c13e87770fee39d20f8c71904ce39440e281f104fa09fc73a8e1d013a428412b41f1817e0d84019822f03e21b1c65141f18e320d84019824f03e207cc05f8267215a394472d82911c460a3c73e81db03ba07241cc89650e4209ec051825120e91c8612782671ca202fc72d828f1cfa0e641b08033045e3a1474385c90e32071470e809d04ae2b643eb877710ea02f43354719817e396c1e58e688c871c6427987208b431f5c3bb87e10581166e3f283b1912221b2127c03304ce394405f8e5b0392093a0bcc17904a305dc013424f85260a447448e230c0e03ee03481fe8067099c05f86431c8a39440e28361040239a401980fb1cc60bac0f587d10ef21f640f3c2671ca2071412987e90666027473a827b1c3903ee0198e6904ce02fc3218e451ca207141b0820101f639f417681eb0fa21de43ec8253065e39d413d827d1c3a3a1c04e864904a903ee0198e6904ce02fc3218e451ca207141b082011cb6079c744864d01f607ac0f68e7f05ce000c71182550fae1f643bb87790fc2220486083b9078a39d47188345033e0ec43a9868681f7099c7288e890c9a07141b08201017e396c3e787d10eee1de43f087d904aa027470e827b01f5079e1b08033017e39a413386431c8a39440e2820103ce0b9c0f587cf0eee1f841b08267017e190c1008e5b07960b020f3c0bf04ce190c72881c503ce094c128824f218d09461b08267017e190c72881c503ce091c2fd8e691cb609543248e8704fa09fc3548e751c3a0f141288267017e190c72d81c901c236dc71141e7817e39a41338643218903ee8578e74806702fc73482670c86391472881c51cb616742d0908305ce0bac0f38e63218e1f5c3ed87770efa1f843bd90c1078a39d413d859b1c3a03ec083809d001200cc71350c784ce39440e281c904a60954195809d05be3874367827b04fe173a860c36104ce02fc3218201218136de60c8db7002e034c1d1839b0d3e16ec16f4db79b6e0b72841c3611c8a02fc73482670c8639440e282011cb6420c001809d03d238743e7827b0eee39d43f090aea1070d84722859d1cd2099c05f86431ca207141008e5b04aa1f5c3ec87770ef21f843e881e900aa016c71190c7210639f2863c25104ce02fc3218e5b182a0f2c60c839f01a5420e1df82c08fef1fdc1b147e984ce39440e2825304aa0ccc3248e7504fa3a1a3c8c7db0fa639fa2cdc0bf1c8a396c0e482dd06ce0d1473e8e69077e0bb464342519cd20d8404d8267017e190c7228e51038a080472d82511cc60bac60a859b1cea09f4743864904aa1f643ed87790efa1f443f481eb03d2167c3c8459b86ba0ccc1e28c1718320e641a8425186c2007413380bf0c86391472881c50402396c0e490c7219239d41e28c1904a20b7417381eb0f9e1ddc3f0908284a3026c13380bf0c8639440e2832b04a21f5c3bb87f70b3543261b0809b003a099c05f86431c8a39440e28201039209f4743864904aa1f643bc87d103d60b9c17682dd068a39f2863c09b04ce02fc3218e51038a167412a90c58fae1ddc3f080bf1cb60f2c1b08201017e43061608e5aa1070d8410080bf215e396a6dbc39d05c222362dd869e8eeb1dd4004487b85360b022cdc32b06d20d8c73a4267817e396c1348e1d04ce02b48414267817e396c1348e1d210602fc72d826b06c2166c722822f1d0a09a48458e6904ce39d41e281db03ba07246db806910f63a243608c2519660a6c73e888d0b6619840ff839f0602037424584f10e3e1c44675488d8392)) (q (ReplayFast.packedGroup 6 0x22a2426c8011109212e4008872902f200440b478b90a61e2a3f8c8830fe11e7e441879e8b4f22542d34775912a1dd2424c89510fd169e43185a6908f21942d3454590a21512422c84f0a89206642585448f3b21342a244eb908e13aa3c6c84909d51e0e42284ea881f206420741018f3a0402050c78d014100263c180088ef71dec00442678c92071482b826710e946ae2f981ef838607ba8d4c131031f15f40c751a78a2a16262bb8588a08b15f482243fd8aea0ff2731c5831cc545a629791689c4f160c713424f8c12093a07dc1cb01f51df60e2877ca177072c85d507b839a41ea6c5c5eb1b15424e0e79092a0bb160c82e505b839e416a352c1cd0d49077e0e481de88030f94200440787ca101a36ac4c70da9042e264810a83fb072c0fe41ff839607fa2c9c57f0b2516462bf85908b1f15fc2c741fb839607ea0fcc1cb03f107de0e581f689bb130c26e44d98986136222cc3e908b1100e1f28402880b0f94202448d8b0212322cac57f0b2910661f3841884bb073412e448f8b02123a245c581091512462c084908927160424947618b061d823b2c5830ec90b960e782e485c3073c17042df839e0b7a81dc1cf20750d4e09b8352835716140d541a58b0a06920d3c585034d06a62c281a88ec7160c3b147678b061d9a893c3a5224d43ae37e90ea8b33072c2cc50558b0a4152880c71b0c8644c437a9100835b16140d651a5882614128d1c18d0a8211ca8d0c12f102b14542bb814f21ee20528cfc52b233b18c438b519b807e023a8ccc5b50c75465e09782f287fb130c37383fc9cc71c0473151958dce1b7c86651938e5a1fba8c8c673221d463e2fe863ea31b160420885048feb1fd43dc4433886614128c5c3a5027e0c1a8c4c36f06a9204637b871e8f0f19ac3c38810905b217c41651878c1e1b5c32150758816418c2139075104d461609b815ea3071b5c38d518182664132871d0e3028d45fe0d89090a2fb15f4096818ea2f715b408990e4a2f304340ae51778e621cbc2e2481f9126207a268c4bd0226439483484d0a28b4514321517581020c6c8b851738b8a38c437a8716a2db19dc8b6480ba2b60f323dac80b0f6945c62b68113028e4384872516f8ae6457a8b6c6730b8945ae2b9910ca26b0c3c89a51698df61c7a8b3c0bd1d4d1fbe2c283ab0fdd206e0a8881aa2cb03d411180f2a2c712f42685161817a061a8afc57f036e16428aec56d20e7044c839515b8f5a20128acc651221d455e1ae8184a2ab102c214515382a21e4a892c56f2249426629090989cfb15b473e51518a5e1c6a8a7c71f0bfe14128a6c6f70e35452e3dd87ed05e51e0600488530f0145262ed85c4a28f04b40a551458d52173a8a1c07b029d41062be839520811fde2c187f6a1df15f41c89040905f1044877479b90161e6a3cbc7a50f2d054644e882e828f05442718146a2830e4c894513f8ae644462bf81b1222114de2a18537030944f63d28806a133130c84c513b894215a42bb845122721e4c3cc889d110e20bc42d847309c2162289cc0bd093603d289bc6110a2e01fc205849f085144d615c8379079944ce27a85030e3544c637c861d0e2d135e28287170c6210621fec3fd09ad44be15d81e31f4544ae2e7912b0e3542663719098a20f143c883512d9f86118c757512b8cee19cc87a512983c60bca21dc4ad08751f7e44387dea24f161409f81750359449605e8182a2471b5c2e743058dbe1712181c3030a060c12890c70321a1447e09b852302b944762a6854f06a942462c29090a23715fc88851198906036288bc5830e5a1c0c1d08762a22b14b40ae47f591321fd2889c4bd07da133a3f5c89d0fd5444629485909087227442184eaa21f1bf438085c4a21b15fc25885250b1d227e44f8835910e20d2885c07d029d442605e807d1c2d441e089814aa20b15fc713504d8b0a0ea482651038df61c6a880c62721fe1712879c36921e543fe33987310e8d43ee2c290faa1fb14442548588a1f70e6c82645a38986168a3e0c80b0f8143e62af874a8fdb224c3f650f790b21e9644987a4a1eb1be437a85c4a1e71ccc3a550f1817a146403e840b1b5e053c27587a1113a210a877c697091543262c183a3034e157c3b147b7a1921eda876c7370e6a1712875c4c70e6a1b52874c2a91ff5136e26184daa1cf130c26b485d90be2172872c16d06be0612871c18521c31eb43d150df82ce04b443e818ea1bb22840a54099825a420a04bc0970016026286dc72d21b315cc3a54e5b8c4e396a06dc5fb0bb6036a86bc6991c61433e37b85830dba1b8439690cea1ab044c73ec4bd1cf9434e37b90d18b061cb43b150cf8ec2433634786930b89432e297815ca193227442a50c78b0a0e7c09f81a69ca314bc72850c58b0a06c4713508b8afe422a839c50f097a41ca860c6fb217314ac318871ea15f215444dc89d113542b631886c6a143037c0c15091874a04fc826508b8a4215c42c847f7874e1fda740c57f1d01420e2be837502de063a70ac0bd00fa385241dc83b20eb226440e4e698a5e39a241ec893107941ce269814b1d1320ec44c87a29d0f1ce437b8583073a1d8a742c83b11321ee2740c5271c4d39f6269883d11261ebc0c24e69835e04cc0ae4e638bf61d8272dc6f70b0618742e287370d1e1d82728c13702b9391638d8e318dba1b842e247ad9132) (ReplayFast.packedGroup 6 0x5dc17052d1825e04b45ae5283825e4b428fed0d10e5a1bf43a592830e9946e609e91b89d2f02f474b50dd8226143c0b390dc95f31bbc3768af88b2347f42c884f309ea43228fec54f0a9a0e8c8fe92f587461d8a414d06324ca20a440f870b084947862bc840b23c113ae41084eaa0e715b40979072a5e7059c8be52f18cf6173a977c51b00fa4722976c4590ac14bae06892a3a546065286ec13121ba46a2900c40b24014ba633d828a988b30fc3b48c44a5cb144c97252e7825a43748be481580fa2052900c07d24014b96286851b151110fe21f842f0a094b8e2ff85fd0a094b862b284d294f31424287850b14f12a3654685151b3d4b7e2f586e8a5bb4a9c8bb52dba5b633aa953c5dd254d1f3e0ea87cf06c94b6e672876919d94b662c28583076d052e097814aa5af0fb48b152d5872a0e5c61752d38dda1bbc68b52d1825a2dda967c4af0b254b3612d85c4a5970a4c85e50a5a14a1f8a964c411095a1132963c5130aed4b161b492a8a5871eb40c352c18eb219fc35f52bf825a48143dd870d0f4a441a95ec35d0b9d049e3db92968243049c0078120a577129c05e8576a57314ac3188444a56f18040ff52b58a4e440a850c12d02ce143c089856d21fa134c41c88411cb21ed4850818ca5671144958c8010f5546b636b91aca51f15cc293928ea55f1b5c8a652ad9142410240bc0bd016e0fdc40b8008a557123483b52a987320f5a953c5db0b9d219e433807500114a9631b84baa547479c23b51438642450a950c06323354a7e8668760a53b011485f529b87d2158294cc2c907ad4a161cb9284a52f15942c452958d2e122a949ce5910aa21ca948c6d721e54a3e39686f721a61d841e8914d0e3e1d34946c6e10dba17ec93e528b8aca48c490c52898ec61d9c8a6871f0e6e1cd42fd85dd0b894a1e1c892858196064a317c38b03211896312862f0b894a0e2f186e8a5033964902527f8bc649f632885c4a4f71ce41aa5217819a485c23a52798c6e1c7a93bc0cd01e549d6066818ca4e70e848768762a40b05bc902489780f6225a938c8170f991a6634d86990b8949be26d90e70e8e046c936c5e50809497e3b087630cfe0dbc92f8476a083059c820526b82ce063a934c4190a09499e06691c6a4cb15ac83191bd099d498e05e83ed1d4949864008824a4bf20dc3e08190a4bb1eac72c81512437486c0c6525b9cb2064292cc5e90801495e0668ed2a4ab19dc20252538aea1b8c91e5251821a057a927c411091549360b38184a497021409a82fca4931a5c3b051918cee4642923c451100149160258402a487140c0ae5241809648fe2f48406a47b14bc880523b819a064291cc40b20fd48de29792358c661c7a919c06903fd48c63db8588a45f1cb4916c6f70ec148ae16d86d4a45302f4763522789e214040af462d8c5a1712912c4a70b11488e41a885aa44304cc0b0521da43a134a90fd163243b186c42b8588a437139c2395219870e05bc8d452178a82063290ac411096d484e0318240a42314942588594a41f1eb40c1520d8e661d32905d0f720d548260978319220d481e1d581a6a40b0e3c8be520380961012900c12d019a05248ffc7a523a947f628181a6a3f712b48e751f98c66190a214c40b019a10a48ea50fda1fa134a214c81f085147de2928590a3eb0fac08684d8a3e707cc382860ca1ab43540a351f180be02428f7c3a923d547b60488017023947ae39c8762a3d31d8c3b0836f0cfe064c23a91e7906a1ef28f2d067089511a62a08468a3c73a240a351e189d6208421451df905621aa8eec1750359476e0208090a3b3007408e442b8856475e41d84cea3ab1eec4198886a3a7443c3b051d1a0e2121c22c51cf882212328e6d131239745dc3a551c9825e0c640a751c7881611ca8e2c0450805470e2f1871ca383149c2c751bf825a059c0c651bd904e20fa8ddc51d220946e609c8026a36f06940ba83aea36b183c38e51b38bd210128d8c54108e5042e09c810aa35f181c0ff51ad8cca173a19bc3371001468e3968764915315bc089910707da22a2423c781108d46862ef8404a28318d422450fd9d12052286fc5710a3a163a86ac70d09a542de34b90a38e5a1d82844d1950ec141fe2288470a0d715a48d3506789fe1c7a727c04f080938f6371864291533a248b1489da2ee1d8244cc4110889225e18a91a0912b010402284d8912701942824891a0fe1902443c579234522162be90de910715b486a41738b0a05ca43fc4bd20d515de2bb906690ef1bcc8a0482f895a20ba439c57721f9075e2ec81d690cb073485b48638b9207c238cc1c30e31217e1068e3c90a7071c8514851842a393a16bc1c1211106462be819083d3070c0f442d5838e0b52169c1c705a50b460e382d684ab071c16841ed838607b20f5c1c303d507160e2825487ef0f841fb43f987c20fe21fdc3e107f507560e081d483b307040ec44738af211ca269c4bd09a5133e25e84ce832b15f40ca418d8afa06320c9c57d03251d662bd875888f315e423c44778af211da238c57908e111d62bc847483a707040e947b390be1eca3bdc8910ef5203e44b880e8ff3225c3fc47c5912e1f12415c89710ed209e443882a8f33221c3cc478391261e0a3cec8990f39040644c8100903322644134801913a2062050c89d01411fce44e87f2881f2004207484f9002))) (q (q (ReplayFast.packedGroup 6 0x1bc034848c9f13174c7c18f87a11e19aa7c2c6510c0e1aac8ac4f83806a40e27bbc439213d3db62cb859d0cd53d4e205849d08e5278e4f289e3004d3d4628187610ec6181c17f81fe9e831b3c1704f37807e4cba796c5210aea1b8c8734ee18d2a105c245443d887a177c02284069c7f126c93b493389a641a4892491b8bb6470a2e3c4e109ce16243db818e865f0974053828a856701142ef843d0809099e869872d21a21bf41b6832f04ce16bc9a990d30e5a1d9486887010b8e0cbc133857505660db437e911707ae00942d782c304ca4c6c1728fff1309171e4998583065e099c1f490d109f21cb42b080250042006c159836d0e021bf43b290d3222e0b849a482c304ca09cc0fe934b06a205ec0d78f511e6e171c7a0829f123524ce1b690d323fa0cbc13390d10b7a4002492c999118e23bc83989f6924315d485f432f86da4344380872d0eca434c1978921268a1ac41eb432f865e24860e681c90022007c1b682c301820a02197c36d05660cbc0e681cf06a207240e589211c7e3ddc7c28f871eda0a7c804893a924307341b681cf06a2445c49089251dc2434c49981cf05661c447fe4ee1870a246271fc32f0396073c1048faa865f07340e7835103963ec480290071f9e0cbc14f893a84cf0db413383d69c6f17942f485ce9053128c414441d883a35da71ace370436083c1138e349c6f38dc11082091c7d38de99b8e36877f0efc06046d1801e030219dc69709661b1a133c33b04ce0b1c16190d3222e1b445e94ed7817a318a368cc91199a33ac5728c25017a0c5c0f18eac8b8f3cb479b82091ea5099e163872d21a213cc9aa8e5306da4a9c2e385ab06760acc38084ff0eca445c33e874d0b9e15cc2f485eb0586098c350931b0da23eb47c184830976112c01f8fcb0136099c76b8fcd1dda401c7d7820905422ed276bd11706da1cb43a6931b0da20acc76b8ee11f3e0aac6124ed7865e328a133cf771f123b5c7c382a504cd3e0e1b682b3222e1cb43a6931b0da23eb42b9854f0a96434427f8503091a028c7e5800b0052034c0d381af1f923e0c7c393571ed93f267e4934303b23f4419787cd0c92401c3c293509f933f247e68f9f26af0bb4648535586da434437e872d0eca434c887865126a71d342e790038aea1ba27e5c0c105113eb68018fcb200a3e147d6829f04122f027d5c21f1f5540267c3832f1eed3f46804832f1fa14d462e4866886770db4868911706761c040fc534f8412083c7be534b8d521fa299fc1970156034a945c157011d487600c801b221d456624186a08b63142490e42b386da434437e90d322b215d415985b10dd24d2c2e742b385663f96163934885670db4159833b85860f5a199c7111d6d0ace159836d21a21c048699345267e4a2c199833b065a3f7a199d01f06663f92945d0d3251633aa9a6c79b10c14a2e88b90d319224cfc868870106da4d148ac85730aea153c37e84ff0a0613cc396876513022f4c82786110b9e330437485e9088a4c0c0d6928aa67f0db41669159223a328a99cc1af034d0ace1b682b307ad049e2848126a51733ac6728ccd19be2db4253851325150ace125836d059a456488e85730aea152c396876521a21c0437e84ff0a0613cc86982c304ca0b1c3529077268a173c00a800d004202b437485e902e6123424a84bb089601cc1b69117056e0b348ac911d0e5a1d9433f8c9119462db490c933f0f7a1e643ef82b3157a307407cc0bd01f10ace06582b2a2b30db4396874d22b209949a45159859a0db41a890d10e5a1d943a6865109e6434c8fe8e53267213e42c1934d22b2400401083e90ac205ec0d783d8a69b1cb41b6874d269719ec4be534986da0f5a9a3c1b522094d16953863aa687294c56b8ca1193e326c9a0c113235945661b690d109e61cb43b290d323fa1d347299158a5874b0c3dc533f870e0e145a5500189e61cb42ba90011ca715d43738e5321cd4cee3d68180a0034cec0109000a67b41940c3533b8aea1cb488786e726761d1a99bc2151ed5402e00e81249fff1ba480586b11ffd402e374863b1ffd400627992332672443c00d93369fff4004805870d1ffd4006388870b20014cee279931d21ce179499cc023004a443a919c0110026443a0c4c607246506060c0853903114cde08e802707ca136299ac5750cee1b9c3a3533388ea14d629a8588a59318d4964533180964cbe05180c0a65b01f498b532b814e0302994c6c709061afa993c04d00a21362992c5b70b7a1a82991c74d21121d2a178c1c3038e0bc2990c7bd106a1eec2be80cd08161e0c29dc53b08e5483e3dc80bd0ade483a98fc51d0ae24c76873931d09b51b4e827874c8da30b7c36986d10ec54c76027811ca63715342a78356a633033c7735317817a12940795315808e012c26c5313a2ee1d32844c72d23224222988d10f0ecd4c3e05180d6a417482c883481589522052362c4ad0d2e1b12986c6152617212c3e6482987da102c2b28828a61305d40d4450189ea140422541718b761ba209cc1710272069a938d27107ed042e0b8810aa60f0e6c0d453058a1215a43dc8e590f5a186c42a818322c611842c451ad8a1215b425380bd0b1215dc42b85411032186c23591ad09a5205e05d8816a607120c25b5301814e4bfe01f80c0a5fb126497dc45108e93a6605e83ed1d314be633d874ca5ef) (ReplayFast.packedGroup 6 0x300aa28c313063e294241fc83f2899513e1f6944ca86f1144a1b544d8a1a15ac2674c6998f21a5c63452c9811a4b22a25c705234950fe0668451287d512615f8c08a88f179420054458e5a510e1d68762a88312bc86f54278a4a509aa1fc19323ce50daa1ec49b20c550ee15e80f4a87340942338ebea86f126c2395267894a114493354359fd2098c7e945a38a3a168aa19c319190d50c63c980f6a85f147498a93f8a85b397c07a458d8d2e12bc967858d0b1d50a62be9428a8571c0c3b0542988a2033424d93d3031a13943ce87b8a84f12ac2c754258bb618e2a11c6e709b550861bf837b1861507e37386770e9d507639692f8907f20d441f507f88a2054440084e520fd506e02493e2a83307fc20b86070925505e3fe81fca82b16dc2e087072799504e2d785b70c71504611f80fb049139762db83e70b7a0fa472e540f8146503602f80d2a8170c2c18186ff05c528de03f8a36a8130b0c1ee5407887210dc84d8248a80b100c200909f008a177c12446ab8d561d82a01ce370801500673193448f2f1e5c07b53ff8146034a9fec7050dfe413a9fdc1f703f201b43fe53f98a3a168c8d984d4880b10e444a8404816702cc12e4415882a079a9fbc1c9039a0a02829c2490c4a414a9fac1cf05b205029f9c43f0975414e124823f0c02414a8d0c43723414fc623e8560a7df299418c8c94a7db179c0ef53eb858e0f72044c4150112112a9f4ca8f07da29f209dc303061604ec17153798bd24de29f3c12d24e90be617c82f70a094f96381876689df13bc2b049e187da278212cc25906ad4f8e2f581de8d8b1a5c36253e18f761e948a151d38e5a1d32362c82f0d8a156c22a862923a54f7e1ce905ca427484c12453dd858e0f5a90ac3a107ad484e909809086770cec35f499d873a0f5a4cdc99b133a009a224c44b242a11229edc0630125123e2478493082212ea5f9c07d17e54f661908bd282e316ac0b853d7819606429eac00b001a034a9e9c451019a06349e8d1e708e54f3e30f862b21d94f361f384c50a09490e279924280e304d403853cb839e072c18453c989f2131c9e3c2e30611406e810901b08be40729e2c44d088e177c85f53c380be00fc04951d7897a15ac3ce48eb91d623b401348db91ba236c01348ffa3ae109247ec8fd11fe009a96bc7030dfa0b82945c56b25ad3ffe10d8ffea2c315bc8b051438a36450a8e8c54b23a14a1e020928a8b6315942d84a8da5ca2a32926c131250d472628d91c8881f15a49264101898204021f1c3e3081d4ee62c193b8867f17a419f52a184624a829a5c5fb26954ce609993389ea301b47a853c18a4e4532903c13f240d20be2c1882e83af07040eb521f8a12159490f53bd82664ef226ac51d09a94d1e29493468b2306cc2c853bf8ae647021fec51f07f94a3e9478e80a77b06bc87d53bb8e021bf487690cd0ec9079e26181e688e312742058470a74715848e8c0af23a111b6253846d27463eba7a9c4511ea54ee626283e70a5e1bdc28253b7870e0e2c49c53b58ed2262a9d9c51d0ae2439a9d8c6f71bc1397634f84929c8f157c3a64e358ed2233a298c5310a09217e71a8e5d10be3dd410c8e46a75f0f941f3852d08954eb61648633048d4eae31a86bea5034a0441c53a985920f721a6c34d0ac14e9e1978282a09314b41f283e70c6a41229d2c583098a0f9c9cec703273948ee39985609fb70e3c91d49e19fe63bdc1488fda93a3125495c89e10932128c4e849e193c212744e753a3904e216a9d0d3a10ede1db450853a193961da44e6529587d20f9c94a4e5d9c6a39747c082071f514ae61f283e725714cf62b2933d1f5d4e7e29784c507ce1bec9cec1370a094e6e09990caa7330e8c1334127824e063a9cbc61b10ae21ca9cac3e51e594e4e29592789017202c8bd5391868a0b8a9c7c2c303bd4e364df83ed13854e2e4f889df07da27fa44cc4ad113113562b884d8867f1354203433d867e150c19e462d8c4618b2441c50f11054e262fd86590b894a2629386f725114e1e0258d238bca42fa690c9cd138a1da44e54d1d9a4634743b48d20a70b002c00680dca707320463c876918fd4e063428d60a6ff073c0e6835890a3070c428537d80c6023a9bdd30b0c254de602590bea6ef18040fc53758eda302a9b9c16f22f920a628b8828a6cb08d49b253718f161f2a9b7c44321854db62218092a6d72c8c59393698ed22ca2589cb0d16221da45895367862a43726e2c0cd1b8942162e89084a6cb180403181fca6c719240e25361967a2cd43b48b3a98a73134629876918a14d7e30381f8a6bb01a40fb535b8b0216145ab80cd18d531260668c48a6b3191c335535780c607ea9aac06303ed4d4e03193518c0207ea9a4c5fb03f54d0e2a9854725f14cde3b48ab4866f0a3c7fe4335866a0cda986c5111a9d4a5e2eb86cb0db149de55a876d157547f602c8fd0a387181c0fd515980b207ba804c5810b0a0362803c443097140162c085830d45400632681c49fff17342f8930d03a93ff602d82af1fa317dc0f64fcf8b02160c35486a29f9b197430386a69f9302b43524fb190aa3ebe28492969c0b212c3ea4e018c0e42ea6ffc03503a537762c08585015a01a406e4ddb9bb638146ff821b1bb93786297871e9bb73784700821f1bb5378610b82251bc13eb6295852f01293eae01790389f3f)) (q (ReplayFast.packedGroup 6 0x1d9428184f927464772aa9c06f03f51aae39686f70d56433c3a355519cb61cd4916554f898e1412aa6c3531ca204dc29786f70e5a453491691690dba1b843bf85fb0b8a0c2411a85be8bfb1d2c321871b0bfa45daaa5c73306d61d328d9c895236555262b8889527f1551e2ed8642aa8b0b043f287d31ff91e463c8871897df180485d4a37946e01ec5f74a37946e29da203c5df080d550e22f841f07ed550621b8400aa7f14a42ca55159ae25452a9ec1370a5a512a0f8c5d303e142167ad8ea11ec242147a1553b99de32dc3b78ce883e307c40ecd08f03b10cde19b9038a36f46dc1da5539802a0034049553795d22b9c3b48ae2aa0354045ea55359fe63e541018fbcaa671b2c16a55318b9a40e2a83c2eb2a0d54be10290388fab1f543ee952d83da000c0e2552b8abe06b2a94c3831109052e188814a913b1a5c887889ca217146488555278ace129c8d3552580be4c3aa91c1b52235478e8f18250a913054472c816729114f46068837f0322171c9e855218e5a4e8c3b0411781fa045aa8fd51b089212eaa8ec5e92405546e29585270975546615f8c4eaa2f005c00e80d6aa2b35bc6d4876d1b5935c6a8a8d710ed235a2a8ac76b0ede36aa082c10502f5544e1b685ceaa2307240e5823eaa1f1a843b0550d815a0972a85cc0f18121da46085509a69a03d27a3c2490482018c0ff4f2b9e8e3caaa83d0b30ea245642cf82d4aa0b4fb414355038a1a144c66e550197ae1da45e850c9835e04cc37b90c8a9ff010ca7ec5e103bd53ee0f18bd0a9f313242618124a9ef2f4c3088cc085bf1b3c16f54f582de04c41c38194860b15d499a83050e8d53ce2e485f308461852a78c0eb1c5953be02f8091257f003406b52818a1e15b495f9281290152d60e494b5271d53b602285e90dc642fa15ac1e30569529e37c86f50b8a38c4a5354eb8d2e48baa74c01503f53e46021938e9ef7016c14b81ec9e9b3dec7c8820f1edd3cae7958f2f044a3cca7a3cf470436085c7ab4f479e9a087c7a352698ffa49a2a73c3b928a2410a179c6f305e553960a88e592435538e2bc8567248d4fa6228849b019e11d489cd15322712a0e9f48a82a9c3041408e54df874e4a22a48c4a92921493625392312499150e3778317225111e63fb870304ba197c3b041938326064427384e90a82150c23c889f0eb1537625094bf242e523642a948ca9b71ce43b054d980561724233842107ed535e1a586a4a937526c6b454d58aea1b8c87954d38dee48da973c11325cd53460898884a99f0dbc0c85497826e1bec9e554938c6245a2a46c1930322138ca46533382a23964a4952178f7a4ccc41a84e108ed1d9e0668e5902a252941b787670cfe485a8e8c019003e034a2aec55d23a14b8628492e0a5171424a4b522b8dfe48aa128c50b251502ce33080b2849b0bd41a5824d04a2097226bd13109ad24ce2b68932a4df15d49375321893e4c82215c50b085522a628788a8a4e71c0c93950fd8a1e43f283ac49720e914d628884a9019a14d2a66c5210dc6440a833c4f120cd532e06680cb18d953261bd837f1865531e30387faa98b12847d8d4bf1f6151a6066946908e9530e11982ca8a6b102c29a54c18c4e1c72a5fc4a1294952f60688538a97718c432148878942033428888730816215429a8151110d52e614393ed050152de37c871ea96b004c2e254b38c5a09225f7c07d17dd52c6310871ea7eb0b6c9fa54af8992131c17054ad86fe0e0c6145463a8c61b62a55c07b062a053aa54c01b00420f9c069848ca94f189c32154a582a2396406691b18326064427391b08a0302342805433a8662952a51c31f14c952863018706a877032ca1d45018a5a14040af549f857a310294dc4c5253552760ab8246a93712a46a854998b5e17043744087810e41baa4bc565099d525631a8444a927033490bd21709ce11da317c16f0c5d524603e80f68a6b1ef472c883510aa14d423945398ec21d8c33f836f2666064429c85410b12488c23a548f8942159c2c488551cb20544a4452258ace4892a46c5390b11522e38183a10ecd5226228921b819a486a999c7bd1cb220d442a93328c5f032c3175487882e14128d4c39102ce46a20b1c163032952163969335232a520e87590cca903044c269547f8022008c08e547d8e5a4cd49dd44dd89b6137428f909ea7774eec3b1440d881a211a5f6cbe70ed22fb2a3dc02f28f3174c81c404d809a0492a3bc3ed13cd29a6189831f14d10cfe027833ea8bf0deca2f5475909a1f528d9c4d92366136a440c82b110129be296811b14dd0c360e781cb061951ce36f922aa8e308348fe50839cb2420aa37c1cf039a0d42a36c04d27c5109e2058497084d44a609883912251452e098839121de078c8a5546b808e047aa34c8370f8206321f8c3f1108d4166096905903191fd63fa8342a8cf017c0135465a2b6061a74fc0bd1d3d3d9e05e83ed10fd3aa63208f691ebe3c440bf84cd1d5249147b354638b4e2222a16d42d0321518615e80f6a8bf0dfc6154fdb82de3f6a579caef092e2bcaa2ec06901a520fe1f6883f2471516e98a80c094df0ffc44a9315264e014a2c6c58d0d2e12bc2a5854d091613fc3b04a6b94de125c5355239892e48e288fc10d223d516618f92e6a4b7496c40154578ac241c422c525d819a114492e8186a8ab0afc55554538c22) (q (ReplayFast.packedGroup 6 0x208c30d86db21a93d963718f648f07142c06681948a7b01f4066842923aa183c38f86eb26421e0c29e927489cb15bc0b3857b08a2126c9e9927528d213943dc87550f3953b60b3959722491116293910d096218c485c85710c8613fc222548d895e4efa9f2c56d02260e0ca9483c725cd47fe1d593e49faf033424f840b025a47fc8854fb98dae4282779cfb91de60a847eb4797825e1e5a961c56f017a059c9619044a53b4b9c1e394d08bd319443504445888a563c2f4929ca4d342d493448ff8a160fb424b840b11fd4c5e1889072a0df0044a3f93f8a0cb0094009811d27f1103e0b3840f10de063a825c52f217218c427f8643088a53b4226503ba0ca45827dbc44309753e3e09b830907321dfa79ec6cf20753ca679e821f1e5114d60668535297e52327bfc6f90c3a1c7a7b9c79b262d395672a8fed1f6e080c7c74e559caa3dfc1058f729cab081410b8fa6817f140c825808d017e41ba436ce551c82080c71c44fd8aea130c79686e32132190c43683e50bbe013ca3f84fd0df21bd4a7085c522ee574ab05c5b50e0a58261718306a3db01048f6560786d20e641ec51018aea14843719100ac0b48bc36e8698a49b159c92656038ad2059c91890eeac030c44affc12f2bfb45ec8709106a4e702f4a164e4b87424f9434992729c3f39bc72582a91c3d57ee7dc821b1f4557e6a008e429c470f347119050abef3e9477282a11f8d57d61f69074a95704bc88552e782ce143c97351cd825e52aa71bcf2d0dc615d471b91cc8e0307e49af8701214506a60d581a90a06157c97a417b804200940bd929aabe71b5c86d55f180fe57b2af7c4a7112d57b62b5924ea4b7496c1e6414d9d120532a68c56d29a142c60b390b0abd715bc92e51b580fa46d2af4c1b72375579e28b9320abcb0af403e80cf08a203dc8a98472a64715d43969322abc712c486f55e1857a033caefc40b22711e5e03e910b057a033c3cb55dd857a033c89c55db893241aaaecc5670b11575e0b392eaabab0af434293e8a2df149c8b755d38ca61d1aae8c49d1f5d573e279915e883b118420e55cd989e31e43b7876d18fe48bc64055cb8eda2992ae4c7110c31480e2ef9202ab8f17cc109805b05423812016c145005a020aae2c5f10c2a21a485982a310a155d619582e484a700ec12947898f12020aa83c0fd2a0d185e17382e48baf175c21082212aea1f243e6888f10961b642cf8616ab8717cc7024f698e1e298a7acd5c31eb21c447b455c38e1a1c2c7ab51898d9e462289ed13d079946c641887b923614dd69ba8c12a3cb14ac8f252798a561bec93c486780d2035a03cc07910cd57061b692f8a40f481c2af87eea1bb06fc0de813323b9204e1bd831121b916962b6811306ea0d7c442439580fa127c079419582621bcc1ca819488ef102c24f847682030f842ea83f7101a204c44786d90b4a1b2c0808774ab7f1db43b58ce6ab7b1da465a546180e65182addc11322c556e62ba90990dc63cb43a3804f24d956de3718521229956d637b91eaa1f715b4a4049338226143c4994e3f817a52243c98e3e89eb06cc87d84f52b5156ce01f80912b63005406041838ada044c0c155af8a4e06cc2ca55ad86d61d2aad5c0bd03020d748d655a9836644127b2d3b30b46013c2b8851d1eca163aad3c6850eb1569624a90deab4715bc05e943cab4315ec2b684bd02da45ec39392b0ab3f15d42b0411b8a5215cc2c786e31e5a426408d8f65a342190a753c41b07da129475392451ec9567637c86f5209d566e0658397032156661a8835702ee3d02a1dc07305f9397e9eb8e5f287549760b380bd09364972acbd4890f55418e228926120c5565631784a724614f5e1bf93d6ab2714ac38f5591871a1a143938758ab1f14ac226558d89061a8a181c1cf03960c0a003c00700060bac16a952d8b3e07ba73fc5f70c9a0a8ca964719a166222c73f859d0e31562e7ef8fc105423bea702c1ed1c0a184a89cc451227211caac4c67b2a95561e1d490d2ab0b128c7d742b585760ad2ac1c31b022602048f1558181be0522abfc36f23d610c2052c0a5018155f61bd837519f555ee0e781cd06b555e65b183ed16d155de26382e2a8bf1bbc09883870a2e03340b78195a64206525b9c2bd18fd2d3605780d6886310c4a2f8b7306e62d32a2fc37106f22d3a9cec5832739224e09a889288630dd4a2f40658862019420c55758bae3eaaab9c13702660eb222cd07108f611629f8c1a127e155c62b9858ea36b102c2bc8519097a044c2b690fd02921b5c3d087a71086208437591b522a955be25e917b0f6a1e323d4d2390a22159c911463b8c7a18ec37d87a88bfb14842ba85fcaadb1ac4aa8556b842238b2a00c21d04223dc2951cfbf040a3e5a12cc72d280105e6013817904b1493e25283ed0855446e348924ea163102c24f80cd2545420e27190830f55153629786f7026616140d8911b0a9215342a78505245a42c40d2553f836254faab4c52f24f1559e2b48bc6aacb1abcaa85563833e0362ab0c02f22b20a3c81c4bdf97b62f7c3b78bd8aabf174c7c1555d85321a22983c1b3260d4786205851b23c21e3438886db22151aae2b986aaaab70e741334e519ca20d4c0208124a5d7102c975555983663a02aabc12502bd555634884b2a323464435690a2a447488c2c446ab8d564efa9d1c3a923d6) (ReplayFast.packedGroup 6 0x3040b68113093602f48928e9b0f56162c400872302f5418e29395a91161278e080809912ca149cad48904820325b4080857307ca3cb40b7818b0afe0cac0bd87230e5a114c4e890750ade06524e8c16f0ad60652229c45102de15e44629529119d0656096942882034efc24a857307ca3cb40b7818b0afe1c24195896d0af2004c0128021003623044f1812d097a143c93a817b11ce1ee43dd87230ada4284089861b0f4a1e74add92010292114c01881008133026445b819513a215fca40934d12da0f9400980250042006c9cf8f2d11b6265c1af856d24ba264a0cac96d29024d344e8857f02de0cac1f28013004a008400d90631e5a15cc0bd872d019a27a490889e313e2273c2858194a0c7418c47892d306be15b492e50638afe05bc195904520c61c8c907c57302f5418e908816f0f721ef4907883524cd2746a40934d13a202644b688c72a12563c8318a06ab1f423c393845102de15e4a94d1d70f723f6aa84c9d113cd52064e8809912da52049f28978a97b15e4228856f22c202f406087ab1b722002a40c8c7119248446eb88af118222fc462835f02da45841f694778f62209cad153e583623a029a6c9d112da243448783e52422241448188d10ade02f41af816d030e1ec441395a307da3676796890893a336744e8832b269a14bc1dc84c507ce1db448b86f7273a51129a6cd9d13a20dd40b7876d257e4d34831911ca69b049c09493b913154afe250896ca0c70f9c262852f273a1bdc1dc832b2889274604c8d9d116225b41f289d11e5a1db446288cf0a121bdc39694bd116527464e888c89b3b1db44c5809907ca24a446488af1e5a27441af816d118a3ebc42b87ad22c22302494c133277102664b68099257e1614494812909c604bc831934d133230ec6ce852b13ee27542b6947709a14d3604c896d257e24a4097906302521db49a6917b0f5a215c7d789d1141e464c648534d8b0a447437b93cd0a42464c4cb492992524e544b852d387ca3cb44fc492992da026495f850f25a60b9c61d852b20c60d7c0b6888322f6044c2b695fd0dae1ebc3d684d106361e9442b8643029224a43198a032ba2275a494c92d1252107c7d7506391de1db483188f4a5a74b7446c835f02da220cafe86d706220c6c8fc8922a57f050c2938c3b1bae4afc96989f925bb23c47b38c909c8f1bdc7238c56a5a7149c61d812f19214afe0a18dd70a4e30ec908882121c24a6e4e996011321438694d812f0622438294dc99710fe264a870c16d06be004c0128021003657f44f1916121c2442a410c013004a008400d88db11d6239c471812f0622143c885807d07da1e9c4108426a42312c495c4099a4220cac94d80990afe15cc0bd872d223a169447a40998132423c2d288ee81330f9479680991cb2215495f907513f2274483552bf82de0dd409685a5024e274447852b78932576294dc96d24220f9448b872d1e5a160c484832b11a205ec8bd85730f5a243448288572bb548460a183b90eda48448b7890ca423050c1dc916f0eda23bc9f2908ea41f15e41f289cf1e5a11448eb89d2a23b0f9479689fea11f0f9479689f6a0eb0f9400980250042006c79688eaa0c7004c01280210036236c1d590d29f5701f440d4f67862257f2723d0d3033a3a026ebc3e50026009408e84d49b2f1ccc6cb4d9d8a421bec9e64d978b0a05d494d4c618b22317e396817a98af15fc29393cc98ab4e5400992b6988b08eca7f4c3b8df630e62c2813f279930de2ba84d8985b059c907926a9857155c2a985049773128c6684af9a1760c2a527c6470ba619a48478faa948f54242c44a458a9e391a2cac7330b291a369a694908d171a2c2ce868c94832ecc6cb95eb1b3924ee96e874c8b2b44743a6416187ae0f740cf940c820301d4080414d984a0e6c1cf893b036648448dd84eb185630dc61c8c3d02c22904097807d0b2a149c62183190299165661c91bb187a15ac9088c3707da142c2ca8ac1095e02f483a8c3a82c330e48dd8c3d0ad6484461b83ed0a1604cca9f8529158212bc0b080bd187601cc83a414d948a142c0a68250948b044c5604a43958a2b1c1f68aca9427049400592be89d724ec9a384ea9037102c1f68451084e206c23944eb927606cc8dd9211073e0e8c74095a90ae64b3c2838593092a13ac5278a13148629145248a470af61c9c0b6856b017a0fb425e906289d72ee45688ad3157e2b145638acb15f22b242bd812f00fa0fb425e840b09d6109a5dccbb9185e31dc63a92d318b2319c097857b063201f46eb91e0977305b45dc8c5d185a317c62b8c55241215ec393845123ae1e8a5dcc11300fa3d9c632870b18c121fe0b6851907da02f4089887e945b3114516807d1771311603d807f148524ee61193eb07a206bc1cd83a3127651a40d78a3f157a06bc27e952902da145495d8c1c927724f449d8ac1148231146219101187a044ca4053eb86da4faa71bd3951c6d448e33d9122a09712b4825552982263082a40d1ad187138de2908e36a8d330a43b48c26a8c74f8c32152b7804a049291ace3b041a3dc28eac23f256e09228dec2051fdd458e87d95bb0baa518a86ac6fb21a9455637d9234a1ab149c91a4e3f893638fa7ebc82508d510a603e8517025a10a43888fd6903b458c8de95a28e17044c2b68517103a4554388870b028e3a24a40481d903a))))) (q (q (q (ReplayFast.packedGroup 6 0x57fc4fb44bf897e1dbc3b3916b11561c0c2c188c7119a147c4fb85a523262432466c51b063e05b41f293cd187204a448695fd06ea51644fb810d186d22b61f2801307ce006c292892309623732455d16b110f1dac5034767a2d623ba25fc4c507ce14b49ce876b0ede45ac50343f18d0601e40a3809907e211cc47884c507ce14943b3888711924e7425f48878b4a1dac4878a0f0e0630e23b3cc910ed6283c3b388c9025e4b721f8c9f900f2051c34180990026147c1f2857509b2009408e876b141e0cac1f884728d0702642de85c10b6e16bc82345178a3e07f61f28013004a15d408e84d880f301e40fe447394161dbc5014079813201e40a386830656275c50583f111e2145c4648dd713f211cc4f44683813201e43418146904f04cca0a4683941612fe3b58a0e80f3051c04c896d03fa221c03c88f3097e15fc19585730e5a0fc40bd87ef115e419441044c191e612fe3b588f488e715bc1efc3ed09a101e603c83df092e102c2bf832b0ae61cb41f8817b2326419487095dd11650f7e2bf832b0ae61cb41f8817b1182464c83290e080f319ec03c88ab0ade05b41af83e522c249743d888270ed6568c48b938b09aa147408680c5218a233a062c31f00fa438a03cc013004203040b6835f081615e41f283df003622b44f78a1108a2125c2b780bd22c2497439387ab122652f40a8880120fe06c423984bf0982370c6e086830d02024446680c50ba201e46d748ab8ed627c2443c1fd028e02644b689dd110e1dac4ef488791c60d7c4e7856f24ba240c89f88bf11c6464c832929a87df13141f38523273907f60a3809912da07f43b7897883fb28144ee8511093a23cc1af816d0ad2162442b87ad030e02f44f74147813225b41f280130b6e16bc00d89cb07de249c69081fd137a024c31f861100fe44dc7418823103e1b6c42c8147138a221c439414787ca4e348dd84d50362043445e8321028d07f669083ef0132272449389cb12da00842db801b1bea2714455898f03fa250406b8317019e078c76d4df587ca004c1f3801b0a4a12c4a9f8dcd811e111a690c90102de02644e5896d1a4237164e28513291e26fa690c3ef124e25b447089bf1c7e01fc4de916b139122ae8c993a08ecf0cac1f8c5830ae61cb489f817a87df272404c896d0ece273469088e102da1c9c49189bd08162384455857907ca0f7c0098021137e0304228849b017a15bc6e284d5021a44943d5815120fe200423986830d0212fc2608dc1018a03241f783f09b8b26fc2b784510af2270c9c684bd12e34984ad1492387ca0f9c4b8476786561d9c49189c492e314942589494924726fc8b589bd0b060fa439684c50ae615844b680130042006c470817b014a02f489f88bd0122250406b807d019e384a3b3c099139625b42508513110e1d9c82489bd0b1221540a88941019e3d4c4df4767910e25b425083e507ce22f48d3876710aa01cc03e8151137a18d422584f3137e11443968761128219fc0678474910f15a44704767917a25b425080991396469c42a88590f4a47244c7870312da008400d87671202035c2b2c3ab0fde04fca954101819e250204cc10112f2026445b896d0202159425083e51e5a25c48d388570f5a23640b68113224a25aa275c16f27cd13a642a92b684fb226c27487588133026413e81af18aa4e6a26fcf2d024909f6443890f110e09f427584df020215140988a0320c64b4a443c27d09d6040404c896d0aca137c47d80cd0262151416389790942221ca6e81270cfe3a6c31885358cf61afa275c4eb01320cac00985bd004248bc12e932529a60b1c06094b889d70db404c44df870e0e2448b40998132259213ec52f020202644b68021003609f44c7939f1876240406a81bd1b8909f62978101065625b42de84c507ce00842db801b09be13ac13e939d273e1bec61d923701aa09743538923097214d42508a029247023431b93ae8a6b38446e68df505524d6a13ec999192225b4250836f002616f401280210b6e006c31994d320920b244c8853511fa06bc9d48f470d4e09f435f44eb89be0404195896d00260094010801b09d62664250892329a641247c789a3132223f41c7853492470cac64884eb8b82009490044df8656170401284df1f1e48042db801b124607f42754f8f8042006c0d7813301ae06aa275c101133225b400980250042006c06a88fd276e03342508ef11dbe52fc108820b2861137e93a810112da004c012802100360dbc7c789990942137c2818133217223f429a899089bf49d47c78923020226641b7896d00260094010801b2772268c393899309be23f427580cf057644ec46d44df8ace1144250857902de03348d8948f09be1e727c7c52f002616dc00d81370df64304881809303f63e3c0af5275865632442e080250b6e006c09b86fb03f64f1a918d23124d5480609b86fb2c1136761f28d9ca0c74afc09345658aca23bc2b6908e9d370f9479689d28acb15a42b2907493c71cb437b85bd0b6e543a2a2c16f02da2342080c09912da04044f1854527ca24022a2c57f273e263c195857907ca062c0b780cd29ea1f04796857311c205ec4e18723097a15b42a28451137d278e9a381018a4e026408089651bae278cad4890893c725b4080809912ca278c83184510026375c012811f0afe0cac2bc8021097a15ac74081b311a2) (ReplayFast.packedGroup 6 0x30404888b113ca43c44e948b1825e0c443798579097a143c88387a11086102c4d488ad8ae6365a34ece8113091a0e46f80bd135514d690888208353261429a85272b5227241f280130042006c90880c1035226fc4de88e1017a1a0c0d888bd1bae024403e938d1c351a0e4df80bd07ca46ec9c68ea48353484403c896d00260094010801b036656bc84584950d06237c47388e311d606a49de850b01863eac45746838366422c00980210182484403c83e50d0626ac4d49263135d1a0e010801b01ae06a229ac10100f226c44e2839b06ce4f740808a0289d304044bc41478a2248e40a884e88203261408086830036008406a858700f225b41f283e70d3a12cc2958631089601cc0a384a10a6a24146ce85670a1223442c480bd115721843cd80f28a6b0f9479684a10a6a41d471f89e48a6b3ebc42a886126661e6c33f80f7056e14d234ec3e51e5a128495c869d019a3c1476988ab135626bc1f689a891570f947968587037a3a1c9c5870b128e25141f689428d3b0f940098021120a367448183ed018248a446846838d06161c25b801b004203544b68587121e27a40de88cc8d0701e44d98587096e006c01080d512da16f42db8e870d3a1a0c066890e8d071284783890f0d06283a080c5c1004a008400d882702ea04041cd873306d20d5406b912705c104064c2896d09420f941f388ab137e159c79689c311c2142405e858910ae218440c879b2b464e344de852b139218c42258073020203ca455c985115622b43b68a0e915b26141f28f2d115625b425083e70eda44744f888f51f5e215c43088190f36568c9c5852b0c62112c03980f9057a255a455d587104d20a615e93e8904f01e44ae47678a56112a385c0d10d0a0e5c90b81928d0712843ab8fb125a5051e06681468a8b140c91b451786de49aa275c1130295114e2c58d96866303043b341a982ea4c1a04cc68507263c0a03cc099130a01e44b681a908a60cc2232c58308c9114e289876911e2283c9cc9117121e253c6489603093227a2198c1a900f202644b68331268e2324478832b07ca004c0128dd70ae6114c08f89f9141e4a0448781b30b2647dc24a941313ae044c7878f1108421c2a229c5730afe3182198ca030353114c19889e70662114c477816d0352231c03c832b12da15e4009802108a215bc05e849b018215142758517140e27dc39384bd2562060a2a2c8c70026006c04884b313aa01f470e44eb91de160c9cc8267222e1cb4486836f133205ec18c857525ce27da198c1a900f20cac4b68513066215149da85832732099c88b872d06de05ec2ba84eb26e61eec72c87a510aa4adc4c9920913c913ae9cc8513120a13ac87b92b68a8b05b428988c1256e215472c8e352732445c45888b321de22e2275c013004a008400d9399222e242490488fc88cb4e6462f43318662159c473433192da01e40d488af0942469c42a8e5909d623449cc846485f3126447341a988a606a417c89e683530be403c896d035215141b7826706611516250851311ce15a42c48855294a2412232c76911e90cc63b489f0835301e40d781a9066201e40d7832b12da16f401085b7003605341cf80cf03fe097406b86a71d9a3b3c1518ed486633e3c03c41a98042006c0d442f988a625b4010801b08ca412417c818b02de03541988513291d0cc60b780130042030422888ef125a02f424d80cd29ca1e4c8b28e8e85f31194296845305f222ac48642f98a8a11942968013004203044b6845100f202642bc85c1098a00941f3801b0a26159c95b885510ae1eb417c88d10b0a0cc419a816523ae209c47543358d060e8c99c43318e4e4e6447a42f9865605b405e91611b7636e419a88011d3a0cc417282f91d4515164b6849b00260084060845108a601e419585bd035e1514468890d0ad202f428992b710ae1eb440c916108d60d7433282c70abf0974143446588a601e44b68021003612cc2af81af0a8a035423288d11206243405e8829104e2422232c0130042030422883e509360334a728e931e0a215423280bd11c621cc477455f88a612cc4b68021003623dc45684cb08a612cc2af88d1120602f4753455f80f2008400d813301ae06942a7855f2b8106a61d180d7035122b622984b3115a25b4010801b11ef062c06a88cd8936495a456c96d08a612cc4138013004203044fb88ed0932459a413c45312da0f94291857509b20434455849b104d22ae03c80990b0a04cc9cc9415073e3e3a413c54511a2243405e92c688a701e49a384528d07431c413445388a601e44b68579115a1a0c45788b1118222fc0b6856f0b2206cc22888cf23761c9c46284bd07da25c2341c8ad00260084060845300f225b4341876703662344481887f1bae24223b3c013003602441f28025004246ec08f876711c623ac1f6807d1c5d1d9e3b38e1513a51d9e0898e968d07239c48289cf036601f424f91bb0e162792229c57f065625b40c588ad1bae483c391872d08a61a0c4e888ed13a601f471f468391ce27c494089e48a4b004c25fc0210181114e22988c087e3275c3088930828f033c47b40798d0601e40a383f10ede1d9c25f852522d605b41af8999118e0c4c1b89049125a0afc1e688050f5a45844f345258a4a050c45581fd22d627da455c31f2bfa04bc8b589988a4b14b4292851f0ede1d9c4cc8a69118e)) (q (ReplayFast.packedGroup 6 0xd32410c2311041253e77c8fdd1f7e10247cb494b82ea49ea4a3c699245d2516a468078928719948e9494193920af44a74325864a0d8c173957490cf028c2418866927b17242f8886323be185249cc1572b62476a496c6b32605209e01e882688cb556c23248ff8ad623fa492c5672bdd248e28795ba922f1474aa449138ba2550a487c0cd29b923ae26488ea921b143c87d490588aa446a129c5d504a5237e2b992ce91bb0fa446f473b8e762372481ce5d00f115762aa855c91fb4a5403c44d7a966414a181c07909ad05061818140902f0f8440b446d8ace11b247bc52324dd23b6a03940491d713ec9e448dfa95201e246ec6ff28e5233e2b992f8919b15c4a1748c98aea507a44fc89f08ed231e37b93b10a5e099c1d08937126a30544639347184630943198f7f21725594aa8956d0d2e07e45da8c1b183e127472a8fa71fda3114108803290df21bc8b048c7856e43249d88e87182e2d2c1b683dd036a48646118abd1cb215a442a8873183618c461248c1a5b207fc03690b4917f08d49ab48bb8df218046f048b98ad248c2207c131081d22ce532811315d122c6671876919b922b639d922a90f70f0c43d4887828a020a413c5d924e2075a410c06323851ea6252866a86930ebc0a683b6813f0a4404f936282130d2408490928eab0834105886c8e171d543858f4d0416084c7c047558eaa57ec10b821f1f511d567b78f6b044a3dd2385c203041246f22d6c5850ac213ec0d343fb8ba21e1c1fd4593827e502a2c8c2c1215207aa198c3311e7e0a4c79a433185320a347a242f98b5a46620c6c995132e1db43b78c911a2e3454867922f0dee342c33f8697233e344424c87a91a0d035629781af2441026615e849b24e501e64138079013225b4198859101aa2384477955b031a23d417c870a831b556c0c640d580f2059c2c88331013225b46e2807902ce209c04c896d2ab6035428985690942162442a948f297e27c41cb894481ab004c01088270182556c00d8079031603542c8896d0b7a16dc4f38a07019a02f4353894b0d0a3a522c8c82701ba2602198c981104e037419843358ae6164cab88529036d0cc604c83310ede221a198c981104e01e404c87f70ede23bc4cc894b02ce1bbc822831322961ee4496861b06d619eca0e85cf0aea279c36b89f7124a513c82489d4831b1da44ab407980f223ec0c683350eaa26c42c889a7036615cc8fb80131176008419889aa8b230cd403c8755031a26c404c88fb1042237c45d8591134e0c7c2c283e9098a15cc6eb872d0fde26bc2b0898d0ada044c0b2920920e61e8c36b87ad22ae436a410c76b13751d560c68979115a23ea34ec0130036024401080c1117a26fc4708e15137914d628191ee866b23ec2c280990e1204cc19a85350d3a14a48bf94148d3b14d447d8335277a063404c8887138914d647d83350266008400d83a901ae477219ac8fb031a01e44d885290362389c03c89bb01320cd43b589a6866b161429481b10e120cd42a79522831b063447d44e98dde04bc42144538aea365a0d6d0dd2611063604c870900f2008400d876f031a269c9d08175075247bc28180d70359063604c876900f206349cc89ba831b02643b493bd273223d44678d9706d227c42ba934113fd04069a38dd68133040447d898509d225b404c869d031a114c4e686f72b6a536c29a8c5706de19fc908812911c242c44de4453831a1a7427489851d0e23d49a3857321e644747dc88ce831b13a42b980990eaa13a44c285270b1e125441089c30d3a15fc080896d019a114c8b78165273e263c098818d137d20869ca89848eab13a44b695231bae1d54462812d11da13944f24755930a13a4293858f092a548c4b68821115e143c06688e711e248447d588e2831b11442bc818d0f721ef48eb88350eaa4bea410c56d09d22614a9185270b1e125434e896d10421144a4480bd104a11ac332954a9043230494890a08d3b0264274857f020201e44b689a711be059c9a388bb1bae26bc2b6857302f61c8c0ca89aa813326142748099020215fc9cf8683877245ba229c57f07d213142b9923a81332614274810100f225b400980250042006c04c898d08a6266a29ac9e31309114e90889931322125c22989a30dee55fca6d8c570cfe24e409495d711b9114e4c9921113220e0c0669267106e1f0446e81a982ce064206ec5732b11026649b801b0b6e07fc010810101ba0dec1dc896d0b820094068809905ca0eb47768edf05d63bc204cc96d01a20ee400d85b70042040406e896d0b7a06a435383b50132262a0d4c73307d213a42bf84c50ae615844c295b513c60d1c97c4101820226144b681a908a614d44638929140e23bc4f395d5129514d6080845303520ee44c28143037e23bc0a18013004a008484784cb0226047c4f380c11d2d114e0d4898500f225b400980250d3a06c46eb811f08a614d434189b32b0e283a341c527187601e44b680130042006c90880c11042262cac389af0d06035c49e8113019e3a3229ac8cf2b0e22ea229c1b11bae0f9400980210a6a22ec45788c9118a484406088c1117e126c05e83ed08a63b1a29acdd70a4e30ec458853511e122c62938c3b002600946eb811f07ca00844588c91132e484408980c113263a644c848b1916222b44d948b1825e0c443798dd70af2004c010801b2422) (ReplayFast.packedGroup 6 0x4440f78bcc85cb07ac6d880051b9e00e40008de3104237ec12a8df70b9a087c16ad5310be21f3442587d885a737dc27c84ed1bfa1c743878bd484ab08c49a941ef81921dd20f5c0051b9e00046f184c309f613b4039821d028a057c5178a5d03de37f42668df104aa08cc6f381eb01d636f20f5c04b234207aa12acdfd09f213b46fb871d1ed107be276800509f601cc0af8dcf028a087451780390002378c0e887431bf251ec3e5836103de36f412a8dc701ca100a12acdf900e6072c2ab8555098a132427b84ed00d2028c013804b1be2244c6f988670cc609542cc8df70896108452b4255898e13142618249296626420f7c21d0e8613b400284fb00e6057c6e78145145e074405a8285058a2982002c4c3099200146de81250082013c6d880df1b8e09543a181ef1bf909566f885d91b7a00d410e90390f960d840008de303a237e4a6c8df70b320a120f7c4c30242050c2648125008236c410e804f1be217640028dbd006a40e43e487f1111e1c34193929705ce0b4a002c04729f1000600084c3000a17642e985cd1be237e46fb9387087a16b46de41e9820e3752003c19f077d00160f78001000a0bac6f484c705ce132417283451bda0cac3e48779135100160038dbd03de1f0c3a890b30002081412a8ded000a36c402c915903d217dc6fd82d51b8e0a5c20142d585aa100e13a8de685ab0b54201911885ab36c40f5c0f11be5001613a8de70f0207ac0f4859f000a016c16a8dc71bd2073c4d54781852e371ca078403833e375212acdd5000e36f40f782551be200f43e487f10f8642cc0008205078e0c8c0a187bf1b9e22440a28db11356371c02d8337235607a46fd8df7052e379c1e986b1047a0b2a003c205000207bc3e190b30ea21f2c12a8df1007a100c0e080070d82373c0bf83c70f9d1b0602094f887a305fc56a40079bda001c6ea41e18e120c9a003c3e107a2047c6e7888703c213e427d83091bd20bac00380fd10a61e04195805b0d82371a443c4c709924e4208fc4c30992010408f44038b5a000212ac2551b7a130c20188871b6226c621c91c4910f101c00045ad9b62101e06f80eb1b8e37540838de6880709546de82051be6100c0228406880737cc6de87cd1096130c2d68df70be6185420d84028b5b130c21e840781da36c212ac7cd10961f2c3c582050986012c12a8df7087a101c6d8841b005e01640418597910e050c1eac7bf1b9d0956261804b0be61854309841b0e1e48fc6fe41ef83de081426183d48003081426180010fa21f1412a83d58bb2174c6f88df9270e37fc6de425580021f443e281efaa5e00a401780391b62373c4b88dd4800337bc1768205098609543a887c3000246ac0f78df70b2e54bc01e802f1be210f46d84001840a130c00080592a5e54c46d885d91bee10f46f842d3a95e37a212acdef05da081416981eb052a379c12a8dd485a70b4c6f68def05da13e427d81e1061608142ac85570aaa15242cf89b11bd20b54745800503d20a541c683730716379c64383d50ec616b45bc49b189f213ec0f0830b295d09561698ded07aa37bc17684f909f607841858205098e13240f581ef000a09541708de884ab37bc17684f909f60784185855704aa0e341b987631a050b4e6f782ed09f213ec0f0830b040a15642ab84c709920d741ab82e51bd20cb412a82d3000a54b24d5c03f098a1324051946693530f1c1b149718986132408fc157023d224627c84fb039e072c9e58de91bc60bac4ac47bf89861324a3544ef89da13ba344d4750d111dfe84f946d21cd18463088f888eb716a42d5869e8b1712a46bb4347803600840694107833e0f4c4d487bf0e6626a40cf83d30efe041c0db9563037a12bc165875b076a0c043df84f90b1611f42c08561267e0d1c042824504e61d323adc19f07a6558c2c08481037a162c27c81b70a5211f42818971095e0b2c88c810711221d6c99f8019003601a4042824504e60774331910e9353067c3bf911907a626a41da94db075926a60cf83d3020e06dcab1877f037a12bc16585290b16120488c8581026e47cc61593cb279a14144c684c7209e552a4d1c50b22251ede3db862e89ff13fc3af848a9337059ca16477f833e0f4c3bf44858b0213dc242856093331dac6c2410787a6067c08386bb0eff0cd40de41078efe0dac0834997802e0074069410787a6067c1d683b3037a041c2768996820f067cab183d327aa1664165823d133206f43df83b3075a16040db95730a520c242829185020e01ac82d933f024a15c42b04999833e0f4c1d983ad2ac6156c243942a932b156ca1549918bba1ba2448d06108fa163a3bfc3d3059608f4ab1819f036e06f4294877f02be13ec033933f01a602bc4c8477f87a6067c9ea95630efe02ac05794f913211dfe1e9819f036e054c3bf81bd0a522244ab14957805e074c9b880829123034c035801727aa160409294f920be15c497189570b1e160423e84ab069a0304448477f87a6067c0db81bd0a520b2c11c823d0b32558c1d683b32ae6461438183090efe4f044ca89978a92155ca1591190b1d26563818581273a4634971806b284a034c05180ad051126460de85810ae61584399872d076526361d6942b076525c61a685050f7f1efc1d6496d83ae51e4813434f8c9a0a8c1a749578df61bdc1da434fa3fa429c0e2434d869e))) (q (q (ReplayFast.packedGroup 6 0xeec7e043d18e3e378429381ba878b0a841548fc4877f395c10a8ff6877708847b84345899255da196c52f220507662e981d90cd50b5e2e98f8705ad0ca60cf81bc864f13e427d8306864b0de41be8c8085c7177caa042d587962aba169c6470cdd09ee0e684c7098a195c8a441e9841e07a2129c0150d4907be17a91ae8383131c262927e824708b49ab411f8c9a00d42f887dd109a1a1a026c225058100d61499000800300046ec8035188a00046ec84c7098613e4276804d1bfa17ac38f86e8809b01346f880351baa047c6e784cd0dae37dc26184f909da37ac38e870f19c1013626180012136376201acdb1006a36f40e080eb1bcd00d60008dd904f600046ec84c3099201346f684c9098e155c2ac803506b20b84173835707320bd46f181231b7a07046f38deb078a373c0bf8ad8824707046f38deb078a082c0008dd90392048c62289ab1bee371c2f982970b21048e0008dd9009207046f38deb078a130c2648db103de048c6e7814514a907be26184c909f613b4aab4035898e132417181ef006a36f40e080011bb213e427d830904a636c4021822d2a0900d66f48ded0002376427c84fb00920b4c6f58309006a08bca7e40358382379c1e2803483df0b546de80011bb209fc0f740359b6200046ec85570a9237dc01a82e91952570466042e9898613dc276909b08950b4e0e08de71bda00046ec8049039231144d58df71b8e37ac1e2822505a608b46f185f3052e0bac2c842d38382379c6fb8225000237649f182d285ab131c26482e31bd207040008dd9016a094c6d880432a0a08b46f18deb05d637b436083d11b9d094e0398ded0002376427d84ed1bd60b5426184c9009907060008dd9098e13241298db104e209bc6de8ded05d20b0c6f5832505c6101c0e0432584a636c40008dd904e236f413785590aae101c1ab42e980023764139826f0aae15243a78deb04a636c40008dd904e236f41378ded09f613b4a3682d59b9e057c0bf81451429094e0008dd9008608dc137827327c6155c2a4874e83d317cc7bd41e18b9a08242f9861483a3176c35a863c821f0a64a3840c98bf607a201ac4c3021d0016572811319bd00066f580011bc600140f08de7042e032401a87c90fe207420f4c4c7098a176c93e41d19bce07a46e380691bda0f140e841e981c203940748dbd1b6237cc0e9c03f00c608d49b641d18c0207ec0ff823505ce36c419180eb028605141ea8dbc806b07846f3821703a6075401a85d31bf103260f0800503a20a0c0648dd4806b130c01e80351be24e1c6de40c9819236c426181e903e3011469141e9819236c40f080051bee07446f882810002378c03181e11bce085c2e681d50f921fc401f89711b9e07a420d809102860c9a0f4c1e11bce085c2e681d50f960d840008de30396131c2628fff04a637ec6fe860724fd03266fb81e11bce00140e884c300e60924064828108424e1c6f841e18002378c0e584c7098a07846fd8607104236c40f486510b8a176c2f185e51bee37f46f8870f0bad07a616a83b90002378c0f08dfb104236c410e802f000a07440e987c90fe20a240f8823303d24dda0f8c1d1000a00046f181e11bf620846d8802f043a0b546f681d305121f2444787790fe20ee426384c91bee07c46f882e91bfa1c3c94b83251bd10ba6261937883e300046f181e11bf620846d8802f043a074c3e5878b06c237e421094d9122636f46f988671b8e015c0f842d5800a37b41e382d485cb4de4a8f42d58002378c0f08dfb104236c430381cb098e131427b84f909da0b5432885c50bb6178c2f28df71bfa1c746f8844b0e1e10846a942d5800a07ba0f8c59712ad07be2ab85490e9907ae35685e883d30b9c1918143028a0f520f0c67f000a37b40008de30aae155427b84f909da07840f484930b3237dc10f87610e3e0f1c3888c131b5a0b246b941e983c207a433f80011bc6155c27c84ed0ec207ac9ab86011bee1c7c10f8711182507ae33f855709f21d8427b854909da36c4017821d03e230046fc8c110d721adc6f9858f089a127c2508bf083d300046f18201046208cc6d88df7005e173416a41e183c207ac0028ded0002378c1e381e903de180411993571b6208745db868517c507be27c84ed1bee1c7c388938118a107a633f855509ee07a424941eb8eae37bc1e98dd483c31d5c6f741c19bde0eec27c84fb1bd20c1c19682e919e1043e20d8421248a37c2064c0011bc63ffc0728dfb1c02371a01cc19f27a900160008de3098613e427680051b9e07ac6d881e105ca379c10b83291bee00e46fe871d0e1e33840898ae6807300146e7803903c20b946f3821703a200046f181eb1b620ca46fb95310f960d843e185cd03de050c03181cb0382155426284c309920d1401f89ab004e484c6e3809b083603249bc83f91be10326089810f15ca47ec56f80c911ae1dd21a2c74305090ca62618235179e044c55641e183d636c40028dcf007200046f184c709860b946f38217065208d421e9365179e37c417385d9099a40e46fe87c90bba1fc40f086e8865300141728de7042e373c01c8df72a621f243f88de71bee0c9e38883cb065107be0028dcf00720b946f382171bee54c43e180011bc607ac6d88063039607440e08555098a130c264891f179e0b4c3a18bd3050a00fc4d580270126371c556809b23f6) (ReplayFast.packedGroup 6 0x1bb4ab884f102c6156cae04acb999202f4252807d1842287631780cb13bb1ef43cc80f2928715cc39695c088d733240ca83890bd228745b441959a7a2a2c0ca838908d615cc6cc9427174a332405e8da51b024814252807d0f7a1e6407980cb18e511ae2b9911713ba3664a138d811b4e368a0cacd3d151617a41c48573199215bc2358da50e4e06545b4446b893602f4228856f15961eac412916108d60d744a14acb9cb236b2559c0cd1c7e57ac9338a3706ba20dc94c87c1299d28762b9856f032a1c8cae049dd8ae611944b7928e91af125c97545e982ce05b45c0438999920e2446b8b2d143a14541b485e9165e549c42c88610f4a1e6c565839b13ba4a6457a91cd15652b2e66488d7165a28741c4955b1666549c42a8e59154e04b49428aca93bb0e6c893813f0df6030c18583d7056e1664a48871f0a562c62492c39b1fc9235e52e83891992337caad8369017a3374253952710c21e6c4ee839b11ae4a646468925179d235e1cd91272532030c079807b146e301c86088d693bb332466e952710aa396425383892ab606e44ee89b316d24b5448f49ddac0e0e22247c48f096d26ce5d48d17235231da1c4cae1193e297466e89b3199227749cc8dc519be549c6468855124a338c44d82c70cf62f3c39383890de618cc9604dc5873e0db41eb82c719bd277666e851502da33242b792bb13ba56545b44dc38a96156c3a549b39b8617a62f48cc9165a26cc599911727322bd4553924d1595370e2f48cc919ba22c49cc826706de29745b4812d094e22e20b1c16f0e4e0e3c0b1453d8a4e334c09685190afa102c29e4dc1819a102c24f925e913f564434280cf113d369e6488da711424bba6dec39f07ad17962f293ba9b770c246b1801703f536e6006825c9b631bdca224dad974a18bc6394da7992248645d24d9f83720f726cec72d0fde2da2680c76b18ed06360c68d009163161c4584d8f874606e26b9c07306a5359e949959a95f348dc89383a515f1358e2978f7f246e07ec9ab800b2aad348e657876d19c5341e6838da49a43124c03c4d0b8fee5452678cd0b0eda33c2685cd650ed2359a683c76d1ac5340e096837f24d533c66b3876f1b4d14d629a904c98fb1ce43bf4429893e10a25a6d2ad23911dfe0ba8585274513de3fb954c85ff0bfc180926889bb4c9c3bf93e309b9121603584f70ac212145a64c7b80220064297852b01213186021950498bf572c52f4c5780864fb2628c04929f930e656c8a55195632c46548caf0226225261bce310b9d306e7e982a11ddd1c2e14286a90e153056187831b14a12fce5f99374982330443b7876d1905304663e876b18f53016a9d95bf2b7a32c2600cbd717921db45e847558eaa08647b74bed97da2faa5f9c76f0ed63032383c75f0d9a1c1a33bc6771e5a43d4027919f24d92fc67f1829d1dc516b62d686e8976b1ccc1ac4a358b6e07fa519c3e707d2122c03c4a31946228d40a38a32953747e454d4ba7a1ea1c7a581c3692419145e096890d10720f5c72c8516952318c452b4a8d8ad6268a01ec03d0bb20cda534c6c30bf61b1a509c5750e5e1b7c3a548ff9936327447f8c98916322c46704a0b9502363c5938a0b1731284669f8b03121a29c2505c90d1d0a4bca4ffc4a3117127e630f917693ef156c770917693e30a5c7d049ef824251fc4f341258986567a011c011004604924f3d177060927962978f7f1c62529c8a848c7918e28fa4f1c017001604924efd0f50e3527766108abd022628fa4eacc8f192a1da464949d193a2329a183c13702be13cc18349d38ed23342390c6510d521c824e8c7691949273e36b910293974b8c31f49bb801a402a08ec15700820472084c3450211187630e8e3093672cc43b48b2c8feb05bc3fa921893531da4566489587da128c90f41098212158221cd0df0ae21474261857f112a0244a13843909aa167ca7092ec92e31bdcac9495792ae3ca479c495792ae3d5c1028f3292af08241098f2e92973d5471682291ebd247e096851511711b46399827904c6173c52283591e82007436848d78ed23012455d46d188a190a448c2c7111f0b0c5e9488d8b6a2232443c4a717ed21f61b683d8826b2fcc51c4087826a021a437c55b0eba124a429c72d1cc52136437904082c7122c246867f0186058c3ac482daa2e284a3a7d0cf0e9d1f664558fae8f670c6c5114469817a1ecc416846922c11f3e06580cf16cd1efea3283cc8f6f2b9c1af8ca48f1f55f45bb837117091e065738ce716de559c64947798aea508a3a7c52b0dee467227cc4f920e243d23a1c62d0c851cd69d98e4f0b451c7683482508e1f0ea44a546c180be120c35643f78ba200dc1fb46ad815a035a346c5cd044240e2337cd4d1aea1db46bd45df8dba1b52216c66f18f1068e2fd86510d3e1d7c3ae8fcf0bbe10b40d1806727aa02ac4908560885b177c21685050c721484a23406780ce1e3a337cc4f0ede31fa223c52b088d17a654692e50a12143c54845e58e6a1cdc8669310870f0e1c1c58c148bbb1edc22645d782da21f431743bb8776390a2d6cf7f0b89167e00691d88b2f0f9c03c83470d2e124a1fcc3f9220513ee2ef85dd21cd13b6346844c899b003c049444d8ad221ca225c19f1ddd10f665183731849101e15e8c248807016c2f982971c090fe62ee871e87ab367c0d88ba68777)) (q (ReplayFast.packedGroup 6 0x1a5c33f856d08021b5c2698e7d107221042a0816d02a21b6c0a58cf519f211c467944018dee42e4396922d21a6132c32191f90c4e1ac435486af26ee10042a68c1506222f122a6c113099604847858f191e4a3c8478a8f1f033e117c764829718390e9e2658121077206ec51181131e160c445ae42b987d2165a15ac69700f105765358a6c82131bdc2c182b902ba1cb43b082b51922525c9cf9169065a214c86b82b519220cb48b48853292e160c9cf94df026e2f3c0b386f707721cb43b083a70a5e03645d286a10ca2196c9df857323a604241848c25298615343e78dc8856b2f3c37b872d0ec219fc869836f0ada41443dc87bd184a186c3ef80cb056a2f4cab493c119821b5c4d18ccc979f0e9c5b64bab817a2e5a5d2c6f7057e0af45e08c6b2ad2370462d454d887e49a227bc91b0ae61b843a343a78a5e1bdc2c181330a9a54fc88885490a0a10fc833415d8572160c1dc8ce502ba06f41d390d309ee0eb21d3c3b902ba06f428484cb074e32445b68b33984a49346664a85857a2d5a0aed587150a0574404885d1f5e15662538ccc82bb1424ac3840721a60eac648836f245e24a4099852f0dee0f344be8ca3184a15640b6914d102255a436b86dd0dc2330473e86990952043466b84b902ba057c067819f047a3ba2533c37114cd0e9e72883a705b236da27bd497273e13da57ac30f17a12a3e086943a950b0d7c6514a6786f231022acc30f17a506962ac81a4949343948ad9134944b2dac4cc8ca093ef460c73e499982ce15b40c290831cf92426a7d8c8e91af04348c2430d86be328215cc30d057122c605e8a7e861b149c1dc8823061a41e4723922f27821b74370867f147e22d434c8a5b27d22962186c52707720c34411c1b71c4d0c36089850f2b0e0c34648812f0622052c8ae95fd0f4a1b5c620880706f2527c1e6835d21b50c3629386f7027e0eac61d830d25110ae653088b10fee0ae42d2929d06fe310215cc823057122c641188b12b6a0dbc94e82b985722e5a458cc91102604bc18895fd1705208e089850f077206fc37b91ef240e32440978311029657f43d18d430f5a56ac69944e78a561c5a18dc45101a2497c27391e88573434c1b7929d02260ee45d5889517222d5c41183ad170649e48bd835f168e1eb418d82b9100a0f32411c113112a2e4429587f719220c4495790728bd315b45338cf307da248a274cce109d2208c66f81630bd2289452481670ed62a3c3b78a890b1a1cb42b9916b150a457c53b80d109e62cca2f4c82313ee208c2748cdf11620374484858d02c617a44cc872d22d62bd4a15867f199236746698cbd025a235a565c6790c561b1a4ccc37306fe2e02484c58d02c62d4c633857322d6457c62c84f321a2428c1b7867f25e61ef441a890889d33384274882302c626645658b69837e14d2565c82309d226640b18aca93331dfc458c76b19c513a6670882319be22c42748a4913321dbc54449998b1a2a148b58a77057a033c205849f22723322274ccdf104613a44cc882313ef1dbc66e4999916216348c9916b133234e467b853b1a4d266615e831f02da0d7c1b989428a6701f424f80f689d3208c66f88b1187a13a43b78c7089d316346338579232645ac6178c59025e1bbc03e8b2d25de13a424f91e10f46038429987ad143922c64fb8d0113321dbc4584999a2d60af44cc807d199215bc05e84a501f21e543d68a1d0ed63502599c40b24be125c664453b819e13a62bc851b25de127c20587a102a214ec2744b2d86be0c7c977837122792bd62b995cf28892b2e3b58cf11b412ace0678476943b05b41af818693fb0ea40d64943879a20143d6894293f706dc8fb49f78ed62a3a4a1d1611991242691c8cc88eff1ccc2b9877e91631dac6d0482382c632ba0c6c18d1a251d261018f968b8f1d24411416382c62b82271c4550cc5138600e80c082c713840b185c7277a2da2270ccdf1286058c2e393bd199215bc0b3955b094e27ec45889b31cb22154439858909c613849e989089367059c4d9904113ed22c64a185c72ab622c24fdccdf0b8e0e647f249f7ab3630ba4f9d32b0505171e66f81630b8e22e60d793ea8b8f327c5b4816319be33242e388b913bb0edc7f24909997a412c66948b9826e242461084a7017a15bc1c59595143a141c271807324a230b22e3c16319be17a4664911704ce250c1b785c70a5e53ac917914d27621b7403c867f1cb6243c4f945c78ade129c2e389dd02624f4c45c85130a2227ec4fe8d9b1b060b1c36249dd9a2a30bc28995949287058c484d34719b90e2669381471a71065693391e71fb5058e5708389032a03740b14907a3aa14f600595b0832b058c1c484f5032a2a2a235c0bd0ade1144a448fd6832b0e240b185732ab633245d28da518e604b4065928509ca1ef46cc8799284e4cb46c0416382c606541c481b327d506561c4816303663a042b991f71b022a2c03e836d2812190404b8e3328a6368a0b1c389199217a40ca916b02c6230c4628a2514ee2acc29e8a8482c733240ca80bd071245ac2f4846b02c62e0469c8d270b1a129403e8d41187a032c4ee959a82c711ac0ca838902c6241c4848b9d0a7b12bc1b688cf0cf60b1c4fb92a70d8d058e2358195071245ac0b193bf092a12bc29e8d7c82c70e240ca846b128604b48b58573159635f46c28d83095e) (q (ReplayFast.packedGroup 6 0x12f498b812f02960c44379837d12461e843d187a510860f842ea87eb1136186c17982f1180e0bba02ec7a5107a052c1288d08801325ec04a805d07ea1db40048a5e87eb2994004c0090eda002407f83e395260f8c36b888302da329a1f1c6fb022647e48cf8169173605ae5fd91751af505a669b88951a5903fe287856d152603fc0b6960109a2220c68783ed0dae52ec68440ff822633f45258d36801303fc18680090dae220c0b68ca08013002426581210cf61bec28781130ada0ee48cf91f902d205acad084d108ba06fc789416b9a52560c5ed41699a6235d48ba8bf480130c346479601001234c207fcd4502da0d7cb0088831a321b5c37d84ea80bb25ec04a89f700ba02663b68a5e80bb02544bd89f70eda0ee460a809512f627dc4bb8973191e03fc61140098a1e044c2bd856d097a4c5c097814b06221bcc1be809912461e843d186db0f1a0f842ea83f50fd6226c3d682ef05e60bc40c285370d9601742fc816b02d21d6400488470d020f8a4fbca65077227dc60ac1bf21212e6e44a8cc493ef27dc1ae8c9522464c5a4fbcce9116627dc64a8a4b825e052c188892324161e8c230933a93ef343c45984cb02420c441b58f1c939f0e041bb8c3e89d7467c8fc84ea92f730544bd93bf092a25fe6128b6d02ce397c05e8ccc92f7025460a89f70a4e44fc4bf8c2514c2328c4bd816d06be32444e7888292ff305489f8bcf0996048404a89f70ae6149c2bf8733185e3244525897b94c225ec4bf80fe9497308452549f7a27e149c6168b9b152622cc5328ca7192a143c0b686fb13ed2e6e5498b9a985b44fc45984cb024215cc293857f0e6630b464a8c2f82ea1bec09f83a5224e12142828dd307823742616ca6518431ccc2b993170dae56b260ac09503cb33b43b68ce481ff0e04379814b06224c5c09796010f421e8c3d289230fd6226c30d85d505e60bbc0f280fe981b00540ff4c078bf203fa5e7c11314c12f3664a8ba5a58633425cdc8b314ca052c188812f0f4657f43d68181017a34da549c35f194d22a64548a92877b4a741de81670ada06143d787a50a1e22141e09146972728ac5cd8099172922a65d685a51a892116abc8b648e4b142c990464b829203b40c142d18a0a1ff4aa940ff8d96143c2bd856d097a458c36c872511121d643a8864b05a203fc42244eb9a8a2a4c6c391751819052e28784ea813304bc18888a8812b025404c87b702962e4c5d2858d19b2333caf5913f16dd02660a58b93146202545b78167174a16343fb8cd92996309ca648099199d2e9604a8cea972702545c98ce716de059c5d28b93012a2dbc67385090fee309c649924d199d2f161b592f08e1f0dac96b870e972702541dc8ce7184e33ac15e8b93194a05b45d2c7b71422333a5c9cce713fa1f7c061869719b244ec667449988a212649e8443b8d2e10ea5bbcf3b14f30a847a14a3183624602511c16d1423129c05e933c856b0ad48d14755905619a2299ca2319f60de4621414b812a052c531447788ee454c299414b8a1e052c5188095077215b43aa8b770ae644844fd836f142253445c28b9309a20fb45cc4a1194620254265835d06be436c5c286d714f23a145084b778fee052a53cc5a51a06310a3c7cb5906e62e123aad19302970254531809529ce28c40a592830f1e457436b836b21b5052e04a8c93012a539c0898a310a1e04bc0a595fd0f461eb43bf87b70eaa02f469a4a6d819e102c24f91388f1f0254941878f14f253445364a958226143c0978311029657f43d18d351a56186c1284a79812a0d741af8cfb062257cc8394a31812a298c51883b90e5a29e43818a9503761d8c1b7929d02b92b2e1628aca952b1cb43f78a79812a298c1dc809529ce132c0908113037e3c2a536cb771ece2e12518ca31012a2a54536836f253a2eba536d121146202546488a9510262eba535c3cb07823d2a518d193012a29ac51849238ada441c744892294d70ee45b44a319a8e3244b008a9494470dcc1b88c328e6f1d9439b950c90df21bc3b0486da14619d488748539dca43a47e347df875241723e7cf37047d1d562b687548f6747bc1d4850323b90d6e1d4817506b51d560c08a1d022629c2235cb4117962f3424d846a8e1700fca9c80c08a9b172c2014109991257ac64540958212153404a46a9948a4dfa2cbc6a5001a4f8a2a6c3b90e5a48b434786970dee132c6f086a90d621c2c2a6818b2886165c0e481cd06d60a0a385c079292e27922a6c6f721720ee4396922d0d1e1a5c86994d30a5e1534ab9859700320044011809302bd165e03c89e48a9b1cb491686f70d2e01e434791ef11f22792200c4011ea914e6141941b050d02560848095093b1cb4238d22d0a4e204435793be88030f2c7a4409582120254869836f253a1cb491686970dee42e453c8a5f147e296c52b80d1093a14e204ac10921a602541d583b90376288c0aec4cb0242044c78587b307962d041628f08812b04241d3958708e2100404a872d245a1a5c03c88b5219d0256ac3872d245a11c420086430c4e057416e91f926ee1abc35886f721721a3c34b867f21a60dbc2b68a5f1462305404a415d8d2e01e445a9482812b005c00e800f04ba077c04a870b1caa21b405a815d02da1d543df44718e5a48b434b807906ba0d7c4ad90cf2289100608995870dee42e453c872d245a) (ReplayFast.packedGroup 6 0x1b8c29091310aea43fc79683e521322624662867707fa279a1a0cf2d07ca26e49298d48831b05acadb8ce882d7338c0b5892919ba33241378cde82d706342b48cc9017a05ac50e87ad10ae21cca938a77118a230c3a78a8a82d726bc0b58d3c831b0ee486983ab031a0dbc69d8341151205b41af831112850d0615e8c7085e3002413a82f080d701ac24486ac8607033c89d42f1ab0e338a13ac6e30aea1cccad6426fa9d648bc33f896f19a61d3c0a38cbc82d753ac917867f135a1d3c1c4415d891a01e204ac7332b71002613a815d001202541dc826f066a125425780d905e201941d9816b01320d0405e83032996397ca168c6d079257aa181c00904ea09bc0ae83b9012a0cd425780d905e20ecc0b5834106062d621a0c099173231946c694cb057a1a1477386b31e050c3e5ac8b99060757545d042ef817a364a13ac15d04de0bc4177913f001205748b58a630012044c54a827500fa0c0c1af83c723c634d213ac0091a56276c4ec82748607044c00482611a6a27ac4f6827485df057489f8009012a0bc4137815d1532143c8b582ee85e309bc06e815c85df002404a856d1a962a6466883df1b1109de1af95ea84eb56841bb872702da0d7c8bd87ab0fe60d0c327888306821b2c3d7883d113615b428784d10baa15ec36c916311121bc43a887592a6617d4095956e84df002467541bb8a16125c40d41858af2491a0aec15d0eda05ae004809519dd05760048ce681ff153c87c409987020e0c5ac406582ce05b45c2405d8a5a4b22004c97b0012017407f809902ba15fc29784cb22d64efc257816b0df604dc8b4832d01ba3dfc30786d711fe0d7c4cc810d02be019428284c91ac623aa0b5d16b02ce03740b5835f193232743c18c8482d704240b3856d0de6414409887b90f5a061c05e816999721c94663415d899623ec47c8b65017a45ac9df857316c6211424a84af0a162d9c93286d72479026607f805d001225ec0b5876d061a09bc0b3857b0a5e15b4650872701321bec09b9169065a42e430786d7197e2894086815f00e605a46654099861a0ee46479051178e39640868803013205745e8416b81fe02544bd800900ba1db426583b9030a1bec91b816b05b206f4728418592f225d413781670a5e132c1dc8c8f20a204c43dc87bb0f5a1fb40c2835d2b122f1437086dd076a4c6c12d85ac830b323c2b683b9030a043404c8bd10a6e21dc611416b8a5e3dfc09b86fb1b75057689a8c2281ff0174004897b012a057407f844521aa0cb48b486d70c1e33145eb95f119a105760ae8a93179a2dc20b4c56d097a0fb44d1842b1072210440087b508b6061a0aec0dd01ff15b407f86fb065a42e436b845d19d103fe6748b710a5e3dfc1dc83b501fe07e464a8bd7295a05ac61440ff8a1248dc8fc84f9192a30a46628bb92c0502662a281bd219501764bd8009012a01740ae80ff077245bc04c415d94ca03fe0ae83b922de169407f876d194103fe0ae85a502260ee48b788a901fe1bec85c816882bb0ee48b7827704ea0ee48b781bb02b909de1dc916f145609dc1f188a884ef2e1c515960116f101764bd8009012a0ee402e916f04ee0e0c94e8c5e84ef0ee48b7826e84eb1db4513426f8eda2daa02ec26f00ba1bec85c8a6505de334202ec27500ba161c1d3426f89960ee431991f9024222cc36b826f0df60f4478583c706d63c32137c26f04eb29944098c9484df28ac98b8b788177044c1de405d975a2de42228b92801302544bd8009227e0c3c02e86fb065a45a485c92370dae183c3b6856d0175098605e82f081772f4465f8ccb00fe493a02ec09512f600241878303227e0ee41d7837d0eda273c186805d0a6e40347f5827504ee09bc1308eb920323e347ea80bb017a19240ec437d812a25ec004830307720ebc187876d227e0df427544f98c6602fa275d13f061a47e437092370dea18cc2978f7f0b0a308c4bc8975057a45b44f282c51fd63fc453586bf0e8a13e4348819726323352187c303227e2a4c6748ca714463342181c52f1efe0c0c18784eb03f21db489f805d0a6e0dac6118ccb121217a229bcaf5191d13ae3b6913f23f248dc31981750e6614bc7bf867b06d60b1405f937f0d7e1b1c259869112f230da1bec38106fa1db461843038a5e3dfc0998302861f44fc2758c950a6e0c3c5eb45378a6e14bc7bf81f906d62f5c6148cd103c617a605e8fa30da23ab229bc2bf057a2f0a275cce90ada47e436b92370c6602fc22eccd1198a4e5c4d143038df62be212bc2bf07e905ae187814b83c63ed202ec2bf057a2efa004c97b012a002402e80dd277e12bc8b58a59017a052c2bd856d097a294c52d816d0e4e4acc50e414b8ada132c53e8a83150e22cc285881c80bb25ec00493bf095e149c2b9916b0b0a0ee408980dd00ba1bec09f90d500321b5c48688410f6a45ec64d80bd0302095cac18c98803301e489887170c4e1ad43a3855722ee0064181405d812a25ec02e93bf095e45ac0b5814b08ba21043da917b1909117608985e904a256842288d04829758040a5416ba77e12bc24a852722d6322409796011a4a46d4697405da2d6017486a82ef02d50176089916b08ba02f402e87af1526060202ec11300b9117669b96011a1d0fd6252807f01f105ae0b58d3685e718c444c42f18e3a0602177ccc52b062f5a0a5c57b0a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5482234d51129651176056816088b70854ae244598b024fc222bc2972a89114e2a58458888b0844a83442b8a1e134220cc5710a3a0a2c14180a728b50ffeaf08b5a87ab57ac66d43c9a07a516a1d6d3270501053eaf1858d0a3a15c42bf84c30fee4e74a1586930832002c00a93f9020a515a04cc76b0013002407c814f075a337c2748529220a02641af80dd1a7d02661d6800901f2053c04c8cc91a2a13a42c392c307a90eb60a783c928820eb48b591bb013203e41dc8c9307fe06c4821844487ff03e404c83c9075a324c07c83fe8793114c0a791bb085606c407c83c90f6e0ffe1ff8cce8857026407c83b920860f243db814f0a3a114c86f84950ae210ac1b88b730302333a215c42b08a703e404c8c92888b10ac0b680f901320f24299814f21be12542b8851d088a06048b082bd0f5e317452687a5295511166c68d7915021e5c632442b81f202641e48533029e437c24a85710a3a29c469a8c4306220af40c043ffa5862dba0c0c0bd0ade06041e6437f89f618e2137c07d1ce9060640288090f5a11a48fa81808133053c2c380f9001215cc04c8cdf09d231d48b585290b1e44146c18495095e0f546648d9b29960af4aef4099829e0264137851d029e15cc1dc915e84df03e4137919319dd09be04c826f029e03e48b5944119b20dfc61343ad829e03e41d6437f857a03e4aea8685019e2a0423b8d78861f032c92d409981320c3c07c87b70fee33ba187c09907fe03e4222830f06de0dfc8908bb2861f03e41ff830f16e610aa222c95316b2320c4a88c6506ea57ac636409987fe0c3c07c8b7301f20264215c0f9029e569463f8d93175e032c05e899a87ff44fc0a7430f826e053c2b980f922d65104888807908560c3c1d6c35d0f6e1ccc467430f81f2290404c830f02ce532c0d487b90f7a1eb441a916118ca35e41a18d8c861f03e418743438d0a2aca0a7c0f919ce0f2413780f900120ee42b4814f1a7e33241af816d017a129c8b08cf10f621eb43cc885710e6360c63a82bd060603d46cd80c30875053e1e480f9194a03e412b844506860f240a783ad0a4615d426d82df021613641f2877902da0d7c2b4826f01f21cb44c1947d290a428c88783ff198621cc42b87ad22c2333a222c0f9077230142b4810d21ca1eb442b887307920eb43bb835f04de03e4396933508a6309c4c2898319862924a428bd510da1112229c0f9075a324a222c2c527550ffe29184d902661614261911507fe06642b08457010e009a1fad47722c10ef615e8c10875b03e41a1919304ad0d0e1e48343029e0ee40de8523077a5114281917907920d0c07c87b70f010d0e07c83c904de0fd40a78523079209bc07c8445274a1c0c85b83ad0686428c48889f50cfe243a222c0f907921edc07c83b9037a15a40a78c110eda2ecc88f85d687eb26d44db83ad07e910ae38193cb07590fd63b68d4a87c71a4412d84e287a31604382948687930f2413785752b1105d60ba8739075255ec229947c86fb11441be43c981f2002467043bd81f2095a0a7c0f9029e095e1dc8c04829f09bc00480f909d2095c0a782b913060eb638190a30d261a3c396867b0609095e8c9814f84ae002407c84e904de0ee41de83c907a20ae4396933507c60eb415e85e5029e232a1f1c2b901f20024274898306d64c8a1e8c0f904de002427483bd04ae0f241dc8b69057a0f440a7c0f907721edc821814e87bf464435c88fc829f15a407c83cd100a201c40487ad0f4a21748d38c930a2a15a407c812f029e32940768a1c87a303e453143c986de0de44d0899f28f90ef607c8c26876b0eb4a3e43af87ce0fa469043758e5a50ac38181370a46394c261918d0d321b7c47b434386ea1e3a137c0f919d5095e07c8ce683cb405c7e982a91ddd03e600480f903ca09bc12b82bf8dc60d0a12bc6830a4e15fc1d79155292e4e7c8b484451efe189c15f825706ba0ece8bb88ce84af059c66491612bd61ec43cc93bf095e2ff412b8d7c857f0ebc222852722aa332405e856f168a2e3c15f83f50f2a1eb450e80dd17010ebe66480bd0ade0ebc3a983b513661ee43d68a1d07650ed61d78cc916a65754a468b9c8767037464f43af99920ecc1d78ba90b1a1cb49168b53173a19fc41443b386ba15cca0e8ce2875f4b0caf58d170b1a34421c0c6e3065909be0f2826f023613f4137c00919bd079607c81e504de14842ba86e321323cb487f913107ca013c1d786fb065a0e048cf925513dd0ebe1d7856907661db4adb9099021a32544c48bc706ba38da1d9c3af2b6e0ecc3b6891487673cb41f29100875f0ebc84c810d12ea323c71b835d178e15bc66543af9e5a0f94485910084df07940048cdd0772348c66494eb00f209ba0f2c00919be56dc0f243a78eda33b21c4c07b1c550dee1bd8e228703148437294c086fb125c8e3416b86a24bdc1ab40f9801205ac7b293bf092a44fc2b9837d0702337c88690d5199228dc2b780bd193e28743d8879901f20af415f8bbc86fb44fc1c0837d19bd0e0606e8cde86fb332405e856f0ae6443464f8a1d0f5e1e9452e8c8d062204bc8858cbc86ef545c82a43438ae24434293873509f6190a1a0c1b1237505ae004816b0eda423c66e8ce512ea4402178c56f1991063677782af202d05ae00482f102d656dc27e818d0ad24264086834121ca1eb442b887319da) (ReplayFast.packedGroup 6 0x3e67ef901f053e3f0201bc03701f2059c0958109061a33a4396870328561d8c1b7814f035205a43dc414f81960334634412b8212053a07cc03701f22daa084c12b06ba03e401b83b9037a2dac6748c230fee059c9eb87bb0fda1ee430d82bd006e25e44ba80090212323c377912919ca2f445e29323058a19ec66586d719ba3d3c05e944d08be397a095c12b006e1fdc674412b806e04ac15e8c22825703e401b8341001200dc08480f902562dd40b39421061d04ae07c803702562daa1a0cb55025630c207cc0090ed603e2192ce57063f037c77243138c9a01642fb82a305e307b4a3a868684af0ccc76040f989c603e48c98256850b40342258f5484af00dc67440f981f2053e01b814f18620af401b8cf906e605b41af800902120f3440287ad22c234320a7c0371846053c15e800906260de401b830d079a05b401b830d100a05a63d691611995053e01b8ca082130c4c64740f9806e339407c83a90e721d948f7869706ee1c3a07cc03701f2095a05dc43f0c7100de004876b006d02662b682f080eb12bc19a4037813201d40b3818b0ae60ee4084814f066a125401b835d06be507462080bb1a6500de03a818b07720cd424a912106de1c0c0b48075006e337ca68856d02ce30946518a6101964f5c2eb8529026e1ef4086815f0f3251820b4c49522d61634396807502ce05a405e95eb1cbe307a0b4ccc71b8232e20a7c09900ea062c1dc8ced15260cd425783d482570024189837a821301d40c583b902560cd404c814f190a32441af84af0211053e396809900ea41443dc87ad029e15bc05e92c3143a0d744678ca2829f01d4098905100121bbc0c583b9066a00dc666916b095e05a4664412b813201d464a8a93174902ee05e8e5e813302642949571092a01d40c580dd12fd02661dc8075031606dc01b80f909d21ccc0b3857313f6441427980bb14c2299452b92cf1b82296a03ac09900e9031615e8bc080eb01d40a780c5227e1cb42b98037001204ac1af816d050a337c2b6831f224250ac1b78a850cfe2d5c5cb80bd27d245843df8b9f0f5e1c34a13883d151a2e4218fc037029e01d4095835f02da0a1466f856d018a44fc0048431150a32441898bab0f7d0a16062913f006e45ac2c68b67108a0fd45b2412b80ea053c062913f0a522d3c5c19571092a45ac2c68b7b16fe57845be40c582560d7c062803701f213a4004831f2242464c1b78a85050a28a218fc03701f213a418f960119210c7e0b6835f006e03e4274856d001241e46488a67062622c43df412b99460316062816d06be16348b5803701f213a439685730cf61d1c36b8883147e295c52d840b093e577452c40c5825616348b580c5001104ae8c98b5e818b294c60b8c85193214ec64e4075864a053c01b80f909d215b4004850d194e2a4c5328987185222cca51816d22e210ac06295fd06e60af473e80750baa04ac40b87be829f053c1ba80dd06820c7a1bac375227e0c945b6916b0b1a2d2c5b18b6714da2d92192c5292ae2125489f8bb122d612bc1924375829e0c7e3998573001203741b5874b0dae0dd418f907319221fdc676437594521dfc54b4341868228c45424341857a32020a7c03701f2053c2744285863e202a13bc4b12281053e29480371992337c8b5913f2ae22e3c24a84af173a57845a9403780121dac2b88341050a00dc8b594271946333413b8cd6806f14742b880370b1e0d0414283b506be0fec0a7898112fa33b41ba84b4829f062ca20814f07ab0f5466843fb86820a141da835f179a0fec66692c319210fee0c5828500120ee4a2094450dd604249619051026232e4af38cc6876b328c653895d12b651049918c9d19360d74af54341850a00dc1dc913f16e223e447d8b6d029e0ed2192c3251745053e396814e864b33441ff8b94850b037428e85710b1e12544bf8341006f15c41dc8285006e27ea0ccd2cd06ad00de0cc8009063e00dc666856f017a0c94651835f02da10f420387be850b00dc28e83b9050a02644118cec850b00dc660819900120c941428ca3232632442038b2c864b00dc2b8800918fa1dac6764285813233b20ccc03714c106061928c90806f00240c083b92bd200dc8c9876b294506061dc95e9006e464c34040378012514428e85710b1e44141dc95e9221a375c261857f01ba1a0439693350e6a1b7c16f906f0cee5214a3e932321124a7c1b78199033e06741ae910f0ac219143308495006e02f40c08e8f056e039414286bf1c2e08ec26e403781f2002452c8cb9099601f430882c5050a1afc84f823b1cce39b470b803707f51846261809709ba272c7368e171cd6184471c46818772147488285712bd2443400486770ed6334405e8681058a3acc1e18eb9033e3a3c0728e170d0747b448b4681812e385c662807d00fe28f233bc51d0ae24c54060859f1199193e24d94ec8c4f00fc49c45fd8ace56522fcc5f72ab917a6103956088a7155422945df8e661aa22d6c6030e0d16962e4935887f31bec1fc442b8ada10aa2bdc21529e515e624d948886b71ce41ad455d805e1a321fbc46707ed153e37a85de8a8b00c4489453782c62c2a299c04b234113ee256890489d715442ae44e38ede002207cc70901f1136e349868f0d2e01e42e244d9a45e1a3c34994eb00f238c226bc4cb1d511346a8884d6892f1b8c2fe44778b06)) (q (ReplayFast.packedGroup 6 0x82c0758eaf1d6e083416a47d58bc211bc256909f0c7e18043a2c1190415183e2f2876106f2536c2be420b9c3239e47218e651ce6082c1e5846717c111f603b80fb045e11f43198637213e183c1eb83dd0faa1d1423795630fa11f560da8b250c22386473c84671ce51d1625d81190067386407780328c1f183c08c80f101d611bc25a8ebe8c1f386473c8e651ce60f2c2338d5888fb03ec117807708fa1d143e8870707ae558c2378acf023239ec14c8e4288fb03ec11785e100ee072436186350c3e427c30783d707ba291423e84af0ae601e4989447d8966160423787d108fa067c1a39177024a046473d8e431ce60a64521411981d63b1476181191d5d1f463ca8e1901c23882307c07701f618d484f87d10796187c2f0860f03922c1c58288e116221c348bb874d0aea14dc1f695ed01d63af23e8ceb701d639923cac0e501d63a42336c0eb1cf501de3ca86bf00ee03ec1348f370cd91f1e71890f50e3e13c4306479580ee03ec134823b1e6e1c2c14984430d862b3a37fc093012e14bc449458f8ede1dac59a858f167919b61498ace80ef03ec02482690f2a03040518293159e1afc3db8aab0c6a2b1433687a30582039403b87e51dfe3b743e986fe844f089c1068fc08f6f1edc72187bf841639923dbc20d0f6b088c7d947b181e23d723d7c42112791e8e7268e7b1c860a3416087e50fc21f4c4458e7e8cdb0f2c7329017202a3ecc7e98647053217dc3ea86810f0a19a433685d10936403c8d090108f2b03ec0248795018200543ce820126a11e7e0728e2c8f3b1e7473b822320251e7611382251cc91e5607d804904d20304051829315560a4c07d822f0d7e2b3a3c7ce4d1cf2027c710478d9cca0394777429397e20a4c1488efe8f0739dc0728efa8f033e941028fe881f70a2c39a80fa8ecb3fdc10f8fe881f71d947be80fb1cae08747f4477f84163e2a3b2c73b0ec91de6980828a8433086471d82271f31086610d82191ced1d9607d87651c76088c7c5476581f6086410b8e648eab48d410c82031c851d460cf945c8e8b0f742008b0e8e770a2c39ac03f13e51c7643d8fba8e1f129c63c46ff85323f4207dc0fb05060a2c05386ff25fe39ea37fc0fb05060a2c05380c1005200fc0258e3b1cf225b432386f58ba61f1a2cdc5f10e220f2c309859b05810a7629981d31ce638840eb829d0f8a1f8c16083cb1cc91a261e587da8b771d841e1c60903fd0e962e98f8728f50a6e20d84212a3a3fca07dc0fb0d7e01cc1248ab681f703ec3878f7c851f117c7f9411781e2039477c40fb851603ec08b80f1205d045e14580fb022e293c078902c822f03c47cb40fb822e03ea126c5f70d1247f208cc6470d01045e02c85330506043c7be8ffb005e25b43e190b31ffa3f4477282ad1fe2001c7a4410f8232045c08780e51dfd043e08787d10f8a51ec2dd4119a06a3e6c087802f051e25b208bc1171f2a3e742e88647021e1d543e84117850600bc4b687c30f8a42cc3f1810f022e408c0038f62822f0f0c14a82c081f703ec39282830dea14cc053802f12da1f243e587cd0f3e1e2c3c281171fe63b947fc8ffb1fd2176402b86470cd603040238f1b028a00b41f68118822f00bc4b687c90f3e029c0728eef0e3a09347758117206e3b2a08bc145022d03ee1d28283014e1bfc7be8f9d1ee201a407d8f8b01a60f2c6de8c4f05363e4c0038f308dff0e942998283005e25b43e287e30e6a3e9437f8fc48e6b0a0c053806901f6034c6de87070e1f3fe45278ffa8e0f2b3c15e8b0e874b0e94383870f0e4b3e940728edc8e3b3bdc7728eff1dea075c3f3887a8e1f18040fd800b13e51c1e1418bef1f4a3dc47e18fc528f61f143f186ff90f63eec79d8007814e001a1d2c073047e18ac31986350c3e14cc1d280dd81ba1bd67be85bb81ca3b6206ec5bb03ae1f343c285d900e60a0c32f80dd0c8a19a40728ff881bb029c0e6832f01ba12cc060800b0026475444e92c51809197e77f8a4f1df916ee7f980e51ded0e9631586330c3e0a0c0538ddd00d203ec98780d308f211f425783a50b76197c378ca450b9e049437443a5839a0cbc1d2834107ae17149d088ee8dd71acc88c85d72b1a180c8f746e59c6222b236fc5fb117d1b6e303865d274e07fc3fb869e8db3181c32e84831f9206243fb86a6863b2c9c18e8b068da310dc84f46cb8d6a3eda35cc6bb1f6d1aa601f936c8d1b117c413458b894e162a340c10f28ea17e2330c04300be4ca411d809281a32b1c59080d1154518e6558807f1629184658d807d143d175e24190768bab51246b443798d2e21ba1b9cac3019e2c221b8c37906e62b041b88abe86f32bec561838515d90dce1b9837915d5163e2b991d28afb197ca86453baa364632286c50d01963122286cb89019e2d4224fc0cb019a2b22227c6751c61112e59483ed163d10f632b80b30fae0972218c5c92b8510ae2be879d0f7220c490d4407807e484a1ffc52302c50fee65583f587da32a21eacd5107da35621e6d099195d0f2615d8c08809b429402643ad875a52e21dac4c307910deea788ea08333113c0cc4375984a0d7e3428cd686831bfc16d918a861f0db433d82c728120c3629c85ce82d302f475f414f9ec60a8c7a14037837e3cea004c4e300121dac01b412b9cae3fd420f8ff2821304dc39984c30a461cec46483d10b89) (ReplayFast.packedGroup 6 0x1dc18785eb10524a62187c873113222541de80770f6e0a1c18786070d2a1f6c366d525048d0c3e1438283009212fc1de86c70b9e224c03b917701821d3405193430a9215d44908171061e14dc37486a70d9a12b423f88b10f1a22b4ad9478d8f061c443c648b195a22c9c4f08b1c8f6f22642e780770ef21edc2da86030c0a400c45848b3873606e2458c65d0b9e1d3458185570aa6097443b81db002a1ba41eb83dd115a06e4048819d03cd22b60ac81550a091ede03b82690cba0ef436388930d4e12b4241909f0fa2201409188a90aea290c3db8eef1dfa3bec748871108ce2c9a454c74d160645dc010825c91332c4c44ac8950ede1db459f4895966e1dac59c48938392073414148898bf63144a7e82870026220242ec8e111de1db447a484795722abc3b78ab4907f2c145888b070a6e20fc584484395a22b0c3b78acc8e0f3d847ad845f1eb90ef603b85fb0b9e0ef4383885d2ab621144219345108e14e2421c3bd0e0e217403b955b108a08bc11d884510ee210c14348779f9209a43e8485d80ee0ef42fd85cf0ff60a0c143804927c608bc42143bd80ee1abc1de885d2732556c34b884501b231143c3485da54e01dc2fd85cf10ba21dc43d85391103073432e8c3690f7234c15d893690ef18fc8b5886f057621ce56889a915a521be55c9337157521761de807710de01dc357885c90df1abc3bc823b04d200ca3bcc28b108a029c060800b007e4a641cc91d4877b01dc35788270c660ef4347869711fa1de442ec283050e08ec024932f0f0d1de695381cd221e1fd43c3823b0ef10ef695385cf077a15cc86f874d0e5e1ba21dec3bd1625211e743865d04ba0034a7e4845850619749d348438a022b3a413c827057a5152420d4d31b1d20f60608c0d0a0120d66de9169037120a6141865d274e0e643084501809209a406080a30fb500ce3cf803286771abc28084b285d301dc34b83d707ba558c41483dd07ae0e8c0dc80770ebe48544ce86930d5e0cec046852d048e0ba4460433b80ee1abc19d48298d8e08ec3c3482795860aec557482395a21dac569416182c2091a10dc21b0406083c7cc421b9ee2086c7e0481d9822314a062c0c505765462062c0c517d1206e02194ff28c5205e7df845f1f79204e3ed930310173f741468fbe90131fdc7e448078cba4d7ca7492a904b910562958f7e827b197435691190d4e04f404485850c06105484d48059d7a038477b44a389464092286c50d1da1200e35384b30a4e3dfa400c71121011fd606c91ef1f911f9e30381228fb70a44771828d1db91ede07082971d5d0a4614889f08f3f03c40758ebe8f0f045c73a80e91c41184612086071e8d101e3cf8ed0862f101c12440fb88ce3fca03bc31700ee3fe47fd8b250c2203ec2e786e321362cbc7f9846707da3ad458d941b0c6e080449e8ff68ccf2724507876d14051896021937c8c230c5c03b80fb05a62cec3338b350ae64d1c3a68a1f0e5e1cc43088ab706423fa2308c8f103923fa43888ff70c4a08ec3088e568ccf0c5c03b8ff9167623c459280fb03921da459e872d0b9e428c8e985eb221e152c2ba8663213609a4330cff30c1f119c75a44b188ce118c7f986d11fe90c5e07d80771ff21b0c35f86d11fe60c5c75a846715b90c5e07d83170d7e18cc628431d893e2a7218bc31d00ee03ec36186bf0da23fcc3078ff91fd20f743338eb508ce2ac45938321062e286c57881b5242a4da459144378cc22c9a18ec60f01f61afc2f086c300ee3fec7fc8fe9063a10dc258909f0c7e3fcc30084671f4a3ad43858e5704220d3a21bc60f00ee3fa418e86bf0d863fe407d86671d6a1e1c23384371fe50c7618e8ab08f0f178484f918f1fe6428c2338b1319a21dac59346678c1e1afc62880fa8c1f03ec35f85e100ee3fe47fd86470392080430f8635047608bc84f8e571f4a3fcc0e185f707c2174430783d706de0d3c75a828708ce092c59388e70cce2c8c2b993128ccf1da4594866729164f7c9cc887515e22bfc55185a70e521fd2307c07701f61afc31a822f1f4a08ec72b861f040217843618ffb1ff2072430784af00f20eca1a7c04904d203047e3809b069d183e84f8ff30c8e183c75a84670ea32c9c58386618ede2c8a307c2691f8e0a8c126846f09650de635f85e1039217943a986c31ff618fc8c784b30bfe180430783791f4a3f1c3308e5704220c4a3a2d3a1140e27143b58a0485e317dc17845f9829a067c149407780ee1afc572458f815a1d4223ec1f3076d0b56056945c80ef03ec622807680c30184047815507b90b4e587858f1675088e851951480ef11f407d85ed00ed082e05680668233046470c8e791cf639cc72186470ba217e444082d280ef082c23e807707ae0f743e88bef0fa2558c23781190f6e386473c8e7b1ce6390c23382991775082e23e80fb00ee082c3a2807905aa18c420d85e103921f6c3c380eb1d6e0f2c1118be885ab03ec23e8077213e1f445f782d48e8b082c23e80fb00ee11bc2f081c90e8a0f943edc49721351d163e88bef0e89082e10587068faf0964a8a420b88fa03ec03b820b0d851f563e88bef0fa91e1e70c8e791cf639cc1fb864708ce17443c347d580f21f6a105c5e103921f5403c87d7086e12c43e88bef04161f6e0758eaf1d6e3a8410683cb2ac617945f647d78bc2427c31f860105ab))) (q (q (ReplayFast.packedGroup 6 0x3e6473b82071f81053e0a78f3a8a03189c2808fc5053e3f8a313cfd920460a8c7dd4615a78612b4a92460f9f823dc410f8fb28c1b4d748ff945c8a030ab41538fa089bb191c33488630ba63e6224fc7670965112e87a860d0826105c259443788c2409a21acf9d055e3b6220acec5055e3a421e2ceaf01c63b721ded43908c6117c75e431d8b3218049ab8efd01ce39e215ecfbf1c86039c76e428f851e3f147d082a91db90a3e14783c505463bfa147cfe3055e3b8a03bd02f055e3be201dc2bd00ee00ec2b9874d0b9e0ef42f58893051e3fe4396872f063a3fdc20a94270d4510565928b1b213e3fcc1f6842108ce2cbc72b8eb52376147431391b2863b4e2401088e7063a12c475a43bd80ee00ec2b9874d0e66211218ec01301810a3e01d85730e9a1ccc2e782bd1ff2224c03b916b051e3fdc36384af00f221142f5909f22ee3fcc2f786071f4a0c741de8324863b3fe475a828708ce3f2418e4325809209a40608fc7014619243c88ee4851f01dc15e803b0ae61d343978ff911261abc95393891fea0f9414788e6863b2c8456380cf1dc903f628e84dc81f708741028e5726ae3e9201dcae500760af47fc889300ee173c07d830d0cba03f4a0d93e30bda3ad400980431fe630dc72b8467082a18e207ec28b0a4a0c7207dc03b0b9e1b7437186e1064a1c2415e8ff9112601dc31980fd1fee1b1c18f8eb5050e197445881c70b8a427407d88e6877b3fa410982291f4a1f9c72b43258076224c03b83250d1e1a5c3498079186d0c9601d82bd00ee21742e783051fee1b1c18e843510f60c34a0d93e3077a3ad40218324886b01dc15e803b10ba0c747fc83051fee173c3718709063e20f414343f78eda2c8a18fc2010b9209a47e3905710f20ec430c8613083617cc9208fa51fe608b42108e56863b0c147fb85cf0dc60a0c44086070d2a3e949a78500860b17ec31988810619071e9c984ad00f243d201dc03b26c2071c2e78305057a00ec8e991170aea362c7f38c91063a3fdc59d87111fd10c7612c822f1fd20bac7d2430580ee00ec0e388452ab64d820e3c03b05a503461038e56818f0c9475a403b81a200ec0638077038e1a3c2e7955b05d1071e068803b057a01dc437813d050e19740e386a71f9a17ec7d28ff704263fa20e3c03b01a204f414382bd1d6a3fe421b8ff508c64daa09ed41b0b9d0346141828b014e0af47be803b018e01dc422955b10de0304005803f1cae08841038ff726923e9201dc1c7018e0af47fc889300ee00ec34b807927324c8c06c909b1dca3fcc18e80d10c1e09a434b80790d26012406081dd002a028c72581ff2bed00ee0e380c7057a3fe403b887300763ad4143865d060a1b1c21b86a70bde3fdc2e482010966106c30a886b101e0fdc7f98f77086a395c09e831e886f01dc32e85cf0bd6031c15e8ff911261a5425688a9213e15d47f9816308ce112c593876916450c1603b82bd0d5e08ec7fa80ed1cad00ee15e889300ee0124134803b01823f1c00a80a31dca57dc152849f019e181c0ff8ff1073e2a9201dc049097e173c2f58ff90d2a1a448bb85c5060a00ec3678fe6838f01dc06380fd8ef20a0a063c2bd1ff2224c03b88990d2e173c03c91950ea2031c42380fd2836426c33040fd908a3df43fb935f0f01031e44c875111261a5c03c91950dae3fe410085010bd6426c6c584db1fe63f9c36483e10ba2071c21b8ff708ce3ad41348fc70c92415c43a88790b4e0ec42f98fa5045a395c7f484212b9100ee0e3909b1fe617441f0804904d203047e3809b014626ec82b8ee51e3621e4063803b01fa1dea21bc8990d2e19fc35786351fea20fc22f84368a033fe41458f7d26f2174c7f981d70f9a1e1442586710cd2117c2ce8ff50d5e3fdc30a841b09650ef670086c11f4a085472b433b81ce3b9215ec89300ee173c1de82bd0ae61d3432c833b0dc2149c28088f1174d140615e833b277e15cc3a6872d00ee19648b584af10050cee57282bd077a1b1c8b5833b00ee15cc3a6872d095e209c9a380970e66196442286a70c0e0f5c1ee879d2ac62aac28087d086770af41de86c7095e45ac2b9874d0e5e1cb42e78077104617ac19d934710ee0a1c33b86e890ef4d1c2b9874d0e5e173c2f5916b0e661a940ed859f27f21ba2411c28305163f3405392ff04850cee15e83bd0d8e15cc3a6872d095e45ac397873300ee19642e788450d4e181c19d82870a02208c561433b8bd61a9443b81db002a1ba49fc8091293a46ea15ecae506760af4186487ba4ee2aba15ec2bd067601dc43d83bd107b1b1c414c8810d2a225219dc8930b9e0af403b86e3077a1b1c24a86d7117e4ea40b19299105223041438049097e20f4566814d0b6206e408689e521361a4419d48c180ee0ef445f85cf057a1b8c94c882902c6224c26c86c70cba22c41348c370d4e0f9447384ad090620141f688e2917f224c2e782bd00ee13641de885d06e620f6363883d11631a543638895882a12ca41ec893186e22043488283050e12cc024927910790dce5668ad30eda2b0a187c8f50eda238215ec5cf00ee0c3c34782bd104e556c42282e9a7c636e429c42bd80ee0c3c34b872d0e9a158c1de867f057a556c1748844857b210c3638495057a2c345838b1106e62c24289922325f51ede04681b8861f21cc18782bb10dd0c3e44c83bd0b9e) (ReplayFast.packedGroup 6 0x17ac7c883bd0bda081c002866f07762f4c25b825f0b9e17ac35c89510ea21b7448594b5184a1cc422a8663125a0a941e98f3b05423b423a8c213017a4d8235cceaf1d6e084470c43bd800a19bc25d83bd088608245e943bd91822f4a10ace2d02d33a840768f5c800b19bc10383bb0b9e00141de825f02d217b421b85ed0d4617ac5fb821318c60a947c88489121e111c35c821482d314046318acf122605a21dec66f07762f4c1de8ccc8427364c6c887691b29053e3ab8c80800b173c337820707760f4c44886b10bd651b40a782130dc617b47c8843702b629fc0028f0c8427421c7af8f3b04263d520a7c8910d62097c0a78c248d633cc479d82051ea919be163820689ff002465544e3964a35642718d9088c736546ac876d1b210fde21b83f71649081e10382ca87ef00246ac420790f6097c2e7887b039a0eec10383f70e5a13643a688470ac615d40048be717d62f945f08513056e129c8d680bd022a3b0c7578eab1d7e291c2e983370d663b121fbcc01040f21ec1dd846307ee1cb485191a30e9a50ac2a5866f00121ebc27f82071aaa33fc6238d5703c612847df466f839a173c26c83bd0ea1081e10386bc88c71ac410443f78776118c1fb80090f5e1af431883bd122219bc2548d5687ef0ef459483f7160d118e1dd84630f5f1aec10444639132002435e8905040f10dc15987af225a25741038f9b08c63aaa4aece7908c638624a8cfa11fa60844726487b87760a2443d89158392173c5228c01283a13642ba88471b1600245da8be517ce2f845118bd890f70eec14485cf108621ea482cd5d1aae1da46ad487b87760a24385887b120a1ac43598914922f1a5461b4915842a243e7578e4301da3efa10ac90f020e18e410a80f8921f3d7c10a8e2c920b0eec144870b104621ee1dd82890b9e1c2c43d884380864f8a385ca450b9e072449b870b264613646c58843176a002461a8c4b189a288c623487b851e1ac4359958b057a0854461470b86e61a4e0048c188777098c1dd468f9ad2002459a43bb8e163cdc34988910e1600fc349827107761a3c13380c107a624244a88915122d1a3e3498271077621ec2e786e10d260eec481870b04e22424347936f121d1a3e147894d0d1d21ee48492a72706421c147470b8d2609c4482469387760b2a347c03f0182173c37080a92a72188461b91770cc5112e22588468c5321ec225c00917d10eee1318271058e0eec22586b10d661a3c349862911fa30dc00f8011018118a6104885d108d112e1dd86b1041230021ddc2c70c521c2c35d922f0b9e1b8c9bc83bb007e1854060844b01521cc4331470b8c5248bc35e86310e162304600485d80122f22314c6290d7a2174a0e85cf0aea4de41dd8615051e210c0048209176d217640e885d107d18a635d8a3312ba25bc314941d0e5a428c2a58663221e48cc00f80c092df428c953918e92bb209c40e495580da18ea4a9c4bb087e15542474951888654e249ec60726be24f40fd49499176250e38f852b012d24fe410948b26a924f600a87f70d491ae62f090c2877b082446086b905660ef4488493997fe03345a34923807e4f6a48bc9131221245647188b1040a3cea489c70f18c524469519010921f17ec351869f0eb6196c8e790c2921712ec310951e8f5f1ebc73a490984122242482c8c1112123fe7df8fdd054640ba47bcde123e20912475ca01138e1db450648c1918257e47d948c19182081ca008f8a918338ec1028e6490f301a435646399c9a0a7c738460f9c9a18e473d42098c1e082480982051f311ebe7cb82071f7d1e0673a8e1901c638823bed0351f860ab4810407780ee3efa353c7112b8d17662e8878088b721d443c888b211a108422d8f791fbe08840eb445b88b615747ce877d1db1116e819877d1df510863538e7a87770eec3d78421204e40a45278e7288430eec0eb85d90f9a1e1443187812062108422d478189ba415c7f143bd877a409c1de8780854b0a9446048e398363eca469c8210d620872466d03108c63b02465c0e31d8123265bb8ed0800300046e582a11bc923167af8e2d1e7617cc3b348c39c420a8472642a5854a3b7414f8ee2854b0aac1528fa091833bd47dd82a11fb122fe85c89e5012d22c67bc8f7105423b62104c2090c1d22a695389f890ef3f7c153901e90c739e473d88631ced1ebe7cd8f9d1f3238ec3d78f94843b08747cc8e3b04523e2a10ec877043a087c73b4895976e2f0c3b68bbe8897173c37083af051e112c4aa89490eda24fa43bd01304423992439d0331fbe0aa477d486f8aa6155c950935526ae018c04981370882512a42ec3bb0c2a0a3a225c44b186d082610982091f1520fe5f98bec882b1054757483d9d8a3abc1518eb0904f0a3c411c501020e053a21bc3bd205a10dc761478188c23b0a313c7810c4d203e75085cd1e611f9e40187e704123e741568f92900740cc156901e8fcf1f9c1568f9d0b9a3b123f3cf930b9a3aea0fcc86503ee07e412d94db0b5248723c8c5f10ecd189e20a84350ef617362f985cd0c264c2c7c143bb8c4e0eea3c0c43504121dee81982af1df51cde82e87368ef3124c25946278c4e082410a8e3a88b740d48188f9b1fc239e47e185cd08b51d86a0c81ff0ab618243b047678b9a08849bd855c8d4f39343be8e208cc3393473d82a91c4118e61518e428c4f)) (q (ReplayFast.packedGroup 6 0xcfe1618239051208f40b48107037e06f40cd87372a2a18dc17e85cf067e10dc23142ed851238ec70c85d32abe1f343c282ed1cea19a432286472a1a1bac73d42ed9c32557c3e687850ba62574338407185120734182800504020bb41a783790bf61fec83b900508fe0eec0df81bd026601c44fe86a5001a00840b9875f27e6372c06f8dbe87773a8406f8ed086f310d420a80df0cbd0d3e1a78ebf01be3be21a7c0ed01ce3a42176c3051b6636d470c8e2101c60abc1558e751cf639c42fd87fb0ebe38b40df81bd02664fca10bc00505860b14131810f042e0d3c49680c304c60b14161830504720adc1008379020e06f41dd83bf1ef23f642e9947b07820bb43e68d690bd21e147b684a71fb90efe14f86491f260e94998901a877750d414f828486f308041b0cf311e8619241d293310e0d0d3e182823d069318e4186c1071c59085e00282c50586098c182823d04720804458821711860164017947b0f961e2c1868337837e050c0418323883612ea10bc5d305860c1411e82390402085c017947b0f961f343c5878506460cbe77c82a11fb90c8e02c82c3060a080418681bf0286020c07387a90c923b8a186ca791da10c165678009189d085e71d8e751c4239342e982a10c921c643879094821f209cae6402d8fb657da002c005005a173c421873a81e33fe47d28ff71fd23b947e380398b921a9a016c21717a6043c0788005007200b214dcf491dca0ca47f840398d8e0c3401c866f002620a201cc5cf0dc61b1c14580a701824de400988810d2a181424f402d81e2085c002803b10ba00b47218fa501ca3cec76e93292ac60f5a016c039000a085c078810f005a00ec42e829b00b203941ee83d706460c140a28efc864705143e8430584d205143c1878d0fb610c214dc02d0076217473c8e770b920f741eb8e650e22100c7108145a652558a01cc0050076085c087885d01e200b401c80e5028907868558850828b1b1c1eb88450736446477d8ed91dde17cc08bc7110ecd00e673c82830516029c01d800907ba0f5c01c80c0805b00ec2e7885d1ff2395c7fb85c9022e00b4aad8597061900b6a368f1b0be601641ee8fe90e22051460586132b86304c51d856910e206bc3c58b49065e00b208bc5cf05163df42ae87cd10960a6c0f0410f81e2085c00286bf17a503c610b8bd3000a043c7218fa5022e1abc0788fbe822f043c7e280051f863e9472182170076002408b864701ca03ac76e8eaf26623ef413485d125963e8208bcfc3149e3dc2087c21717a6001410b8117021e2224141865d060a1abc44983dd07ae21141cd81b911ba2792182c03b0012249c182410f821e045c10b80050646001436186310b9e506c2f684b308de0462197c1671acd0c8e7fc85cf28363ad42588bca821f001410b83230d860a2c2998283265600a408783bf1cf10c8e72b8f7d05060c8c1454117842e045c12c950a85e3428c41f411785e2045c19786af066e00ca197c32f05e2045c2f08217000a224c01d80090d860cdc1a483d707ba1e540cf956327aa11bc8d081188693249c41f896f0d8a1f5219bcc51022d0cbe1788117042e001401d80091cca0cbc3578033007600240248269051b393414682c10fc2222c997878e865f39e473d82990bee191c1978287058216443f082e705da0bac4248e711cc21a1c1a5875306910cbe13487a285e3001472b8117042e0bc43578ff507761abc7fa8e5700924cbc19d42f19fd201647fc8ffb055a3fc417883dd069e3ad47fc889309622fd45fc892b01be1da47728bfb2ac61b141bc42f19ff23fec3238893007600245f38927107e2fac3b483790d8a0bc45f0830317c50ab63238757055a0bc2191c02f1ff2029c060804b12da293c7f987cb1ff60d8435785451fe9045e00282170646045c73c828b0506029c07880c1205a1abc0874117800a085c1918337022e0f5a01cc0291c76174c81c87c50fc60b0414b80391c41045e0028217066e0a0c145932b0052012c1df810f0d5e1974197839b27aa045a087c28b0096043a1dfce3b1ce6174c81c87cd0f0a19c4334845f0c8e39d43578e7a866f224c01d8009124e20fc95393230e5a17945f08be51cc618fc3628be3107e00245f38a112bd605b45a183a917bd0c8e141828b1cae3df47f4802f066e0f5c2e78ff91efa174c01d8009265600bc00780471e36051481c87c30f9211143f88fe706461b3c1a58616866f3fe42e98893007600245f38927107e173c95393230e5a2f849bc8e631fe618fc22f86c51fea2f8c3578ffb066e44ea107c7130e2a083a103c2071ef9083e21986fe841b0efc107820d1ced08967d287b51c85085e10b86b90efe390c0028fa51f6608946228fc08eff001435c87b51f491ae610b80050f5e0842331d46d0b9d0ef672b8ff5077703b475a4211842208343df42119cae08447f44217800a0eec7d28f71042e3eca1ddc005040e1dfc7be4207840a080c7f440d18eaa03447be40058cc600141dd83bd040e311437b93b11285081e00283bb040e1ae435847af808619be9f185ce87770eec3378005077a1ebc103825f0086173c88b826723a617ac64883d312423cec0f190848f5f096410443bd877a198e4488206877b00141038663077a1ae61e990d28cc70014337820704ce096422ac3d312950ef679d956b1ea900161de85cf040e) (q (ReplayFast.packedGroup 6 0x2b4045828b000a0f741eb819f01a60154ab1846f132e18d411d803b213e00ac01986af023100ae31a828b213e08ec0e182011ff2395c75a8ff3096200ac1f080ed0ba23fd43578ffb0bee191c05b866b10ea42cc3ba85a722b21b2416782e705c23f9a042c0050072000c145823b00b31f44063403181460582001c031007200ec0048003000900c601c8005048e065c0458039007600240028201010a01241ee83d704d20abc29980c10976026c051841b005a05340dc8143017e016401882c10fca1f843e9888b03da167407281c51dc500c602c8fc71fe63b9401887190f110abe01c80850092065c13480c1014600b43c389131fe9065e01c8005032e00ec0048003835a09041008002835b00e41578004832f00e401d8009000a08040d6824304d2012406080a3032d0cee28889fe864b339c18c8a5e835b001431a9203011600e44498201148a4d0c11f804904d2030425f83dd07ae028c05488a9005a04940a689bb0372489c0d686af0ef106b63c381ac85af15841a680b10d49000e1348f3700050abe11d8734855b00b4182408b81160a3601c8237807605ce0048cb2811700e40458005046e0a340b9429b81c23b42146c28b04020a6c8fc85eb0d7e0a1c36386c10cba00ec00488931eee0ab4150828d21ea02f44df428da17248dc14642ad807600247fc8eb51fe6119c4df90f51e9248dc0df429b8d7e0a1c36386c105350a867608ec31d220ccc2e4840285370a2c01d80091eee0a6c40282a101c202f477d8eef0e22356a150cec11d220ccc2a6429b9ff23fa47fb8eb510023fca0b9c039046e05ca146c1bf050e1afc32e86c70076002444984b30d3a245a126c52d037d08de01c808b000a18d4145823b046e1abc100909f096611bc08c8ff91cae3fec02c8647049a0ab4157829a846f078414541e98476078601983bc835b3fe472b8ee51f8e3fd47f98719101a1512078cff91efa395c7fa8ff3083e1a32001c02d01e20b043f287e10fa6222c0d687191dfa3bec9b185f3000607b20d6cfdf03d23b8a0cbc049017e00b40cb81e10f05065e7fc83250be63fda0c6c03902e7091c00241578072090400240f98076002442287b30a19022e0458049265e00e4134802d0d2600ea05fc28d1cad022e01c873b0109022619d8ff4810b001401c823e80e3101c7a44039800a0b0c042807100720cfc7e080050b9e3ecc79d8711037e0bb46f086e3017e496425d83f6810b01c401c833f0d1e3f0c0028f3b037e09c47b88245011a055c1318f171f42192416b84a709763efa01cc005058600e419f8071000a0804347808904be02148188ec31f361734384876f06920b4a042c039067e021412f8305015a02240388005040203e40b9900900be503415580d7020e06fc0cb808d011606347e486c1090e06b4a8a8739024a47141fb41ad9f9223dcada86f90ff5063639b8d710fcd05ce00280710072097c12240f984be0c141008ec11f323d7c2e9955f020e1f3440187851f921bac81588cd0ce10216044833f007201c4002825f05420c1412f8237039a08040c682ab037e06f40aa8085011603e40b981ad00421a9207cc0f905a60bb40048333069302f46ac40f99bc21be407c42ed85a600246b742ab901e1c447aa418d8c4e1c440c642a1848a001211bce071c123bec760877b11963d7c06f82ab205606fc0de8e77203e02340998159097211fc282860301f31d7c3fd408984c600e600282c3067e00e40028089051208dc1828823069203e4083892d03ab05a414f8eb101da3f720b4d01d01da3aea07cc92d02d100e600282c3000a0224144823703360cfc0028089051208dc038820100720c14ac588e30be61724388861310d620ac07c90571dc503e606f82a11d61022600282c303aa0cfc04482ed1fc102260028071067e075407c80a3018602d415b83050d1e0d5424a933101ea1e6442d8faf1046120c25c80d70112147c66f4355860a09c41008f3706aa0d8408383bf1ef23f74a3d930b0af50dce309886b105619c21aac349060903e6182833701f1075619f800503aa3bf41618fe105420c120eac005058609c419f8071000a08041aa85f30b920c1445888e30e22184c43587c503a90d561008fdf1df610247cc433f858a001219bc1071ebd0c361868e70857b0d3c3c04217855e570a0cdcefd1cf2037c76140399cee393471080391cc901c60388005047a0af410b82c5066e098c19f819b121d0cfe19b82bd000a01c410b82c504c60cfc7e14337800a01c415e821704723dc411e8e431f8608041448fa10c920cdc49683a52662205a19bc005057a0b1408742bd8586001210bc00500e208f472182391ee200bc7e1820128f20b143e5878b1c863b7402b82bd066e3cea038c005047a08e40388e79042e0a2476182c5082a0dcc0cd835486e70014038823d1cf2405411c821705123b0c16184151ec2041c3be873720420dcc1e080bd188d105606f8efc86ab03b4816421780e2001411c82c50586098c7f082171dfa0bb6182829f2042041c7b042179f360804204419b8bf6175a038c00505860b1411e82390402085c144807105da0cfc2fd87fb1f92175c39c87f702d2041c0df81bd032e066c8f5835509e6057c79e85ce867f080411c823d05860bb4144833f06f2041c39b92a52a290de61008f631d423cc432386f52abd) (ReplayFast.packedGroup 6 0xcc01582890456015e30381fb001619ba01ccfad0e3d00ce001802b051208ac017803300720b2c4478073000600ac144822b0596020c1148057202e3f4c15384552019015e02b8eb6810740cc0158ec100060a2411582cb00ae115443b40579dae2b3a01cc00300560a24115802f00660b1c01c80c300e6245438580570452405c7e982a712960a140de4057a0660cdc43b403985122454385887304520792019c00300560a24115803900660b2c09185a91f2100ce01c802f005639dc70c8e4d013a00cc726886310ea222c04d9362806739ec21086610fba2b3c3c280328073000c0158289045600e402181230b52077a01cc02b05120b1c01c809b0e1500e6330870a806702f42d2402f800600ac144822b26a2002ca7e402b8056000c1388f9b006608041198231058a0b0c81890151cf21574388802f0f961f343c5884b0072039c4338efd0646015c0418143037e3d82073d031205a108c30c4039a0621e4481a40338056039c1388f9b006640c41658039111d00ce13880330005039e001811910421acc7008e79205a039c77e4119858e09c47cd8e0b1c1a000c81a808b20621af42f880e51cf24a844918117a6ae4d5409b84410ff9039611087670e1220fc17880c78e061c02045c6bb063a40b201cc21f202900ae138800300720b0c01592a112464d5c9aa852d026e182c3048c2b0e9a151c045402b807200ac163821d111d00e601580030072208406382cb022e0804115806910ce06249ff868f01ca0d840df80b72326545208bc0c7000600e4410802b0596080411581170b9e000c3038119060a000c29e84bb03fe25c42b282d3037a002476880cb17150466a8a86e305c9045e00186070d1e039408b8119037a06362b281578a7a07fa08cced101ce3d7208bc69f0d46545432d9067091903967268e3b1cee39d473286490ba61c4425384a90cd6477c30c40c7858a00e4001805b8c0e14f40fd40398056000c01c82cb045608c402d95cd013602fc7af8f631e623d542f88116817f01a40df8107016e468ca8a40b7a2d222ec0ff409b9c9a026c73d405b805600e400182cb0b9e08c4115868f2b9a198402d8495016e12dc29e848f132a1d8205bc6d72a2a1b8c6838faf10ae186c945845b0bb1016e02d8eff01ce40ba02dc05b094e3be41548fdc80730b1401586bd000600e405186150c1a09c404fc21d1801026e153830c807300ac35e82b7000609c401c92a112464d5c9aa803f10de04dc22093430e9a022e2a487fc8073000c01c853d010b000c0fb81fb0e0a428a01cc53d0071016e323808505523bec02d8ed8810b3de47ef805b84420e9201cc03903f617bc02a805b20663e743b382210e1220fa02dc05b1df63b641108a4e80b70aa47bc8fdf0ece1c44a1a4055843a225201cc4211cf61f7401bc78509b900ce9a8800b002a3f2a015c0030466001629e93508007001401c803b0012000c7e18fa50056016c1238033050e021475740338482080404f402b806e1c240018fc300723e94002820100560a1c1458eaf00663f0402a80ef01c23efc76e80eb1c863cec36083290e3a3f1202ac5c9017d00ce001802b1d5e00e414580371f8600ec00480050c6618dc0198d588057000c7e18039007600240028201011600ac12082691e6e015201bc00300723e9401b809b050e3abc05b808588ba021205fc7e50fc60ec441586190c26106c0198f6c816f000c00280390136091c7d28eaf051608ec0758e42813700dc0018fc3007200ec00480050402022c04d809f84d200c402a409b82ae022e0d6802a80ab3e947d08edd005a168404f40378072000c7d2800500aa00dc143828b1d5e0a3411d86c70d7e1b04042c0e11db900de02a8003007200ec0048005010a545439685cf0e9a15d466f93791f7a0f540468036810b02d402a807300063f0c01c8fa500760024002820100b63f0436385c9092a055c1348fb31f421c443248d6b1e7606fc0468d53089a21843cd80f3052242f202dc039000a015411d873a80ab000c72180391f4a00ac0758eae8067119c84f8fbc805700140018e43007208fc024932f000600e43924003811600e4002802b07ae0f74001828b050e224c1008033008608ec22e88350c86016c2f582a100aa32440708eef05d63bac1a582de80ab0f7441a845d07ae00ec42086c70d7e19740e3805503720edc91b834b21ea24dc14b80bd1dde3bac175899280ab06bc1cd8253012100ce0458039000a00ac001828b275a091c31b84bb213e10dc019812b1aed00ae01c8003050e022c015845d010900ae02a802b0072000c0028201016d016e1008ff91fd23fdc772809b0e22172402d82171ff502de01d80b70542038405e8efb1dde1c446c940b79fd23fdc75a871105dd026e14382011ff23fa47fb8ee50be61c442e4805b0c2621a485991ab05ce0bac7f394d70696007416e40858056063202ac03900060a1c01586bf0d8e001402a86c1048d015601580390d8e000c145803b000a08041238f7700aa0a8405e80e11df63bf477785f30e2217241b9405584023fe47f48ff71d6a3fcc2f987110b92119c1b9402b8072000c145808b0076001411d83dd07ae00ac14580592ac6067c237805500661b44981811880ab0a2c7fc8e571d6a12c43a88ed701da364c6c88b970742144cb018c90805700e40018287010a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfc268405b8052001411b40078006016c09e800680ab4e0ca8582bb10a5011e034819f27fd00be3ce8ff71fd208a472b40078052000c141800700aa00bc014800500060f740158bd3106a4d54013402fa91607e2015d3832a160aec3b28f7c804f08647be8e5704423fda003c005005200ec00489c917d20a0c05380030396001c10e8f2b1bb6018c01f919b02aa4a1c0de802702b21324085941705b2093c8b48222800f00a4002803b00122fa40018601018a3df407d8fe8800b000c0038029005e011c1eb8005045a00ac1ee814500b100160178049018202a4010804703ba0294003802900060f740448dbd07ae0e640158835016a00140a2822d0d8e1254303803b0396173c9a19177024a058c045878d00ca4cf4673408b9ff23fdc7f48711063d0226017804900060014036c6072b6207fa023c003000a181c0038029008e201c14340478006016c002402b805e000c0028607000e00a4117880700520a1c015802f8006001400380290516211430383d70732055a002c00300521afc3618005008e001c2f0822f0c020f749a8937700da36f40dc802f0c7e0cb4a3682fc805f198c043400580520a0c0038003000a0f741eb858f0d7e18ac31a863304020a2c36185330c0200ba002c0290d7e000c002828a810b00241fd84ce800f001c04486970052021436380030c0e00ec004809f0db2022c2b287b304a607fa04fc00701121a5c01480850d8e000c303803b00120a1c433818d0115022601480850d8e000c003809f0db2022405f822d04d2016205fc089010a00a439d8248813f000c01480850d8e001c14380890506012430381cb097e14f40ff8c05186e49e4aaa408b837a1432044c003000e3804014860701124d5c02c40898006016c0034085800e1abc04286330c5602240148003045e0a0c42280570f661a5c0de80f8811300a4001822f0506211432e82350c0e072c7e68745127617142a58f9f03fe0d040148003037a0b540384085800e00a40018e01010a1b7c02c40858006001c014808526a224f400594fd0505021600386af0006181c0e580851f9a4d447cf801b0a9624ea042c02918a20a0a041c7870112395a003c0290d7e001c0018029051608bc337800b26a1011e117844300864f6a017c0dd03a6395c71d829d1cf5001e01780a7000600a435f86c303a609a40038047010611e4a084083800600a435f8047005e09a436181d3000e072c1d793cf2856241a023c007000600a435f92a717de0ebc30081cb21da50ac9bb4007805e09a4053824b000600a435f86c303a602d424a8601007600240e592a7010618cc31a87450b9e29149a1893b018215242a585630aea12cc023808505aa5044240881d011606fc0039185060e141c16686cf033234740b681870f561eb43f98857067a16241c68d6c811704fc0d3815b060214c2042c493244e06fc038408380521afc02ac005000500be01486bf050600ae0248003045e56c49a84029800600ac01780550c0e1fec014805790120622014c029000600ac02a802f0c0e1fec1618263046208cc02b86f71bc206fc037c3bb1c59015e0148003005600bc161826304660b4c17680091ab202f412b405580520b0c014802b04be098c02a83791ec10156015802f0006098c01482330b9e08c40df81bd017e01543d980b3091e0af202ad5150dc602dc01bc9e3249500be1628029800600ac0178085005100ce300935100de2552014c02f0052382c706800300aa18049a8937700de01b4041402f8052000c015802f04c62084700819a805f0b1c0149035000600ac12f8f9b1c163834131802f20621af42f880e51cf200cc03193570b7e182c3048037027e015c168800d0882097404b88ad212100de0de8f608053000c0158029006e0216303893d0ff500de014803700ab000c01582cb111e098c12f8055291608749ab8609010a1d448b48942810b3b04755821f1d6d015644780030056097c9aa821c806f000c015937726a2005423c806d00de09542cc860100520b2c02a803681074a9c31d4055800600ac9bb935100da1664131834f008a1bec4a98551091d01163009344806f39ec6d98e211b6a00dc31d8e710b560e6412e40378562053a014c0030056097c163802911a6181c49e883f03f6006c4404029805201cc01b802b008a11e400a8084808b01cc0158263058e00bc12f809e806f00ac13182c7005e000c12f81f9013d00a60158263058e00bc00181cb006600a416a90bb10f216a42d985b50b6e543484881bf22d2173c08486e8805300ac131802f0006097c0149357006d00a6163802b04c600bc01986bd0006097c2d9860b0c1207d402a8057001a00a4022825d224e06f47988f631d423d6c323846703b1015e049808f088204dc615874d26861524a2540558056098c017825f006f386471d8e7b00aa00dc3e640558056098c017825f043a557a019c0030056097c9ae935503ee07e46da8e7b1b66388403693fb00aa0ac473891b7037e14bc10e883e805f000c2cc82550d760af2015c033000600ac1448057005e40c40418e7904560b2c073888e8107382c706822b26aa4d5c02180630c4a54f40494057800600ac144822b00ae0b1c019800300560a2404190311c16383411586bd011639e448a80e784524052045c0630c4a010c08b8092810708ac04540338006) (ReplayFast.packedGroup 6 0x822026c04d01c201da053c0a71d6902d604f80e70086077a028c3e707d20572026c0b51d2100a6001802900a201349ef907b0171035e1d7805a809b01440018029039a012c05c907b0e7248b402640b980a2000c01483af039a016a04ec657039a443ca6d907a80ef3b940718ff480a3000c014826b00a201dc120807700a2027c03b804b2a16000c01481cd0cae24c404e40b59d6a03a475f409d81a20272053c09f1f4a3df42e68ff6814b0a6c7a4409d8f8e190a03bc029000609ac04e82b30006176c02580290cae014405380a508ba0ebc1eb83dd04da0ee40e686cb01ae02d431b862321ea38c438d915109e212440dc8d7f00ee053205ac21301c202e2052c09d0566000c2ed804b0052195c053805104da1b2c05a8a33039a43d422e83dd014a14ac3108e44814b18f404b85ff035e12446bf80a512723be205ad50b042602d405284612a69038607780e11df1035e75a8ec51d5e02d422b8e90814f02740538003056600a413286cb01ae02947cb8ff5205e3efc81281d705321f14344901081af118c05fc4a70d1d029e053809d0052000c32b81cd0bb61ad451990f50c66000c32b81cd117d02d675a8eaf04063aaa053c0030cf6545204ec051047e029c025805100da0274001802904da00d4001826d0bb6195c0e68059097612dca8d8621085e160413d80eb0a0a082c1eb40a780a2012c036823f0c510276025805100da08fca854051800609940144035806a01447fa879f1ce9014607680ef1cad00d675a879f1c3100a60148003006a179c0e4867b00a219d432189810f8d01460148c450096027401a80030052179c0e480bf014e09fc3219067048e4e3c36e800b001a004c02880b523ca195425d848b01ae0af2053c0bf006a18dc01482390096029a05fc04b006a00a4001827f017e17b4139951f03c102fe05f80030052012c01a8675000609fc2f381c902120784368951b121603ac38d93ed002638c2075c93121e900e60218038812718cc3188092813b00d400180290bce0724917809d0cf6190c33a86670f8d039e106810b1f49027601a80bf0052012c04e823b0c6e029e0538002813b00a4622804b013902e67f984611fe9029e13f84bb03c1027605f8035245e04243144035817e00d40538029000607249cc80f10139029e01a80290096000c0e4804d80b600ee23989c8806b000c01480bf0076039c025951504fe0ee40758201014e084c01a8f770ea203ea01ac0f901de02e47ee902b202223fc817804d006903e67608ebf0666129c6d440eb800600a405f803b04fe3182073c03b188a00a204ec93700b500ee01d80bf01f21d4c087810b0052000c13f80e7023e03ac3078e4d013a39da087cfa51f8e3fec72b820d062503e601d804b017e043c07c810b841a042a087cfa5041a03e6123950a81e300b41a3805a807703c407c8753021e080405f803b01ce03ac73283cb0f4503e60878201009602fc014811703c203e408c411f8cda3b1207cd515077212dc23780f901d61e8a08cc0bf0096029e0539382822f09fc001410f809602fc12c81092a15042e1138e42813b027408f41098422089207dcec5107a3af47608eb70b96166a07ccec51d5e3ac470c864d0d0103c6001827f0051039e7628eaf1d620c4c70c403b80763e9205fc029007b09cc001403b9f8e3fec1898e56805300ec14080290402000c02580bf047e09041eb80e7029a503c15986cb122600f205fc04b005200ec14087cf017d039e0168501014e0cc42fc940f047d00ee01482c30076043a05ac7430c5a1f1a01ecfbf1f2e40bc77c803d204900ee1628029816a0a0401d80290006012c5e0802d0a02029c051806701e2039c1e48931125e19d433e888721ea23fc25b853b097503c6a8583a3068e474402d40e79bca0a6470740dd981224c44978c9117ba2d1c4438497026205bc0938c0281a3178caa340b580762244014403b805200ec140806d013e012c00183dd07ae02a42fc940f005a1b2c48980a480770824014804b01a22304917870907721ac41e98501016a00ec3ab8dab0eae0372072cde51bbe081470140dd8ee22294424868b08de1284803891081a308240258259104e4e0a05ad00d1f7608147c94029809600a4314922f089500a60148281009601b4068809f0fae48bc05a40d180be02fe01695cc816b027c03686a9014a02a42ea84a708c502a61038fa4814f3e947e382a31ff502967fa87491f7d027e10d8fa5269e3fda036c0d10eaa3e92014c0290096208cae6405b8cfa21b2025c67b0005012671891ca80530a3cae680030052225448c83de80773f147ce8205202d00a600186b70411001e2218096800b06fc1bd8f48800700a4003828b050e001401d800302e6012411683dd07ae163c02c404980520014001800717a60a2c337800b00864d4401740078052000c0258007013e012402d83d7074201b204fc04b000a00a400182830a7a1b6a003c0030096181c0038005005200eca638283009208bc0b983dd200a1d6c446869f0cb61964378883500d9012e02d8029000a000c025826907ba0f5c0238c2501170a4c42940898c02182445d9393062d012e0148283014e001c02592ff0491012e0148005000e0a0c02d800307ae0f7402383af0112029c10081cb046a24ec060854b0096123c3c380f08113173c05385b30b6a)) (q (ReplayFast.packedGroup 6 0xa401886f700c216a42f385e312360a046e184f12a364aaa030d3f700c201340188001000600a432884b72a361a6c05a80ea80c300a4001800127ee19442fd80db00c201447188dc3239e1a82030c0030d960162021c81b05010006001806104f20184100800f006200a4001800100860994139867d125a02b405880ab1ebe0aac79d40ab801e00a400180310e5a041c3b186030dfa02ac03640b18dee204432189711bc231ec36e88f729de004c4a340ad815a434c0838709118a3cc2021c00100c2080400780310052000c13282730cfa02e405880bb085a238cac5804311621c441e285cd01f2364a05dc0511022190c4b88c7b0dba1a646bf894e8173000c030800f04ca000401884bb016202344b8842d037e2322058c00300c209cc000824480d735bc0048b3a800301840078029000608f42fd81eb00020994241806b015b10b448780f101cd01ae0018061005217ec0f58001090608f401880f121a500060308003005208f42ed8031001e0af413285fb0b0612ec31b842d00020a94037875f212e02ea030c031001e000c014806100d617ec34d826d060a1b34016406b8006018413f826d00d6090c79b800f055901ae001806104fe1f3c001806104da00a4328800f006209fc0358051005a10b437b8637047e56cc8a8894d1c6102ae3478a090ede271a035c031005201ac34d84b680d7000c030800f006200a43289303097609b4016842d126e1bdca8d8637123625348b94061806200a405880ab0502018434d86030fea0132030c0ab050207340148031016202fc7e480ad00d6561c030940d048501ae0078031000601b401a86fd23de5032030c00304f600a433e8fc90ca21a84243806b039a00c437b90d301720d2c0d1814500c21d0408440bf81620132055c0b1001e000c1358305015602fc27140b1800600a4058930300b21b2c12040b9839a434c31b80b90e8207040a240b18392003c01880030052194413584b7260612ec34d802d085a24dc31b8e31017102ae4058ff480db00ec827406193d24b4c4eb8a0307da128a007c00f0062000c13383d304e61ac44484043865e3efa007c003001e00a4030934b00624e6488b8c910086027c5e08c0f18122fdc5a385132499010e01880432732000c03085e704fe01349ea81de80c300c4014911700c2184400180290bf6003ca12806100624e641ee87b7047d0186018802904ce1d7c021939911ba445caad80030392179c13f8061009a03644cb869905ba131c875874108ee02ac0b04061800609fc02181e8801f010c018802900061bdc7438061001e01b49d8809f1782302451c8bdd17ee221c28a85fd1fea3efc5a38813052a0a5c1d192f50afa3c02036c6f70b0619442fd80db0d424e6446e852b0822176c1ee871b02461b8c00891d101d24f12030c0310dee010c00180290ca24e4c06883d707ba0e8c46e8061048208fc2fd811927ee048a030c04300620f5c1d188dd000600a432880d107ba072413f81230d36558c026400f9d0e179c13f826b2732445c03080b52972003c5e093850059018688b8e870ca217ec00786a0808700a425b847f08f600c434d93030976042c001806d01ba0f5c1ee83a30ebe0e74021809f027a2f0401686a5001a0084058875d0ebe160c33e904f024a131c85f81b90a5a22b42244043805212dc23f80310d364c0c25d810b0b06000c0e4827f04d600b449b8059209e010c03084412a9d05162c1875d05ad042e0018029006201b406e84bb07ae0f7412383a30f6d037632885fb0fd250943508443090608fc13f8058801f1a6c32885e7001d01b6018806d27620f5c6c783dc80db00c47438003005219442ed85fb0d42042c0e88443222e003c03685db21a60dbc88b93991d0e037209ec1cd005a2462007c1c903be003c00982dd0d3238c4875410b80621bdc9c984ba81731bdc27340778d1e0e9c61c4031817200c403b804b000600a432887210d3e180c085824704821c7c6f080430a5647c2085c003005202e403b80310096194434f86032726042c25d804c821700a400187210172042c03b41238b8a43d436e9151037104660688118823f23ac0244119ab6614bc97f801f021f38c44ef410b84fe090205cc077058602e2078c107042902e60258003005203c413986510d3e180c35184872b1a1c84132803100ee190c38f82450e7e1d04295907d09de50340d083050d1e162c05c40f180ee0b0c014804b0006194434f86030b72240c3ad8721006201dc13c82730006125c38f8de10a56091425d81f1037e3d747ad8ea1083a3d7a024c6670091038e333862c8063000c03b804b2a2a03c407180290e4200c4ac680fb84261d4407c40e381e2012c00180e3270609ac01640e381c603c4120807681e3012ca8a82c300ed039e0ea863881733efc7ee829f203901de02580030052194405c80fb01e21c8403b805f00721be434f4077800600a402580770e42039c5e94109a2ee1b5482740fb80ee000c078827f18ae0162078c0e300ee012c04f8bd281d703ac38b89311c6103be136802d178103b600180590106547c71e938681d3176c3658051091a152c2aa855b00921d2c0088061041d01de00180e300ee09cc484407781c6012c00180770c51038e0018721005102e600180292696012ca8580b901c3027c2f380b48173542c9a5807784e6) (q (ReplayFast.packedGroup 6 0xa40f98005001e009c00185990396190c06886dd0e8200b49178675009100b64c080ac80530004002800f004e000c2cc8069031207fc30490a32a2a1c7ca8a852b2b9a099413c951b01e2026c0b480290302526a014d02f054e3f72007c005058e003c0138005000216640148e01006a01840008005004e00a485d86091c024d74007800304ca16648b4871f043a14ac5e08135013500a61618004801f00f4002c0030cf6000400280271c0200d40018029005a42ec2db85bf00d24d440079514805b315c0224029800200140138e01006a01a49a88029000a000c017867b0c5100a60258001004e00147008069000642ec9ae9351006a182401686431b7a1c7c39f874120fa034a002c001004e000c00280290cf608b402280692a2a1cb40188281007e503a018d07b00720b52014c0030cf60014000802700d200c49ff80292a2a1cb401fc7ef007d00a60188001004e01a49ff80291b7a504201fc1890b7500e602b87de8063009c0018029050241ec000800500d219f401895151a16015c51a809c8063009c000800300520a0483d8069258a4752014c11700960014000802700d2000c01495150e5a07847c280388053000c0008027045e179c03481cb07ba0f5cab1933f033e00a42c093d501a60d1c01880af03c200fc47689210986284c09286530b8a1ccc23e403f83c212ec02184488073428ca1583c280630e841e190a280531944303869f07420622002c0030cf600040138005045a01140348235016e190c0e58003005248bc3338031201200fc051940f13560c5c8dc80390a561ff2018c001000a08d40018029004e08b4022922f0cce190c37180d100d202dc0e582810cae43d4018404587ae11741ee8047050100160138005282249e437d800103e60924001804d01a201a40e5805521a61c8418280450502392498784bb1466125c8bb938700b210043d8812b1aa10166068933f00b21d048a881be80b31604242811f0caa122a02ac027000a5044000800305ea0154917872d075619442a7834708d101560138005282249e400081f30492000c02681cb008a0a0402384bb06a61004a4d8d5104de29ca002c001004e01a411780b70006013413f8004809b01a41eb83dd0b1e011c0cf8281045e02dc0dc40458cae41ec07186670dc900e6333844e80574d5c304806326a202dc4a14027800619ec0008027005608c44108035075e018c9a885bf000609cc132800f2a164e0c01c8873043e0792015c001004e018c0018045009a4d5c9a88607006a19ec02a826b00550136001867b008a00040e5800300b20ebc026805b2a29013602c8027000208b411a804d2146522c3048f46809b009c1ee83d700b201140019383011609b4026848f097602cc04688b280b3009c000822d046a011403181cb000619443038611200a1a7c38191170e5a3d443b181ef00b200ec33e806d0212131c3a0903d25fd016611a822d0c221944303869f222e013403b809e808b00040138063000601149ab85bf26a216dc0074045800619ec000802700c608d405b822d008a022418b927903fd01160138001000600a41d780d1045a072c140804d0cae12ec87a93928053018c11a80b70c8608b40e586510c0e1844718927900260242013c0030cf600a4000800300ce011402c8279000600a40338001008a0164054802726be542c88b844a80b3016416580a51121019e001806f04f2000c03780290002072c05486510c0e1a8480280a70d3e1cb47a88071010612ec23f80668153000c13680290002072c1d7808b00b64e0a053c00300de00a400086510c0e1a7c133872d1ea2029c13f8248814f1944303869f0ebe40140e59425019210fc041406f805200040e58003014e54543968f51057a01bc06b8077896e12ec20895150b06072c303806780da131c37e824d0a09010e29681b88053000c33d80010006010c03382cb00ee240c182802900b209b404540778396434c01a87010e5a194430386a105ea07ec068854f0036251a033c00300ee09e4033808280ef0af4033c0770002072c05480028087000c055827900060004033804301d9019e055800304fe019c1618248815b072c328860703d61a6434f406780060344136800103961804119863707ae0f7425d8051015a019c3288122815b0e8c0a68721011502ae15e80030002029c02181cb015319f433a951f2a360f945d340438bb64d4400d86750085029e1618058814b09cc10e409f814a3a82007c1cb01a2003c87a8948804f016413f802680ef000411a82330c6e12ec0414067875e000400185db0c02072c33a812280c30874a85403980723e72021c1cb0c0218f4295810e80733b641548f78806b031c85140318e3e14ac03b402d805e542a014c1cb0ca2181c3ad888d0b89003e71886428003000c33d8001001e000c01a827f00521f5c2258279013d00a60018001006a09fc007802904f200b404f80ef2606031460488871fe900b60018031001e000401a827921a61bdc13f80290ca217ec06d852b0d4200b40518067231a0324072892e805b09b413f80ef005a546405440358002003c1658001001e000c01a87d701c2112a01ac001001e00c4014800321a6018427593030dee1c249fb8043018a029c01a805f0071010e37b86510bf6036c06486a10a5612248c681a3088e082c02140618006) (ReplayFast.packedGroup 6 0x1dc28a8c9702da024695d8caa81074e640414089999a4cb4660408381120e6c7f2808906d2020c04694d502c6044c8d68ccc8113022404185850ad2161c04889d5011a2744097816d06da19ec1638fe507ba173c1b7814d033a01b404c857514261b9cae087230e624e9c0e4809b131633bc2e293ef0c3e205435f8cc50c0a16b40f3409b8ed21bcc823861f14d21afc24a867f20d642bc3ac409986da19ec2e786d702c641cc4998319199d01b64ea950100da0c5489740918106024404c82c90c6647e427e86d702c6044c2d884950cf61b1a04cc36d0cf60b1c2e786d70dc614e40b181cd022616c424a84a90d8642b4534865d12ce38c2048c0830a2a13f40b18113194605b495d8ccc811f274c6674089873e3f9409f839f0106023437d94cd0616058c1b68113235a02249629127056e030c2cc84ed0e3e14ac65c4089811202362c392da811304fc1cf80830df65334185816302420db408991ad1b7a0b0c0158cd1194630945e9838d00f63892041c083124a2982041d3990106058c45a8a650ed2298c1b68e3714c1020e0418a512732142452988b7116a29943b48a6314c2022452d836d058e19ec2e786d714b2489442b808b0c361afc5468a9081171a543488c368113299439384a11f5e215444d8071147d020e1cf8fe514c101fe27d8e3080ef00240868113079901c637983932b4d01be33c93a680db4d7c9bb86be80d710144d8402da9ce00b2034c57101f9019e39e83e280c715442294061800a233a02cc72f0a9d015e00290da80ab0b14123404d800a0eca024c5670931010e37c914e807f0e6c1eb403d803248942268d4c807326348d1403191de00244e240198a124c32002c36d003200140b94029807232b2002c36d005244fc002801906ba00c2014c019007a00a48b78009196900f6014803d00320024002872d0afe1fbc0218a75009200b401f851d0ae2578c1da8d530d064422021c49d000900a601e801900120014396857f0e1200a4007851d0ae2578caf483b50fde1a0c021802d22122952025c009192d00a6384803d003200141ae80290093132c09080450e5a00243f7802d0ae645ac33d874724b20fd478f403d89fe0062018c4ff00531634024401986da001400c836b005200c41738db115cd00c6002801906d600a456e8335092a2b9c74081b70dee1cb429384f70afe15cc0bd88d515aa0cb4b02804a80532b948c9913f0e5a16348b58031007a00a402b84711622410c5688a210f2e2c72014c58d00f22394014403d95da2bc4579803c80330db41b5800515ca2b7400c916b0b1a013456f8adb153e2b54a2f8ad6809b015c381804b8e5a2a7c56f8abd15ae05bc18d4019a2d616348c98371227e006201ecaef142e2afc20595e480332b6c50a8adf15aa2af403e80188063163403c8b2b11d21aaa014c6ab164d0066067849b063247243d087a70fd605443cc802925f60a6407b400586da00640048cb7007a001474081b70236001400c803d006213fc74081b700120d74025832d06d61b5c6578009192e32a40b68a8d20d24582025c009190e012c5b04049801232b4af58b60807b001400c913f006213f489f800906ba13fc657804500120122018c01922d605ca013ce592b3500665728ae9003200149df84af092a2b740188a15227e0afc56f836b004e2a9c0ca8b00804f102c1f6850b009a009c06f837d106220cc30d881f151a461c21240278ad60fb42858027287a499403f88250dae00f454d404d8376033454f4031a77e12bc8b5849514322c5c89f811b08a22a8458c84bd0ad60dac57e872702de10aa00ccad9000a3a040a181b715ba016427e93bf095e0064570804d00fa0fb456f8ad5025e015200cd3bf095e15cc293857f0df604fc00c86d715c201f428c83ed151a00c456f4059a2d62b6a02bc4a509362c5a02ac5190b8e109a026c31115a90116004811314a9010e0048ca8800b0db41ae8045008600146ad8b11227e2e34af58d6100ea01aa002c04300d6010c0228009167e0134598913f15520e0c593916b28822c745959267019a20dc3e0800503250136004913f15520e0c2949571092a2c9c0358aa90a5245ac03a8b1d1656102c06694a5287e06ec41c813100e6094446b8af68087011489f804306ba2b646558b612bd632cc03a8cac8097059c4264045808a32d40228a55009a01141b5835d15b2012c00780550d0619dc64b8cb302da510402b8727196d015e8b087ab017a15bc654807d1b5e0614656404b809601568b58cb2809b01141b5835d160e334468d816d1ab245ac6a6807d009a51046aa8035188d013600780990226220c38690e28097044c024c2611951011e0048ae6808b0024573804380121dac574403f89d22cc201ed3330eae529201cc0cf183100d6376889e806320ec213402f8a1e044c0a4402da866410a014c6ef232d009e2b595f4801f13a429b400595a22cfc3428b2a800701ec03f8a7a8003000c0008005001e08c4013867b0595009e00282c70002009c002800f046200ac49f80030b3209e407d8001004e00140078231005624fc001950b00d24d54016935704e6166425b84bb088200a41e8402d827e04dc9ea808e8053381c6ef821f1c05003e001867b001e0014165800f004e000c0028001005200b4a8a872d28561c0c3b18f85020e09e410a402d8002)))) (q (q (ReplayFast.packedGroup 6 0x51fc027904f0aa649b4081808280d345ac33d8069083102361b6867b00221364a89401f8e5a160c1b684c30aea148c1da91d3087a0eb2008c01f002203049fb4087a40a04b49f0405f85f22642025c7332b3209ac2ca402d8cfa099437482db06a1009e2098417096900766148cef0196146c82c40158052135a006c021002a003400e802680570d1c4814029a9ee33aa013d46f02f1008e013802302c614242b48587005200acaad8369000251a4065867b058e2f14a4c8171005a05fc04784a7249a291c4ea82bb07324a64a80402d8dae29142ef87330b624b8424a88390d8e29a472c92a70b8a46240d4402b8052059c013802302c614241b6867b058e173ca4c8171274e07242f586e90b6a00ac133889d06de531460f80cb0322396442a9225198d00ae284946913a217f4047402980460064014955b00961da45b840298032058c28480290ed22dc401382b900460db433d82c72a261b5c0b88b4b11f22d9402f93a7244a2d8c2f588550d8a443c0a88b672146033c33f92fc8053008c025402782c6009c88b826706de32440148167026215640934027811a008e016802306d2021c2978f7f0032556c0b18569004e46b46688b6512d230744b5839702ce53146b3912b1c62331c27d8cb8804f00b40118369010e14bc7bf858700320cac384816300120434013800102fa05fc33d8bc5058e0d8c2ef87ff109e1dc401580670c6648dc05286c70d7e140c24a84b30132022c065893680cf19ec29c825b13ca004c9f18090805719ec47d8b4b16ba38c4038806716cd009e29783990df604dc8aa830b0056057a011c019005a058c2848569010e14bc1b68095021a008c62a91ad013a44ac36b84d319362d946688c1d107205b40134095803200b404381630a12005c04d809f070e531404a89dc813f305c642924d1935026e00c88f9013a277200bc52f21821bec196813722aa057c01583092126005c26640878b0e00640dc93eb005901fe8a8959d0b9d00b601680290136058c284807f16663242016c09b0b0e00640dc96070052556c0b18c91005a2994614839102ce1424096917d010e247a04dc02902c614246518c250bfa333204cc5090aee2a3c3ec40958e5a050c9d886f7118e18c492485dd1975021e08987b90f761eb43d2864a810b21643d288570f5a215472c8167022604b48df9581030501fe29783990df64b1409b916907f23f94161830b0c024d4431e89e3010d00b600c8b6d02ce41045e7802c80bf56148368a8c809700645b7402da60a3332014cb6d0033027c014804b02ea0062014c09f005a04cc0208587009600641d489fd0fee47bc3ef84f30dfa1a5c1bb882d05c20d6c356805f02bd006600c8041001232da00cc0410b0e1d4c602802d003215d403f8a6f008200a429181330b0a09d400489a50132347a03fc009005a010401487530032161c6028095134a026c68f40198ea601042c38c05014200b400c852d026601042c28009013e012c03f89c1138656245e28c4b0a9202940418be51c620aec27d83031abd01fe0168019013e012ca49852d026601042c2800912c225946439589178a02142a48071010601fc65640a18ed201040048d5b19920064020802d00120284a498cff188e01c48258d54814b13e4ab440198ed201040048019014a489442b88190c3602a40538d648153010405280090032489442b861b1032029c62580410012029400c922510ae206430d804b005a05cc05389c31a9e270442a81510686357c4f2867300cd029e05e800919520fec546846d207e1b5c33285410b9e0d74508404b8052010402540a18ea601042c38462810b010434940718942033c3428faf10aa054444d84750a7e01c2014c029008200244b040298082002401480a12b6e02142898cb4810b02840148575013e50741ae816d010a029602084fe814701e447e8459075d028601680290b0e010404f8c05013715d43718f2d21fe0f944f240298082029404f867b0051021681d9224805305b42b48009195e258c4b2895f097a14240428cab017a129c50892252576026c42a8857022a0444656802902a220640c284512b4650dc97d87290e560ce405083f30bea1032042c5090ad20024654844d10ae1eb430d8cab01460212052c58700823014020816d005a15a4004809f014a32bc4b28cb7097a142439380a7195a13ec4f240a78942162442a94e31955029604f8041001219ec0b68caf1952113442b87ad0c360fec655928b0147458436b92bc813f01040b9409d8a5e13648a6409b88761b1406182b7148d02661fe8575098618c484c86e3010601dc87f9172812327cc1454077804a0f9426f4041a732010202cc3850295010602088b90059010602082c3005a06bc04d4041811a01dc01693bd035e04cc2c2852f1cd20354020809901221ddca7c88ab0086026c1e78891130225f402c409b86da0f7202cc95700b2413c10785ce813300b40d7887c812316149ae81a527f5020e37c91a480ef0e7c01693bd035e04e42c981332c1606ac1ed82c3217500b62c38009010606fc2c2856914aa02643968535240e325c643816d025e01dc0168815195202442ba851f19560ed474f40918012048465780451e1501de28a800900ee024204cc009010629542c38c0500ee026413a8caf19560dac8d640998106002452a8587180a) (ReplayFast.packedGroup 6 0x20a00ec01d15ca00ac1b6800319ca008c371897d00fd007e36e8733014a413c7188a4504b60d6414382831e82076c270401d800656dc06040159fd21c447fb400b84ca0f4c1ab400386da005400f93470ae600fc16382c315ca015c00e800b036602448dd91f702c6048402f80970006044c0148e288017007c01f82c7058601540059347018e328a00ec05706da005400f803f058e0b0c5728573268e00740d98091237647dc19081630242017c08994f71e45007602b801f007e0b1c161805500162b949a38ca316da030c0b6801d17ad002e01f82c719d6015c01a803f003e15cc58182650cea19f433282c700aa13d4015873305864d1c00a836d00b651bc00683512b320d5c9fe86cf27ea00b40b2904f00164f5486f8439004e417c17d8b6d27b20174a13864100523bcc04a405d8d4611ac03d801d06ea39ba02dc057003e00fc1618573268e0db41e9809123ee02c202bc03f003e0b1c9a38a60806b00d401f4055807e0b0c163801f0ae60db488b826723a6096438083d304e6255c048403f803e4d1c00a86d706da0f741eb81b306de015c01f805d00c601ac036805b00d201541db405b80ca016a036c01f007e4d1c531406b807e33aa031c03f003e15ccac48cea80bb00fc1b6801f0ae65074675405b82c624cc505403f80ae0db41eb801f07ba06cc2b98063007e50741db801f007e018439787310cf6005402b806306da0f5c9a3805c807f005400f805700c60db41eb836f07ba06cc2b99347007e328c5308b6d25e61ef43e08799114633b461286ed0e4e1d64065835f284e022201fc6d706da0f740d98b6d06da0f740d983d706de018c651816d268e1cb4008857308ca474c02d803f0cfa199453090a1011e058c28e90df14261354827869900d6398c303824708d5018e1b683dd036615cc9a3955b258a56246768c9114c22db46668131169a139403e8cd7284e330202bc05715cd017602a93a700d24b7a02bc01f15ca0184397916b00ba015c1b683dd03664d1c00a8ae915ae2a7c50a80a7010e51042578aad15961ba202ec01f0ae65624572405786da007c2b9941d15c900fe2bf81210b3e041486f80630249007e00f82c725b600fc00f82c3058e0db412c8ce506da099c1e980910586445c38080230aea474c1398956807f007c01ac2c715c9007e050805d0032339c1b68057014200fc02e801919d20f740d78a5f07ae06740a68dbd003e00449a1867b002a1b5c4ea8ca112f201b4097832500de45740b18575142602d430f86bf2942181434a81e719aa00d465f405d807e028402b836d003e4d0c33d83d707ba00540dc83b700ba339c032813706da008c2b484c30aea284c37385230e9a1cc46778b6f208e309c6b3944b198501761b683dd037200fc02b83d7076e04dc050801f002219ec1b780150dae017467486ed18462dac65080cb02ce18bc39387b90f7a1f043d6861b0f32228cac8875919aa19fc3618ccb092a12b405e912501e632fc0868073151a0ffc0af405d826e1da40118513098615d437385230e9a01740578b7080bb2e1c69b80b3015500fe0508057003e005436b803f258a02a4ac4857502c6008c67389d519d2308c5b58ccb0262410427287b90f76335430d87ed151a150c65f805d2a010286a9b805786da007c008867b002a4e64aad91170e5a0ae49918171274e17ac88790b700ae008c6118b6b199633540b3849b0635015e5738ad5153e2b8c56e8abd2a06493200fd2db06da0f749cc81b9003e030200ac36d017e15cc8798057268e173c33d80a10586328c57280c7036646ec8fb816302420052063cced19d6030e5b68a61010e2f4a050c36d017e15cc3a5872f21e6015c9a385cf0cfa19ec1ee83d7002206cc1db802b27fa02d4050816319462b946758ced16da4a0453040a1a1be009c05040bf817e0db42e782c30cf64b6c133825907a63d6467540bf86da173c33d80bf222e4b6a05fc0bf06da0f5c2e7867b01fe370c96c80c3024a1cb49b083b7018b006467240c386da173c33d80c199ca008c57240bf86da173c33d955b21e64d842ba802319c901367bf84af00f20132021c1cf05ee0d1402180b48177149c2b9836d07ae0edc917805723a611944088011251902e62ab855325c645da04cc6e10e6245dc30e80990d7e1a5425940518cf6173c361805114d21b1c61b86330cba14e205bcae9003233a2019c3d702760b0c0198345064d01562bf867b00c245ac008806f0b9e155c39786e90a3a375ca2082ff009a1a0c30f8054816b45dc36940b39cb206a4a5f80cb18de24dc1e89176803f099c1e9872d2ab6160c1b6801e813f0f5c132816a803f130c2ba85231426394c3a68465003e0ed433a93f7221e171402d8e63013d02c604b8321071102be61485fd19a102b603d90fc81572154912408184020c5404081e3012e3904432935f26ba387a054c367007e367a053ca9f142a2b9c56d842915bd029631194b681434c7c2d1810320bd027e3038605115a091a01fc367007d02762b68113121a43f413e883880b30c5402c409b85d24e9a04cc6f90a5652c2017c62f025a00bc3dd401d80f633bc190801c805f1e940174095812e28b43208e6a812322441ee406f8b560774037408f825a450c450818e8107323c52f936716d5013e26185210aea1b8c7969099142607f43a585cf263a)) (q (ReplayFast.packedGroup 6 0x2d840048013195a033c0088cb11956126c05e85790c9e38fc3c98825021a01cc07a95a305760fac5e484d5195e09dc1fd4015801200140098cad019e00446588cab15b245ac89f8ca914aa0df403e8f73106d004e00280111962005400284af001645aca208012802b001400880751961004e89f9403002d00460028011190e32d42898587001230143fb9193192e32ac2fe8b608023001465a8513001232ac926800d80422d82004c00100190016004800500222b8a002c01d000900460078011000b0024574876d000900463968060800b2b8c00780150006149c002857300221b743708f7f002500563b580468023149c00280110b9e44c4397801480270054009874c802f048456c8caf195632a41fd8045094a3c9a005c005002e0db4005401786d60db400d801f002e008600c8ad8803f006c60c801f196a1da465b872d031600e400d8c9707162b6400f8cb50ed232dc28980cb0352396442a800f0d2e32b495b8caa803f006c1b68025195e008400f8023196e0e3c1ae8ad90ad242640868885081e29541c08c86804b008400f801b06da2b640b7801b06ba2844655402386da006c00780078dee000c91790b7000e19fc6568cab028e32a2010c0170032006c1b68ad8803f006c1b68c968037006c002801d0eda02da00ec76f00122b9c001922f0cfe003ca75800715be2b6c0a38adc8037003c1dc800d002e00241b58ad702de1dbc573801b001253ac56f804915b9006e3b68ae8802f00145b5800306da2d843b6876f001e2dc45b7922f000e53ac33f8b6316ca051c5b34007800e1d3a00ac00722d9004e00391768023001486c40038002000a007c00119660024572400d8d262af2005ccb100122b8a003c00b130a003c00883e5000e4ecc2db800b0a3a15c4006807921be12ac1bf91bb09aa00142c083e9004a0f9c010801b03fa0474888815320be004c39683ef25ae1d340bd894101a607fc249875f06a2012c132824110be00541f88927078e3fba009c00f001a004c4e440118202001a007c0070016003c01d8a030ed215d42328a0e801f001c2e084c50b8616bc2ba800100221cb426d82b501460ae2006c007288201e2003c07907d217042e185af000e0034007882f09b61cb48d1942b06de005c018801d001200644c789bf137a2404098833a803b002c479876f11c1005e9cc82b8801f00340008010801b001c00580790b1a12bc2b988df22d655c42948013002e003c0d98d97001a23844df89bd10fe269a00bc079095e2372009c00b00121302008c745001700040058031128a001a005c0070016000403c94eb139a002447a400b8eda002c000890100322382005c00b0a2a00041f2876d1e5a270c4df9225010a2382005c0010016003645e8009115d001e000800711e1002e0058e81001a0f94796800b0026006c03b924302b63784049802711e100360058e8107ca3cb429780790b024e7c018800d00220024480898f002e27348208e5913922154179803c802f01e437b90b7139100460058e81006201e4470876d11ea1bdc85b88f0801b002c740803112520064187400b801606d41f28f2d12f2008c46c400b91b2001e00489648007258400488d480030db400382c70cf600344928001004216f4292855e8003002c00382c706da003400186331b7a19ec35f861103b619fc9f5801127ba067c02885cf0dc606bc0b19559000224949cc86e10dae0dbc38483b90116007452f8773114e1fe400b89210966479403980b706ca3284393809c803b0db400382c70cf6000c00586330d7e0034008808b27ba173c37181632ab236f40a69399008202dc56a807115bd005e001836d000e19ec2e793eb001a0b1c00893dd033e0144aac80992b81002e003836d001a249433d85cf058e026c2de8003000e0b1c33d836d0b9e14e400689250136197435f86310b6636f49f5801127ba067c0288495035e55640a686e10dba002c2b1801714be323c65f808117a1005e0208a1515aa225c556400d801a000c1b680070cf6173c37093eb058e004400b801d0371005e0018007058e4b1437d836d0cf6173c3718017246e51b44dd903725d10036001836d000e19ec2e786e1058e0044006801d8ae6149c02691c0801b000c1b680070cf6173c37182c7011a00449ee93eb037214bc1db800d006e007c49b89790026009401081630046142446d88d1249a239a006c01100cd001e00180072ab203145724007803a4d1c1b68003009e058c74085730a4e15fc014802b15ca001c00686fb256a0fe438f86d70dba00cc1e98043001602943008309025200b42b6802f14c100360038ae5003a00a4015934706da000c02781630a4e15cc1db80bb0586003436b8035145e42845a0403594c215b4968802f822602b2006c64322661d2c95393770172256445a893512b6016448e4007803a00a4015934706da000c02781210ae647042938e810e6643cc58186dd0dc219d4003801d0ae62c0c00190f30dba1b5c3998ae5268e0db402781631d02027c1e9800c805b28bc28b8b40801b2db428b8a608017004405a40078df64b141cc871f058609e4139800b001a0b8c003805302ee0502014c0031d02556c88b826707a602ea013c02314050076001836d003a013c0dc816301220f64013839915ca008c52f8c2319422dac03d802e804f0dbc0b18ae50046) (q (ReplayFast.packedGroup 2 0x14008800b0006005471b8cae802b00140098cb10a12129c008800915b202f400c8b61037a032c92687d91ae6321a009c011000a149c0098cad095e55c2009d16b0012033c0028cab15b202f4654837d106220dc40c879b2b460fac1fd8caf2376135408683950c9e29540d88b608023001456c8005002a) (ReplayFast.packedGroup 1 0xf000200140098cb1001a00140098cb10006295428a8009025a001c65b92851cb221549128caa800f00140098cb1000e0042001c0051956)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33691 : (runProg 6 (evenMask 217) (s33691,get4 s33691 0) p33691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h56 h64 h72 h78 h86 h87 h90 h92 h102 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7695 u92 92),(R u1 Z3 1)⟩,⟨Z989,(R Z4694 u56 56),Z989,Z989⟩,⟨(R Z1778 u102 102),Z5402,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z6476,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z161,Z3820,Z161,Z161⟩,⟨(R u86 Z1142 86),(R Z5033 u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2029,(R (R Z5583 u56 56) u87 87),Z2029,Z2029⟩,⟨Z2801,Z6863,Z2801,Z2801⟩⟩,⟨⟨Z429,Z4216,Z429,Z429⟩,⟨Z1404,(R Z5142 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2239 107),Z5666,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),Z7146,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4456 u26 26) u56 56) u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1581,Z5262,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5803 u56 56),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3325,Z7429,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,Z7772,(R u65 Z30 65)⟩,⟨Z1005,(R Z4918 u78 78),Z1005,Z1005⟩,⟨Z1853,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1853,Z1853⟩,⟨Z2662,Z6739,Z2662,Z2662⟩⟩,⟨⟨Z218,Z3885,Z218,Z218⟩,⟨Z1160,(R Z5064 u78 78),Z1160,Z1160⟩,⟨(R u8 Z2058 8),(R (R Z5603 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2836 u87 87),(R Z6923 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4266,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1433,(R (R Z5165 u78 78) u102 102),Z1433,Z1433⟩,⟨(R u107 Z2271 107),Z5714,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7251 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z764,Z4504,Z764,Z764⟩,⟨Z1605,Z5295,Z1605,Z1605⟩,⟨(R u49 Z2497 49),Z5856,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3432,Z7492,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u92 92),(R Z4968 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1881,(R (R Z5538 u56 56) u87 87),Z1881,Z1881⟩,⟨Z2679,(R Z6796 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4092 u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z5104 u78 78) u87 87),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5621 u26 26) u56 56) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2889,Z7004,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z558 107),(R Z4384 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1489,(R (R Z5195 u26 26) u90 90),Z1489,Z1489⟩,⟨(R u45 Z2310 45),Z5742,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3201 126),(R Z7321 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4566,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1632 64),(R (R Z5336 u56 56) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2518 113),Z6073,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,Z7534,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1123 86),(R (R (R Z4987 u26 26) u56 56) u90 90),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1956,(R (R Z5559 u87 87) u102 102),Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6830,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4152 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1304 u90 90),(R (R (R Z5121 u26 26) u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2212 43),(R (R Z5640 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2983 126),Z7096,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4430 u26 26) u90 90),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1540 u22 22) u26 26),(R (R Z5237 u26 26) u90 90),(R (R Z1540 u22 22) u26 26),(R (R Z1540 u22 22) u26 26)⟩,⟨(R u109 Z2328 109),Z5771,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u128 128),(R Z7366 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z936,(R Z4624 u102 102),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5374 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z6332,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3545,Z7601,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7708,(R u1 Z18 1)⟩,⟨Z993,(R Z4710 u56 56),Z993,Z993⟩,⟨(R Z1782 u102 102),(R Z5408 u56 56),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2616 113),Z6584,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z177,Z3842,Z177,Z177⟩,⟨(R u86 Z1146 86),Z5042,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2041,(R (R (R Z5590 u26 26) u90 90) u102 102),Z2041,Z2041⟩,⟨(R Z2810 u56 56),Z6871,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4232,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1410 u92 92),(R Z5150 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),Z5679,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3052,(R Z7176 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4466 u26 26) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1585,Z5270,Z1585,Z1585⟩,⟨(R Z2457 u16 16),Z5815,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3351,Z7440,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3674,Z7779,Z35⟩,⟨Z1009,(R Z4933 u56 56),Z1009,Z1009⟩,⟨Z1862,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1862,Z1862⟩,⟨Z2666,Z6759,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3892,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,(R Z5070 u78 78),Z1164,Z1164⟩,⟨(R u8 Z2067 8),(R (R Z5608 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2867,(R Z6927 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z512,Z4280,Z512,Z512⟩,⟨(R Z1439 u26 26),(R (R Z5171 u78 78) u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2275 107),Z5720,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3124 45),(R Z7293 u16 16),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z774,Z4520,Z774,Z774⟩,⟨Z1614,Z5302,Z1614,Z1614⟩,⟨(R u113 Z2506 113),(R Z5863 u56 56),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7507,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u92 92),(R Z4973 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,(R Z5544 u87 87),Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z6806,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4108 u56 56),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1245,(R (R Z5108 u78 78) u87 87),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R Z7043 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z587 u16 16),(R Z4402 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1498,Z5205,Z1498,Z1498⟩,⟨(R u109 Z2314 109),(R Z5749 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7334 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4576 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1640 64),(R (R Z5342 u26 26) u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2523 49),Z6122,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,(R Z7578 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1127 86),Z4997,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1965,(R Z5567 u87 87),Z1965,Z1965⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R Z6842 u92 92),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4162 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1361,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2996 u90 90),Z7112,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4438 u26 26) u90 90) u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u126 Z1549 126),(R (R Z5241 u26 26) u90 90),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2333 45),(R Z5779 u56 56),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3270 64),(R Z7390 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z957,(R (R Z4636 u56 56) u102 102),Z957,Z957⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5378 u56 56),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z6406,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3557,(R Z7643 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7735 u92 92),(R u65 Z22 65)⟩,⟨Z997,Z4728,Z997,Z997⟩,⟨(R u107 Z1815 107),(R Z5414 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,Z6664,Z2648,Z2648⟩⟩,⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1151,Z5048,Z1151,Z1151⟩,⟨Z2047,(R (R (R Z5594 u26 26) u56 56) u90 90),Z2047,Z2047⟩,⟨Z2816,Z6892,Z2816,Z2816⟩⟩,⟨⟨Z466,Z4242,Z466,Z466⟩,⟨Z1419,(R Z5154 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2247 43),Z5687,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3070 64),(R Z7183 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4480,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1589,(R Z5281 u56 56),Z1589,Z1589⟩,⟨(R Z2484 u128 128),(R (R Z5828 u56 56) u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3375,(R Z7448 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,Z7787,(R u1 Z39 1)⟩,⟨Z1021,Z4943,Z1021,Z1021⟩,⟨Z1870,(R Z5527 u87 87),Z1870,Z1870⟩,⟨Z2671,(R Z6773 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R (R Z5080 u78 78) u102 102),Z1168,Z1168⟩,⟨Z2092,(R (R Z5612 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2873,Z6962,Z2873,Z2873⟩⟩,⟨⟨(R u43 Z531 43),(R Z4300 u56 56),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1470,(R Z5180 u78 78),Z1470,Z1470⟩,⟨Z2294,(R Z5727 u102 102),Z2294,Z2294⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7298 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z810,Z4536,Z810,Z810⟩,⟨Z1621,(R Z5309 u56 56),Z1621,Z1621⟩,⟨(R u113 Z2510 113),Z5978,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z7517,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1063 u22 22),(R (R Z4979 u26 26) u90 90),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u45 Z1892 45),(R Z5548 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6812,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,(R Z4124 u78 78),Z320,Z320⟩,⟨(R Z1275 u26 26),(R (R Z5112 u78 78) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2177,(R (R (R Z5631 u26 26) u90 90) u102 102),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7059 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4410 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1513,(R Z5225 u87 87),Z1513,Z1513⟩,⟨(R u109 Z2319 109),(R Z5757 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7345 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z883,Z4596,Z883,Z883⟩,⟨Z1654,(R (R Z5347 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u49 Z2528 49),(R Z6194 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,Z7584,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u86 Z1133 86),Z5009,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2017,(R Z5572 u87 87),Z2017,Z2017⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),Z6848,(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4176 u56 56) u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1384,(R (R Z5130 u78 78) u102 102),Z1384,Z1384⟩,⟨(R u107 Z2228 107),Z5653,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3016 43),(R Z7129 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4448 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R (R Z5246 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R Z5785 u56 56),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7402,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z970,(R Z4648 u102 102),Z970,Z970⟩,⟨Z1744,Z5385,Z1744,Z1744⟩,⟨(R u49 Z2576 49),Z6422,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3585,Z7652,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7744 u92 92),(R u65 Z26 65)⟩,⟨Z1001,(R Z4912 u78 78),Z1001,Z1001⟩,⟨Z1833,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1833,Z1833⟩,⟨(R Z2653 u56 56),Z6722,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3875,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1155,Z5055,Z1155,Z1155⟩,⟨Z2051,(R (R Z5599 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2827,Z6910,Z2827,Z2827⟩⟩,⟨⟨(R Z485 u26 26),(R Z4258 u87 87),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1423,(R Z5159 u78 78),Z1423,Z1423⟩,⟨(R u43 Z2251 43),Z5701,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7228 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z753,Z4496,Z753,Z753⟩,⟨Z1599,(R Z5289 u102 102),Z1599,Z1599⟩,⟨(R u49 Z2491 49),(R Z5839 u56 56),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3395,Z7456,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,(R Z4948 u56 56),Z1028,Z1028⟩,⟨Z1876,(R (R Z5534 u87 87) u102 102),Z1876,Z1876⟩,⟨Z2675,(R Z6783 u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z251 8),Z4076,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1206,(R Z5085 u78 78),Z1206,Z1206⟩,⟨(R Z2100 u72 72),(R (R (R Z5617 u26 26) u90 90) u102 102),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2882,(R Z6993 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z551 107),(R Z4376 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1475,(R Z5186 u78 78),Z1475,Z1475⟩,⟨(R u45 Z2301 45),Z5732,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3147 109),(R (R Z7310 u16 16) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4550,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1625,(R Z5331 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2514 113),(R Z6037 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R Z7526 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1076 86),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨(R Z1939 u102 102),(R Z5553 u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2718 113),Z6821,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (R Z4140 u26 26) u78 78) u90 90),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1292,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1292,Z1292⟩,⟨Z2203,(R (R Z5635 u26 26) u90 90),Z2203,Z2203⟩,⟨(R (R Z2968 u26 26) u62 62),Z7073,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z609,(R (R Z4422 u26 26) u90 90),Z609,Z609⟩,⟨Z1517,(R Z5232 u87 87),Z1517,Z1517⟩,⟨(R u109 Z2324 109),(R (R Z5764 u56 56) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,(R (R Z7360 u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4609,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5363,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),Z6298,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3519,Z7597,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3813,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u86 Z1137 86),Z5024,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2022,(R (R Z5577 u56 56) u87 87),Z2022,Z2022⟩,⟨(R u86 Z2773 86),Z6852,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4202 u26 26) u90 90),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1399,(R Z5137 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2233 107),Z5658,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),Z7139,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4452 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1577,Z5257,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5793 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3320,Z7414,Z3320,Z3320⟩⟩,⟨⟨(R Z984 u87 87),(R Z4680 u56 56),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R Z5394 u102 102),Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3599,Z7656,Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7697,(R u1 Z8 1)⟩,⟨Z990,(R Z4696 u56 56),Z990,Z990⟩,⟨(R Z1779 u102 102),(R Z5404 u56 56),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6534 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z165,Z3823,Z165,Z165⟩,⟨(R u86 Z1143 86),(R Z5035 u102 102),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2032,(R Z5585 u87 87),Z2032,Z2032⟩,⟨Z2804,Z6864,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),(R Z5145 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),Z5671,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),Z7149,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4458 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1582,(R Z5264 u56 56),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5804,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3327,(R Z7434 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3660,Z7773,(R u65 Z31 65)⟩,⟨Z1006,(R (R Z4924 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1856,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1856,Z1856⟩,⟨Z2663,Z6742,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R (R Z5065 u78 78) u102 102),Z1161,Z1161⟩,⟨Z2060,(R (R (R Z5604 u26 26) u56 56) u90 90),Z2060,Z2060⟩,⟨(R Z2837 u87 87),(R Z6924 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z509 u90 90),Z4268,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1434 u26 26),(R (R Z5167 u78 78) u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2272 107),Z5716,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,(R Z7252 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z767,Z4512,Z767,Z767⟩,⟨Z1608,Z5297,Z1608,Z1608⟩,⟨(R u49 Z2499 49),(R Z5857 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3433,(R Z7502 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z4970 u87 87),Z1038,Z1038⟩,⟨Z1882,(R Z5539 u87 87),Z1882,Z1882⟩,⟨Z2680,Z6797,Z2680,Z2680⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R u86 Z1238 86),(R (R Z5105 u78 78) u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5622 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u128 128),Z7005,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z565,(R Z4388 u87 87),Z565,Z565⟩,⟨Z1490,Z5198,Z1490,Z1490⟩,⟨(R u45 Z2311 45),(R Z5743 u56 56),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3202 126),(R Z7323 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1634 64),(R Z5339 u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2520 113),Z6085,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3488,Z7535,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1124 86),(R (R Z4988 u26 26) u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1959,(R (R (R Z5562 u56 56) u87 87) u102 102),Z1959,Z1959⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z357 8),(R Z4156 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1305 u90 90),(R (R (R Z5122 u26 26) u78 78) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2214 43),(R (R Z5642 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2984 126),Z7098,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4431 u26 26) u90 90),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R Z5238 u26 26) u90 90),(R (R (R Z1541 u22 22) u26 26) u62 62),(R (R (R Z1541 u22 22) u26 26) u62 62)⟩,⟨Z2329,(R Z5775 u56 56),Z2329,Z2329⟩,⟨(R Z3260 u128 128),(R Z7367 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z941,(R Z4626 u102 102),Z941,Z941⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5375,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3546,Z7602,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7725,(R u65 Z19 65)⟩,⟨Z994,(R Z4712 u56 56),Z994,Z994⟩,⟨(R u43 Z1789 43),Z5409,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z6586,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z181,Z3843,Z181,Z181⟩,⟨(R u86 Z1147 86),(R Z5043 u56 56),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2043,(R (R Z5591 u26 26) u90 90),Z2043,Z2043⟩,⟨(R Z2811 u56 56),Z6872,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R Z1411 u92 92),(R Z5151 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5681 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3063 64),(R (R Z7178 u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z724,(R (R Z4468 u26 26) u90 90),Z724,Z724⟩,⟨Z1586,(R Z5273 u56 56),Z1586,Z1586⟩,⟨Z2476,(R (R Z5819 u56 56) u102 102),Z2476,Z2476⟩,⟨Z3357,(R Z7444 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7782,(R u1 Z36 1)⟩,⟨Z1016,Z4936,Z1016,Z1016⟩,⟨Z1863,(R Z5521 u87 87),Z1863,Z1863⟩,⟨Z2667,(R (R Z6769 u16 16) u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z231 65),Z3934,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1165,(R (R Z5074 u78 78) u87 87),Z1165,Z1165⟩,⟨Z2080,(R (R (R Z5609 u26 26) u90 90) u102 102),Z2080,Z2080⟩,⟨Z2869,Z6937,Z2869,Z2869⟩⟩,⟨⟨(R u43 Z516 43),(R Z4284 u102 102),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1466,(R Z5175 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2276 107),Z5722,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3125 45),(R Z7295 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z775,(R Z4524 u102 102),Z775,Z775⟩,⟨Z1617,(R Z5303 u56 56),Z1617,Z1617⟩,⟨(R u113 Z2507 113),(R Z5865 u56 56),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R Z7512 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R Z4975 u56 56) u87 87),Z1042,Z1042⟩,⟨Z1887,(R Z5545 u87 87),Z1887,Z1887⟩,⟨(R u49 Z2693 49),(R Z6808 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4110,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5109 u78 78) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2155,(R (R (R Z5627 u26 26) u90 90) u102 102),Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z7044,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4404 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1503,Z1503⟩,⟨(R u109 Z2315 109),Z5751,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7335 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4580,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1643 64),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2525 49),Z6134,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,Z7579,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1128 86),Z5003,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1967,(R (R Z5568 u56 56) u87 87),Z1967,Z1967⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6843 u92 92),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4166 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1362,(R Z5127 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (R (R Z5647 u26 26) u56 56) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R (R Z5242 u26 26) u90 90),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u45 Z2334 45),Z5780,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3271 64),Z7399,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z958,(R Z4637 u102 102),Z958,Z958⟩,⟨Z1731,Z5379,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z6410 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,(R Z7644 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7736 u92 92),(R u65 Z23 65)⟩,⟨Z998,(R (R Z4907 u78 78) u87 87),Z998,Z998⟩,⟨(R u107 Z1818 107),Z5416,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u56 56),Z6713,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3861,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1152,Z5050,Z1152,Z1152⟩,⟨Z2048,(R (R Z5595 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2818,Z6895,Z2818,Z2818⟩⟩,⟨⟨Z472,Z4244,Z472,Z472⟩,⟨Z1420,(R Z5156 u78 78),Z1420,Z1420⟩,⟨(R u43 Z2248 43),Z5693,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3080,(R Z7184 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z749 u16 16),(R Z4484 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1590,Z5282,Z1590,Z1590⟩,⟨(R Z2485 u128 128),(R (R Z5832 u56 56) u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3392,Z7453,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,Z7788,(R u1 Z40 1)⟩,⟨Z1022,(R Z4944 u102 102),Z1022,Z1022⟩,⟨Z1873,(R Z5529 u87 87),Z1873,Z1873⟩,⟨Z2672,(R Z6774 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),(R Z4068 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1172,(R Z5082 u78 78),Z1172,Z1172⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R (R Z5613 u26 26) u56 56) u90 90),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2876,(R Z6972 u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z545 107),Z4302,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1471,(R Z5182 u78 78),Z1471,Z1471⟩,⟨(R u45 Z2298 45),(R (R Z5728 u56 56) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7302 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z813,(R Z4540 u56 56),Z813,Z813⟩,⟨(R Z1622 u87 87),Z5311,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2511 113),Z5994,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7522 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨(R Z1064 u22 22),(R (R Z4980 u26 26) u90 90),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u45 Z1905 45),(R Z5550 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),Z6815,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4128 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1276 u26 26),(R (R Z5114 u78 78) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2178,(R (R Z5632 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u113 Z2937 113),(R Z7062 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z592,(R Z4412 u87 87),Z592,Z592⟩,⟨Z1514,(R Z5229 u87 87),Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z5758,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7348 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4600,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1659,(R (R (R Z5348 u26 26) u56 56) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6202,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R Z7588 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u86 Z1134 86),(R Z5017 u56 56),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2018,(R (R Z5573 u56 56) u87 87),Z2018,Z2018⟩,⟨(R u126 Z2762 126),Z6849,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4180 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1385,(R Z5131 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2229 107),Z5654,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),(R Z7132 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4449 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1574,Z5247,Z1574,Z1574⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5787,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z7405,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z971,Z4650,Z971,Z971⟩,⟨Z1748,(R Z5386 u56 56),Z1748,Z1748⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,Z7653,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,Z7769,(R u65 Z27 65)⟩,⟨Z1002,(R (R Z4913 u78 78) u102 102),Z1002,Z1002⟩,⟨Z1837,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1837,Z1837⟩,⟨(R Z2654 u56 56),Z6724,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1157,(R Z5057 u78 78),Z1157,Z1157⟩,⟨(R u8 Z2053 8),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2830,Z6911,Z2830,Z2830⟩⟩,⟨⟨Z500,(R Z4260 u87 87),Z500,Z500⟩,⟨Z1430,(R (R Z5161 u56 56) u78 78),Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R Z5709 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7229,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z755,(R Z4498 u56 56),Z755,Z755⟩,⟨Z1601,(R Z5291 u102 102),Z1601,Z1601⟩,⟨(R u49 Z2492 49),Z5840,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3399,Z7457,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z4949,Z1031,Z1031⟩,⟨Z1877,(R Z5535 u87 87),Z1877,Z1877⟩,⟨Z2676,Z6784,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z258 8),Z4080,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1207 8),(R Z5087 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z5618 u26 26) u90 90),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2885,Z7001,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z554 107),(R Z4378 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,(R (R Z5187 u56 56) u78 78),Z1477,Z1477⟩,⟨(R u45 Z2306 45),Z5738,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3150 109),(R Z7311 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4552,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1626,(R (R Z5332 u87 87) u102 102),Z1626,Z1626⟩,⟨(R u113 Z2515 113),(R Z6040 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,Z7531,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1077 86),(R (R Z4984 u26 26) u90 90),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1947,(R (R Z5555 u56 56) u87 87),Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z6823,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4142 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1293,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1293,Z1293⟩,⟨Z2204,(R (R Z5637 u26 26) u90 90),Z2204,Z2204⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7085 u92 92),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4426 u26 26) u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1518,(R Z5234 u87 87),Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R Z5765 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3250,(R Z7363 u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u86 Z921 86),Z4611,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5368,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z6304,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3521,Z7598,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3814,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u86 Z1138 86),Z5026,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2025,(R Z5578 u87 87),Z2025,Z2025⟩,⟨(R u126 (R u86 Z2775 86) 126),Z6853,(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z406,(R (R Z4204 u26 26) u90 90),Z406,Z406⟩,⟨Z1400,(R Z5138 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2234 107),Z5660,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),Z7140,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4453 u26 26) u56 56) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1578,Z5259,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5795 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,(R Z7424 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z985 u87 87),Z4682,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,(R Z5396 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3601,Z7657,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,Z7700,(R u1 Z9 1)⟩,⟨Z991,Z4700,Z991,Z991⟩,⟨(R Z1780 u102 102),Z5405,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2613 113),(R Z6552 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z175,Z3825,Z175,Z175⟩,⟨(R u86 Z1144 86),Z5036,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2035,(R (R Z5587 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2807,Z6869,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z437 65),(R Z4224 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),(R Z5148 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),Z5673,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),Z7152,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4460 u26 26) u90 90),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1583,Z5265,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5806,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3328,Z7435,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,Z7776,(R u65 Z32 65)⟩,⟨Z1007,Z4931,Z1007,Z1007⟩,⟨Z1858,(R (R (R (R Z5517 u26 26) u56 56) u87 87) u90 90),Z1858,Z1858⟩,⟨Z2664,Z6756,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3887,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1162,(R Z5066 u78 78),Z1162,Z1162⟩,⟨(R u8 Z2062 8),(R (R Z5605 u26 26) u90 90),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2838 u87 87),(R Z6925 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4270,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1435 u26 26),(R (R (R Z5168 u56 56) u78 78) u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2273 107),(R Z5717 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3119 45),(R Z7253 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z772,Z4514,Z772,Z772⟩,⟨Z1610,(R Z5299 u56 56),Z1610,Z1610⟩,⟨(R u49 Z2503 49),(R Z5859 u56 56),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3434,Z7503,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1039 u92 92),(R (R Z4971 u87 87) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,(R Z5541 u87 87),Z1884,Z1884⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z304 8),Z4100,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u86 Z1240 86),(R (R Z5106 u78 78) u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5624 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u128 128),Z7006,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z579,(R (R Z4392 u87 87) u102 102),Z579,Z579⟩,⟨Z1493,Z5202,Z1493,Z1493⟩,⟨(R u45 Z2312 45),Z5746,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3203 126),(R Z7329 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4572,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1636,(R (R Z5340 u26 26) u90 90),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R Z6108 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z7536,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1125 86),(R (R Z4990 u26 26) u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1961,(R (R Z5563 u87 87) u102 102),Z1961,Z1961⟩,⟨Z2734,(R Z6839 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4158 u78 78) u102 102),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1306,(R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90),Z1306,Z1306⟩,⟨(R u43 Z2216 43),(R (R (R Z5643 u26 26) u56 56) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2986,Z7109,Z2986,Z2986⟩⟩,⟨⟨Z618,(R (R Z4432 u26 26) u90 90),Z618,Z618⟩,⟨(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z5239 u26 26) u90 90) u102 102),(R (R (R Z1545 u22 22) u26 26) u62 62),(R (R (R Z1545 u22 22) u26 26) u62 62)⟩,⟨(R u45 Z2330 45),Z5776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3261 u128 128),(R Z7377 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z954,(R Z4628 u102 102),Z954,Z954⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5376,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6366,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3547,Z7607,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7733 u92 92),(R u65 Z20 65)⟩,⟨Z995,(R Z4718 u56 56),Z995,Z995⟩,⟨(R u43 Z1802 43),Z5411,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2626,Z6588,Z2626,Z2626⟩⟩,⟨⟨Z187,Z3845,Z187,Z187⟩,⟨Z1149,Z5044,Z1149,Z1149⟩,⟨Z2044,(R (R Z5592 u26 26) u90 90),Z2044,Z2044⟩,⟨(R Z2812 u56 56),Z6884,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨Z1412,(R Z5152 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2245 43),(R Z5682 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3065 64),(R Z7179 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4472,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1587,Z5274,Z1587,Z1587⟩,⟨Z2479,(R Z5820 u102 102),Z2479,Z2479⟩,⟨Z3361,(R Z7445 u92 92),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,Z7783,(R u1 Z37 1)⟩,⟨Z1018,(R Z4938 u87 87),Z1018,Z1018⟩,⟨Z1866,(R Z5523 u87 87),Z1866,Z1866⟩,⟨Z2669,(R Z6770 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3962,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1166,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1166,Z1166⟩,⟨Z2081,(R (R Z5610 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2870,(R Z6949 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z519 43),Z4296,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1467,(R Z5178 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z5724,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7296 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z776,Z4530,Z776,Z776⟩,⟨(R Z1619 u87 87),Z5306,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2508 113),(R Z5870 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7513,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1057,(R Z4976 u87 87),Z1057,Z1057⟩,⟨Z1888,(R Z5546 u87 87),Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z6809,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z309 8),Z4112,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,(R (R Z5110 u78 78) u87 87),Z1254,Z1254⟩,⟨Z2175,(R (R (R (R Z5628 u26 26) u56 56) u90 90) u102 102),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R Z7054 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z589,(R (R Z4406 u56 56) u87 87),Z589,Z589⟩,⟨Z1506,(R Z5223 u87 87),Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R Z5753 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7338 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1646 u16 16),(R (R Z5345 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2526 49),Z6148,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,Z7580,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1131 86),(R Z5004 u102 102),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1969,(R Z5569 u87 87),Z1969,Z1969⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),(R Z6844 u92 92),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4168 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1365,(R Z5128 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2226 107),(R (R (R Z5649 u26 26) u56 56) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),Z7120,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4444 u26 26) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (R (R Z5243 u26 26) u56 56) u90 90),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u45 Z2336 45),Z5782,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3274 64),Z7400,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z959,(R Z4639 u102 102),Z959,Z959⟩,⟨Z1742,Z5381,Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z6414,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,(R Z7646 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7737 u92 92),(R u65 Z24 65)⟩,⟨Z999,(R (R (R Z4908 u26 26) u78 78) u90 90),Z999,Z999⟩,⟨(R u107 Z1819 107),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),(R Z6715 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨Z1153,(R Z5051 u56 56),Z1153,Z1153⟩,⟨Z2049,(R (R Z5597 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2819,Z6898,Z2819,Z2819⟩⟩,⟨⟨Z477,Z4250,Z477,Z477⟩,⟨Z1421,(R (R Z5157 u78 78) u102 102),Z1421,Z1421⟩,⟨(R u43 Z2249 43),Z5695,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3092,(R Z7205 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z750,Z4490,Z750,Z750⟩,⟨Z1591,Z5284,Z1591,Z1591⟩,⟨(R Z2486 u128 128),(R (R Z5834 u56 56) u102 102),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3393,Z7454,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,Z7791,(R u1 Z41 1)⟩,⟨Z1025,Z4945,Z1025,Z1025⟩,⟨Z1874,(R Z5532 u87 87),Z1874,Z1874⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨Z247,(R (R Z4070 u26 26) u90 90),Z247,Z247⟩,⟨Z1173,(R Z5083 u78 78),Z1173,Z1173⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5614 u26 26) u90 90),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2878,Z6973,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1472,(R (R Z5183 u56 56) u78 78),Z1472,Z1472⟩,⟨(R u45 Z2299 45),(R Z5729 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),(R Z7307 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z822,Z4542,Z822,Z822⟩,⟨(R Z1623 u87 87),(R (R (R Z5327 u26 26) u87 87) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,(R Z7523 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R Z1065 u22 22),(R (R Z4981 u26 26) u90 90),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1930 109),(R (R Z5551 u87 87) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z6819 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4138 u26 26) u78 78) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1278 u26 26),(R (R (R Z5115 u26 26) u78 78) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R (R Z5633 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2942,(R Z7065 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z596,(R Z4418 u87 87),Z596,Z596⟩,⟨Z1515,(R Z5230 u87 87),Z1515,Z1515⟩,⟨(R u109 Z2322 109),(R Z5761 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3213 64),(R (R Z7353 u16 16) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4604,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1665,(R (R Z5349 u26 26) u90 90),Z1665,Z1665⟩,⟨(R u49 Z2530 49),(R Z6242 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,(R Z7589 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3810,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u86 Z1135 86),Z5018,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2020,(R Z5574 u87 87),Z2020,Z2020⟩,⟨(R u126 (R u86 Z2769 86) 126),Z6850,(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4188 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1397,(R Z5132 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z5656,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),Z7137,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4450 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,Z5253,Z1575,Z1575⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5791 u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3317,Z7406,Z3317,Z3317⟩⟩,⟨⟨Z982,Z4662,Z982,Z982⟩,⟨Z1749,(R Z5392 u102 102),Z1749,Z1749⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,Z7770,(R u65 Z28 65)⟩,⟨Z1003,(R Z4915 u78 78),Z1003,Z1003⟩,⟨Z1849,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1849,Z1849⟩,⟨Z2659,Z6725,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1158,(R (R Z5059 u78 78) u87 87),Z1158,Z1158⟩,⟨Z2054,(R (R Z5601 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2834,(R Z6921 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4262 u26 26) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1431,(R Z5162 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2269 107),Z5712,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3102 u92 92),(R Z7248 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z756,(R Z4500 u56 56),Z756,Z756⟩,⟨Z1602,Z5292,Z1602,Z1602⟩,⟨(R u49 Z2495 49),Z5851,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3403,Z7458,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,Z4951,Z1034,Z1034⟩,⟨Z1879,(R Z5536 u87 87),Z1879,Z1879⟩,⟨Z2677,Z6788,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z262 8),Z4084,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1209 8),(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5619 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),Z7002,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4380 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1487,(R (R Z5189 u56 56) u78 78),Z1487,Z1487⟩,⟨(R u45 Z2308 45),(R Z5739 u56 56),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3151 109),(R Z7315 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4556,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u64 Z1629 64),(R Z5334 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2516 113),Z6050,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,Z7532,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1094 u87 87),(R (R Z4985 u26 26) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1949,(R Z5556 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6824,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4144 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1301 u90 90),(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2206,(R (R Z5638 u26 26) u90 90),Z2206,Z2206⟩,⟨(R u126 Z2973 126),Z7086,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4428 u26 26) u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1519,(R (R Z5235 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2326 109),(R Z5767 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3252,(R Z7364 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u86 Z922 86),Z4612,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5369 u56 56),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),(R Z6312 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3525,Z7599,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3817,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1139 86),Z5028,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2026,(R Z5580 u87 87),Z2026,Z2026⟩,⟨(R u126 (R u86 Z2778 86) 126),Z6857,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5139 u78 78),Z1401,Z1401⟩,⟨(R u107 Z2236 107),Z5662,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z7141,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z677,(R (R (R Z4454 u26 26) u56 56) u90 90),Z677,Z677⟩,⟨Z1579,(R Z5260 u102 102),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5796,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,Z7425,Z3322,Z3322⟩⟩,⟨⟨Z986,Z4684,Z986,Z986⟩,⟨Z1771,Z5397,Z1771,Z1771⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3602,(R Z7689 u92 92),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7707,(R u1 Z12 1)⟩,⟨Z992,Z4708,Z992,Z992⟩,⟨Z1781,Z5407,Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z176,Z3830,Z176,Z176⟩,⟨(R u86 Z1145 86),Z5041,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2038,(R (R Z5588 u26 26) u90 90),Z2038,Z2038⟩,⟨(R Z2809 u56 56),Z6870,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4230,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R (R Z5149 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,Z5674,Z2242,Z2242⟩,⟨Z3047,Z7160,Z3047,Z3047⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4465 u26 26) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1584,Z5267,Z1584,Z1584⟩,⟨Z2435,Z5810,Z2435,Z2435⟩,⟨Z3339,Z7436,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7778,(R u65 Z34 65)⟩,⟨Z1008,Z4932,Z1008,Z1008⟩,⟨Z1859,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1859,Z1859⟩,⟨Z2665,Z6758,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3888,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1163,(R Z5067 u78 78),Z1163,Z1163⟩,⟨(R u8 Z2064 8),(R (R Z5607 u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2839 u87 87),(R Z6926 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4276,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1437 u26 26),(R (R Z5169 u78 78) u102 102),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2274 107),Z5719,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3121 45),Z7272,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z773,Z4516,Z773,Z773⟩,⟨Z1611,Z5300,Z1611,Z1611⟩,⟨(R u49 Z2505 49),Z5861,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3436,Z7506,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u92 92),(R Z4972 u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R (R Z5543 u87 87) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z306 8),Z4104,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u86 Z1242 86),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u128 128),Z7016,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4400 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,(R Z5204 u56 56),Z1495,Z1495⟩,⟨(R u109 Z2313 109),(R Z5747 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7333 u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4574 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1638 64),(R (R Z5341 u26 26) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,Z6118,Z2522,Z2522⟩,⟨Z3491,Z7569,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1126 86),Z4991,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1962,(R Z5566 u87 87),Z1962,Z1962⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6841 u92 92),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4160 u78 78) u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1360,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R (R Z5644 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2989 126),Z7110,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4436 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u86 Z1547 86),(R (R Z5240 u26 26) u90 90),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 Z2331 45),Z5778,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3262 u128 128),(R Z7378 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z956,(R Z4632 u102 102),Z956,Z956⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5377,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z6402,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3553,Z7634,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7734 u92 92),(R u65 Z21 65)⟩,⟨Z996,(R Z4720 u56 56),Z996,Z996⟩,⟨Z1807,(R Z5412 u56 56),Z1807,Z1807⟩,⟨Z2628,Z6590,Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),Z3847,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1150,Z5046,Z1150,Z1150⟩,⟨Z2046,(R (R Z5593 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2815,(R Z6891 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z463,(R Z4240 u56 56),Z463,Z463⟩,⟨Z1418,(R (R Z5153 u56 56) u78 78),Z1418,Z1418⟩,⟨(R u43 Z2246 43),(R Z5686 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,(R Z7181 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,Z5279,Z1588,Z1588⟩,⟨(R Z2482 u128 128),(R Z5825 u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3372,(R Z7447 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,Z7784,(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4939 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1869,(R Z5526 u87 87),Z1869,Z1869⟩,⟨Z2670,(R Z6772 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),(R Z4052 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R Z5078 u78 78),Z1167,Z1167⟩,⟨Z2083,(R (R Z5611 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2872,Z6950,Z2872,Z2872⟩⟩,⟨⟨(R u43 Z522 43),(R Z4298 u56 56),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1468,(R (R Z5179 u56 56) u78 78),Z1468,Z1468⟩,⟨(R u107 Z2278 107),(R Z5725 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7297 u16 16) u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z809,Z4532,Z809,Z809⟩,⟨(R Z1620 u87 87),(R Z5307 u56 56),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2509 113),Z5953,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7514,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1062,(R Z4978 u87 87),Z1062,Z1062⟩,⟨Z1889,(R (R Z5547 u56 56) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2700 49),Z6810,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z310 8),Z4120,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1270,(R (R (R Z5111 u56 56) u78 78) u87 87),Z1270,Z1270⟩,⟨Z2176,(R (R (R Z5629 u26 26) u90 90) u102 102),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7055 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4408 u56 56) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,(R Z5224 u87 87),Z1507,Z1507⟩,⟨(R u109 Z2317 109),Z5755,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3209 126),(R Z7339 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1653,(R (R Z5346 u26 26) u90 90),Z1653,Z1653⟩,⟨(R u49 Z2527 49),Z6182,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,Z7583,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1132 86),Z5005,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1996,(R Z5571 u87 87),Z1996,Z1996⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z6845 u92 92),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4172 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1383,(R Z5129 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2227 107),(R (R Z5651 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3009 43),(R Z7128 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4446 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R (R Z5244 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R Z5783 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3283 64),(R Z7401 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z960,(R Z4640 u102 102),Z960,Z960⟩,⟨Z1743,Z5384,Z1743,Z1743⟩,⟨Z2575,Z6418,Z2575,Z2575⟩,⟨Z3582,(R Z7647 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7738 u92 92),(R u65 Z25 65)⟩,⟨Z1000,(R Z4909 u78 78),Z1000,Z1000⟩,⟨(R u107 Z1827 107),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z6721 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R Z192 u72 72),Z3868,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1154,(R Z5053 u56 56),Z1154,Z1154⟩,⟨Z2050,(R (R Z5598 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2821,(R Z6901 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R Z480 u26 26),Z4252,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1422,(R Z5158 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2250 43),Z5697,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3099 u128 128),Z7206,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z752,Z4492,Z752,Z752⟩,⟨Z1592,(R (R Z5288 u56 56) u102 102),Z1592,Z1592⟩,⟨(R u49 Z2490 49),(R Z5836 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3394,Z7455,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,Z4946,Z1027,Z1027⟩,⟨Z1875,(R Z5533 u87 87),Z1875,Z1875⟩,⟨Z2674,Z6781,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4072 u26 26) u90 90),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1201,(R (R Z5084 u56 56) u78 78),Z1201,Z1201⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z5616 u26 26) u90 90),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2879,(R Z6992 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1473,(R Z5184 u78 78),Z1473,Z1473⟩,⟨(R u45 Z2300 45),(R Z5731 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3145 109),(R Z7309 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4544,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1624 u87 87),(R Z5330 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7525 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1067 u22 22),(R (R Z4982 u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1936 109),(R Z5552 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),Z6820,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z4139 u26 26) u78 78) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1279 u26 26),(R (R (R Z5116 u26 26) u78 78) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,(R (R (R Z5634 u26 26) u56 56) u90 90),Z2202,Z2202⟩,⟨Z2946,Z7071,Z2946,Z2946⟩⟩,⟨⟨Z602,(R Z4420 u87 87),Z602,Z602⟩,⟨Z1516,(R (R Z5231 u56 56) u87 87),Z1516,Z1516⟩,⟨(R u109 Z2323 109),(R Z5763 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3220 64),(R (R Z7357 u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4608 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5351 u26 26) u90 90),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z6253 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,(R Z7592 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3811,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u86 Z1136 86),Z5023,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2021,(R Z5576 u87 87),Z2021,Z2021⟩,⟨(R u126 Z2771 126),Z6851,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4200 u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1398,(R Z5135 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2232 107),Z5657,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),Z7138,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4451 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z5255,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5792 u56 56) u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,Z7412,Z3318,Z3318⟩⟩,⟨⟨(R Z983 u87 87),Z4676,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,(R (R Z5393 u56 56) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3598,Z7655,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,Z7771,(R u65 Z29 65)⟩,⟨Z1004,(R (R Z4917 u56 56) u78 78),Z1004,Z1004⟩,⟨Z1850,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1850,Z1850⟩,⟨Z2661,(R Z6738 u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1159,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1159,Z1159⟩,⟨(R u8 Z2056 8),(R (R Z5602 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2835 u87 87),(R (R Z6922 u16 16) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4263 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,(R Z5164 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2270 107),(R Z5713 u56 56),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7250 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z758,Z4502,Z758,Z758⟩,⟨Z1604,(R Z5294 u56 56),Z1604,Z1604⟩,⟨(R u49 Z2496 49),Z5854,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u92 92),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,(R Z5537 u87 87),Z1880,Z1880⟩,⟨Z2678,Z6794,Z2678,Z2678⟩⟩,⟨⟨(R Z272 u22 22),Z4088,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u8 Z1218 8),(R (R Z5103 u78 78) u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5620 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2888 u128 128),Z7003,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4382 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1488,(R Z5191 u78 78),Z1488,Z1488⟩,⟨(R u45 Z2309 45),Z5740,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3189 126),(R Z7317 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4560 u102 102),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1630,(R Z5335 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,Z7533,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1122 86),(R (R Z4986 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1955,(R Z5558 u87 87),Z1955,Z1955⟩,⟨(R u113 Z2725 113),Z6826,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4148 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1302 u90 90),(R (R (R Z5120 u26 26) u78 78) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2210 43),(R (R (R Z5639 u26 26) u56 56) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z2978 126),Z7087,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4429 u26 26) u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1522,(R (R Z5236 u26 26) u90 90),Z1522,Z1522⟩,⟨(R u109 Z2327 109),Z5768,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3255,(R Z7365 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z933 u90 90),Z4620,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1678,Z5370,Z1678,Z1678⟩,⟨(R u113 Z2551 113),Z6314,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,Z7600,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3818,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1140 86),(R (R Z5032 u56 56) u102 102),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2028,(R (R Z5581 u56 56) u87 87),Z2028,Z2028⟩,⟨Z2787,Z6860,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z423 1),Z4208,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1403,(R (R Z5140 u78 78) u102 102),Z1403,Z1403⟩,⟨(R u107 Z2238 107),(R Z5664 u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),Z7142,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z688,(R (R (R Z4455 u26 26) u56 56) u90 90),Z688,Z688⟩,⟨Z1580,Z5261,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5798 u56 56),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3324,Z7428,Z3324,Z3324⟩⟩,⟨⟨(R Z988 u87 87),Z4692,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R Z5399 u56 56),Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R Z6456 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3604,(R Z7692 u92 92),Z3604,Z3604⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33691 ok33691)
