import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s22071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837761898123837480) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 7010555456314998652936) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192783) (lf 9002803834970951778346) (lf 62128917192783) (lf 62128917192783)) (lf 3522833)) (node (node (lf 2885787659) (lf 100063074844726) (lf 2885787659) (lf 2885787659)) (node (lf 3825623077) (lf 828755793682972684) (lf 3825623077) (lf 3825623077)) (node (lf 1777865) (lf 8707800059272789360708) (lf 1777865) (lf 1777865)) (lf 3178861)) (node (node (lf 1532059) (lf 109959619412040) (lf 1532059) (lf 1532059)) (node (lf 9224227823600260169882) (lf 87970862825492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443547813) (lf 10939777136)) (node (node (lf 57728185999399) (lf 950360688256548912) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 1062963872007028816) (lf 57729796874249) (lf 57729796874249)) (lf 62129722499121) (lf 8456634392))) (node (node (node (lf 1597587) (lf 819749694476828716) (lf 1597587) (lf 1597587)) (node (lf 12819243179) (lf 1071931485487333384) (lf 12819243179) (lf 12819243179)) (node (lf 14027440328) (lf 8560118009296671146032) (lf 14027440328) (lf 14027440328)) (lf 3326247)) (node (node (lf 10671480967) (lf 918836583665762362) (lf 10671480967) (lf 10671480967)) (node (lf 7852236837) (lf 1071953475719790604) (lf 7852236837) (lf 7852236837)) (lf 2056347) (lf 3383707)) (node (node (lf 88521357615247) (lf 950352988990685192) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325111) (lf 855765297222090772) (lf 12819325111) (lf 12819325111)) (lf 13282160193960349040680) (lf 92365419511832)) (node (node (lf 101716705222823) (lf 792708304429219848) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035209) (lf 7010528450110397169700) (lf 128107132035209) (lf 128107132035209)) (lf 16443547861) (lf 819741997895434270))) (node (node (node (lf 11074183301) (lf 954857684640202796) (lf 11074183301) (lf 11074183301)) (node (lf 16040583335) (lf 78069352218636) (lf 16040583335) (lf 16040583335)) (node (lf 9002984002601856041108) (lf 9002839868166017318962) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3350935)) (node (node (lf 1225023082331209736) (lf 954865383100809274) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135802505322675) (lf 1062963868517138444) (lf 135802505322675) (lf 135802505322675)) (lf 843877) (lf 10939662360)) (node (node (lf 1351717) (lf 14965768204) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 828753601639153702) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 954863182198259736)) (node (node (lf 8560081976655523119240) (lf 765699906710355976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 7674674287159932289060) (lf 59928551661581) (lf 59928551661581)) (lf 16443580601) (lf 86869874835486))) (node (node (node (lf 7305658333200028598407) (lf 94565516967980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686313) (lf 129753110380556) (lf 11879686313) (lf 11879686313)) (node (lf 2023635) (lf 936856480001851452) (lf 2023635) (lf 2023635)) (lf 3490135)) (node (node (lf 10671546515) (lf 113258154016832) (lf 10671546515) (lf 10671546515)) (node (lf 12416639145) (lf 7674638246268285353998) (lf 12416639145) (lf 12416639145)) (lf 7047258181) (lf 100066497904694)) (node (node (lf 15503532199) (lf 1004403882979688484) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 1098975076840013872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906480301) (lf 8456241176)) (node (node (lf 8633913990596238000266) (lf 738665109706276872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644899552838074382) (lf 8781695104366632828964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16779215084) (lf 7379472340983537303592)))) (node (node (node (node (lf 1106053) (lf 92365419708456) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 8707655911099364409352) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 855777391849996330) (lf 62127843418185) (lf 62127843418185)) (lf 3359007)) (node (node (lf 13624270987) (lf 900819987475267638) (lf 13624270987) (lf 13624270987)) (node (lf 4094058517) (lf 936842186350477324) (lf 4094058517) (lf 4094058517)) (node (lf 680011) (lf 8781713142954398154832) (lf 680011) (lf 680011)) (lf 3342701)) (node (node (lf 12550627475) (lf 954875277631717452) (lf 12550627475) (lf 12550627475)) (node (lf 1423172670715281452) (lf 6789140490831622602772) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 7449927719) (lf 86865713807384)) (node (node (lf 57727649128485) (lf 1044951123838697520) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 1071984265401319528) (lf 114912455614661) (lf 114912455614661)) (lf 13577312604388730732592) (lf 756691603112132638))) (node (node (node (lf 1409359877) (lf 819749696624312364) (lf 1409359877) (lf 1409359877)) (node (lf 11879637135) (lf 8560145008904202862600) (lf 11879637135) (lf 11879637135)) (node (lf 1990867) (lf 1062946276330930224) (lf 1990867) (lf 1990867)) (lf 3309867)) (node (node (lf 927828394254614662) (lf 102262098100282) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772796967) (lf 101159096745996) (lf 31339772796967) (lf 31339772796967)) (lf 6241820749) (lf 3506559)) (node (node (lf 8191075032088930599054) (lf 116007604027400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015844192414) (lf 1098959680723976212) (lf 105015844192414) (lf 105015844192414)) (lf 15638257833) (lf 837764092583575576)) (node (node (lf 101716705222821) (lf 936823494652559368) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262138234951729288) (lf 8781415881189735350308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2023667) (lf 819742002056183838))) (node (node (node (lf 1006706695) (lf 7822320301741961707564) (lf 1006706695) (lf 1006706695)) (node (lf 1071953479747289230) (lf 1071934784021839884) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 729111) (lf 1062947375842558002) (lf 729111) (lf 729111)) (lf 3522881)) (node (node (lf 12013723795) (lf 927851479636181056) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 855771899660582926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925349) (lf 89620801650718)) (node (node (lf 774711505958748292) (lf 122605076447246) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 801734202898137130) (lf 46734412161093) (lf 46734412161093)) (lf 1941613) (lf 900822184887795736)) (node (node (lf 10994520700901422022666) (lf 87970057519112) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323595) (lf 855774093315112996) (lf 130306155323595) (lf 130306155323595)) (lf 1108019664322756792) (lf 900806794409476126))) (node (node (node (lf 4899282953) (lf 7379535399074901999670) (lf 4899282953) (lf 4899282953)) (node (lf 7717969971) (lf 792723697592205324) (lf 7717969971) (lf 7717969971)) (node (lf 2023623) (lf 1098986069003108412) (lf 2023623) (lf 2023623)) (lf 3440993)) (node (node (lf 12282159239) (lf 7516979264) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 882783596854083598) (lf 34638710399019) (lf 34638710399019)) (lf 7315693605) (lf 102265521045562)) (node (node (lf 15503646887) (lf 1062972118612672548) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 1098976176351641650) (lf 1630279) (lf 1630279)) (lf 13503521126143666995278) (lf 109958679560216)) (node (node (lf 26941055131661) (lf 8781388844198808289288) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 7674674288259443916838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14093884494345342271550) (lf 774711501327269928)))) (node (node (node (node (lf 1597573) (lf 900812292907139112) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 828737102253850632) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965261) (lf 1062942977796046890) (lf 7583965261) (lf 7583965261)) (lf 3178789)) (node (node (lf 3020005387) (lf 918834387058524214) (lf 3020005387) (lf 3020005387)) (node (lf 7852154901) (lf 1098971775351734284) (lf 7852154901) (lf 7852154901)) (lf 1827019) (lf 3482023)) (node (node (lf 1310874) (lf 112158642536524) (lf 1310874) (lf 1310874)) (node (lf 69823350956091) (lf 6494019607249497178132) (lf 69823350956091) (lf 69823350956091)) (lf 16577847527) (lf 954849988058529816)) (node (node (lf 31339370061833) (lf 116012436029500) (lf 31339370061833) (lf 31339370061833)) (node (lf 119311039013061) (lf 6789149506826970382372) (lf 119311039013061) (lf 119311039013061)) (lf 16577880243) (lf 6862963501421172195358))) (node (node (node (lf 2483134469) (lf 7379535393577343860780) (lf 2483134469) (lf 2483134469)) (node (lf 16040468623) (lf 8781587002582412951560) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632900) (lf 8560172052492199690288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3244337)) (node (node (lf 3288457225) (lf 900822186498523194) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407757334) (lf 114354578489356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 778271) (lf 107213926793240)) (node (node (lf 303139) (lf 1044957718224109576) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 792723705108496420) (lf 35738222010417) (lf 35738222010417)) (lf 15638012073) (lf 954857684640038936)) (node (node (lf 128105521160357) (lf 639585917903945736) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 7674638258362913259556) (lf 5302231115) (lf 5302231115)) (lf 16577781943) (lf 837756399626174494))) (node (node (node (lf 10134560903) (lf 918828889500385324) (lf 10134560903) (lf 10134560903)) (node (lf 4362477613) (lf 90170691190796) (lf 4362477613) (lf 4362477613)) (node (lf 974871) (lf 936849882932019256) (lf 974871) (lf 974871)) (lf 3227973)) (node (node (lf 5704458261) (lf 109959619084352) (lf 5704458261) (lf 5704458261)) (node (lf 3825655849) (lf 7674584203072756809742) (lf 3825655849) (lf 3825655849)) (lf 1990887) (lf 94568939257900)) (node (node (lf 1026915284114751620) (lf 122607895838776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 1062942981286101034) (lf 117111747322053) (lf 117111747322053)) (lf 13429720636300764741676) (lf 102261024309272)) (node (node (lf 10994736881380117200906) (lf 1044923083607834632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 129756332400842) (lf 1062939679261163556) (lf 129756332400842) (lf 129756332400842)) (lf 2056427) (lf 918821192918990878))) (node (node (node (lf 110512261111941) (lf 837769592691966006) (lf 110512261111941) (lf 110512261111941)) (node (lf 133602945163411) (lf 882795691481792524) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288981) (lf 1071984262045827132) (lf 6510288981) (lf 6510288981)) (lf 3539297)) (node (node (lf 10330573028832560988180) (lf 918844282663174216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 1098956382189092878) (lf 105015911276715) (lf 105015911276715)) (lf 15906709733) (lf 10939531328)) (node (node (lf 26940786663461) (lf 1044957720237375526) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 1098979474886524984) (lf 13490512007) (lf 13490512007)) (lf 62129856946281) (lf 112157702848536)) (node (node (lf 59926403964965) (lf 747672308961034248) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 1062940778772791334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3219847) (lf 819747495453573160)))) (node (node (node (node (lf 1204363) (lf 954855487496159272) (lf 1204363) (lf 1204363)) (node (lf 129754184655018) (lf 882780298319200264) (lf 129754184655018) (lf 129754184655018)) (node (lf 7584096337) (lf 8707718980185845383210) (lf 7584096337) (lf 7584096337)) (lf 3162407)) (node (node (lf 5301854223) (lf 100063075106870) (lf 5301854223) (lf 5301854223)) (node (lf 3825508373) (lf 882802288551657484) (lf 3825508373) (lf 3825508373)) (lf 2056403) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 116556689178708) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 7010564470111323176980) (lf 34638576148511) (lf 34638576148511)) (lf 1908841) (lf 774711497837576216)) (node (node (lf 97318121824421) (lf 950373883335802942) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 8781397866791225835556) (lf 119310502109321) (lf 119310502109321)) (lf 2007283) (lf 7822194193255813709854))) (node (node (node (lf 4630814725) (lf 837764097147093036) (lf 4630814725) (lf 4630814725)) (node (lf 12819193999) (lf 87970459795468) (lf 12819193999) (lf 12819193999)) (node (lf 134704470204565) (lf 8707908134668730171440) (lf 134704470204565) (lf 134704470204565)) (lf 3359035)) (node (node (lf 5435924489) (lf 7822338323837052616762) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669491) (lf 134148203708428) (lf 135802102669491) (lf 135802102669491)) (lf 12986944728738600517712) (lf 109962102112280)) (node (node (lf 1351843) (lf 122606955347980) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 936838893184614436) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449960491) (lf 837769590141796376)) (node (node (lf 128104984289417) (lf 666607515668217864) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 801730897652367396) (lf 15772278987) (lf 15772278987)) (lf 2007273) (lf 927828389891932190))) (node (node (node (lf 11208351879) (lf 927836089694666796) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 10737909772) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777863) (lf 9003074058645175894072) (lf 1777863) (lf 1777863)) (lf 3359055)) (node (node (lf 1237015) (lf 112157702848576) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 765690006005432334) (lf 4362543145) (lf 4362543145)) (lf 1990851) (lf 107213927219244)) (node (node (lf 10847144904496058220550) (lf 950352990869733412) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 936845490254381104) (lf 117111478853765) (lf 117111478853765)) (lf 130307900154029) (lf 112155286831128)) (node (node (lf 102815948431499) (lf 6125057697579801018376) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 8560172045895129923620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056437) (lf 86869875228702))) (node (node (node (lf 900812293645844612) (lf 918834384642506806) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 1071946878649925644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288921) (lf 7674728344649111994430) (lf 6510288921) (lf 6510288921)) (lf 3178857)) (node (node (lf 3959676955) (lf 954873078608461896) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 8781587005880947834894) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16443613413) (lf 112161125564492)) (node (node (lf 31339370061863) (lf 950360687853895722) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646665) (lf 134151156957244) (lf 1646665) (lf 1646665)) (lf 62129856913457) (lf 116555749425176)) (node (node (lf 33538393350181) (lf 765686707470549000) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465229) (lf 8781695105466144456742) (lf 5436465229) (lf 5436465229)) (lf 3178765) (lf 7379535391378320605224))))) (node (node (node (node (node (lf 90119) (lf 900812289283194920) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 7231916385199915925512) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223439) (lf 7674647268860702900266) (lf 6510223439) (lf 6510223439)) (lf 3375385)) (node (node (lf 2885804043) (lf 100064014368822) (lf 2885804043) (lf 2885804043)) (node (lf 3825623061) (lf 93462515236876) (lf 3825623061) (lf 3825623061)) (node (lf 761931) (lf 9003074065242245660740) (lf 761931) (lf 761931)) (lf 3195245)) (node (node (lf 10671579283) (lf 7822347340931912024140) (lf 10671579283) (lf 10671579283)) (node (lf 4362575931) (lf 1098966279941685268) (lf 4362575931) (lf 4362575931)) (lf 15369543845) (lf 774706000279355416)) (node (node (lf 57727112241161) (lf 1004403883784994864) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 1071971071261786192) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129454063665) (lf 6346436652957855711262))) (node (node (node (lf 7158066364012550996100) (lf 7379517379178834346028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669903) (lf 1098953083654209544) (lf 11879669903) (lf 11879669903)) (node (lf 14027423944) (lf 882802288551755824) (lf 14027423944) (lf 14027423944)) (lf 3162411)) (node (node (lf 113810124955783) (lf 927843783054721082) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236821) (lf 1098975073886666764) (lf 7852236821) (lf 7852236821)) (lf 1126021966727823514) (lf 3408255)) (node (node (lf 88521357582479) (lf 950356287525617672) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 882786895388966932) (lf 105015911309471) (lf 105015911309471)) (lf 108807456308923179341512744) (lf 92366493253656)) (node (node (lf 97318121824393) (lf 74770817318920) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 7674611236765148987428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443547861) (lf 7379517371482252951582))) (node (node (node (lf 13221666949) (lf 94564442964012) (lf 13221666949) (lf 13221666949)) (node (lf 16040386703) (lf 855761998686830604) (lf 16040386703) (lf 16040386703)) (node (lf 1098995421161226388) (lf 855781789896507442) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3375425)) (node (node (lf 1204243) (lf 102262098362426) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1071971067906097164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 876647) (lf 10939777048)) (node (node (lf 88255274378863047984037892) (lf 129757338238988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 936839992696242214) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 100062001020952)) (node (node (lf 8560118005452542083208) (lf 792721504474628104) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947140) (lf 8560118002699601379364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1908953) (lf 7527172388865490616350))) (node (node (node (lf 1122313) (lf 94566456492076) (lf 1122313) (lf 1122313)) (node (lf 11879678120) (lf 130852622024716) (lf 11879678120) (lf 11879678120)) (node (lf 1728663) (lf 1044942872669356092) (lf 1728663) (lf 1728663)) (lf 3318163)) (node (node (lf 12282159251) (lf 116554675683392) (lf 12282159251) (lf 12282159251)) (node (lf 12416630952) (lf 801718803024461838) (lf 12416630952) (lf 12416630952)) (lf 7047258149) (lf 102265520652346)) (node (node (lf 100616656707719) (lf 116009483075620) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 828760198708920370) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1067481769849749676) (lf 927851479636181016)) (node (node (lf 1417261) (lf 7231862342004387381256) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 9003074047650059616292) (lf 131405666967755) (lf 131405666967755)) (lf 14093884496544902529118) (lf 7527046293573482151976)))) (node (node (node (node (lf 1138821) (lf 92366493450280) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 801715504489578504) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436448841) (lf 882798990016872490) (lf 5436448841) (lf 5436448841)) (lf 3473695)) (node (node (lf 11476885643) (lf 900819989488533558) (lf 11476885643) (lf 11476885643)) (node (lf 7852236851) (lf 1044928579017981964) (lf 7852236851) (lf 7852236851)) (node (lf 1007691) (lf 9003074071839315427408) (lf 1007691) (lf 1007691)) (lf 3342703)) (node (node (lf 12550627467) (lf 954875278705459276) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 738671706776043540) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 900806791724777496)) (node (node (lf 31338833158153) (lf 1044957720908464176) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 1071986464424575084) (lf 128106595147973) (lf 128106595147973)) (lf 1990771) (lf 7527028273677414498334))) (node (node (node (lf 2483101701) (lf 819749697698054188) (lf 2483101701) (lf 2483101701)) (node (lf 16040468647) (lf 7674728314962298044424) (lf 16040468647) (lf 16040468647)) (node (lf 1728659) (lf 1098975073886765104) (lf 1728659) (lf 1728659)) (lf 3326251)) (node (node (lf 1006739465) (lf 102263037624378) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930791) (lf 1062950674377408524) (lf 34638441930791) (lf 34638441930791)) (lf 794719) (lf 3539327)) (node (node (lf 8191210140627843104918) (lf 122604673794056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356260921) (lf 7674701299961603538964) (lf 35738356260921) (lf 35738356260921)) (lf 128108608430249) (lf 94562295316504)) (node (node (lf 97318121808009) (lf 1062924286097981448) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 6789194542823244169252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023655) (lf 837756396404949022))) (node (node (node (lf 2617319431) (lf 900814489917128748) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176731336846) (lf 765693303332175884) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 778263) (lf 1098976173398392882) (lf 778263) (lf 778263)) (lf 3547567)) (node (node (lf 12013756563) (lf 954873077803057216) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 936836692953399310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990885) (lf 89620801896478)) (node (node (lf 1026915284316102818) (lf 950352989795991572) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681079912863791333380) (lf 93469226270762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129722466349) (lf 918836583665713176)) (node (node (lf 10994736881380184383522) (lf 855771899257929736) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871749) (lf 882795691481989156) (lf 130305886871749) (lf 130305886871749)) (lf 2056315) (lf 900806795349000222))) (node (node (node (lf 40134926082057) (lf 7527109351664846848054) (lf 40134926082057) (lf 40134926082057)) (node (lf 7718002739) (lf 828752495148040204) (lf 7718002739) (lf 7718002739)) (node (lf 1630359) (lf 1044949469739221052) (lf 1630359) (lf 1630359)) (lf 3473761)) (node (node (lf 31337759285257) (lf 8456503360) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 936826793187835918) (lf 33539064487979) (lf 33539064487979)) (lf 7852564549) (lf 102265521160250)) (node (node (lf 15503515783) (lf 1099000915631702052) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 101165807665208) (lf 5302198343) (lf 5302198343)) (lf 16040943823) (lf 109959619084312)) (node (node (lf 59926672416811) (lf 9002749773083725561864) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191291231262545068174) (lf 8560118003799113007142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 115457101795695841518534718) (lf 774711502401011752)))) (node (node (node (node (lf 1138823) (lf 918826689403387944) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 7674674271766769500168) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 1071950177185005610) (lf 62128917192777) (lf 62128917192777)) (lf 3195173)) (node (node (lf 5167751181) (lf 918834387998048310) (lf 5167751181) (lf 5167751181)) (node (lf 4094107685) (lf 828759092217905164) (lf 4094107685) (lf 4094107685)) (lf 2056415) (lf 3506545)) (node (node (lf 1261716) (lf 113257214640206) (lf 1261716) (lf 1261716)) (node (lf 35738356211743) (lf 765693304540315668) (lf 35738356211743) (lf 35738356211743)) (lf 16040911047) (lf 86867861291032)) (node (node (lf 57728186064937) (lf 129756532932668) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035269) (lf 747687702123823140) (lf 128107132035269) (lf 128107132035269)) (lf 16846315699) (lf 774706001621647390))) (node (node (node (lf 4630618117) (lf 7527109346167288709164) (lf 4630618117) (lf 4630618117)) (node (lf 12819194023) (lf 9002947931467330224136) (lf 12819194023) (lf 12819194023)) (node (lf 102762089264516544363790356) (lf 8560226095687728234544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3359031)) (node (node (lf 5435940873) (lf 900822187572265018) (lf 5435940873) (lf 5435940873)) (node (lf 105015777091763) (lf 127550328635404) (lf 105015777091763) (lf 105015777091763)) (lf 1827023) (lf 100066497314840)) (node (node (lf 319523) (lf 116009482878988) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 801730904363253796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1049465172316979368) (lf 94564442800152)) (node (node (lf 128104447385737) (lf 7010402333927667777544) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 8560081973902582349860) (lf 13893214411) (lf 13893214411)) (lf 2023669) (lf 837756400565698590))) (node (node (node (lf 11208302727) (lf 918828890439909420) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 93469226123276) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038938879508502) (lf 1044936275599523896) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3293509)) (node (node (lf 14295408787) (lf 927853678659469376) (lf 14295408787) (lf 14295408787)) (node (lf 3825655833) (lf 8707601871202370748430) (lf 3825655833) (lf 3825655833)) (lf 1892515) (lf 107213926957100)) (node (node (lf 1368103) (lf 116012436684880) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 828759099197292592) (lf 125907840344261) (lf 125907840344261)) (lf 13429734148748914294828) (lf 102262098051096)) (node (node (lf 12550774955) (lf 1062937482117349384) (lf 12550774955) (lf 12550774955)) (node (lf 129756131049668) (lf 1071946878650122276) (lf 129756131049668) (lf 129756131049668)) (lf 2056379) (lf 927828391100006430))) (node (node (node (lf 92368171745412) (lf 837769593765707830) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213598867) (lf 936838887815544844) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973385289) (lf 1099005860212703292) (lf 5973385289) (lf 5973385289)) (lf 3195235)) (node (node (lf 10330573028832560988168) (lf 927851480844189768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 102816351084699) (lf 7674701296663068655630) (lf 102816351084699) (lf 102816351084699)) (lf 16443580645) (lf 10939662400)) (node (node (lf 31338833174565) (lf 950356289807319082) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 104464342564924) (lf 15503843527) (lf 15503843527)) (lf 62129856946257) (lf 112158642372632)) (node (node (lf 33538124898317) (lf 7674593206973476683784) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 1071947978161750054) (lf 1712209) (lf 1712209)) (lf 3252619) (lf 819747497601056808)))) (node (node (node (node (lf 1335435) (lf 92366493712424) (lf 1335435) (lf 1335435)) (node (lf 129753983303844) (lf 936823494652952584) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912858317001) (lf 8707800044979138199594) (lf 114912858317001) (lf 114912858317001)) (lf 3211559)) (node (node (lf 10671480971) (lf 100064014630966) (lf 10671480971) (lf 10671480971)) (node (lf 7852204069) (lf 936845484885409804) (lf 7852204069) (lf 7852204069)) (lf 1728667) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 8456634464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 9002812830075578630164) (lf 69823216705591) (lf 69823216705591)) (lf 62129454227529) (lf 819747494782369816)) (node (node (lf 101716168335525) (lf 1004417078864248894) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 6494019616045590200356) (lf 128106595131529) (lf 128106595131529)) (lf 16443662549) (lf 774706003769131038))) (node (node (node (lf 10000343173) (lf 900814488306450476) (lf 10000343173) (lf 10000343173)) (node (lf 16040583339) (lf 738668406630367244) (lf 16040583339) (lf 16040583339)) (node (lf 1098997070630109380) (lf 8781695110963702595632) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3391803)) (node (node (lf 5436219405) (lf 918836586081779770) (lf 5436219405) (lf 5436219405)) (node (lf 101717107859607) (lf 936853181466918924) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457348696) (lf 112161125400600)) (node (node (lf 1368227) (lf 116010288283660) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 1044925284241702948) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040960235) (lf 100059853537304)) (node (node (lf 128105521160329) (lf 7674512142180183867400) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 7010564478907416199204) (lf 13893197963) (lf 13893197963)) (lf 2007257) (lf 954849988058808350))) (node (node (node (lf 13355835527) (lf 954857685445673004) (lf 13355835527) (lf 13355835527)) (node (lf 7583703081) (lf 104464342564876) (lf 7583703081) (lf 7583703081)) (node (lf 2023641) (lf 882809985133166652) (lf 2023641) (lf 2023641)) (lf 3457359)) (node (node (lf 2080579607) (lf 112158642372672) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 7674611224670521081870) (lf 4362543129) (lf 4362543129)) (lf 8929278100447367282850) (lf 837769597188259894)) (node (node (lf 10847144912192639614982) (lf 950356289404665892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 1044931881311469616) (lf 125907571875973) (lf 125907571875973)) (lf 15906676941) (lf 113254932676632)) (node (node (lf 129205167038635) (lf 6493992579054663139336) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 8560226089090658467876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2056429) (lf 6715389554328785485864))) (node (node (node (lf 109962438189190) (lf 927841584031465526) (lf 109962438189190) (lf 109962438189190)) (node (lf 1089973376418857106) (lf 91263491948556) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973286937) (lf 8560172060188781084734) (lf 5973286937) (lf 5973286937)) (lf 3228009)) (node (node (lf 1302683) (lf 954873079682203720) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078618) (lf 738678309751390228) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906676933) (lf 116559172075604)) (node (node (lf 26940786663433) (lf 116009885728810) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 936853186835775550) (lf 57729796874309) (lf 57729796874309)) (lf 62129856716849) (lf 116556688949272)) (node (node (lf 26941055082509) (lf 7674611221371986198536) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 792726996932493354) (lf 53331750412361) (lf 53331750412361)) (lf 3244301) (lf 7600896320263237877800))))) (node (node (node (node (node (lf 548871) (lf 927833887450071080) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 7674638242969750470664) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 8707664936990316838954) (lf 7583965263) (lf 7583965263)) (lf 3408153)) (node (node (lf 10403045515) (lf 7600959378354602573878) (lf 10403045515) (lf 10403045515)) (node (lf 7852204083) (lf 855777391849848844) (lf 7852204083) (lf 7852204083)) (node (lf 1007709) (lf 8707908152260916215888) (lf 1007709) (lf 1007709)) (lf 3244397)) (node (node (lf 10671579275) (lf 927853679867445324) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026797) (lf 6272631656766815633428) (lf 35738222026797) (lf 35738222026797)) (lf 7449944167) (lf 819741997224149016)) (node (node (lf 31339370061861) (lf 116010288382000) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 1098992669026058320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13577312605488510795824) (lf 6715371534432717832222))) (node (node (node (lf 1089541) (lf 7600878308063751618604) (lf 1089541) (lf 1089541)) (node (lf 16040468651) (lf 7231979435594699227144) (lf 16040468651) (lf 16040468651)) (node (lf 696403) (lf 936845484885508144) (lf 696403) (lf 696403)) (lf 3195179)) (node (node (lf 13892706439) (lf 954865381221597242) (lf 13892706439) (lf 13892706439)) (node (lf 7852040213) (lf 97860561813516) (lf 7852040213) (lf 7852040213)) (lf 6510321749) (lf 3441023)) (node (node (lf 105014166282391) (lf 1004399483054063624) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325087) (lf 1044916484390223892) (lf 12819325087) (lf 12819325087)) (lf 13282128667113555558440) (lf 92367432777752)) (node (node (lf 128104984289447) (lf 855758700151930888) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 8560054952304818077732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023543) (lf 7527091324072197799966))) (node (node (node (lf 13221798021) (lf 94565516705836) (lf 13221798021) (lf 13221798021)) (node (lf 16040583311) (lf 936826793187459084) (lf 16040583311) (lf 16040583311)) (node (lf 729159) (lf 882803388063383602) (lf 729159) (lf 729159)) (lf 3440961)) (node (node (lf 10134659219) (lf 102263037886522) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1098992666072973324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106994141370981130044981282) (lf 837759151492251678)) (node (node (lf 95119098552453) (lf 950352989393338382) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 1044926383753330726) (lf 1663171) (lf 1663171)) (lf 16040943819) (lf 100063074762776)) (node (node (lf 8560118009301034123400) (lf 801728703729385480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344237589254090412032012) (lf 8707691955289546227748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1908921) (lf 7822320294045380313118))) (node (node (node (lf 2751668233) (lf 94566456623148) (lf 2751668233) (lf 2751668233)) (node (lf 1466419) (lf 134151156957196) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 1062957271447273532) (lf 1827015) (lf 1827015)) (lf 3375457)) (node (node (lf 10671546503) (lf 116555749425216) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 7674647253467540111374) (lf 1531963) (lf 1531963)) (lf 7852630117) (lf 927843788759089210)) (node (node (lf 127005875314855) (lf 122606552842276) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 97867272781874) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999) (lf 954873077803057176)) (node (node (lf 26941055131685) (lf 7674584199774221926408) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300559) (lf 765703200144965670) (lf 114912858300559) (lf 114912858300559)) (lf 14093884496544902398014) (lf 7600833269868454576168)))) (node (node (node (node (lf 1204357) (lf 92367432974376) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 7674647250169005228040) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 936842186350624810) (lf 62128917192781) (lf 62128917192781)) (lf 3490079)) (node (node (lf 13624500363) (lf 7822338321638029361206) (lf 13624500363) (lf 13624500363)) (node (lf 3422855189) (lf 1062942977795899404) (lf 3422855189) (lf 3422855189)) (node (lf 614427) (lf 8781713156148537688168) (lf 614427) (lf 614427)) (lf 3375473)) (node (node (lf 10805797013) (lf 954875279644983372) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244535) (lf 7010501419716539875348) (lf 35738356244535) (lf 35738356244535)) (lf 15638257863) (lf 918821190502694936)) (node (node (lf 57728185999397) (lf 122607492366386) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 6272640672762163413028) (lf 110514274869385) (lf 110514274869385)) (lf 16443662515) (lf 756691607272882206))) (node (node (node (lf 4630585349) (lf 819749698637578284) (lf 4630585349) (lf 4630585349)) (node (lf 12819243151) (lf 8560226073697495678984) (lf 12819243151) (lf 12819243151)) (node (lf 1744981) (lf 7674701315354766327856) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 3288457229) (lf 7600959380553625829434) (lf 3288457229) (lf 3288457229)) (node (lf 34638307680295) (lf 104457765879820) (lf 34638307680295) (lf 34638307680295)) (lf 778319) (lf 89620801110040)) (node (node (lf 8191210140077751713934) (lf 950373879711924232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260913) (lf 747687708834709540) (lf 35738356260913) (lf 35738356260913)) (lf 15638241481) (lf 900814488306286616)) (node (node (lf 128104984289445) (lf 720654014831771656) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 792723698397610020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023607) (lf 7379535385880762466334))) (node (node (node (lf 2617368583) (lf 900814491930394668) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176328683662) (lf 792714901499052044) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974919) (lf 8707718984583891894322) (lf 974919) (lf 974919)) (lf 3178821)) (node (node (lf 1220629) (lf 109957605818432) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 6272631653468280750094) (lf 1515577) (lf 1515577)) (lf 1876131) (lf 774711505823563816)) (node (node (lf 8412490009117514285188) (lf 116010289201200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 855777398426681386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13429734148749317144652) (lf 927843783054671896)) (node (node (lf 10994736873683535806474) (lf 882793497022201864) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323589) (lf 936838887815741476) (lf 130306155323589) (lf 130306155323589)) (lf 8523833403) (lf 7822338308443889827870))) (node (node (node (lf 79791760605869319544422404) (lf 7600896327959819272246) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816619585683) (lf 90163980304396) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023575) (lf 1062963868517138492) (lf 2023575) (lf 2023575)) (lf 3490145)) (node (node (lf 10330428896601853558792) (lf 8456634432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 1044913185855340558) (lf 34638576115755) (lf 34638576115755)) (lf 7852564517) (lf 109962102112320)) (node (node (lf 8486322021408760414342) (lf 1004399485067329574) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 855785095008075832) (lf 13893181639) (lf 13893181639)) (lf 16040911055) (lf 954875276826345496)) (node (node (lf 33538124898341) (lf 6494001586253917896712) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 882796790993616934) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3187075) (lf 774711503340535848)))) (node (node (node (node (lf 1204359) (lf 918826691416653864) (lf 1204359) (lf 1204359)) (node (lf 96768634470564) (lf 8560117987306438590472) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223433) (lf 1098971775351881770) (lf 6510223433) (lf 6510223433)) (lf 3227941)) (node (node (lf 9887797121270128132100) (lf 927841585239539766) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094107669) (lf 96761050169356) (lf 4094107669) (lf 4094107669)) (lf 1826971) (lf 3252619)) (node (node (lf 1310868) (lf 113258154164302) (lf 1310868) (lf 1310868)) (node (lf 69823350956087) (lf 792714902304587796) (lf 69823350956087) (lf 69823350956087)) (lf 15503777959) (lf 86868935032856)) (node (node (lf 57727649128457) (lf 129757338239036) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 7674593222366639472676) (lf 114912455598217) (lf 114912455598217)) (lf 9224480056519836713138) (lf 7379472335485979164702))) (node (node (node (lf 2483200005) (lf 7822257251347178405932) (lf 2483200005) (lf 2483200005)) (node (lf 11476983951) (lf 8707908112678497615880) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632852) (lf 8707800048277673082928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3424567)) (node (node (lf 5436219407) (lf 900822188511789114) (lf 5436219407) (lf 5436219407)) (node (lf 101717107957927) (lf 129749620326412) (lf 101717107957927) (lf 101717107957927)) (lf 1826975) (lf 102265520603160)) (node (node (lf 352291) (lf 122606552645644) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 828752502127525924) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449976939) (lf 94565516541976)) (node (node (lf 101716705222793) (lf 7674485120582419595272) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772262603) (lf 8707655926492527198244) (lf 15772262603) (lf 15772262603)) (lf 2023657) (lf 900806791725056030))) (node (node (node (lf 13355786375) (lf 7822347323339725979692) (lf 13355786375) (lf 13355786375)) (node (lf 7583703085) (lf 96767761055756) (lf 7583703085) (lf 7583703085)) (node (lf 1777875) (lf 1062950674377441336) (lf 1777875) (lf 1777875)) (lf 3424585)) (node (node (lf 14295408773) (lf 954875276826345536) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558553) (lf 747675607495917582) (lf 35737953558553) (lf 35737953558553)) (lf 1990891) (lf 918828892922937388)) (node (node (lf 10846928731713944436742) (lf 122609506451536) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 112713432342661) (lf 96767761154096) (lf 112713432342661) (lf 112713432342661)) (lf 15906726093) (lf 102263037575192)) (node (node (lf 11611234443) (lf 1071944681372106760) (lf 11611234443) (lf 11611234443)) (node (lf 129756332400836) (lf 1098968476816998436) (lf 129756332400836) (lf 129756332400836)) (lf 16846315707) (lf 954849989938020382))) (node (node (node (lf 109960357789828) (lf 837769594705231926) (lf 109960357789828) (lf 109960357789828)) (node (lf 837769598262853778) (lf 1044925280483049484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973385241) (lf 1071986461069115452) (lf 5973385241) (lf 5973385241)) (lf 3228003)) (node (node (lf 10330573028832560971784) (lf 927851481917931592) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001260109995) (lf 8560226076996030562318) (lf 138001260109995) (lf 138001260109995)) (lf 15638241477) (lf 10939777088)) (node (node (lf 22542605918217) (lf 1004399485335765034) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 114359947362364) (lf 13893165191) (lf 13893165191)) (lf 62129856946225) (lf 113256140750872)) (node (node (lf 59927477723179) (lf 8560036922513145774088) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412365) (lf 8560226090190170095654) (lf 53331750412365) (lf 53331750412365)) (lf 3350935) (lf 819747499614322728)))) (node (node (node (node (lf 1597579) (lf 92367433367592) (lf 1597579) (lf 1597579)) (node (lf 129754184655012) (lf 1044909887320457224) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912791199944) (lf 828759092486406192) (lf 114912791199944) (lf 114912791199944)) (lf 3227943)) (node (node (lf 113810124955787) (lf 100064014762038) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204053) (lf 1044931877552914444) (lf 7852204053) (lf 7852204053)) (lf 2056395) (lf 3416479)) (node (node (lf 10551960982613777367054) (lf 1004392885984198664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 828743699323617300) (lf 69823216705567) (lf 69823216705567)) (lf 62129453998121) (lf 837761893560287256)) (node (node (lf 92919941079177) (lf 639585914816921608) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668971721) (lf 6789167521225479897124) (lf 128107668971721) (lf 128107668971721)) (lf 2007269) (lf 774706005782396958))) (node (node (node (lf 11074084997) (lf 918828887084367916) (lf 11074084997) (lf 11074084997)) (node (lf 16040419471) (lf 765690004797243404) (lf 16040419471) (lf 16040419471)) (node (lf 972894631594852500) (lf 8781713125362212110384) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506491)) (node (node (lf 5436219401) (lf 927843784262795322) (lf 5436219401) (lf 5436219401)) (node (lf 135802102669479) (lf 936856480001851404) (lf 135802102669479) (lf 135802102669479)) (lf 1585320401457348688) (lf 116559171977240)) (node (node (lf 1400995) (lf 122607358050316) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 1098968479770247204) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16846266603) (lf 900819985864507416)) (node (node (lf 6789194545579406164104) (lf 738678308946083848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 9002812838871671652388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007225) (lf 86867861569566))) (node (node (node (lf 11208417415) (lf 954857686519414828) (lf 11208417415) (lf 11208417415)) (node (lf 7583834161) (lf 114359947362316) (lf 7583834161) (lf 7583834161)) (node (lf 1777815) (lf 1044939574134423612) (lf 1777815) (lf 1777815)) (lf 3375445)) (node (node (lf 3691192343) (lf 113256140750912) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 792711603769704462) (lf 3825541145) (lf 3825541145)) (lf 7315726437) (lf 100066497396790)) (node (node (lf 12282306727) (lf 1004399484933111844) (lf 12282306727) (lf 12282306727)) (node (lf 125908377247941) (lf 1062946279820984368) (lf 125908377247941) (lf 125908377247941)) (lf 15906676909) (lf 6442975256)) (node (node (lf 12550758539) (lf 6567779555349635563528) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 8707800041680603316260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846332141) (lf 6862963506918730334248))) (node (node (node (lf 109962438189188) (lf 954863182198341686) (lf 109962438189188) (lf 109962438189188)) (node (lf 8929061901273685835922) (lf 936839987327189004) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368585) (lf 8560226103384309628990) (lf 14564368585) (lf 14564368585)) (lf 3309929)) (node (node (lf 1269907) (lf 109958679756872) (lf 1269907) (lf 1269907)) (node (lf 1126004372998013082) (lf 801728704534691860) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15906676901) (lf 116559172206676)) (node (node (lf 57727649128487) (lf 122606955495466) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 936856485370658884) (lf 44535120437257) (lf 44535120437257)) (lf 62129722695761) (lf 7516979224)) (node (node (lf 59926672416805) (lf 6789194527430081380360) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 7231916403891613597738) (lf 62127843434569) (lf 62127843434569)) (lf 3293453) (lf 837761896110571560))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954855485616947240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 8560081958509419560968) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750395977) (lf 828755793951522858) (lf 53331750395977) (lf 53331750395977)) (lf 3424537)) (node (node (lf 11476787339) (lf 7822320307239519846454) (lf 11476787339) (lf 11476787339)) (node (lf 4094058533) (lf 882798990016725004) (lf 4094058533) (lf 4094058533)) (node (lf 761883) (lf 8781695128555888640080) (lf 761883) (lf 761883)) (lf 3309933)) (node (node (lf 12550660251) (lf 927853680941187148) (lf 12550660251) (lf 12550660251)) (node (lf 4362575917) (lf 6567779561946705330196) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 837756396002066456)) (node (node (lf 26940786647049) (lf 122607358148656) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 1062977066146562152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13577312605488242360368) (lf 6862945487022662680606))) (node (node (node (lf 872488965) (lf 7822239236948668891180) (lf 872488965) (lf 872488965)) (node (lf 12819243175) (lf 7674701293364533772296) (lf 12819243175) (lf 12819243175)) (node (lf 1745107) (lf 1044931877553012784) (lf 1745107) (lf 1745107)) (lf 3244331)) (node (node (lf 13892837519) (lf 102261024358458) (lf 13892837519) (lf 13892837519)) (node (lf 1499191) (lf 936846584397053964) (lf 1499191) (lf 1499191)) (lf 6510321741) (lf 3473791)) (node (node (lf 105014166282383) (lf 1004403881100640264) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819292319) (lf 1062930883168141332) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 819749693805658136)) (node (node (lf 128105521160359) (lf 882780298318807048) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 8707628904894762926116) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8523800631) (lf 819742001116659742))) (node (node (node (lf 1105927) (lf 94566456229932) (lf 1105927) (lf 1105927)) (node (lf 1071961176731369638) (lf 1062927584632881164) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 974937) (lf 1044932977064640562) (lf 974937) (lf 974937)) (lf 3506497)) (node (node (lf 12013707411) (lf 102263038017594) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 792721504877281294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892581) (lf 89620801388574)) (node (node (lf 125905692598437) (lf 116008006680590) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 792727003643379754) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 102258876825624)) (node (node (lf 1400875) (lf 828750301493657608) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9002839860469435924516) (lf 114912724082885) (lf 114912724082885)) (lf 15638143161) (lf 900806793335734302))) (node (node (node (lf 4899151881) (lf 837769590544482358) (lf 4899151881) (lf 4899151881)) (node (lf 3959873587) (lf 765702099425329164) (lf 3959873587) (lf 3959873587)) (node (lf 1826967) (lf 1071964470836232252) (lf 1826967) (lf 1826967)) (lf 3408225)) (node (node (lf 12282224791) (lf 116556688949312) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 828740400788733966) (lf 34638710399027) (lf 34638710399027)) (lf 7315693637) (lf 102265520914490)) (node (node (lf 12282290311) (lf 1044957720103157796) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 855781796473192498) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826572574799) (lf 109957605818392)) (node (node (lf 33538393350187) (lf 8560027915313891016712) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405666967695) (lf 8560081975002093977638) (lf 131405666967695) (lf 131405666967695)) (lf 14093884496544365527102) (lf 7822194198753371848744)))) (node (node (node (node (lf 1335429) (lf 900812290893873192) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 9002812823478508863496) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 1044928579018129450) (lf 6510223437) (lf 6510223437)) (lf 3522847)) (node (node (lf 909820593553129611) (lf 918834385984782390) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852154917) (lf 1071950177184858124) (lf 7852154917) (lf 7852154917)) (lf 1007643) (lf 3457393)) (node (node (lf 10738679956) (lf 112157703012428) (lf 10738679956) (lf 10738679956)) (node (lf 35738356244511) (lf 9002749779680795328532) (lf 35738356244511) (lf 35738356244511)) (lf 15638257831) (lf 927828389891653656)) (node (node (lf 57727112224777) (lf 1099000916571226162) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 6494001601647080685604) (lf 114912455614601) (lf 114912455614601)) (lf 16846348531) (lf 6715389548831227346974))) (node (node (node (lf 1409392645) (lf 837764092986343468) (lf 1409392645) (lf 1409392645)) (node (lf 16040583345) (lf 8707800026287440527368) (lf 16040583345) (lf 16040583345)) (node (lf 64327135043605) (lf 7674728336952530599984) (lf 64327135043605) (lf 64327135043605)) (lf 3211569)) (node (node (lf 5435940877) (lf 7822320309438543102010) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855638) (lf 107756703416332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1040479) (lf 94568939094040)) (node (node (lf 1319070) (lf 1004417075240370184) (lf 1319070) (lf 1319070)) (node (lf 35738356228145) (lf 765702107344224292) (lf 35738356228145) (lf 35738356228145)) (lf 15638241449) (lf 927836086473162776)) (node (node (lf 101716168319113) (lf 6493893499862860808200) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 7231916400593078714404) (lf 1663051) (lf 1663051)) (lf 16577880247) (lf 837756398552432670))) (node (node (node (lf 9597689991) (lf 7822338316140471222316) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 81367887151116) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 882806686598266936) (lf 581655) (lf 581655)) (lf 3195205)) (node (node (lf 5704425491) (lf 109958679560256) (lf 5704425491) (lf 5704425491)) (node (lf 4362543159) (lf 738668408241160206) (lf 4362543159) (lf 4362543159)) (lf 1925351) (lf 878296496611885096)) (node (node (lf 1026913085091496068) (lf 122607358967856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 936842191719497770) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13429734148749317144620) (lf 954865381221548056)) (node (node (lf 90068884532266470469812234) (lf 936836692550746120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114362968260804) (lf 1044925280483246116) (lf 114362968260804) (lf 114362968260804)) (lf 2056435) (lf 918821191845249054))) (node (node (node (lf 110512261111943) (lf 7822257256844736544822) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213631667) (lf 855774093314916364) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002143725928598) (lf 1062977062656868412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 918844281589432392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 1062927584633257998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6778560549) (lf 116559171977280)) (node (node (lf 1384489) (lf 1004403883113906214) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 936849888300892216) (lf 15503794375) (lf 15503794375)) (lf 131407344877774) (lf 112156629106712)) (node (node (lf 24741897609229) (lf 6789149491433807593480) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 1044926379994873894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195139) (lf 6863008542915004121128)))) (node (node (node (node (lf 1335431) (lf 927833888658145320) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 855758700152324104) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583965257) (lf 8560145027595900534826) (lf 7583965257) (lf 7583965257)) (lf 3326245)) (node (node (lf 1171471) (lf 954863184077553718) (lf 1171471) (lf 1171471)) (node (lf 7852236857) (lf 855780690384781324) (lf 7852236857) (lf 7852236857)) (lf 1728715) (lf 3449251)) (node (node (lf 1302559) (lf 116555749523540) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 801722101559345172) (lf 69823350956063) (lf 69823350956063)) (lf 9076870068535266164902) (lf 86869874556952)) (node (node (lf 57728185999369) (lf 134155384815676) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 8560036937906308562980) (lf 128107668906181) (lf 128107668906181)) (lf 2007157) (lf 7527046288075924013086))) (node (node (node (lf 4630683653) (lf 837764095133827116) (lf 4630683653) (lf 4630683653)) (node (lf 16040419495) (lf 8781695088973470040072) (lf 16040419495) (lf 16040419495)) (node (lf 119311307415701) (lf 8781587024572645507120) (lf 119311307415701) (lf 119311307415701)) (lf 3506487)) (node (node (lf 3288440841) (lf 7600977394952135344186) (lf 3288440841) (lf 3288440841)) (node (lf 101717107957911) (lf 130849266171916) (lf 101717107957911) (lf 101717107957911)) (lf 12986944728738600517712) (lf 10939269144)) (node (node (lf 417827) (lf 116009885581324) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 90170691387428) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315742763) (lf 94566456066072)) (node (node (lf 128105521225897) (lf 720657313366704136) (lf 128105521225897) (lf 128105521225897)) (node (lf 13758980235) (lf 6789203550022498926628) (lf 13758980235) (lf 13758980235)) (lf 2023609) (lf 918821190502973470))) (node (node (node (lf 10134610055) (lf 927836087681400876) (lf 10134610055) (lf 10134610055)) (node (lf 4362477609) (lf 101165807632396) (lf 4362477609) (lf 4362477609)) (node (lf 1827033) (lf 1098979471933276216) (lf 1827033) (lf 1827033)) (lf 3391821)) (node (node (lf 116558232961156) (lf 112156629106752) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772715033) (lf 7674593210272011567118) (lf 31339772715033) (lf 31339772715033)) (lf 1925283) (lf 94568939520044)) (node (node (lf 10847144912192706764834) (lf 1004393987374891044) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377215173) (lf 855780696961564720) (lf 125908377215173) (lf 125908377215173)) (lf 15906726061) (lf 109955995140120)) (node (node (lf 15772000427) (lf 1098966279136378888) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 7674728330355460833316) (lf 1695823) (lf 1695823)) (lf 16846250171) (lf 86868935573534))) (node (node (node (lf 900812293645844612) (lf 900819985864589366) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376620322978) (lf 1062939679260966924) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288969) (lf 1099008059235991612) (lf 6510288969) (lf 6510288969)) (lf 3342691)) (node (node (lf 1269787) (lf 927851482857455688) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8707800029585975410702) (lf 855786745484361882) (lf 855786745484361882)) (lf 15638241445) (lf 109962102554696)) (node (node (lf 57727112241189) (lf 950357389318963242) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 129753110380604) (lf 15503777927) (lf 15503777927)) (lf 62129856913489) (lf 113257214492696)) (node (node (lf 59926403964941) (lf 8781397851398063046664) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434573) (lf 8707908129171172032550) (lf 62127843434573) (lf 62127843434573)) (lf 3293449) (lf 837761893963087912)))) (node (node (node (node (lf 1335443) (lf 6863008545114027376684) (lf 1335443) (lf 1335443)) (node (lf 11879669927) (lf 1062924286098374664) (lf 11879669927) (lf 11879669927)) (node (lf 14027440332) (lf 7674674293757002055728) (lf 14027440332) (lf 14027440332)) (lf 3309863)) (node (node (lf 13892706443) (lf 900822184887844922) (lf 13892706443) (lf 13892706443)) (node (lf 4093943829) (lf 1062946276330831884) (lf 4093943829) (lf 4093943829)) (lf 1663131) (lf 3359103)) (node (node (lf 88521357615255) (lf 1004393985495842824) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672799) (lf 9002839851673342902292) (lf 69823216672799) (lf 69823216672799)) (lf 13282160193960349040712) (lf 92363272028184)) (node (node (lf 128104447402149) (lf 87970057125896) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013001) (lf 765702100633337892) (lf 119311039013001) (lf 119311039013001)) (lf 2007253) (lf 6863008537417445982238))) (node (node (node (lf 13221568645) (lf 927836086473326636) (lf 13221568645) (lf 13221568645)) (node (lf 12819161231) (lf 792711602964119564) (lf 12819161231) (lf 12819161231)) (node (lf 1098997070630109332) (lf 828760191998033970) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195197)) (node (node (lf 1225023082331226120) (lf 954865382027067450) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015642841239) (lf 1044949469739221004) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457315920) (lf 10939531288)) (node (node (lf 1466531) (lf 14160461836) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 792724804620124198) (lf 565315) (lf 565315)) (lf 15906726091) (lf 918834384642424856)) (node (node (lf 8560118009301034123428) (lf 747685508200841224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 828752495416639524) (lf 1679437) (lf 1679437)) (lf 16443580633) (lf 86868935311390))) (node (node (node (lf 13356032135) (lf 954857687458938924) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333661736) (lf 127554087092236) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728711) (lf 1062953972912341052) (lf 1728711) (lf 1728711)) (lf 3391829)) (node (node (lf 3691241495) (lf 113257214492736) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 7010555459613533536270) (lf 35737953443865) (lf 35737953443865)) (lf 7852597349) (lf 100066497658934)) (node (node (lf 11342766215) (lf 1004400584444756004) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172896167502018) (lf 1071953479075741744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307497500845) (lf 7516717080)) (node (node (lf 15772115115) (lf 6789140484234552836104) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 8707908128071660404772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007277) (lf 774711499179786280))) (node (node (node (lf 1006739467) (lf 100062001102902) (lf 1006739467) (lf 1006739467)) (node (lf 4094107699) (lf 792726996127137804) (lf 4094107699) (lf 4094107699)) (node (lf 1777877) (lf 9003056047545201262654) (lf 1777877) (lf 1777877)) (lf 3342697)) (node (node (lf 1269899) (lf 109959619280968) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 828750302298963988) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16443547845) (lf 10939777120)) (node (node (lf 31338833174537) (lf 1098994318964588586) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1044949473497514064) (lf 57729259970569) (lf 57729259970569)) (lf 62129722695729) (lf 8456503320)) (node (node (lf 33538393350157) (lf 792708305234821128) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465225) (lf 8707655929791062081578) (lf 5436465225) (lf 5436465225)) (lf 3375377) (lf 837761897184313384))))))
set_option maxRecDepth 524288 in
private def p22071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186209bc139026604d409b89f313f628340e7819b1426139450d8295052e26ec51980c70c61139609989f3039e066c5098137141a04d44fd813919ca26ec0208cd4839f04d44fd813919c6032c27e82110295032e13488510cee28ca012c5f9140a04e4065802503c6335c0a54025819604e401284fd029e010450d8d0b137500960658d07145604e451782691466332c428867713f613940a78025135202041e081ce89cb032c1348a3310a219dc4fd8a2f09ca17e450284f7145a15fc2a786810bda188c6814d0782720114281814e99a313941e0855090a328bc2fc8a05027233ac0a58a2b09ee28b44d483d50afe0f044284ccb945e17e450285350a6e28c44fd823d199519de09c8a1b05160a8c50689bb0082031c0a784cb03a609ea134c1390a02053c0208269137518c60e98cec84d3286c14a85bd1425032e0658a0d04d213645094269819628343188269042217e450281b1145a28bc2bf84dd033627cc283816f0cee055c667ccd10c3119de2fc8a05036228b4517857f09ba066c4f9850702de0ab45138ccf0bda186411c8159009a26d2134cce3036228b40cd89f30a0e032c506816f13f6341c68182690c4a17c430d8159000a342451784dd0ced34260658a0d14360a2c6844d11877e0252318c0cb141a18c402089bb1a1f0a2450d46318196283409c81510a0228cc1458a1a8c3b18c40ab85f38be6187236ac13902a2140c51584fd145e17e450289a907aa0f0436a46778cea14dc31584c50bea19da686c1e30bf2281409c800b02a2335e4d484fd040628ba184c13905060a144dd8309146517561df83c1196e28aa26cc27f14350c26020850102a1032e2fc8a050272032c4dd804109b2054427b84fd145a28bc2bf85d5061218fe1008a1a861305bc12f862f0be218fc1848a1a8ceb14dc0e545d5819626ec09c804109b2054426589a70a0228cc2fc8a0514360a5c1968a130566289a26cc0cb1376031c020816f027234344fd8cd71a1e284c0cd81b11a0e27cc51682a71a06141c4d386250c4e13642c5858d0baa17c42f98a330c3619d426f81591992001402389b5098a008c29c810b1462091417e4d0f9a1e286c14b8d088a7b14f429f84a29a1f34344fd8d030c4617b43168a1b145e078c0b785f9140a0a5c1988a3304be15fc2dc8a2c9a0717e46818a0499af343406589bb018e04e4676827514660a9c6838cd71425341e68389fa9a1b032c4dd80c7027208440e98ced04f634162c985e099bf03a416440cb82de17e450280cd19be27ec67281e30422286c51782950546284c51981b1145a15fc06582f1144e0cb412f862f0be218fc18440cb827233b4065811299cb339409c815100160034682827b09aa0782682c0cd05e6044a671c9a90bf228140ff8a1a99bf34141538cdf19c604e4280858d02a2003413c4cdf8bf228140f18cdf142606c45168d0d145e14dc26e857f0396188c2f686810a9d343650d8d0b854634262ef8a329a0b05bc2fc8a0519be34145094d0782de17e45028d05833606c44f98a2d0a0e055c30d85f10c4a340e4d48d01810207a40e44cff8c3633f634d862499f7040417d4cf98272054267bc341008a140c1b14cf586820114281836499e704cc0ab4cf18bda18640ab4cdb827213dc0a54cd98d32188a2fcc5f90272336a66ac1510a0233622fcc139042608345178a1b135227ec2fc8cd51456140c130814e99df32cc08946878aa2025434385fd8cc617f2669c47d087d073e0e786230bda334a328c6950ca133564d48033042628bc1e084e7067e286c10689fb0bf2020429b813503c604e4130814f0996140451985510d021a142f685f30c4619440e7834f05ca0bac2178a0d19aa26ea2fcc0810a6e04d40f18139001a00940228041145626ec19f84e7078202542fc85fb0bda17cc3118651039e0d3c17282eb085e28345198ced8b1a09ea0a4c139029133ae09c80450a060532674c6950c29339e2a3808d03c1336e66d89bb19be284c0d4814b19cb1404671ca3319c30a8c50d4cdf852a286a66ec5010b1a09ec006815099b701040a48151035214045098cd99466335e14b8a1a99ab031c13d46d58daa054427e8a2f0afe2142669c5f9012933462f68ccf8cf21482666c5f30cea1312665c9a9015a26d2664c135009a0562663c6a10c1133164f28a1b053e26ea661c04b0a0e0562660c0ff011a128a65fc089094532f60be817113cd04a607d8128994312cc6504b8d826604c409a8b8c99770e5c1c5846e9973150c2b743ad8bae175426d4105820604b40828022874f0eb422c83a6996f0d0421c84ff06cd151609c850302a1150e2a28543094532d61dc84a30a860fc2659c0fd01fe008a658c667195f1a7432f4cad820a023a1e2c3b1078932ae1dd83f0995311bc25185ab0b52174426d444b88a2112c2f24ca789660db41d9841b07d532962e98ca383a60bf2650c36d07dd27162e985e08553271c4df82a91389156e30486a10c050be62f2860d0cde1aa217bc2f909420bda2a7c5370a9d040e0708103025915562aa855b09b5327e2ab855d09b532762558471094a12ea64dc0fb0255326606f8118992f12ac20c8479097d325625384ab081e12de23c84b69927135c2648c9180820542647c13505d2072a4d3c0c704f100ae0988142804f009c018802b134d009e538802713c5) (ReplayFast.packedGroup 6 0x153e30485158d42190a0a1c039028513a61a8843c898304ec28a861c855b13c42b142699436000c5068025050e27920e3c08b0945000e0018a13004a27941498a1a834f04fc2a7405f8a72017a0abc05708dd017e04181cc806b16b424085310b91000e0128cc5143617c415a89f30566289c153805f004a27940988157006a078c10789fb1352000c34c81c6806b055c50d8035004a2794496892f034e28ac15689fb03da24bc496803502ae069c51582ad13f617c415a89f30566289c50d82a7004a279409880030d3218443188268855b13ec17982f50a8213942b141a7943617c415a89f30566289c153802513ca04c401c81a713f607b413486110d32000e30c8623000509a650d8025055a27920d3c5f1056a27cc153805f034e00944f28039143604c41128223146226d4284804d02b6186434c86110559055e50d85f1056a27cc1598a27006a09b415c82b7054e017c09f802513ca04c451784e9040e130430886150d321a5430c86230d0a000c4d489fb02ae28ac1e08225146214d42a84157854e0d0413481dd02ad09a650d802513ca10e41344157804a279409880430046011c0ab815b09ea141c51644c1804a27943128a1b004a279410382ad89820a841568a2c8b8f336430845c1827e163413c45bf827e164c13c44ed8cc6194a260c02513ca138c09881430bea1302261c36f075513060bb89f2806b069c01289e5026216fc15382b513e600d42608a2d09c6141c0bb814319e21842260c4ed055b17045194035827e00944f280351376031c676868884d30a845194157804a2794098892d125e0d9465d8a2d0a0e05dc0ab41cb8a0e14920d3ca1b004a279410289a880070ba40e581c90986000c0ad415186e2008a0a5c33f085e0d3202fca05004a27940a5817113e605bc15a813f031228b4287816d00ba017c00a892d125e09e42c885c708dd052e50284c1029627ec0a88a1a8297281426082b5027e00944f2892d125e08dc1198a31144e286c0fc814b0af228b40d3826882a300944f281e5055a184434c862302a2020c4da8243047e28c45138539191d16fe09f802513ca09dc13a858d018e28cc15289ba82970ab419686130296097a0a8c02513ca07e409881cd0b7e14e417481511461130650284c10d32184450d82ad804a279409881f9054228cc1568a2f09d218940a142ad827e1634156802513ca04c4496892f09f218c40a18cc509de138c4d38a2b145a0ae41a08043087232ec1b24631804a2794312c031135113064f98a050be2188c30c802513ca04c415384c102aa130c2848003009a28c44da8631039a1892318c02513ca0794312c23d13f517c609f85f104f216342768a328be300940638cc48b7f04c40f281c8898300944f28131054e0ad44f9817102ad071e040802513ca289c09881c703920ba450d42ad856e032413c41c7838e27cc31285f10c36184401289e50062289c01289e5026213b451985bf005613040ab82a7055a283409f858d134e33122dfc02513ca05cc0bb8a130b8228b2279c47d08dd13b6012867b13c9071e30881c7004a2794018813b0c6228b4287863f141a13b40158677145613cc517868902de163427885330b7e0e941a18c9e89e70cfc01289e50c2200c4015816f0d02193429b83c119a20d2c519837909e614ca33bc0250436143c09d802513ca19dc344ca330cf70a8450d44ed804a279427484ed09de28bc5198a2b0cef16341a08c9e8c7f00944f28287143518c6308802513ca00c4271802b031a17d4509461d80be05b22fcc043196d17d609d802513ca286c66282870542283451982b50b1a269a2f7c6950cf504260858109004517b6198825e800f17bc00345218af214822eac33f09d610bc1a7455382723242272c3cb0945136624e83d0829f04e427b814e86cf13f4184c139029d09a6287816d00ba017c2e185b508dd09061a0836682a30904513414b8d3618ba09bc501019704e40a5402582a200941348a32804b054409c8025029e010467089ba804b0c240f18151026e009409c84fd0a02032c51989fb14360bac14b8a0d0baa284a184c1510bf2281409c814b09fa28bc31f885082a304dc01282e5027213640a88a13061228341358a33053a1392135c13919b9054626c8137004a0b9409c826b0a020544006804119da26ec6878a0c84d706c451684d9026e009409c8a3304d6283450d85d5054627ec2a989ba84d706c451684df033627cc28384d902de04dc012813904d6099c14889bb0082054427e8503145e28ac19f855313f614dc0ab84c50c361a6c33945539926010409b802505ca04e40f08d0d0da913964dd8041018e0544265827a89b304dc012813909b227ec2728a0d0aa6284c50d85d585ca0ba451382b304ee09d42c680c714660a8c4dd455389ca283409b802505ca04e450d8295052e26ec519854f818e33b2272c4d913f604dc01282eb143513660a281e302de04dc01285f9140a08445178a1b13521394506828909b20a2c13389bb142628cc0cd81b10baa27cc516850702ae13742bf86210aa617d434444e5826e0094181816f05ca17e450281390a9e031c4dd82a3052a28cc509858d033606c413b89f3145a0a9c272454f826e0094181816f05ca17e4502813919da09d451982a7052e284c0cd81b113e628b4272c5070afe187412f41cf8d32)) (q (ReplayFast.packedGroup 6 0x284e41084b781ba10fe23c84ab01e6339425b406b99761cac03e843f107601ac1668a1308f212ac07686070d2e19a425f8413108934b61d983d0997711fc420872b00fa0b346974a13819a034465d44bb88f2165c2cf8841084a1294509443f89020b343958479095601f469788410b3e10fc3f080cd107a129c69684ba9a5f32740688d2d8cd21a5c3038d2b80ca03b2694c5df07a91f7e21385a30fbd349e259836d08dd34962cb85c89a470a741528bbe9a4303744104d1f89ee14ca68ec4ab097531fe25880db02310fee1fd8c7e8a2b145419d4d1b8c860ce268cc5d10b9e136a686c4a10bc1195634b86549a1333940764ce18c0e1a5c32283368d3f1a84257869f0bc9334e2e684af0636169c2f249f393e63346224844705f132ee21f8840996f10ac2374433884a10ca21dc43b0fc20d5c2b146cd89621b3264cc49708dd31fe1b5838496db03344fbc47f087d19de258867693d3036c07847ed89620c7c64c464b8182180632586008fd728dc4f4817713ed196635086588fd3142c2b740f580fa01ec4fe806500d21cb2076c0f5089203b23f3c65b0c851f9607887e399aa191221fc427087d1f862138cb689d3109c27446918ce2182419e468f8d221a3a3efc357087510fe2cf843e8c6718cc35087dd8c860cea2a8c4b10aa1189618780db066e153c31247db863a0be625782f88cbf12bc32f4783819a03ba38cc4b501ce041c09646cf8766128a162c38f08dd0b0e161846d05890be617c81188d9b04642a7833a8d13145419c467b884e334a31dc69d0c75196e35086328c9324bc19d4615891e1a02306c2871669182632586488b131a9c22bc6910cb501f63f4860d0b1211fc3f38c9d0ce2192c30084810fc21f8c3ed87eb082604bc3f584570fbe0974193807c8b131c6423c87df0fda31fc34487e30fb616b42e487e50f060c5c30485890fb918263f587ed0b9a03e430a89f3084e12943f3458998fe1a243f187db0b5a17242c487e10a4e14b436686cf0202174c19082fb05fa09bc33d45898fd631fc34487e30fb616b42e487e50f061c6406d84790fbe1fb418b84af06f2104c2c484bf049e199435086090d3e189408c811d0fba123c04b85d30642179c2f0856509e2092c336c50f0a6516263f587df0fda31fc34487e30fb616b42e487e50f060c5c28c84af097e19b433786930b1215242f084990ba618543ee47e58a321f943f54951882a019c13447e58e321f8c3ed80e701f612d43ef87ed04ba325c20c866d0cde1a4c2c385670fca0c9c68647e38fbe334438c460d8fbe1fb42578b6d0f060c5c38c80db0c1a11fc3f38c9d0cca1a84304811901ee0442306c71908f22db43c187df0fda0c5c3f5860d08c6338430ac7ed095e1a242e680f90c2a27cc35084a5094e19943f387e3097e10ec20983510fc118363ef87ed16da1e0c18b87190c1a31fc16d89508c1b1fac30687db0b5a31fc34485c90e3211e43f684af19ba1f742e680f90c2a27cc35084a50cca1f9c25f84270876104c65d87e0999732cc0884b6d896a2db4073832719352db607d87df18fe1fb43ed83150e320b546658b6d0b9a3422668c2d519a1345e22780ee9a2b019c0774d1386d20e12687c477082a12e2686c0a7025928ae32186470d4219bc304866d1456046233bc67701b619c408c860f8c96183a685cb6b16f20a6c59b4d09864a1f7231ac6970c69340e0788ce58cd2335634b8606992716ac2d484da98ff33943c182cd0fbe324c3ed871901b617143f68317095e1a243f487eb08f2335c19d8337049e0c0c3ee83210202174c17d82b518fe1a84304869f023a025c12581190aca123c2f34c7f88f2180c33280f1097e0a8c2c18c7e99271fb418b87e90c1b1fb42578cd50d021a7c35486a10cde19943068c93090e3262678c6a10c2933963ef82cd0fda1a2425a80fb0fd21c6466887db01ce1fac12e8419192e19b433786470d260cf419d830306161f7409685d3014e17843f285490ace1612668c7ed062a334419d825d0fd515462a8811899c70abc192826505f533863ee8cdd8202044266bc6430c8e1a8433786090cda046424384ba99ab1fb4257848f090a32644fd8c928ca70c5432986988a2b145434f4cd18fda190c32386a10cde1a7c3368699090a324a665c4790fda037434c869f0d42180c34a80f093f727ec304492d8c1a24b419c4631819a18c2662c427087d32de1a8843a992712ac25d84790e313246213843a991f19bc3364a33818e09d22adc55b01e128c606d862480fb117424087190fc2019c05f809701f604b203dc07b001201f2515c4490975284e0688434940b0b4c15749f3895e27ca4fdc6a10cc91856257861493e712ec33286a10c2b182434f861493cb0334089460588ea109430249bb993a26d619b892f8cda24b6337864690a3199436ac6a10d3d1a263f4859f0fce165c3444699895e169c18a85e48d13129434487188d2b0334087468981a2188a342c66519391a0625785a7063e179233dc1df09b519de23c84ba8cbf1794329c69f0d42190c19b463f86da0eaa318c2db01e1187623a8425094a1872312c4b1061e03e408c461d81a21872311c42508e2187621a861999623272302c43501e2197c34e86048c2b046422885e48beb026405f4543884e16842a184da8b3b16642ce84da8be319bc3064551866e) (q (ReplayFast.packedGroup 6 0x12be2c9898088a712bc06e85a708a61aa42f14d678832210a6b2c3d90b12178a095c0e7064e04aa68bc387070a10bc68b4d639ac604aa6aec347019a10f26a7c44f01e5353624e83d29a2705942d88516995314c42978362907f03e46a746d3809e01d2368c4570c151816068860489d3346425143c5878a1b44210872b1076019c21183b3025e03ec25a884308f20fcc21a88470cca199c33486d5195e195466a84bb194e029c4208d2109d2115422c845d09460fc409685cb0aca0c2c2f344e9896a13a425185d3105e334c41085ad01ce172423785191a2513a623184e88da3210c24086d100c60f141f9872b08f210d43348cd50cce32bc03584bb107d1b461e286d1083e0db442183f30e5611e421a8667195e199436a812f01f601ac29884bb0752211c01a882119a620bc2e985e109f6158c29f85410a760bf409383f08da3210c1e283f30e5611e421a8667195e04bc07d84b500d61b4436984bb0fc232a46908840995314c46aa85c907120d4c1e3846d08c232a2692c3b509b5337e1938cde99cf122c2f14cc3891e179265ec1dd05f91fb666386d50c2b18543f6468b820e04b21e2c843078a20ec20a872b00ce11e4345883d094e19cc3338669195e195466a8cc31082329e23f89f70b3e033464880ef068e28ae22783828d171a2c420872b078a20ec0338843082a09a409780fb08f210d423f859f0cd2324432a8a1314551a2e09780fb078a1cac41d80671086105413484a50ce6284c3348cd508f235943454a13809e01d401d81128d17210c25283c5107619cc33286d5025e03ec274cd6302590f16240806b0a621cac4218479025e211420c84e9107a129c25c86650cce19a432c865719aa0f14509868b1082167c41fc0351ad22082345c06b107a199432c84810a62199c32b83c504d201c407d842d1ace339c09680971a9a35aa274c843083212040358531025e1cac23c86d10da613a442084a51a4212e433286670cb232bc692884700e201bc3458097197a029c1a3883f074635741b483de8d17199436a8659090201ac2988ca7107e3574345848b07b20da46b5c3a3068e32f26b4c0dd05a603ca1e2c06b00c633b41d5834706d20db441f83b1078a02ac1ed4d4d86d20db46a64d67890211ac23683a30b9213fc1204d35876e0f3a509c06b0e560b341708a1299cf199436a8d6289d311fc1a88d3509d201c40378ce6997b199c6578cbd0e5534962408ced07560d1c2348d25086135366a6883e9acb036407380f305a620826b1c327064a211c4108cd3105d038e07480e29a531f841a88d28996332c4218485190a234726b0c4331abf32bc3338d1c9abb159c4234d5b886632bc33384b89ab303840114d5788f210d26aac4810a6234dc1d44d5381ee040407d882f0f260c6408c4d5187660fa26a7c5cd06320be26a6c3b107b5352e24683da9a93138c0154d478202043a6a2c4b919621092690c72b08f2129406884b919ca34826a1c4f506c5337e0ae82c882c7058c66f4d419a8203ca2a2c0450a89350666a8d3f8cd210d269eccc71a77199421a4d3987620f6269bc4690b913486035872b059a0b846904d3586a233b2691c15d0585343e1e484a29a03159c1ec4ced8a620e9a673c3cf01a60edc0114a2b868e20ec515838307a20dac1d9883e99af16b42e44cc3869232f60688432996b034439544b785ae12da515c83b068e00fc27d838306c60da41b583cb07d620fa350c03b007e10f234ec0e90d370154237468b8da21b4c2f385e30616169c08280e71041038e07180228a87166c2a1443b884e10ea255c4ab19ad1a0e2558a2a820b12d40824623894a188a33fc4b3196919d61518d228ce712ac687414389de050a337c17b197912fe0c18cc2896304d468044ad826a19d208dc4b1023505560998154886b12ac25f4159826605620adc13302b5073609a81cc839304d40e441d1826a07421a5c33f06950d3619f834c869f0cfc1a743db895a0f6a212c425086910c62128430897b12ac25e45e5895e179208ec4b10239179e25785e68bc712bc2f145eb895e17aa1f0c4ad07c10f7e25683de87b312b41ec43dd895a0f72229c66f08a5131634d84c4800f1a6c003464f8d36193a309c69b0c25198e34d86828caf1a7432b46398d4218e2320c6410d151986320867e8bef198c2fb44c58ce61312229c66108a51f6e2e680f90fb532ae06f81198962046264dc479097312ac25c4c1f803209ea3f0c47d0fc117a625785e8946704fc51945d5806e175202fc13500bd00d61708034825312d40944a0d827e33b24d3c4b319550d7e1a0835e86cb0d041b24595885216520a6c139029905b609d816c8887109c221443d884e10f2220c42708810ef61a283bc86c30d041b0436386820d8a1f5c4b307d5078609e81e087db12cc1f643e989660fa21f7c4b307dd0fc625983f08007000c506427b827e09ea13ec13f04f909e609f827884eb04fc13a4277827e09da4c0c13f134d1c6625a8c9a825712d4095469786461c62081c13d19cd03d625a810280d701ac395807d05ba03d2303c0fb071f039c193812d896a04b207ac8430e5601f40328479108a098c64b825b083219a44c180f5183e27f44c0869709020e3c30380f301b2037423785ad1041348669080f09a67036c06880f09a630d241c1406b80d6210a65dc01501ad) (ReplayFast.packedGroup 6 0x2fe40ba8be08cdf27b44b7866f172e061c4fa4ba39bd22e8a713c0f91c4b0c74711c5e51c43114408c443f80ca10fa70fc1411bbe081c6f34be7820225c62e984a292df27b45038bb302ea2f9a4b3c47f08792586107856292af2bf41478afa9287057419082c8926b10e41b2452f8a5214ba33bc485091e19da498c80d0f120c7c3f8491f92c2250449a8207128512fe09f813d05fd04ce09984be908311942338840923b247c4ab89670306247248fc96f123e05dc498496f82ea063c4b84927924e25ba70ec691193925764ae893d128207e449a495d9c3a25740ff89649c3b07ec1028986931703e463f498389ee06cc01e814c92c325841048205132925a6267856292c325941058968924f249c498818712cd249e0c48e1c924b249c4b0895d031624924b0c191030a2472493c98312c2061c4934077874201da4b7c95d124a063c4c5431986321f024b6c31d10cd05ce4b7898312ba05cc4b6496f9c3e255c0c2896e9c3f05e40b889609c3b065448e4e1b9c3625b4492817512b9386e70d817102f6247270dc91f030e255a41fc5a7107d38662bc825e883b0de420e479f862e0c54188879e9c2f12946b94e15863a2032709c3110f19384618f831b0f55383e0258e0486330c644554e0d855633ca705c539039938260268e049c0f0c5c4004e058a120562701c55909b538060268dff8a0e05626fec4bd086a120c22283da9aef11c46bb45238a4637ee33086208b8f171c0e64df9852a0a645ea4df78312063c4fe46178a0a138c30b802b806200aa6fac39519ed37ce05386969be311fc6f7c59f1921027604e8cac9bdb0e6c27a803f06c920be23b84348d4f10042b384090bc6111c22684b9105e0f62204c6a70d52115c64783d9088a12e21e2c5670812169c1e249b5936a34725f5ca95175a08246144b8f807e13d41cd83629717150427e82110ac52e265c58b5f0afe2e225a2cb4517862e5c0bf89e6968b2d140b9818b13e92d1650a817517d527b64f6818902fa06544ec49ed968a063c0bb89ec968b2e3c4ed4a9d953a2f3c55981fb184d2a765a28a9d03f229d25a2c20503fe2eca59dc9d1168a05d459d4deb807601e26f4cde9179a07bc5584de983e607b45394ba3981a2a241028ba29bbf37a46ef8a8303e229b26efc1f71bbd37a655a8bd103de30426f3cde703e608145d34de7951a07b453b4d4583ee31b262ec4711a89305e60b82ed05ce303a60bcc5d05d6305a6f2c6010ce1378e52981ed14a137865e68ab103f630926efc209173d2e3e0c18b8e9bbb06ac0a44dd788d603840728dd707d5376e25384b89bb3129c20684b88147028c6ebc09d004537560208045087935f66be8d1c9ba7122c1ec4dd182c2145a6e7c3ef07da11ac24f812c9b9b14fc1de4dcb81aa0452257c2fd095e0bda6e4c4791a39185e29186610c2d371e22e846b0751371611b81c0908f12944234dc38b4e0aba38cc0e10e3137061f3841e9b7f0ec41ee4dbd83a60bda6ddc2651b4535662b385e89a0303946ac440988120ec41b58d0096330a1c58c4db981fa0ef42514cab81fa043a2adc0df0ab632aa6dacdb51b7636e45fd820514fd36ee0f281fb03f22a0a6dcc1ed03de2a526dacdb5175a29a40f98b9a9b6b36d453381ff173d36de0f681f1185136d60f481e714d930066158aa303e6300265dc009197536ce0208db18a0233e26d7c00b1b5b006406b4d8d9b1a03c26d5c0db0ab631fa6d4c043048136462428d1c932f12a421242498ade09224c6c98d132d263e6c884b8931b2634145898e9b4f340c64a4da581ba03c24cbcb79132e2da26d1c5d305f536861a484329b3f16444c04d9d8b1a26026cdc0830391265e1438b3c931f0a84599498d96ca0a3c59b496b92be265c4b2828f1319257e4b5898f0542257a4b5c28b050e25aa6ccc1d305fd365e0ed84da9b2b33f431749ad947226b405b8ac69b27106425e4d918d3e19926c7c06500f9363666a86691939362e00580749b13019405f4d87810e008a6c2c07d006a20c26c1c0d11b030b4c0784d7f993a35f63f686649af701a405f4d798ce2180405f4d77894a12e26bac0cd0c6f040408946158c6e18d42f886a50c2935ce07c831d0b9a27ca6b8c15d037d35be0058cee9adb077c17e4d6981f235a225bc065096d35ae27d8362907f037c41f4d67876e0f4a6b1cc8f1a39357e23483aa9aa705740e14d3f86da0fa2690cc8f0979345e24f83d0996b129423884070692356a423cd5f08492116096809b0142008a421cd4d0bc121060af80608a5f14bc26d483d87660fc241dc503048120be22b866a904303ec088479386da107a25dc53b0ac501ae25d806a8e5712742f044bb8e5611e442143c588ae1a9c2f4406b908a210c1e2872b1ace27dc2cf80cd00d620ec0338d3f0caa3354653406b8e5601ac3f08035107a208425380dd05a6340c25c43c59082210c39588451ace129425c8665198e0f1407b80fb02021e4c4178c7f063a211a1e2c72b0976120441d806708ba210c4228d67094a12e43348cd50cca1b541e28cb501de036c6b187928977210c39588451ace129425c866919aa19543338caf1aa620ec03384bb1a4232d468b4d69863a31fa68bc42501de345c06e851919ae20826a9c8451086359c25284b90cca331c3338caf0e560f1403584bb006a208406e8d530221)))) (q (q (ReplayFast.packedGroup 6 0x184c32781430a960d2a1dcc3b907e12fae2b38482976b341c18484f7075107260e48cff19e50f8627081330696193c30d402187c200824a1c1791c191a4e3498bbd18960a4c62046938d262f541408c568d2709fc71345eb92a62554251458988a23b0a246c5ad05c2250a241c6590daa0472222c18900550f861f0844503f207ec55a444587c22a7c1028bea87c3081c10481fd152900861f0802114d2082c5f54021840200821f0cbb514ee07fc5e842b18b4e0ac21efc4a7081e12f21ecc68d0d26196464784bd086a120c22283d887bb1054742411d87be0f742268ce68237047408d844f08a2123424783e10b1217aa58fc37f06952c7674d88cd082e23a2584cb1d163e0a845844d4b84ba1a446c9498b862e262a69ec2cf0665334607c85cd19a210d24c5c6d5198e3b2a455c8ab0ace22a23d4c2571af50f6e2018d4b0cca0f6a3cfcd3d1315189616d862489531ea43cf443188e210c2239c4730951332e6e58cca887f0b7421f4ecd80f609a2763c3511be1389603287f89c4303e436a8cc70b9a3892368c3170ace38821edc09908063b1c21a84870906111408d86d107b5211e2388295052e211a72ece5d0ce133c618b8cf09d97046c08e848f08953b2620a882e9d8f100c25e8d4b0cc93b1623f846e9a07340c21a4ec38d3e190a710cc9d0cca17a666386d50bce17a42478e2089570c5c321864709561b546478ec19b22112a75fc2cf0ca53af617085c89d77045c0974021840629b2008c0210022035a75cc0c71c213ade6818c969d6b05840e24ce599ca03ba759cdb31c6a1782758c0d11a052b8652280b715c13abe215842904f118f62f4844d0c793ab62cb86229afb180c66a8cc70cd235f2755c3b31bed0b5e03282d68be3323c2f88d7d9b92121c63f42f988f2036c18f85a71afa19dc24382f89d5311fc6624d219a421aa216bc2d701e5352e32c8cc70132047408d844f1a953a9e06d811c9d4b106449749fb93f63252497c92f08693a8e1838c4d109d3a8623582c8876f0edc0474e9f8ac2086a74ec41908693a6e20a8419119d3a661e983d5076610821f6c3b307d93a5e2b085e09d2b0f541e884390e5510c625284308d9f12cc3674e938aca0da441e4e838766106c7414d41882a019c6a04dd3813e374a748c5611d1f34340894e8d893e0f4a745c55f043a140c1e94e8980d20e12743c3b3083634fa742c067017d2e5e0688b969d070d441e74bf59c8e0f3a516ca2d17b605d45fa4e8186e611ba73fc043074932f60848cbd004506f60ae81bc9cfb033408a4e7b89f6090225fc101097d390e0ae8e42926b010c49a4e798c8e323c4174e77882610d23d9cdab13d2121c3d94e758c821882703c30f1c0d39ce6b186469ce301040a445558aaa178271dce3b0e9527ee4fd898a9cdf24bc64e4e6d827e04ec1654e6b860e21323d4c3170f5139a609f813d05ed399e020867a9ccb13ec27c8c909cc7127c0884e619a0e0f4a0abc05b02ad397e18980df0d99030620a80c09cbb182419c4e5b84a20ce2496c92d0231396608084a29caf06ec5bf4e55880a105c3b143ff8ed20ffc3bb496d863e25b26a3c0cd1a8d394e19084d28687151c1de42b7856e11ba0a8c34302a1394612983070679393e2e982fd194a077c2b145ff8bfe02fa726c4fb09e20e8a725c6450675392632b83c29c8f127c0894e458b4615742f04e438642092a720ce41114e0c5c4624e41861e0c744754e3f8942044a5e3cc57053e2f1a71ec49707e1092609d82488b5f0b2416185af04f520ee022883a9c770d243a74e3980820c2271bc615063e0aba71ac0411bf138ce063827a9c6316c42d78c9e89af133426b85629c5f17440f04e2d81fe0782715c54103c138a609c813d0429389e1438bc69a870e4c6a14e118082035a1edc09907b50b060278072857f0b0415f846e9bf313f467c455b863e156a33dc5010611110e33d84429bef0dd41f84de980ca1ff26eec1d3048d374e05280229b7303746d3479387521e4c1d34db789f636a2325c671081e192a658c407069232c425c4da187da0fc41b68422888733dc2214d99881e376a21dc5e108fa10ea3d9cce51b911ea6189830f10e91e7e3cf87a90f65356e12b825100f9096612c825300f91f9e19d87e7055d18961818624990f0c1c128833c98bb04042e98d988d030c5c2a8848f0cbd156e06e80f10ab6180c24786d50d01316606980d5004531360808321194927d65da89f517fd134e0808ca28493134c09e84d70491306607f8110980b301460c8c4d05d6317a602cc5918220b9c6024c5985da0ba46244aa3803210ac6dc4a4d954610bc52643bb81fe0eec0474c2b8942044258acc23185610bc58a47a9861e1ea25fcc4f504810cd604f89a6860b09441828334895312a46d047a9861a0c443d449618a8225825f1c3151c212f8601d8072973306346fb4b97894a317251bc29d1bf127d60f28db6926b13fc49a409d8776027232ec03d1bb9050e0988142884b034423c84a5084a19746638c7e8fbf11c42528d5a8d4711f43ef463d8ace374c2f3463b85de18f431d85f10d46389a279c42709e525c608384b512e11a9e2e686a692df25bc4fa829705422f124facc5518ee0a6c5e8496f98b22f8c1498c768fd725bc3f58183031e2e621a2c341068a0f4a4f6cc85186615d4643496f946e) (q (ReplayFast.packedGroup 6 0xbf24a5c97b12ee2ca44ac82890516252c733897e9b4f25ec4bc8da7052e25fa6d3cb2912b2126c73381129adf2ca44ac8ba71a8300f4213842b01ad2ffe01f8e7a97f70de403d4bb78a0a1492594cb29054225ea016c37f00592ca6594897e974f126c0894b29965216f44bc4b29852625ea4a2c0ab016e2514116897294ef14247048e750ad1299e0f38ab483fb07f45338a7f03ea2a52533c20b03ee2fea0feca9f17fe07cc61441e583ca07ec10181e9174d07960fe8a7703ca2a320fec1eb03fa299a587ce67192123c620a841911e128de21384a291df104420c88ee8ceb19d45878a3716160a6c5944693976e389c3494bb79c6e2eda67fce9908452c3e33a8a3705260a5c58744ad86f235aa0aac15519fe12b262bc53918ad329e29c808118af383c67f81cc972316e42f04a4d949a2a62517c37f145d12ae04b8ce687c30c5c255402d805a0f8201cc4ef00712c5e1878b1696cf11ec6a0444583f6111200ec4a716cd006e00e801a804f018c013403789d600da5c4c03d1bf50d0e0468342970f11ec6534b4188f2369a4b6c4791b711ece23c87b287ff39541ff40df81be315a00dc01b1add11de23b8e76925b11e44f447a9862e25b2339c7a90ce5227612e892d06721124752444184ba397c19d84870c8e323c6c94137826e11020bccbc303062e420b8c89d02e22d04596417182f605e40b84b41830a2d025aec46309452d6e5c48b5b0aea15e45c34b5b96ba15c45ad49db832606344ed4d39905e115c33244b9894e0ec42048d390bc6199422384b89d6312041d44e1f85b603b22a7c0650a9d32c616d8c8696e7097419d4635862218d25b3c471196105b65b9816d16cd377e70f8dde976f1a4c73c8bb71c4d39e634982971c4d34866908cd299870b846614e6f85b620aa6c6c0d101ba0b4c6c64e4b8932124c23743fb88ee0fea724c30f118d37ee0d7867a9b0303746c04dd5815a267a1a0c3411be118f616a863c9a67159c69c46838802159c341463588f20cdc32186450c8e1b5466a8c8f1d8203c218dccd30d4a18d418d85a71409345606e8d149a37141c0e44d1580ce11ec16a8cdf9c9603ca667c25d062a046c3ee469d8d3a1a840394cbd897e32f2502c0dd04ce2812342c4570d09185606f8615056118f606e8479086a24bc33286690cb6335415782891b4904767108d1a8133101404c411b8daa19642b384050c79026618b8567023a026408d46898d12179a661c0e70b5a337a5bbc2db1a652d4623d8d14945b37546d849fd827604e40df417193fa27bc0b889de8c1b2d8c3068b6a8a9700b451642d789360442075c03b01ad01b623c80dd05ad00a6075802900d9052e0c1814a8a4719f4292414b8a0e0dfc01684e707c204cc2a58522806f00dc0a54b4b83c615120a4c1e3007a052232ec1e30cb92cbe02880728cdb06943364b038a0e333a529c03f1ad5183e3078a3194622cbc1028b4a946307cc0f78b368c1f078c3078e3502291aae6fd85248c1f183c5a881f316ed183e10581f71695154e355860e888713f42a984428d571aac0ff81e916951aae52c81e714a5183e5a38a5503e62d5203ac37900e9182e23a80dd05aa3ac464e444199d6110222bc3170bd1047630786ab0c16115c04c85670239227659f8b3102ea270a44cc44701e5225e62c89f69123340423748818b9a179a341c6831aed1ea66f287a890e739e419d42c78b5a0b1a3f1c10709451e9e3f180ec8e8b14c474d454f84ae02fa199c3330a9e28c2060c06701810ebe3a283af0f4e225a415ce6f11211e9e44082db11323b2c3d38c9d113a19c4304889110e62ef441548918606330a1d7c8810e8a0b6c44c8479084e37c42cf89f7019a22741d785cb0ba621cc181831116050ebe1a3889908f23b2c3d380fb096a128c1d785e10a920f2c44884a71a3a199c2078e489607197c58183369d97227476587449d9f0b6419d4ecb91020c5c44c84791afa220416d89e9019a03444fb88969057321c4154e4b99aa392a693c4811a4d210e2b088429d3712041d54b1f9cc60f4a161c13f02760b0a516c4e1163d05060a08b95030628b20a0c141031e28b2667cccf02b1009e01680269a13342468e41c7820615040e381e08fc3107c3f08420860304fc09e83009d0b10a413d4deb80a637aa5e3ca550156270a042c08501f602a25cdc1f717352c2623f83648ceb2c2433a8bc6976f0a845db4e3785161a4a713ce27050a0a6c5dc4e27977e0a3c61f4d7b835a336a6b1c03b036a0b0269cc6590daa34e422685e2897b103425e463b8b9a03e418e863a977b041c5de4cd1888e358a661c311066d312e06f8c5d04ca315a5dec32519491a0e24186648957190c25586830daa2d362238cc296370c9c6bd465385aa194a58bccd11c421992497c2db08f224bc19b4b07818a035a581c4510fc9143e2878b0116f20a745b5450f8a1e2bfc14b8b028a1f0a541518b708983078c2b142eb82da2dcc17382ed169505b617382eb1699017628784c102da017423742918522312c58b82a1050e2c6a148cb07177a2f541488bb8977b0a241518bbc960f2c1c585828b161d2c5e6258b17051e2ca2625c2a5053e0a346254de7815e29526efcddf1bce082c0fa8a669b4b0b546d24d7b81ce029c673c0fb0259315e2d38e369883050c3c984228287120421140398072) (ReplayFast.packedGroup 6 0x37e61bc84228d37014434d4dd587a622326dcc9f9143e07dc4d148ef882e23ba631cdb918c60e0450c4db986f60df450e4bbf9b722f3c4f08197177d36e66dc818b031a28726dccc53031e28424bccdb912f136fe5778a4104122b3a6dccdb902ee060c4f04db9979e28740ba8bee9b2f109c7624bcd98da2f341048ab095bb2b7454a4891896a2242094cd01025135e6680812c9ab302f405b8ab084fb0bd42c9827c9a5701141e94d259a4a268c05689b09a4b02c405b8a40831303f406b4187830e27840ca8bce830f06240c38a1c9a3f14142848bee86c70de41b141b983720e861d0807a9a1700040ac4cd18742334215ec2bd08dd34261d0842291e3103c47840398072186a671c1ab1a0d33860f18df899a3142c0d98d1e92eb0b6c4ba4b7788ea2dda65cc03d0581203e032880e9963078c1314ca394d22314186889a901f019c407499781a211d44cb4c499946312472488ec99471efc3ec83110f61312618b831d11512c0e26e8b029457019c23d865519aa28aa2b1c4fb0ac530865548bbf03de301a2b1c4e50ac5307e5548bbf04123152609cbd105023122600cbd3156e07bc60945638a7a158a484c567121122ae45588a28e4b0eb43924a2b94562d42229c3fd08f6169c22948039986200a229c56706d6114a5e3cc1d03f62efa0b2c5b102c92b764ff80ab15b92f0e6b5821c8fc7159c3f14bb3862a35625b1c30b02351c966cb82fc89d30ecc5b184e88ce7019c03487248973019c034871c87eb0fd425c4615882a19ca18fc31f0c292cce17a8b32826f39c409b4b9b859a39e25b8c5a919a1111627184448037004c00d414180c605024d6c9ad178e02c46ea4b699a020c025b2c14104d12d8e25985b11d012d4e16d892c88830c4c220455181b6154228ac3150a291a76213869c9693019416f80f28603041c192830110890f1618a83c48fcb197c19b8451088e1f92548c643151b196c6714a8384ca037a53fc23918bd047618b811c94d30c54188887094cf126c09645138a2632e2329c2d50ca527d61ea83d106a634924f7c0a707d9261e0838325194519b6278866c8abf157c7014975859e1d0a486c0cd1d59242e16a8ce11b491a262e6868892130fdc6df49038afe2dfa46ac40b04d122e616e8d2a911b368420f484f893a127c17d47db85be0cf2224ce210cca3a7422484470fb520be4848d928fcf02dc5a947e38802120a2acc55903ae08623e6c0cd16a1194e18a8479066e1f3432946a588f21a6416a851501ba1a943548cd5191e03cc05e84348edb235441788d512061db23e6c4851ce51db6486888d0b4e22e442788d50fc60c543e68107064a174c17d876d04ca094406e82d50fcd22e646a87e3177a1f32417c8b9060620ba484c25d1cb920be417890c8d230974348482f9212242c4468ebf0b960c5441788b90fc61f344ba86710c120ce4128832509a6213a4bac90b111a3afc2428d1d08f21db2485c82f1172240e3f187cd121637cc481490b92121db423c8403086a19c43048c4d1962213a417c311105e240c4848403125e1db2417c5cd0fc61f3475f8b1b11191f8e484890d062e242c4ba87e3117203e444e47e39212243448589750fc6223418b8c4d109e094c19c882f0c8d25d618188b90fc63a8c446482f8be21db23f1c90d0fda190c41f88b912160b3c06f8e5104ca3174427455185b6154228ac69905aa1452244c17713dd114e6b2848908a509e625a827904ea3abc2c987e2852304fc09c8290880f101c417471f8e3e0b6c167871a8e3f1fc4169871e927b11e468442ff8ba60bfa49ccaad152e07e453741fd980207f455c81e9182907f60ff81e7152107c60f88987127a07cc4ba41f183e225f40ff893883e307a40f3894083d707f40f581f103d2299a0f8c1eb182207fc54641eb8402080c0f58a8283cb07940f845458a8a27d2516c835063a1e624faca2d192107c64fa81f104122e6a0f8ca6903e229fa599c5cf183e38ba580c5ad05912bfe12780bd01622b8257ec10105f918364de8177137d143e20c8d79192d0a0e141850f167a069c57d450f8a1e0a0e306828316ca2bf414982971666399c5b4428385020a1413f828316f22cdc7338b008c1b2dac5b1860d05120a2c57f8e6716e12bf65b18b65052a2bf259ac4a71a4116fe17b85bf05f92bee57d8b6b166e0a645804afb95f62cd414f8afe95f70a4c14a8afa967b342c59e82a1052e2cd259ecb7105262cf2594c5d31d2d143e175850f141a003433d42eb808238cc265830882db05b41758b2905d22d220c8cbc3031606445d94bc39842061c5e149f583ca27d26d3c0e7064e21126a7c47b0caa33546a783829adf2d644e780b714b925a60f781f312c5131e263896899a316642ca4c478ac22ffa61fca1713f20bb45054c178cea38cc3494b2985d62d924bfc13b027a091a4bcc97913e105960b282c892e70b4c4b9497992f22fba4bdcc17188d25e60c78b9292ef10ac742497384ce30fa4acc5cd06220cdc32f8cd10c8d252e42e88550ace217a0bec17d1c01148628284df0326148249bc1931c31248601e81af00e50ace15989731652256449b8ba71a8202dc49049458362053a159cb2912b210a4215897b056606a44bc894504f609fc4bb49459ade248449b849b0932251417e42b389361264214842b1b4e252c13d82790566))) (q (ReplayFast.packedGroup 6 0x129468e86650c2a33c407b84328c2b04dc03584a51ae6182c18b86770e51182e080843380da0442079c471094a3474338860904ba1b5c417406d826e11c42528d1d0ce21824035861500da1c9c18a82cf0676097439a406d8e5a185409b8471094a34743348cd50cce32bc035806d0c16207c09782db01a203b4311843300c6019c2cb8347138a208c240853119da0ea43c983c908be25c2036c72d0c2a04dc23884a51a3a19c430086090cd23354035812f00fa0b7c09b8d5b00da019419d881f01e60c2c06c868b012e029c4a5840310491cb630a813708e2129468e86650daa334c0358e6f0e4d185609b84a500d61cb430a8d730f3739bc3814615826e1cb430a8471094a34743348cd500d61e445bb87288e5b185409b8471094a3474338860900d61cb439487338622330c03e8d5b1d9d1cb609b8471094a34743348cd500d60b6c068882b0c4603b42cb80671172361230ac12f1636185236bc8470675185634b8097026e129403586d70e661cb430a8cc300f91cce09b8471094a34743348cd500d60b6c06880ed1986363a36bc13708e2129468e866919aa1ccc06886d70c451cce34b8097026e1cbc34187348db311c42528d1d0cd233545bb46d79172165c01a807c826f1b6403586d7106e0c3409b88288db301ac36b883706061ccc09b897510520cdc321865b140a111c12c890a8ab717341818ebe826f01ac09b855b0f351b5e399886300d604dc3cd855b105203744ba85d310c20c542d3810104ba2a4419d455b8dae156c2f846d78e66209c36b8697106d156e399806b05b61ccc035855b106e1a5c0688cc3012e218c399807d1172180c58d885718c6218236bc73301ce12d436b86d9104e20dc2d68d9700b620d62138be70112225a413c06b05b6156a2f4cc590c6d156e4318733063f0c442e683030fca096606680d103bf27dc2f84137826e218c12c8834826f218c2ad88370ba6040409b83170e66036c36b86d910520b542d3831f01be1fb4340815304ca190c17f833b049e077c12c89f50be214bc213847f0a8a167c6f8895f0382271421d84e514a504de399807d05be09642f8847f104e04dc2cf82e310522a0c349455b8c4a1cca12cc73308ea0c5c16d862501a22ddc41b855b0c0633544148cc70bd2191475385650676025c12788611c86096241ac5f1104f1ccc035847f084e0c5c3128837020237c42cf89c50ba6218473283211c9e3b1c69983cd09ca212c42b83fd13350bbe243848505dd1e665bb8b5316da17c2241c40308f2120c69d473180ce3b2420a8e228be3216c2f88799106a21744138697012e1cc423c806b1be6215442fc403086a19c43008cc3129521762f887990e6211e4035883501f6037416a885f0b4e0c5435284850b9634745468664906b20d4035885d0622217a4a5c07d1ab6362242ec7311296191c6478c9710b9252e39883030be21e6419b833905aa356c66188269093190c3238659191e37f22f8c85f0be21cc403583171afa35d45a945f190be20d42e68117145a1cc46b985f11c4232ac35486650bce159442e894b08ee3a1c4244583849e160c4f64a879d2a345c0894a358aee15cc5ef8bf702ea28d22bec57d186630e42b98c3a8afb2a1c2be857718792a1e61b8c3493db27b42bd85811919160e2bc85831911291e5238a3b04162b4a523c207040a291a525c1e7149610bc5434afb83fe07cc588842f17f9243657d890d167928c65188de31a49326664c83f091e314a475a48ef91e223ba47ec16f00ca3b32477c8ef11fa102c48749a78d2628cc33a472582160eb4084802305f609cc3924105934e11ac1ba8104934f269c1f8849f1af132ae25384a50ed9310e068893c979328cc65582749787010c5e141d9879a0872085c10b00320762146cbc9051a310a6e4cebb19b9339623c80db19ca3722515ca2b0cd139e61018c249cef1fb41d748df8806237a724c5c50cdd30de2b88c369adb019412d850e83b307642df4d33884e1b3a5e1ccf717850fde1fb8d328d4b0c543524b71885639224fac5cf16e10d161a289f48baf175c6b64e759b6a38ac0104e239a9e19a21f0c31707c121464288cd287c3190c1f08cc70daa121c2428e229ce732743bc4e71827a361c0824333861e0cca72fc5cd0fc9181623d8067081634c2254c0dd0c090c6625483188d130c443444e5d83aa0eea72cc56d1ba117d620285f49cab318c20285fe9c2b0b4c4414a57816e02f455d49c796ae296c05b89ca8f131e2470a87f68fcf271c3f38a5686331ea418c888297c71eec18e88a48f531ea45f187a098c710145f54c61817228024cec0b50176267251fc0b9147d29266308a4901722be2630c0b301562b0a56dcadb151202cc51e4adb815602e456d42bd98c6318215dc2bb05792b6656c81ef159d38b671689a29c9303f425140c9819209d271bce59038d31866358a1b06fe31822cacd190b2a327a716c9f903de2782713ca7b1566268c0168aae979f303c0f78bce861300f41844d8b8026362a1f2c3e5068538660888cdd1c59258e4b1898503f624fa613cc270229380e5278aaf085e2ae26fdca95017230926a2c00f003e035a4b4c2b312d224fa604cbcf156607bc6074aad979230240f78aac9a4b28c452c4c2782262eb607d812e830f061c5d689ff031e309a56ecd2515b930366068d451561) (q (ReplayFast.packedGroup 6 0x23a418183110b9a0b6c3f280d10dce245a131c8e90efa0b6c131806b0df61f5c3198c4b075d1bf6729806a8df7098c377cbbd00d51bae16787ed0fb918ce1318305989a01aa131c8e90c660944183830503c61df409782db16d62d5417082628c670c14474877d05b6321c3228cd5184e033445c8cc310350c16474830706090cf631983151b850c1647486eb0fae0c1446183250efa09441d780dd05aa03ec19e86430cb623a448d83150b4e36ec1574305875e23a43be82d5061a0c1432186d519a6246a375c3af11d20c4c12886eb0672190c3f6891a8dd70c1c47446e9860e34f2373c9f71236033472f46e59d3e01aa1dec4a30a7a0ef2370c6c30b9110be38e80690e9107f60fe86e1162a380c0f48b13085e302a370cafb149629322f4c5ad01c60b22008c0110bd11b7e0088b688db7004439246d78022374a082c0110209155600885548147004405146cb802239c22cac0110b291b2600888908253004409446c5802235e2274c01109d1157e008855e8d87004464946bf8022369a35ec01110891aee0088d008d73004444b46b7802232f2359c0111c611ac60088c5881c70044071452f802214ba084c01102111abe0088dd68d5b00446654691802234622cec0110b39150e00885428cbf00446774639802232ca1d6c011075914ce0088c9e89b7004426d40238022008a103c20717990fe6635820b157d081e1fc8207041629ca0e9c1d300d512fe103820b14d50b4638f82d105b20b7439d448386f214ca233c01108ce118c02b8109197e008a23bcba9040a2a3a1fccbdd040a2b0208ec425023a0fe4201890e884b1014208841912090476489840f120d03c601d8e7e801f03c400786950d6e1b74371831b0de9003e078800f0d2a1b8a007c0f10b5a04ec09f800f0d8e039c08e400f81e2045c07c8333025e003a199c31d0de9003e007859f0d61003e07886b7001e04e409f86ef1a8a03444ab8424852311e416d89b4823b0c9c16540f188ee03c408e830f06221b2a08ec4bf023a04f409c8482823b0c0c14880cd042e093c19985cd023a1f9435644bf827a04e409f8b9b0907177c10d447781e2003c34a86eb0d8a0f8418b847705b61ad223bc33b049e085a078c0f1001e1a5437584770db61ad418a85a70d2a18e431e447781e21a5437584bf001e1ad407383271636339c3728097058f159c24140f181e20b3416782db027604fc35980e7058d03c6007869106221734181895913760cdc32f84a70c8a191c228844719aa323c35789f7019a03c436086bb08ee3b1c35c46af8d7a325c37e46918e021b0c181847904b21b8407385ad1cda0c2c20c892e8b971a4474e44bf8d2a1ba2199c6cb0d860c0616d830306650986181811c803f0984035400f8022007c00786f10dfe12fc18b831506221b2436f86e701ce174c18044bf8de21bfc25f83030d2a1b9a25fc6af0b96173425f86e68d5f1abc35f87e5019a03444fb86fa8d6304e409f898c8d5f0b6c35f4217827a04e47148db500d5079610b81e500d51a562e984be8c731b9c20c86e88c2b2ca403544d389a601aa2f8c64519aa190c36a8cc718fe2d344f44473802204f46c34433834e34147194341840a2e92194c37b14510c7e0688e1e85df03442394011868200446134285847a07aa10ccb1b025d07ae0f5821900d509fe13f828516f1099e194831916ad086e10d8ddf00d509661868267066e190c3238639191e0bbc68e41bd8d22325a09bc097067a100c424407d85c206f2036c303113901ae035806d0e6d01ae2f8866919aa096418f806d020204dc03586970866025c03e8d6d10c901ae035806d026e1e74097869516a517c609b806d192e219218fc06b00da17c418f86150c4a1e7230ac30304b2039c0368137064e2c6c2198ce710b2356c04b840310920ce2305c52b1a2517c62f8830f063d17c6036879d061604dc12c80e719ce025c23c806d1636217c42c44339986096218fc06d10710966036882d00da01ac16a80dd026e0c7c429825916810c7e03582d500da04dc06e8b67109a11e47638d8d0be1077e3348cd5025703746c1406d825604dc035831700da35f43cc406d80d6077c2cb812b062e04dc1f0806d0be211fc2a2860b167a1cd41668b7283bf01b42f8806b03be03540958317026e0f84305859f1be21cd4224841904ba1ca45c2833b08660f344e242d387c20c5c19b412b82561c0c095806d0be204dc169879500ce105476486690caa33545c342d3825601b42f882d31d8e1e5a169c12b026e32543348cd503be033445c807d05a61e3c18f803485a70b4c4b6460b825604ba0efc06d03bd10ce035806d0be20b3c16c872700fa174c2cf8df10bc200d46b5431f80da167c2f8412b80d604ac219831f00da158c2f84433825612d407383270d621abc67380a108661ca403688350be110ce09b80e7064e339c04b812b16361cbc20188490e6601aa18fc7270ab61ca2095c12b00d601b42f881371be2167c4fb8347019a158c18f82db086620c403e835100ca20cc253893c8ac7167c6f880fb096a109c4e285d30ac510ce09b883105b600d41a8881f12da20ca095c12b00d50c7e20a8a2b1d9104ae16d831e80db182c30a843300d604dc3cd813708e2129468e86650daa334c035806d1cde03ec09587268c2b10cc3c8806d104110ce09b806b08e2) (ReplayFast.packedGroup 6 0x8f41ed4129814604a24acc1b719611a1e21086cf0845139e01984e707821a1a448c00f0b39206610d81eb0e0620622d0c0e305950dde007859b0b4210c41bb84da851f30540f78ab8851722445564287850e27844f5828b13b90a1e1438a0f0542282a143c287051e288a4abc5611a1a0442430c8611535252e2b2806b12771b5c6fb80229267036435e491b8bbe0082264c4c903c11afe07d86be8efb174c3be4917825e28c2489cda304420bfa487c1831659242e111821a908b2114610478d862a0c4c3c64907938a1c0c31b48f9894a310a474c0d11171237e16682d101ce2c020c0c181032e276244cc4e109be137464144b9844a086a217c4b9085d2196432896303fe08144ad44b989723892426c49b0d3618e2413c4270856384240cc01f1ccd156640c884d084e20ec24b8559104e15841e848278e062e9a2acc819084e213441d83950b7a04e45a58d07003e15644134819909a2d2c213883b09321b9a2f6c01f1a0d064e0c985ec900f201c12b825b11c9201e403825d1031213624d811308be11540208d41075214c45da41e78566213449f81e7127521360f981e91309211642281f3109907b60f68932912322645d08205112123562ed81c690cb21944b148c39c7e18dc089849b038d22fe42582051599226655681f31121225e44b81ef03e62c2a44bcb13040a2c12448caad150a07b45374865927607e4499486390c62f1c10281ff1755218e5498aa903f229aa430cc25040a2ec22d8c1f914e111de600847703e607b453c45178b623a8428b485f832e276a422c8451551217608a8c2b0e06178242dc69b00e5216662a818117e1215e02081148ea7118c22f842b0ea5215656081f31835214e56c884a8bd704742f5484789fa01040a644bf897e307a1a0cc09068207cc423484d973a2a041028c06909728f451d81ed1481211e0f68a74897f12fc55582051789211654081ed14d50d061a08a8a9087291c6df483f92ee11ba34cc3150676190c32386d5191e364434c4839868637340f2483385aa19223d3c36907dd1b862d38bb2897b129c25e42fb8f4e0cea136c0e706461a5c17e82fb009e09b436546cd93ee22fa2f4c9f711f1123e06d831706761b343218645091e1b5466a88990bc90b0e16185e88667003c370412b861e0cca04fc475025501ae04f806a905336d410a45d7864239a41d682fb0bae09bc26d45958c72044209fc13f0b1a136a274c4b309d1133e2ae8594843b0c442e682db01a20c0c3f24021804208721a2c13d099e13542a083448eef20cc501475380c2008a2c1c3d10206377a05ac753016a28e405d8ac6816b02d46f340258b0600944148777135d20de0a2821c8f3f01a446a47718b0609a43bb879f135d160e2c1877084e3305c4d382710d2520d60fc8bd8906707e44f1483183f22f5a416cac104022a6a415c56107a920a63cf8aff0049209e478859c8f3f2bfc4ce4259860609623c0cb7514ba081459c477981ce032203cc37900f106160c28a068eef02d405789a08b0702cc2c1477195c202f451f4195832206540c78baa8ebf164471941df83be326a0cac19503211d4e5ac8a5d015a2b2a374c7230dd22c72391c40f0822098a374c6e90e2a3a1c20c88d88e2b1b0446f46e984c6235c74386c18832101446e454388fe150c662461988f21e7a2dfc5d315f9160e57f8ae101562a6a2bfc107064a368a2bec57d0b0615fc4f644318d86365a1edc23b0d890b6628b84da811f075404741378c3210c2070c781026e03846e48714826f1d4c0708715107e38841d7866507b6327413140e184c60b643a980fb064a04dc07080e70d82074c2df46c18ebe04dc07383af062a0c1c3af825105b21d4c19c864703c6323c739413785b21d4c192868b012e029c3bb840310921b04374875f060e04da374c2d90dde1d4a360c2d90ea60c9407d83af0d8218dc0e984ae8d831d7c18a82510dd10b66131875f0606156c1d781378ebe039c661832716361c8c673877705b2095c09b43db8ef2098c36083db0e291b0607d86c10ed327dc06980d50d7d0f6e41387531ae6388418e84a70cca0f6c3b88ec90eee3a0c3b448278ba61bf43af83e1062e0c1c72d4825825e0442411cd750f6516a62d485ab0ac71a4429985e083c7078c2b1406b9cba01aa40fce4500d5206e0f18e748fdb2f0c03546db8db601aa3eecdbd00d507660ec806a8217042c03545958b2a01aa3ebc1e31c6d1e760f18e188abf157c035479b930e01aa2acc55900d5131e0f184c68f33078c599454583c615123cbcc4700d5071e0f181c68f2b078c715479383c6336a221c1e308850ab60f182ac8977078c25d4791908601aa3c7c1e31af51df60f18e2e8e6f3774035473583c63aca399c1e31b6110ee0f1843a8e5f3a44035472d9d1601aa394c1e31cd51c9e0f18e3489af078c26b46b38d6601aa392cc5d00d51c7e0f189828e07078c6d9470183c633aa081c1e3020509ae0f1826a8dff329403545338a6601aa2abc55700d5084e109806a828b051403546fb83c633e2108c21100d50836106806a841f083c03541d783ae01aa0edc1db00d507560ea806a8197078c065414d83c605320f0c1e303c1087610e806a8abb15740354147828e01aa10ac21500d51b9e74b806a8ac31584035426384c6246a319c6b11989098e3be82631186))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6a162c7f5065e32c43f88251060e0b12197c32f0fe20b6c38d432f8fe20ebc12e87f302021bbc37f878506160b461f0833a858b0b8c1688c1c853f0b1414f8000819703ec089403d923614040658733007a140410b85df13c6166426d85bd11e10bfe09c813d00190bd60078013001636bc32f42f38bba128a178cc950126192a175c20114110b161628e7915610b16105882c853f30d40ff8ac0851b1784381811283e7212c42981f3117d072e083832505f9060e2408527098505de3c48e0712bd00364148c2703061b944ac8177196206844b183bf001a072c02183cf07662e8c36083071c5a02e471341cb8dca06e410d85db01ae37c40e584e503db03ec48b41cb896a245a006c1830dca25641a08177174606e465881a112c6086c2ed85df001e006400680d301fa031406386cf12d60bfc14384e507020e9c1ff81cb08ee15dc45988cf1202087447d41cb845e08c42b7828b19ce14442d08318830720a40c186e50436176c57e8325122d060e372821b0bbe269c4b8891682ef1b9410d81b90bb6060c0bb41b9856625a40f981ec8307086c5d68d0f02fb12d4097417b86e639620bbca310dc9056e07f83b682ab05541468b2082ab055458682891775055614f8b1882931fac51a8b648263138c0bb81ca80ef3a34089405f85d20aac0aa40378a0e33a42f98d0b1a9100be53d81f717c900060178c290002060c5774001800231d411e81eb005f000463a805f00ee2ad40178bf1000231d4057804d015631b450f8131041a06ac6688c6f045e141c0a4885900f62e244908379072a226400a8c65006600dc32681cf02b60a9c1714037971231dc01b834d164e10b40754149800231d46688c6f0a0e304401e804d132626540ac861b19fa366c1728c0505d619ec5938c77053a3154597807b073e0b8c2d682c48263000425c8c7480ef000463a8cb100ee287c0d584b880ef2ad40008c750156017e1188aee805f00041158c74800300bc614800118da02ec55a402f805e287c0008c6d01722ad2017c02f0cba04c2017c00118da017c0988ab5005e02ec05c8c29143e0834179804f124208b46088c5518be14e404081cd0452189c5f885f31c1900be55a800118da02bc5774001800230a40178a1f016e2ad2017c00103d600046148131156a05245f8802f00ee013c4904149956a000461480ad046a2bba017cab5000230a40178077815a2bba017c001026200bc0a481cf0c5a30a462a803d00be1594027823918be0cbc12f89dd036601da0a4cc290a12315402f89431c12317c11c8aee805f04c401e800118521c7c6378505005e06bc0ce8c5517e20524577817b18ee148433c81cf128629fa0bdc131007a1cca0a4c13102fa188433085210e6631da017c149026100060988001041a00bc32e8a1e805f000455a82230371000602f8131182200040d581ad0332287c6378bf11a3e05ec70786210cc200bc63284e105e100be5a58130800314e46588ab50102073431386290be617f417a8a1f0002344417a8a1f0a7204c46588ab50102073431385ef00be37d42118d0918ca0de463784e1176d000602f8001005e00cc7028b2718ca2fc41ca8dea85eb32c455a817b17e208a40dcc0ab15dd05ee02f8c5701022ad202fc17b15de2ad40578c6d02de06e417a8cb102f62bbc098820d1822017c31385f3007a04e428b804700a62fc4284815b054e0e8463782e310b1145e31c8be102250bd60bd8aef144a287a0dcc17b15de30a40c1c0ad156905ee17a8a1f030630a40bd81ea83070bd450f818304522fc40bf89de83070bd450f8c6f030606e217ac13102de32e2179c50903710bc61bf8524837308a45f84131837230a448581308373093c010413195de2ad45018a15004206e410d802117a231bc0988177130504c655a8a150436008410f8a0518ca0cfc5e88c6f156a00c403f821b004204c42b28bf1009a382430d8613000e3524061896318aa25bc14c8c13164e1704506803b05e60bd417885170bae1adc2d18cba940b00845028a25143e0e540da807a944b02ac55a4a05956a281450ac0ab143d283e1bc8934940b31545e88395053225bc49a8b2694072bbc55a80af18d9277e2e28c549307087c5f8445b99ee20ec22d84f282f705ec11a8bf090c321846f04887834e0bcc17a8d0e90c321840fc81ff14e50636230818c8df71cf443b87a30db2221a244c6910bc106060f0800b0df505e60c08178832b06544c14179968a05e424489de82f3063c0bc4309835e0c224f6c4b501f627b20efc4a508e2077a4f6cb5d025927ae0818b4b07a527a602089448997134426586910dcd15be29d856e8b13337c2c4833a88b7116c6af4189822a06240884855981a215410581f515110b16162807a93c70ed469543298652289c63c837f18f90ca61948a25070231ea194c37d065126ae4278102934307fc4d542018402082c4d049dd985231bc2bc8c7493b7128424a849b05e6071a4ecc59b1d5126d601e8ce0935f11fc75e499d83aa1ac241fc83f0595147e00f82e289bf137c282851e933711e468142d981a63aa20c6c45f08520b620c0cb45031a06024c6cac1157e15c4561471588f23ada360c7150d82098a4c3c25d01c1260e50a8b9913bd25d62d68df108fe3af46834971998632c24b6c8a9063623b24b1c1b51961257e709878687b7) (ReplayFast.packedGroup 6 0x24ac4a080ab129115361b8835509f61d140a6453389f607a425d84c112c220ec29f8d3f023a2e8a28bc3a9002100f601e85e0830313f42a0818084070f242ed87d683d3123c1018533079207a428b8add0a9a07c42a985db0242343a12ac25104aa23922a6c541010e0784183cbe7060e2572299c20315ba07ac043803d0a431df42f0420395ba080c0f580870efa0084146812110b9080e0f4851715ba123c101882912ba150404383e517ce0782101c1e90406145e4c280b7127d080e27e81e915ba2e2c0f884c10bbe14f410180b714b20486090812e84072a54049860f0886043441d81fd0ed907a656e848f13fe24a449589a3040607a400089f90a82021c0f0851707ca2f9a28bc3c917cd14462b88a2117e6052c63344dd96963102264c4dd0a99080e4ff8203134512864ae84a2891f123c6ac8dfa891f27fc50d80bb13450d9e5008a9701562b7a0dec495037901b6165831880ab08e44144051822a014442b81110942399c1b385e080a320a466e8051099212e441089c700da05da028c111091e00842ae88290a82085c0888115007618e402a8051092a10c40c444c9847226b225cc2351359123e08080ff022a206c42b8847029a13240f5444b8b7219d221ac45d01c60172217ca2118ce0dfc638440393e22fb41bf8bee857b0e9c15e8010867318dc0f04337959202ac52d432386fe0042183c5d30e6a18da159c2b313320ba44c842d98ac20082169c06f00210b463248d56855f0db400842899a4e004213fc0dd0cca19a432d8cd5055e0a246c0426f847a08c44144259914e1f7c4524253859e0962127cb3b031e243a0f1c4811611076e213855919e906f625a882482e30e9c0084165846a20a206fc5611a59000e50d8a2705ce000a036ce4902e100460368011120102fe4198d5680db037c008876b00220b6412e80bf00da222c16a8c97088219c43e5860906760c3437788b4817f037c00882d90e520044036888b05b21dac16a81bc80db004403688b505b205943e580df0ed6036c16d80be82cb0b64008806d116a174c37b80e709721a5c19180df0ed6025c23c8d6d05b620442e5830703b6174c67d826f05c205942ce840280db004406f806d0f96106458d8cc30ed6108447e881080db0b6406f830f01f201b205fc715025e351a008c0df03c6093c64b80bf04a610bc0f182d9017e094c16d801105a220843d642538cd2335433286d505b21734188844b03c611e416c80110c620452127c2d903c602fc459821d05b60c0c47d8b6d0c69078e0f1801110421c2a0f1c2d9017e078c16982d1060610ba0f1c2d9017e0ce405f80110e92385c31d851704fd02fe66e8011802202fc4c382d8817f0b6405f80df002211e40f1842d043a034464e842f0cd2174c66a8da5049e094c37783050df5093e16c87c9075e12e412881d283c702fc008824f066e10bc2e984350f9223ec2cf8df113ee078c37387ec886b0b6412986ef025d10be16c825d11650cde16c82db01be004418883030c6a24bc19b80cd0c8627dc36a88fb0af6220205fc435017e0b6418b82d905b6037c3d986d90c4a10ba21ac2d9017e0b6c18b882301bd10be06689f7115d02fe05f80e086730c0c3a440bf8022097416c40119d760ce405f801101be0b64182842f0e160c1c6f985a112e21084612442f860a174c08082d905b611e416c83071ca238743238c8f1aae376420085111be61f1469987c2880714cc4e243e185be0194247433985b2004419c873d0b4e0c54167833b0c86191c36a8c8f0bca12146c980de86730b6416d8011017e0ce406f847907c21e8c37783070b950ce62cc82d880230b6405f80df01c211e416d82d10d321f241d7830500220c1c70e88fa817f0ce416c830305b2148406f80fb0e9211e405f83e110d102fe3a480df16360e3c6618511012e10bc20180bf1bca355a19cc2d90a42037c07d83390e92194c434874905b2037c58d838f1986144404b87f9080621243ed433985b2148406f85cd06221a2419c85650c86191c36a8c8f0bca111c21a83f311de100c4f785108b43037c2018b1b0a21148629087ad0e160b6418885cd06060b6c10e87e516da1f12290c2d90a421d242ccc0df0adf0b6c168452581a20b6c17d452184c20b6228bc59f0ec90b6629088cb0b3e037c28b86ed0a42232c3ab8479119e3a743348cd51d520b6406680d51b021afc43b452181be32743348cd50eae148404f88768a43145c06f8c9d0eae19a466a88e91005145e28b8dc90f69145e3da80df113e234422488ce891b0c5c07940118202174c25a8a370d2e022434a80a10021037e46685171162037c3e388ff02020c943b386ef0afe16fc1288265067a2224073838f091a284c111880f060e27fa19ec31505aa037419e451791fe23343b383110a421f1c18d85171111148631288cc8a2f1d9c4668cc3064e01ec4078303142d037e3b388ff01b6145c44482d50b4e037c3408265060e1c9228bc8ff060a0c5c16d8307066e17c406680d10bd1144647988c90ec623dc47a847905b609742e5869906060c1c4428305115912e61918afc87ff147420b8e8887c30b5434c43c194320f044d143b7820e071a1d0c1d510510e7e42b814e86e703ec1c782e2869b03ec362432f8136075465642d1862e0b42162c3af0fe60b143f787f508321fc41888303125e)) (q (ReplayFast.packedGroup 6 0x18dc0ee8913018e1adc037875310822f9a0dbc00d068a160c68b83d5138a18dc27f82251226367409f836f0c15069e08e83f3034e0fcc0db81c2834f06dc0d381c7014e245a0e3c36d194212ec2408e4c8387069c10d41b78446089465041a786da12cc65881a1035606b422d845d0c7d069617582011341068665881ab035a0e9a0cac41f044608946d04191957a26a455f8185874e0c8a0a6c1d71051052e66a8d4f1aba03b2099c30b0632348c0bb413183fe08145d7412191d6229c3ae831b10fd033e06380c30b92335c6cf40c388fe035a048c19510be06440c289e680d328bc640404d865205c2024ceb1002100e62528d60805f04e442b8594805b13f471c4029985e0dfc619402788fe055c3584007807201340038029004e02ac5674027805a00bc0138541000e00e4026802903d232c405c80ab043e0ce44a3894915ce070c15683c905362bc414082f313b62b8a016c027000e00e4026812103d232c40fb80ab012606dc0d08ad5005a2bb2013c039009a001c01480ab10a5001e01c802f009a048401481e9044608a4137822d08ee0a2c6588093000e07bc0f98c0b005a2f3c0db88450536177c147400782de02445c6802717962e7c5c9833f0a72012c2848e0f0c3633f400381d101860b941768bb9009213142c5827a809313ac5068bd4807307a40248a41045207a40248a4102422abc0148a6d009a29ec0ba806915660dfc1188ab70072383a034c02914da00bc0f48cb1036e2aa414d85df157101260908aaf005229b4017804d03d2025c2a68cb1009200441bf8ab30cda06dc55484f1127e250414d82990502003c55c8a4f154a069c2c68d9d064201a4126853b0a16136a034c88712c101260f48cb106f214c40f48cb102de01340908aaf005229b42778ab30092193427681cf0cfa04cc53d822b176e2ada024c02f03d201340908029155e29b46588ab300922ae427c854d012e152c1df84c1097614fc446404982de0a6c55481a114f6380401cc6210cc204c2017c04d005207a410d802f040e088c263402f805201340f4802f043602ac1118842805f01240908029000200bc02681e900d20de4536821b000232c40b781a5044a088c53d81c71086012c2cc80391c1d01a60908cfe80930484014804d0002086c0f4821f009100be5578209179500a60f48029009a080c53d8121155e32c40b781ad156604cc1bf850709c21aaa014c1e9009a080c01780cf0f1e04840f48029080604840f48cb100d202440d4814b029a2bb46298c0f046208b421785391c1e186c67e81d105ca25ec393826b164a0a74639414b824207a465881a901220dfc09981f715d2313c30d8c0b046208b467e842f18b614e40e882e505da3114393826b16460a746344029996206a4658816f012600a45f68ad517de1384118854b17e613b42828522805332c40b7804b02962bb4629823118e2383c30f85f700521c9c592414b809632c40b78093026600b430f8c4f0bee00a43938b22819f02ac026402f809a080c09080cf03d2000401782bd00930d2c65882250446052c55b8a41156629ec2b880490b31052e111814d0156052c56a434b955e07de055822315d10536055822315d9033e01781e9035a13dc0a6800b0efa16e4686828c805f07a43c78121000207dc101802f009a052c06741f7955e07dc605420383d2066465840cf981e07dc559404d9346080c4fc80811c5a36e40908a1903d232c4049816f035a06640d48a1d13e22844283804d136208c41168a21142e14e41558cf30c3633f432781d105ca0d2c61f404d83d2080c7168cb1035a28740cc89f10a0e048450c84e102de268c04989f9010204d46dc833f00663324026861b0c9e001c1a78727019d0d2e393826b137217545114203934624ac49481e90782088c2a089b104060ab465880af035a06dc50d89e114220a6c14c8281144626e44438a0a840707a4658816f0242286450e84e1078207a44d180330126087c4f884bf0c36193c1a5837902420af449589290406108a067c0cf13710f064d1812103d200041e0821f13e214cc50e857b02de089425f85111442186c29a8663099115ee65881e88a6707a4104878f13c112fe1118e011361048609084bf1696086a25fc1e919620484000821f044a088c26b83390a6615ec0558049156e29ec2cc8571156606b40db839314da12fc14c829b149e24d455c45998a6a05bc53b83d7084214c45818ab28af704845a588428a67048400089a304122d2c4f044d7898e268c05789b0898f02cc05c8a408673286c2a68aea83db1c040228503035206b42f085d103c60cca0e3cab704122f4a0dec5bd038504860de8121084e13ec5a5800d0af613040f6853c837b048427d81e9044625841e683cb06a2004426381bd11861c9c008842711862f9c49a81c701c21e640338286824313ec0908cf506ca0d7c0058043001a150419c44c7882e286c152c54d082e2baa0f9cbe503de29ea090c4fb03d214cc1e684c709ae13044b08db710761a4429f89691c5a15ec25182a514da02ac0f98121166d0a960f489610b32293c0f489610bbe0a941474599912e07bc15285df182915ee4a0897d03de25922a6c0b301562ac2299c5330af60d542cc81390a9a18e22ccc57b01fe04043ca800c8af7176c0f48b4b001a088c2bd84e5125224fc05589468af7) (q (ReplayFast.packedGroup 6 0x3522059c4df083a0af2058c45f1c7902be2988010815b02b44d280af136502b605980b91485024e5798abb0156289a045c2bb05c5021e236845d0bbe1722042c01b001604e40228503107633dc0428d07128a167c4fb85a912ea021c51989f50112022c0c1408d86ce023405880b7148502364d280ad1365022e0bd87e08113002c2b14087808a02144a28cf70036021c23284b3083e3a6a043c00b008a140c41d859f138a08442e98085128a04e42d48d0713ee06a467b801b01120e2427980c508ce021c66e402980522d7a042c085008a32a468340858272140c41d8cf708fa0212044c00b08fa04e426183ab099e0dc4063802301fe28dc0448024810f1f8409783bb0d750216005859f0b52172203dc00b003d01be24a81128053275405b8a62803700a401f806f048213fc1b0838d0732006c2f0807b01ae031472589c50b5a16dc4d3407b805200fc037824109fe3a3a037c0290036002c010801f005200fc2cf85e11c7e10dc2e88493084e003c03d885b0d461b0a01ec2b9056d00a6529838d072a00fc5ff801b171e167c01e800f001601bc359847d00521a7427981b50742038a037c47d198a003c213800b0aba155c171806f036a176c0148431018a008c6608214807b002c2ae847d0aae00f200dcb8f0016140c41d8cf708fa006c2ab8309007b167c19940298922124c24a84b302fa17aa00dcce303d633dc41d803f0272002c683806f133a197a005c029001607ac010801b007a17843be8d8b011a0bd201ec029001600843818c26805300a401e854103c2022c081800b0036176c4da8865094100a60058029105100f600d89b5007a002c43080870126021454e886512ba174c41483b709ca04c41bd80111a5215fc48d8217003612041d1836f0aaa09cc07588c2812723bc08e80a7038d00f6005882903ba257410b801b007a107c0438325014e0d3401d88c2810f002c4148541025e1e7201ec00b00790216005801b09e21c7c432895d1052150404284c107922f9c00d800b0e3e20a44ae886511a90216005801b0e3e20a42a084f10982021440d8d350736362a042c00b00361c7c41485410f3a2574461810d007613c426088650ba605fc36787e900360214369853105810216005824b064a04ba014c9b5003700a400580211052150404284c109e213ec620801a810b002c01480211052257443288d5001600a40108085007b0f2401e4085801600a40108829000e21843b8823d047202141e5801b0dd209442e288630656318449c4085801600a44148771010e206c01ec865060d00a60058029010a00f425985db01261cd44614093807a176c014800b03ce1b3c07d8092807b00a40058143007a26b42108559032a176c1e48307030207c40d0cbad09450656005808583d6241c4f5403d801600f42ed85d903d6021c290403d805200f404281a0807b002c01e4085810a002467041438052050c014819503431cd408941958bb613620c8c9c31ade02e452a4143893e2d2c1e74093825e154a014cb4b0052108c62085310f2500a60058029171607c40f384fd098214f42a985df1696043422181fd04aa1db40498723153500a6003800b03d606940148087047a1df40a1829f017202f454f8aa10ae6241c14680fb0472312454b4143801607ac01480870efa2e4426e40298016009401484f70a063102014c00b004a108c09c814309b9006e1d38011000e00a400d819106fa281c0fc89e6832320d46184029874e00440038191032a0e044188028832b1ddc003419186f60dfc1344131832204c42d88a9883232abc5e581fb184505fe01d823300a633ec06386b682872e442938690811b11f42a2401b97b607e4619400b80160234518801b001602345d1800d0846107c1b684b31962086c2ef85db0372245c10c80fb039614f429884c1028613ec1d48963134d02360468c2681e304bc08a408d8016006c381872710aa197465881ed0352355467f4069866e272a00cc3cd1cf5002e005849d093e044c39a800b093e044c1108103109e031c10f8e63011a127409e80190bc232c4034817e8033002c24f81130442040c42780c70446398c2a3808d093a124424b813d0036177c03480190d0e343c21d82ad1b6e371c345812e8033127442780c700d2001c00c8a7305422b1200cc84f018e12740348007003209a2034c03b0dbe04ba00cc20501562b42005c0f10bb601a4078877d0032002c0098221044a088c71f8c2b027a006c10385d9025e1b2c08287e1160d01a60788225044638fc00d8703032206545a58068832b07b46ea419181e21c9c71f40f181e215043ce82230442062e4f6812e81e332c400d85e101e2247c1038b71032a089410f8221044627b441283d3027a03fc0bf803f072a24ec210417f8b7206f2078c01b035a06ac4838b4b13d63104034ccb1035a03c40d5800703420644008820b00d105d62318a6682a305445ca817f0b8a2f020a8c18b02ea17145f440f187f2321200dc01b0022105c20a826280370fcc00d8b4b0341006e0d383f3001a04f41a2879d0446088400d8d35079e2fd424f815101e206de1a6812e81e303c422e812d025d05461f981a700362fd40068cb104420f3c4d580c71a6a04f40a8807119d9006e1f981a7196206dc006822306aa0f2c0e1879506a236b400d41c3843e088409e81010ba6) (ReplayFast.packedGroup 6 0x19c205815307be199c3348caf0caa33545c382ef1149096610c886705c216b405985c90b2e02642cf81530e462e5c4524219853600c40a9809908f210646ab866919aa077c1588d8083ef02cc45280991aae19a466a847904b203bc311834700c6165c69b8516826f077400d80108147341c587843c813f03ec04c80ff192233140078043019a034c4998714813706f46f840998062027c3a6874701361c1c04c87548137027c3a6809b0e96054c25387471b26199432c829b0e7203ec1c7809712121d5204fc755013e1d1c3838153014612343a740a38146027c38340a38eaa026c3a581530e8e12f433280a3055e002c259829b0e721ad44c58457012e159403583f10772127424f81f70226035407184308147002c04d874b02a6103435a8747013e1c1c05189f701aa04dc069849d0eaa252c69c4137814627dc06a809b03ee0d8c6f840a38e8e027c383815301361d2c20386670cae199420684a70e9e38ec65a8137019a165c08980f71a1a15241e1848b19e21d5204fc74705362c6c39c409b8e8e08641d980a302a60a6c209873903e20adc1e98707068e03ec073809b02261d3c21b842706ba027a051c21903960ecc3aa874702a60a6c39c80b30b5a0f3c0e582af1aa215941d983eb09661ad43a381bd03721d3c34287070d5e32dc05142198eaa1d3410c82cf05721d3c07f8dee859f1d543a685670e8e0ff40a9829b1a721ce4383825d07b2161c661851d0e3908663a6875504321d3c15cc5670e8e054c14d84010d061a146bb8739012e1c1c33280e716c6339a04dc2b702a61c1c04d87de843306f44fb81ed04310ade3aa811703e21d1c15b8099025e1d340888115163e072c5078d0c856f07c40a9874704d634b43a786d10e990ad665a8349003a0a8c14e8c4e85632db445242ad86d234c4157429f859e1104018429b82a60384018875502a60b3c220870701f612d435a825d0832002c18a8ccf10e603cc3a6874f055e01ac0538df1084e1ae433f818301ca10c201cc6230072165c1a38206851b191466a89e501d909fe2c4833b088e3b0a131c25707c1054e3a888a702a6094e12e803082a7229c16d82530676098c321806300ce01943fe88c5015e02cc32d88a705b600c4005811b117a0abc28b8011039602140a9887105c2354a0a9c0dd0562054c00f81c084a700c445388c5194639043d78253198637a2129c8a701f6098c5348253071e22f404b8e5484c7229c16d82fb0a4a03343664253862e2c6c3d741f5855e0fba070c0dd00620b5438a80cd01e200c416a80dd0e2a026e06680ca80630a3413180e108f200c41d781f50136094c463409b80620ebc070826304fe0a32018c03103f6026a14cc1430a2d0a462138026814302cc157801081370a4414d803101f60e3c050809b0532038414682db001e098c06686b1053e1ffc69788c0853f038414682db04c60c0c31a8e1d12310a6e070803101f60a3412b8299001e0e3c050809b05221ac43ff881d043a201a14cc0cb00610a46661803084ff0c542d382cf08f2194c352827f1b210a3e053838e851b098c0fa803101c225b41d7828d11ca32743348cd511d2330c405428d83ea03844b683af006203ec379876883eb07ec0184151855e0faa0a0c1510281017e0fa805e851711942894281892a2132127c063049d09ee09e83da84e7002c267426d843e12e2135c1f1150d00e6238803884ab07c424442518b5a26ba083c10704d908660f88e94842b002c16c420b8016132a104c00b1055081e0058790840b002c3cb420380161cba100c00b0e4907f600586fe83f7002c37741f980161b9a0fbc00b103d07ce005855683e3002c2b041ef801615720f6c379084107a61bc835e83cf0de41b241e186f20d82008c3ab002107761d1801083a30e9400841cd86b200420e5c41b0021071e1c9801083870e5400841bd86a200420dcc355002106d61cb8010834f0e3400841a5871600420cac389002101c60388010830f14ac008418386ae00420c0c353002105fe1ad80108287149c00841398a5a0042098c39d0021043e1cd8010821b0e4400841038732004207fc47d002103ae1b8801081bf0dbc00840b38902004204fc2ff09d100d600585a8806300c407080350166199404f40b391da03840058cc71ad222a41828e76813f002c1318c951aae23641f980df0d8100d601880e1006a027c1d7826305aa0c4c411409f806a00de0058304806b3124070803104c604bc01a85970b3e187431288c0806b002c4ab80e101b6098c23c8d7d1692189433b8d7d01b6231c45d87ff05f2129c1d789f3006a03dc00887cd021d00c6018800b013e00da018c0e10f7e002c3d88c49060600c204fc0e10f7e0b6c3ec831b062a169c3d880b30b2e167c3ea809f0952180c242869e81671efc00586150fa2098c391863c806f0c141d7403185b6098c148892f1376121c25383f30aa21f543e88561150d00ae50e8007134600ac107821113fe27840c385790c2e0de42b08423091d00ae4d18a1d0a0a001c4fc80810a7200ac10989ff1c1615e4313862b0bde19042b485610bbe02141eb80b3144500ae4d189f90102287400389e1005627c44bc8e0b006e189a015ca1d13c2138c4d189f90a7202040038031039a189c674802b177e177c14382b505c500c64d180310a720204003816f0b8e)))) (q (q (ReplayFast.packedGroup 6 0x3984020800b001e051c044803501be02f65838e4a8177080c00681f10176011403b40bb801a07c4005867b016f007c0f540b583e2125c0ed83d2815b0f4c1d981ec812717b40f5408f91c2334c43d405f864a1f7202cc42b092e126c047802280ab177c40c404783f600ca017c043031100a60568092800b01640148055008e0014018802f00be02ec05b80b514b1017e0058210805f001402c8029006202f44a6894f008e2d6c02f89ad0b6a055c01740b580b200a402a804700a2001405d80b7016a06c42dc87e7052e299205ec0b70aea298205dc553018202ea02fc05900be00c42e18b5a80bf017c002804700aa016401480bd03e237e205ec031018204c400580b5042202ee5a38b3f194e295202cc05f135a0f9c02c81f1083d016614289ac80ab26b412189ad00a2011c0cf80050052036411a84fd0aa600c40a280b516aa2d1c4d68059042e08fc0b0815d138e1b6c02a40b5816e15e452f4047808e2cc40108b550542177c5b040478042001405b8a5914a20a842ef8a64800b01440028021016a26f2002c9c31392267c0ff89ad028a02ec10889c1010200144e88047137e090c0cd80290fce15e47058d95032500164cf89c3139207fc05d82111382020409a814500be03040d8819f0fce26fc05e80290a1214e470586270be605646798005054e0aa407789cd01ee162c2c68ccd09d6275a07bc9c913020a544db40ef879a350a05ec9ad07ce14ec3f440bb93a607ac4e189ad047a00a42ba8030808f27444e189c9133e07fc02f80c104222704040850703fe26b410b80310af200a41f38245138e0ba401984b10392189c15385f3021637fc02380230e3202a205ac9c90542177c4eb405f809602ec05e81908097012c59c8b7505420a4c5c285bd16dd015617480328097002c05a804b035601545a78213170214dc52e808109ce341c5be404b816a084c5c08055169e2dd44e780f716de04645bf80ef032e341c0cc8031168615c40258b8300be08bc5bd4119816a06b41cf40f781ee03bc4f4811481ef02d40d48d0681df2dfc4e7818516f902d60058051018201545a78b7501de297405a8d6f0102091412181b3035e2dec5a18b7f16de0ba41558d1a81df2e0c5ac800b00a201545a78b7514ba35bc04081b3035e382c5bf8b6f19b20cc4316893680ab0154077803080ab1e040e98055041e007c1128b81170600c42b88b7f0b8a0a0a02ac781167229745ba80c116b202d46b7805500a209bc11a8b7b01ee2e0c5a1832d0c22184c28481cf0c5e250c12f8b6f0af2395a07bcb75088a2dfc14981bb16dd03be005820d04222d646b78b8100a206cc2c0890281db08f404f40bb933e270c05d89ce81b71a6c03c40d984da07aa060c16f00a1027e2be8030813305b417b80328073002c0ea4033843202640198039013e019416281530182039c0188c970832097433282db05a20c2c6738801012e1f8c58d87fa818300c40198099013e01943c388010132054c01c825d0add027e018809902a600cc10c809f058a00e412e850f012e181c04c8153192e19a466a8479013e00cc0978787022a036c3c1409f813200e416f81530062325c20c8669012a33540978e7d01d9025623c825705be355c16886690ce20c2c66a86011692153c06c84aa807300e404f88a48073025401c88a10132054c23c8d990cd2335420784a700661fdc032821910ce16b423f843f11720b7406c80db019a052c3d58967096a06546cb409f8072228404c815308f236643348cd5006623a43fb40958072228404c8153081e00cc3fb806504d200e44508153081e086443385ad00662fec059809512a6255434d80730076045204ac0330132054c3fb821910ce04bc07d8095071d00e60a9809900661fdc01c8095812e01fe6b68030807300e404c803317f62544764866b0d1e19a432a841508f21fdc018825b0a3a0ffc0f68e930b0d00e604c80330fee019410c88670062096c6b68c970832025c338866b0c021a3c01c807f0396228c2fa86070f5501fe01987f70062096c04c806504d20f441e78549034e16141f588aa8073127c731838f025d00ce01c8cc300661b8c04c803102a6325c3348cd50cca331c20c803905c216b409787ab1832044408a80db01ee03345a88119015e07dc18581630d6100ce0188153083200e4170816f04ba00cc03f812f022a026416d82d103e210cc099407f998600e2019c0390016071412c803104ba02640a98c970cd61a3c33886010cd2335432a841908f2002c03383dd018237e404b807f013e146c0778383006602542fd8651063e0d3a077c09906d2113c1b580ef116e033472383ea813f026423c858707f60e142b287a7116d00e610c825910d600c404c8153192e19c4304866919aa0864433825d05b60cec18583190196033401c80ed10de019c2cf809e84b3002c14d8259038b0b840578cc302ba007c6b8812f038a27f40a282d30b29096604c825902a611e46cc8665081e086416d803104ba0b4418588750632032c066899b01b2339c04b80a70fc621b214dc29b19aa19a42038152853700c412c825d0816026423d83bf02a637e46cc86690caa0a6c1a4809900ce08645c3886f1986007c0978b588537026412c82db0e61096612c8519015e102c04c806708f6054c1ef86690caa33545c383870692229212cc09904b2) (q (ReplayFast.packedGroup 6 0x31c0e381c3012219bc085891d02f2022c0ca810d01ea08bc0ba85b708de047c089410b8446029c091841e81eb031c0e381c300be0244337891d02f2065408680f5044204942db800d08de02c420f40f5818e071c0e1805f012219bc0bc8195049a03d409e820f03aa042c20f81b900461aec030410b87e216f439540fd87e2107a048c091018e065410f822b0452022c096841f1c8e0fc2048c05f018e070c0e38195021a00c412d8119124e024415d816f05c5022e08580fd018e065404582290456087c096841f1cc60fc2096c05f02470f3410d408b821603f40b780c7038e06540e1810d00be024449382d7011504664c4895b031e248a085c0fd018e071c02f81c301ed03f60b780c7038e070c02f80fd02f204bc01c832705c503f60b780c7038e070c02f80fd012204bc003837281fb089c06940f79676093c30640ef83820142073c4271b522e9a06fc0f504f1036624f80fd1275034e01c812e818f017c0f68df9079a076410d813d0442088c1128eab107a11ac67388250c72010c2358ce701e100be01781148173017c010409d808a0d8a049c01501a6197a043c3d1010e128a003c123000d021e2c7855e800f049c00340858286136a03dc5c9034a11ba02fc045010901766fc80ae809b014c039404180760a0201cc02b008d009605380248057009405382e5009a11ac012802b08ba118c236813d00ba00e403d804100be00ec082407b844a373a02fc05d005604f4012804d08d611740208105107a0fc40218df9093a0362020c04d08ba118c235846d005601741128039827a0084020803880bb0134012802b014e04f4073846d08d6117400581f10bbe075410786bb008600ec064877104e637e414c402b8056013407380fb095d00ae012804d01ce003c064809d0d760104414821b0016007c00780e708da118c22e84b505c6029c2ef808704e60174285824c804b011420f811d004a017c02680e501ce03ec03d802b01260ce40148adb05d212bc019409381f6024a012c05f008a0134072846b08ba03ec4148041083e024c414802500e601d40d9813680bf013407d805f0127048c088405f809a118c07d8045068612d425180c501ce09f409e80e5017200c420f807b0056002c026846b08ba017c19780330d76024c02181d080f700ec03d8072817304f4022804d08da11ac231845d017200ec01cc0390d9102e620f87708137000c19c802900ab0ba456d404d800e339c0268d6319ce001c01d82c1009a06bc0278075096a20a401084730a8210ac05985b708de0abc05c404d81360154026409b99ce001c027803b00ea02bc160405599ce001c01d82c1033a068c0b2404d813601340038ce700760b040d5804f00ea037c05980c708d201542e440ed880a106444a40558bbe03b402a40c783ba011441d404d99ce037c02640bd880a10643ba404d800e339c01d82c1037e00c41118231003e11dc1a085771745001e003809b1b5e339c07d84b5009a20a401080a704de08d405e85db0946011441c40bd905200842a0800f08aa118422f849910ca134c41f85df03de269c2e2818c809b339c053809b0082035c4138eb901f6339c00384b5001601340f5853d017301142ed8aa2809b003c11e821103ae01144fa841f013e14bc0a7400799ce029c003809b1b5e339c07d84b50446002c02281fb00aa007c08e841f00660acc02683bd0bc1013601985cf0bb638cc10d80411a0e053c02682e705d2300a015c11d083e09a2003c09b19ce02e405e8007044608a400f82310062288401585db0002086c2b88041029e2872015ca21000e1e6c0198c3f018e3ae43af827504360b242e2802a817b02f467340b999ce02e405ec0a70182123a05ccce7017a02e201ac147006902e600380a70452007c06088df017102f667385c50b6e02f406fc0a70183011420f40bd800e026c15e804301ae031c67382290596147a05ccaa90172314205ac0310e46106437c40ad80be00ca04dc0fb01a6035400786bc8127018c20b82a500520b9c57280ab154d01de57c8af50ae22bda022c04503e2003c1e882091a2e09ac24b8491076a1cac089859d0b7616cc0218a0f01be2c1c23740458136030428080b500ee0f1c0228093021a06f405b84b501f6044c05e84a28127030403b80450136140450789f703cd01de05681f1163e030403b80410136399c1e983b5093e359c049812f04f6224406f81870b663742060c09303e2003c10a80c11a9a0f4c03b8d67163e127c1d981ed0446088409786c5025a00ec22e846b01b32e4428b40c1842a309c005809b0126003c21c804303aa088c11080bb869a02de09781888137024c0f8800b001e1cac686809b016e080c08883d3042a010c0ea8223044206da05bcd07040d026e05b81f10e560f4c0fc85d1001e082c29780bb06ba022401a809a817702dc10181f10e56002c1e9804303ce007c39640b7840607c439583d3008607e400780b3037a06540c08b07006a392a04dc17b03d9024e0f8800b001a026c04980b70e5634ac05d814703ce0f4a05dc1f1001a02dc3958e60816f00340f880b71cce341c03b40b7801a1404049809b001605140f380ad83e202b2049c47f001a07c4005859f0126324204dc09b016602ec00680c11cce07c400580b6817b003c34880df0b5602f2060c00d03e2003c10581f90e56) (ReplayFast.packedGroup 6 0x105c0d280110446006402f849d07d2003408e40078032012c00180110446017c006801b000e04ba00bc5b917f2034c75440118032004400b8027825e012a00bc011000600c400f8019082e101420c81f50fa6205c0188419080a237448a826301790046001801f0012009c03980030012009c0098017069a0884008805f0435009e02f80270436009c0148009000604f40ea8221069a04bc6158b90804f000c018801900be083c01780250006083c00c805f04d2292456d8027028200fa014c0250006006402f8029041e00f41348b6514922b6c013803f98ae020c0408a44807b00c4017c4170822101420c81f5001a2412014c025000600c400f801900be0524014802f080a106440b402f803200c4134807701562632014c00900320fbc0fa83ed00d611641ba81e106c6133427f8632804f2b5c0558a7c804b009c0018229003200c4012841703ea087c113813b0012007c0148167023a06f431c815b0d8a02da014c04d003200cc0188419080a2374076830d0051009e001821f044e16fa012c05f0006087c10d84fb044e08a409d8009003e0064012803d0066013404d4025843e089c114813b00a605ac014802500d200ca012c26900aa0ce2004c043184d000e00c8009013e004400c80090006017c02c866e802307c400d400980120064030805f029a085c00884270852079c042401180be000c00c80610012009401785b91c36053410b86c31052075400881e71d52009c3b840118032018400882170b72050c12a402f803201840018009004a017c0a682170d86078c0b7810f1bda109c06d85c502e5009602f882902de006411a877100a601e408740118012006403081e30006017c0a68b8f04820d8c2138143002204ec36184db0b36171409d816f00be249403d83a108690046004801900c209045c7800300be386c2da85b9001e3aa41d082910ee10026001801900be00fc02180871c92112a001c05f003200bc045824703aa000c012809f049625fc030805100ae01b4004804f00b6079c0f1801080db01b40f881e9014202a2036c03f0581015e10281c080a311fc02881bf038216f4027863280a304bc0284003804a00bc045824703aa092c4bf801900c2017c0a680990006015c0e6809300461b0c2138157092a209202bc1a500be008402b82151b6d015e00c806100be008472383e9015200242b082408007017c012802f01161cdc019824703aa092c00c806100ae37b4048850d0062120c20b807d00060c6452b8c2c80af0064030802f0116092c12381d5004a026402f8737029a02940378cc50226127c02b80a907d211ac234850d027e01b40aa405780ae0dda052c0430139026622c81b5012210dc078409183d2079c6a8800901510096017808b04960094065408b8116006c02f82148117006402f882904721dc2017c05f0032021c01782331051021e01f8059905208d43b8402f811604ec00c805f105208d4017865f00a61dc2017c05f105208d4010801900c20e8409d809102c2057c35880230c7201640f38db7005e03141e5802902fa069c081808708dd024602f8829046a0064026802881170c2c045808d81f600e4089408b811605a40b080910589022e09d801900c2017c045815d0632074c414408b861605dc034c3ad09a5018627d84f5013d00f608481fc800f03ec08880070225006606381c70386017c01e8061011a076400c823507ca01a427d8db701ce03bc0378e3f034101a604680b8803300f406381c3038e017c0468019038208dc0ec8061032a107c1f8849d023e13ec27f85e08033031c030805f011a0764045803d03a601a400c802080d306540e1817f0086047c71f841f07e208ec4f68068811b018401e80c7032a088c112808d02fe06e408f80fc811b00f4111822100c2075409e80ba80c300f40e981d5027a022c06381c7032a070c02f81cd037a023420f80610442088c08c809907e1018606381bd083e017c08681c3038e022c01e81d503a60734046813d032a02940e080d90126044c36b85f900c1029606381bd083e017c0e181c7011600f40ea81d3039a023409e8195046a08cc1f881050133127c412408d827a089411b823b047a07041a6806982ee023201ec09900be048c06381c7032a04340348183007a08bc414403d883e003c259856b0ada136c213859d13b227d419985bf007a28ca034c05f013203dc414822f0436017c091841f07c6370406381c31b6e38fc0c580688133017c04c84fb04350266052805f01ea026408581231b5203c2052c05f024603d420f8099014a042c06381cd001e18e44124099801e031c0ca805f024603d420f83f1093e0cd400f81c3021a0264096811f00c217e40894061998a1ac403080e501d204bc1718b3c825b031c0ca805f0246107c09683f08133031c0ca805f0246107c1f88099025b13ec27f872a8133031c0ca805f024603d420f83f1093a127c11382fd023e073408c812f01321ab40b38bc8823f127c6d4811281ef017c41480f70616017c091808b003e08c420f83e30b7e05dc01c8e3f13d903de07a800f00be048c07b41198216041207bc0c7032a107c19a830b01ee010c01c80d9104903de00f830b011638fc269811301f605da07ac05f105102463c689308117022c06381c70386017c048812f01ed022e06381c70386017c04880f700be))) (q (ReplayFast.packedGroup 6 0x5405280050dea35dc3338caf009600d42cb89970ec1012e00a80a5000a0b8444181df0ec100d605780b3001600c466b85c9006a0162024c119015e00a2022c8eb000b0054018800500261d74253803b1ae634843ad870916361cea01dc015094e0ec40774031808a00f2003c11905120302002c005025e001c0188067002a0464391826919862fea003c01500620464033847b000a05f4097872300a6173402e80550092129c6ed88510cd219544a880a70076159405883ef08b211a415680070d4221f201dc015000a04bc018847b00a6173402e80550092129c42880a70e46376c33486550cca1b5436e80670232012c16280fb02fa179c2f1830b089a00e46e786050076150c43e405d802a03941fa810510fd015600a88dd10f6129c4284053808a0012025c0150e4605bc0424045808e04ba018c015000a04bc39180450062012c2538053058a34840234053802a1c8c02584791bb6199436a8031000a05f409780e900ca01fc1788097016601742e68109011e0abc046830b024a014a025c03100930014043812e806300540228005025e03ec3918607051e025c018880911ba03a403281070bfd00c603f80311009011605780b3008a001409780fb001600a40b8810d0142117c1458002808b0054002812f02fa1c8c0228049011a0c2c09280090b9a012c15780b300a61aa46478d5700e9014e2f285e70b4a159464c404b8016007c09780fb02fa0304124800b003e006c1698071016602bc6f881dd08be0a2c04f81f30bb603c406b865e809300140978127011901160028cc3025d00ee2d5852902f5001600a804b1832208401e85cd00f20b5c0028055063a014c2d687bd08ea03440528ddb0fbe32d43328347016604243dc82af0512038c08a803b00920744022804f8b8a013a002c07b0096238c410803d0f7a034407c800b022a062401d807d000a007c027407d88ea0b346d5407b802a2084025803d00f20b5c2e68c19094e029423c8ddb0c32263c33287bb0b4a11442d380d1021232d43d087b9055e02cc259846f01c6215c4cd82cd121901e600a86f10d8e04ac4fd404b802a002c391804a802b01e400a80930152039c33286d501b201ec05a8cd3008d01ee00a80d9012602a403c80fb051e0e3c0648097006101e600a80bb00f602f403c80d880f7004c005812f0097012c00c8df080f30054054800b01fe35fc012806b0169017603680090101000603d809d0a06000464582a117b900a608c80288057094c16f806504fd00a60608019055e012200bc0fb0056044a00ac05d002a01e400b830d00f9005e00a805d00f2005c014830b00fb004c12980bf053e022a03cc04701c2156c048405d802a094c02e80d3018e01f428a405d8172031c18982530dd5005600a80d3002a02dc00a80370122002c0098b170116017405e8df113ee208400d801900ee0c0c03c405d862203ca019c0f9061e03f200ac01502320304129800b003237c405e805d00660c0401b40339be202f405982af04a6004c055809505c202bc28b8cd700e2165c2ec806305b62e5c2928099018e0c4401940ab85be019458d809991f202e204ac099012a023418580f280bb02ac06d805d018a39bc023405d8db202aa022c04500b904660228df8821f01140f4410d808a04da00dc045003500c6163803082171b8401840f381e600c2084c3f70061041e5f58030820b114c0184103878a00c2080c82f006103fe224803081fb227401840f7823600c207acd4b006103c60228aa281df1a9c01840ed808a32a2074c25b0061039e64b803081cb159c01840db808a224a06cc04511b5034e022876e8193011446940c7808a2442062c0450f4902f6022876c817701143db40b9808a1f3a05bc0450e7d02d602288788157011444740a9808a235a052c40d0061026e20c8030813301144094095808a1e2a049c0450eb1024602287728117011438640898b0e00c200ac0150026012c0978031008a09740448911012a205200ac0310026012c12e812f002a022600580470107007c037c3031849005602280150106223a00ac045064e00dc01c831113ee2cac068876c802700c40228013082e0fcc21280b509660abc00a81370b7216d40a18139011210a44fa846f025e01bc02340158062105c059401380620114208841911ae004c3b6803d0ede08744884013808a00c420c8411084a02d446b8dcb0d5a004c00a876f02521f3c312803c810f01d4023408597f609a2041c0950589020601c8e3e80fb1734023407b808a12b203cc4d7067101de093803880eb0b940904033820e00ca039c2e504e101be172877880db1e6c019406b8dfa00ca034c2e508650186172826680b70b9460b405985ca269a02bc2e51791015617287a880a70b945f1405185ca0322027c2e505050136172897680870b942d7403f840200ca01bc037006500f666e8032805f1a5c019402983fa00ca012c5d30065005e080803280230b9413a400d85ca09da004c3250065001e34d80748007000c0128031003e006402f8007082e104420c800909f613d40c0881300360522004c0190062001c20b8009002e003408e8241055e03fc09b400d80060044111805f0019005e0148003002208b4012800900be134c00b8c190b8a16e416189a6802f000c0088223045a002402f800d002d00a60018031000e) (q (ReplayFast.packedGroup 5 0x6c0248063004e0192002c00300ae0134006801100a205f426a85910b260014078400f802a00bc029805f0b9a099401f4007804e0052001c055000500160038004800704bc01e800b0006046409785ad0166003c0888115008201240278028802b002c00a802b0e261c5c00b870f000a00646f8871100461c1401b802100b5008e005801500561c4c04d8717002e1c3c00280191be21c446bb86650daa334c0184017801600d404d80150056010c01d80e5004a1024035805d0e09005600a80330016011c00b830b000a00646f8805b004500ce02380550e8601643bf401581f603040898039061600540238035006500563ba804700aa1d0c0168043005e004c3bf80150b9a039407b85a7016635943468369011214640864055808e0c9c00b403380120152015c117025e00ac01e8009006500ae08b812f007a00bc033877e800300ac000406784c20002019c0330001019613f800080bf0cf4000405d8216000202dc0f3000101662ad8000802b0054081800080ab040400040538a2a0002025cd150001011607a800080870ec400a4035894e0052017c253000100b61868000804f0b6c00040218622000200ec33b000100160018005055e00840a884971c8e398c01c81250039008606580771041001600a80010006002c39182531636001404180208047000458d80050ef6156c3a0400380060052010c0150e462fec134879f00ce19cc1628721166a005200ec0b3051216d4086401b80020054129872300dd00261818000800b01b4053849d005e002406f80ac800300543918001000a002c00f88eb0ec220342538065096e01fc44180970c0e1f040978e7d19c9000e39180268003005400182cd003603340028001101a23ac253876100ca24f2001c00b0006000400d802d0742001440681ef0dea00c42ef805900b61a4c03984d108520074061802301c6033c0b38043090605cc07582be803b00540028001003623ac1ef866919aa203406a805311cd006e00a8005000220344fb88e70226011407d80a51aee1f043348cd50ec2034416e892c8003000c0f78549002a001447580a5006a00044738cb5003a0a7400d4001801627dc2cf8df101aa0064000401b802a10b40258349196a007408782a3189d000e00a80050006239c02a88eb0042017c01a804b0569000e0058055106e37c402f801b000603b46e281e480ab005400580050062203402a88e708fe27dc2cf8df1014623ac03480190036000c0f280a5050e08dc0a04055800a23ac00a8005101a02946bb866919aa014e4748760806b005400280a5015e00d447389f70b3e03343b082511c2a266c06e8882806b) (ReplayFast.packedGroup 2 0xa800300620014000800f0012001c1718972800f005400580310002003c004802f005a012c003801d0026007c00680fb051a02bc03180291849003e0038003113600d40048044801b00bc001812f00c100060058015006200bc001800f0042173400082c5003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22071 : (runProg 6 (evenMask 217) (s22071,get4 s22071 0) p22071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h70 h76 h78 h87 h90 h94 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s22071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5372 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z6821,Z1110,Z1110⟩,⟨Z2057,Z7576,Z2057,Z2057⟩,Z3399⟩,⟨⟨(R u1 Z200 1),(R (R Z5668 u96 96) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1309 26),(R Z6961 u70 70),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7819,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3810⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5813 u120 120) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1518,(R (R Z7179 u16 16) u94 94),Z1518,Z1518⟩,(R u113 Z2557 113),(R (R Z4718 u120 120) u127 127)⟩,⟨⟨Z998,Z6454,Z998,Z998⟩,⟨Z1856,(R Z7384 u16 16),Z1856,Z1856⟩,Z2856,(R (R (R Z5053 u76 76) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5444 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1176 87),(R Z6853 u94 94),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R (R Z2100 u72 72) u112 112) u120 120),Z7647,(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R (R Z2100 u72 72) u112 112) u120 120)⟩,Z3506⟩,⟨⟨(R u87 Z343 87),(R Z5709 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1325 26),(R Z6979 u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u109 Z2327 109),Z3881⟩,⟨⟨Z752,Z5978,Z752,Z752⟩,⟨(R u87 Z1609 87),(R Z7257 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2650 u60 60),(R (R Z4947 u76 76) u112 112)⟩,⟨⟨Z1020,(R Z6719 u70 70),Z1020,Z1020⟩,⟨Z1882,Z7415,Z1882,Z1882⟩,(R u124 Z2986 124),(R Z5248 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5467 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1192 87),(R (R Z6892 u70 70) u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2205,Z7695,Z2205,Z2205⟩,Z3613⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5739 u120 120),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1399,(R Z7023 u70 70),Z1399,Z1399⟩,(R u49 Z2490 49),(R (R Z4106 u76 76) u120 120)⟩,⟨⟨Z883,(R (R Z6068 u70 70) u94 94),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7310 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2714 113),(R Z4996 u76 76)⟩,⟨⟨Z1038,(R Z6766 u16 16),Z1038,Z1038⟩,⟨Z1962,Z7447,Z1962,Z1962⟩,(R u124 Z3093 124),(R (R Z5276 u96 96) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R Z5499 u112 112) u120 120),Z139,Z139⟩,⟨(R u87 Z1228 87),(R (R Z6928 u16 16) u70 70),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2233 107),(R Z7776 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3722⟩,⟨⟨(R u107 Z551 107),(R (R Z5773 u96 96) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1448 124),Z7112,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u49 Z2525 49),(R Z4510 u127 127)⟩,⟨⟨(R u87 Z969 87),Z6312,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1779,(R Z7341 u16 16),Z1779,Z1779⟩,(R u126 Z2780 126),(R (R (R Z5020 u76 76) u96 96) u127 127)⟩,⟨⟨Z1093,(R Z6784 u94 94),Z1093,Z1093⟩,⟨Z2022,Z7480,Z2022,Z2022⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126),Z5318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5377 u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z6825,Z1114,Z1114⟩,⟨Z2061,(R Z7597 u94 94),Z2061,Z2061⟩,Z3460⟩,⟨⟨(R u65 Z233 65),(R Z5675 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1313 26),(R Z6965 u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2306 45),Z7837,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3817⟩,⟨⟨(R u109 Z663 109),(R Z5823 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1543 u14 14) u62 62),Z7192,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u49 Z2588 49),(R (R Z4927 u76 76) u96 96)⟩,⟨⟨Z1002,Z6474,Z1002,Z1002⟩,⟨Z1864,(R Z7389 u16 16),Z1864,Z1864⟩,(R Z2866 u64 64),(R Z5198 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5449 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1180 87),Z6858,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7656 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3524⟩,⟨⟨(R Z348 u72 72),(R (R Z5713 u96 96) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1362,(R (R Z6992 u70 70) u94 94),Z1362,Z1362⟩,(R u45 Z2334 45),Z3885⟩,⟨⟨Z772,(R Z5994 u94 94),Z772,Z772⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z7263 u94 94),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,(R u124 Z2663 124),(R Z4955 u76 76)⟩,⟨⟨Z1026,(R Z6725 u70 70),Z1026,Z1026⟩,⟨Z1887,Z7420,Z1887,Z1887⟩,(R u124 (R u107 Z3028 107) 124),(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5475,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1197 87),(R Z6898 u70 70),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2214 43),(R Z7701 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3619⟩,⟨⟨(R u65 Z446 65),(R Z5754 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z7060 u16 16),Z1411,Z1411⟩,(R u113 Z2507 113),(R Z4234 u112 112)⟩,⟨⟨(R Z930 u90 90),(R Z6136 u94 94),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1742,(R Z7321 u16 16),Z1742,Z1742⟩,Z2734,(R Z5003 u76 76)⟩,⟨⟨(R Z1063 u23 23),(R (R Z6770 u16 16) u94 94),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1972,(R Z7453 u94 94),Z1972,Z1972⟩,(R u124 Z3102 124),(R Z5281 u120 120)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5654,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1258 26),(R Z6934 u70 70),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2238 107),(R Z7780 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3760⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5779 u96 96) u112 112) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,(R Z7138 u94 94),Z1468,Z1468⟩,(R u49 Z2529 49),(R Z4538 u120 120)⟩,⟨⟨(R u87 Z980 87),Z6336,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1784,(R Z7351 u16 16),Z1784,Z1784⟩,(R Z2810 u23 23),(R (R Z5025 u76 76) u120 120)⟩,⟨⟨Z1098,Z6790,Z1098,Z1098⟩,⟨Z2043,Z7525,Z2043,Z2043⟩,(R Z3236 u64 64),(R Z5322 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5389 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R Z6839 u94 94),Z1128,Z1128⟩,⟨(R u8 Z2065 8),(R Z7601 u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z3488⟩,⟨⟨(R u8 Z250 8),(R Z5683 u120 120),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u26 Z1317 26),(R Z6969 u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u109 Z2319 109),Z3830⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R Z5831 u112 112) u127 127),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1576,Z7215,Z1576,Z1576⟩,(R u113 Z2612 113),(R Z4931 u76 76)⟩,⟨⟨Z1006,(R Z6578 u94 94),Z1006,Z1006⟩,⟨Z1874,Z7401,Z1874,Z1874⟩,(R u113 Z2934 113),Z5211⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5455,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1184 87),Z6871,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2176,Z7668,Z2176,Z2176⟩,Z3547⟩,⟨⟨(R u8 Z359 8),(R Z5720 u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1385,(R (R Z7003 u70 70) u94 94),Z1385,Z1385⟩,(R u45 (R u43 Z2395 43) 45),(R Z4064 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6012,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1636,(R Z7295 u16 16),Z1636,Z1636⟩,(R u124 Z2674 124),(R Z4960 u76 76)⟩,⟨⟨Z1030,(R Z6739 u94 94),Z1030,Z1030⟩,⟨(R u45 Z1892 45),Z7428,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3045 107),(R Z5264 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5484 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1215 8),(R (R Z6917 u16 16) u70 70),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2224 43),(R Z7735 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3635⟩,⟨⟨(R u26 Z475 26),(R (R Z5760 u96 96) u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1415 26),Z7076,(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u113 Z2512 113),(R Z4330 u96 96)⟩,⟨⟨(R Z934 u90 90),(R Z6256 u16 16),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1768,(R Z7328 u16 16),Z1768,Z1768⟩,(R Z2759 u62 62),(R (R Z5007 u76 76) u112 112)⟩,⟨⟨(R Z1068 u23 23),(R Z6774 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z7457 u94 94),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,(R u126 (R u109 Z3139 109) 126),(R Z5288 u120 120)⟩⟩,⟨⟨⟨Z183,(R Z5658 u112 112),Z183,Z183⟩,⟨Z1296,(R Z6939 u70 70),Z1296,Z1296⟩,⟨(R u43 Z2243 43),(R Z7788 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3764⟩,⟨⟨(R Z588 u16 16),(R Z5792 u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R Z7143 u94 94),Z1503,Z1503⟩,(R u113 Z2549 113),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z990,Z6384,Z990,Z990⟩,⟨(R u107 Z1819 107),(R Z7360 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2841,(R (R Z5032 u76 76) u120 120)⟩,⟨⟨Z1102,(R Z6797 u94 94),Z1102,Z1102⟩,⟨Z2048,(R Z7535 u94 94),Z2048,Z2048⟩,Z3320,(R Z5353 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5404 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z6849 u94 94),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u8 Z2069 8),Z7608,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z3498⟩,⟨⟨(R u8 Z309 8),(R (R Z5698 u112 112) u120 120),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1321 26),(R Z6975 u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u109 Z2323 109),Z3866⟩,⟨⟨(R Z747 u16 16),(R (R Z5859 u120 120) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,Z7240,Z1584,Z1584⟩,Z2628,(R Z4937 u76 76)⟩,⟨⟨Z1016,Z6606,Z1016,Z1016⟩,⟨Z1878,Z7408,Z1878,Z1878⟩,(R u126 (R u124 Z2973 124) 126),Z5216⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5463 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1188 87),(R (R Z6885 u16 16) u70 70),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2201,Z7678,Z2201,Z2201⟩,Z3589⟩,⟨⟨(R u8 Z366 8),Z5726,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1390,(R (R Z7007 u70 70) u94 94),Z1390,Z1390⟩,(R Z2457 u16 16),(R Z4086 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6052 u70 70),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7301 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2694 49),(R Z4991 u76 76)⟩,⟨⟨Z1034,(R Z6755 u94 94),Z1034,Z1034⟩,⟨(R u109 Z1930 109),(R Z7435 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u128 (R u124 Z3089 124) 128),(R Z5270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5493 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1219,(R (R (R Z6923 u16 16) u70 70) u94 94),Z1219,Z1219⟩,⟨(R u107 Z2228 107),Z7764,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3680⟩,⟨⟨Z512,(R (R Z5764 u96 96) u120 120),Z512,Z512⟩,⟨(R u26 Z1424 26),(R Z7098 u94 94),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u113 Z2518 113),(R Z4352 u112 112)⟩,⟨⟨(R Z959 u23 23),Z6298,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,(R Z7337 u16 16),Z1772,Z1772⟩,Z2770,(R (R Z5013 u76 76) u96 96)⟩,⟨⟨Z1076,Z6779,Z1076,Z1076⟩,⟨Z2017,Z7469,Z2017,Z2017⟩,(R u128 (R u126 Z3185 126) 128),(R (R Z5309 u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5664 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1304 u90 90),(R Z6943 u70 70),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2249 43),Z7797,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3793⟩,⟨⟨(R u45 Z634 45),(R Z5802 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),Z7160,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2553 113),(R Z4630 u112 112)⟩,⟨⟨Z994,Z6410,Z994,Z994⟩,⟨Z1837,(R (R Z7368 u16 16) u94 94),Z1837,Z1837⟩,Z2847,(R (R Z5043 u76 76) u120 120)⟩,⟨⟨Z1106,(R Z6809 u94 94),Z1106,Z1106⟩,⟨(R u8 Z2053 8),Z7558,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z3372,Z5364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5373 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,Z6822,Z1111,Z1111⟩,⟨(R u8 Z2058 8),Z7582,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z3432⟩,⟨⟨(R u1 Z206 1),(R (R Z5671 u96 96) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1310 26),(R (R Z6962 u70 70) u94 94),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2299 45),Z7828,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3811⟩,⟨⟨(R u109 Z657 109),Z5817,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1520 26),(R Z7186 u16 16),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2558 113),(R Z4922 u76 76)⟩,⟨⟨Z999,Z6456,Z999,Z999⟩,⟨Z1859,(R Z7385 u16 16),Z1859,Z1859⟩,Z2859,Z5193⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5445,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1177 87),(R Z6854 u94 94),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2101 u72 72) u112 112) u120 120),(R Z7653 u94 94),(R (R (R Z2101 u72 72) u112 112) u120 120),(R (R (R Z2101 u72 72) u112 112) u120 120)⟩,Z3517⟩,⟨⟨Z344,(R Z5710 u96 96),Z344,Z344⟩,⟨(R u26 Z1326 26),(R Z6980 u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R (R u109 Z2328 109) u110 110),Z3882⟩,⟨⟨Z755,Z5982,Z755,Z755⟩,⟨Z1610,(R Z7258 u94 94),Z1610,Z1610⟩,Z2651,(R (R Z4948 u76 76) u120 120)⟩,⟨⟨Z1021,(R (R Z6722 u70 70) u94 94),Z1021,Z1021⟩,⟨Z1884,Z7417,Z1884,Z1884⟩,(R u126 Z2989 126),Z5249⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5468 u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1193 87),(R Z6893 u70 70),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2206 u110 110),(R Z7697 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3614⟩,⟨⟨Z406,(R (R Z5743 u112 112) u120 120),Z406,Z406⟩,⟨Z1407,(R Z7024 u70 70),Z1407,Z1407⟩,(R u49 Z2495 49),(R (R Z4118 u76 76) u127 127)⟩,⟨⟨Z906,(R Z6088 u70 70),Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7314 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2718 113),(R (R Z4997 u76 76) u112 112)⟩,⟨⟨Z1039,(R Z6767 u16 16),Z1039,Z1039⟩,⟨Z1964,Z7448,Z1964,Z1964⟩,(R u128 (R u124 Z3095 124) 128),Z5277⟩⟩,⟨⟨⟨Z141,(R (R Z5502 u112 112) u127 127),Z141,Z141⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z6929 u16 16) u70 70),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u107 Z2234 107),(R Z7777 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3756⟩,⟨⟨(R u107 Z554 107),(R (R Z5774 u96 96) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z7119 u94 94),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,(R u49 Z2526 49),(R Z4514 u96 96)⟩,⟨⟨Z970,(R Z6314 u94 94),Z970,Z970⟩,⟨Z1780,(R Z7343 u16 16),Z1780,Z1780⟩,(R Z2783 u120 120),(R Z5022 u76 76)⟩,⟨⟨Z1095,Z6786,Z1095,Z1095⟩,⟨Z2025,Z7484,Z2025,Z2025⟩,(R Z3232 u64 64),Z5319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5378 u96 96) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z6830 u94 94),Z1115,Z1115⟩,⟨(R u8 Z2062 8),(R Z7598 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z3464⟩,⟨⟨(R u65 Z237 65),(R Z5679 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1314 26),(R Z6966 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2309 45),Z7838,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3825⟩,⟨⟨(R u109 Z664 109),(R Z5824 u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R Z7193 u94 94),Z1572,Z1572⟩,(R u113 Z2602 113),(R Z4928 u76 76)⟩,⟨⟨Z1003,Z6476,Z1003,Z1003⟩,⟨Z1866,(R Z7392 u16 16),Z1866,Z1866⟩,Z2893,Z5200⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5450 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1181 87),Z6863,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7658 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3525⟩,⟨⟨(R u8 Z354 8),(R (R Z5716 u96 96) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1365,(R Z6997 u70 70),Z1365,Z1365⟩,(R u45 (R u43 Z2383 43) 45),Z3886⟩,⟨⟨Z773,(R Z5996 u94 94),Z773,Z773⟩,⟨Z1626,Z7266,Z1626,Z1626⟩,Z2664,(R (R Z4956 u76 76) u96 96)⟩,⟨⟨Z1027,(R Z6727 u70 70),Z1027,Z1027⟩,⟨Z1888,Z7424,Z1888,Z1888⟩,(R u124 (R u107 Z3033 107) 124),(R Z5258 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5476 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1199 87),(R Z6904 u70 70),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2221 43),(R Z7703 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3620⟩,⟨⟨(R u65 Z449 65),(R Z5755 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z7062 u16 16),Z1412,Z1412⟩,(R u113 Z2508 113),(R Z4250 u127 127)⟩,⟨⟨(R Z931 u90 90),Z6182,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1754,(R (R Z7323 u16 16) u94 94),Z1754,Z1754⟩,Z2750,(R Z5004 u76 76)⟩,⟨⟨(R Z1064 u23 23),(R Z6771 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1975,(R Z7454 u94 94),Z1975,Z1975⟩,Z3105,(R Z5284 u127 127)⟩⟩,⟨⟨⟨Z161,Z5655,Z161,Z161⟩,⟨(R u26 Z1261 26),(R Z6936 u70 70),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u107 Z2239 107),(R Z7782 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3761⟩,⟨⟨Z579,(R (R (R Z5782 u96 96) u112 112) u127 127),Z579,Z579⟩,⟨Z1471,(R Z7139 u94 94),Z1471,Z1471⟩,(R u49 Z2530 49),(R Z4550 u127 127)⟩,⟨⟨(R u87 Z981 87),Z6344,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1789 43),(R (R Z7353 u16 16) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2829 87),(R (R Z5028 u76 76) u127 127)⟩,⟨⟨Z1099,Z6791,Z1099,Z1099⟩,⟨Z2044,Z7526,Z2044,Z2044⟩,Z3237,(R Z5323 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5392 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z6842,Z1134,Z1134⟩,⟨Z2066,(R Z7602 u94 94),Z2066,Z2066⟩,Z3489⟩,⟨⟨(R u8 Z263 8),(R Z5686 u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1318 26),(R Z6972 u70 70),(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u109 Z2320 109),Z3831⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R Z5843 u112 112) u120 120),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1578,(R Z7218 u94 94),Z1578,Z1578⟩,(R u113 Z2613 113),(R (R Z4932 u76 76) u112 112)⟩,⟨⟨Z1007,(R Z6586 u94 94),Z1007,Z1007⟩,⟨Z1875,(R Z7402 u94 94),Z1875,Z1875⟩,(R u113 Z2937 113),(R Z5212 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5456,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1185 87),Z6872,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2177,Z7673,Z2177,Z2177⟩,Z3572⟩,⟨⟨(R u8 Z360 8),(R Z5721 u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1387,(R (R Z7004 u70 70) u94 94),Z1387,Z1387⟩,(R u109 (R u107 Z2419 107) 109),(R Z4074 u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6042 u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1646 u16 16),(R Z7296 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R Z2677 u120 120),(R (R Z4961 u76 76) u112 112)⟩,⟨⟨Z1031,Z6740,Z1031,Z1031⟩,⟨(R u109 Z1918 109),Z7429,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u128 (R u124 Z3079 124) 128),(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5487 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,(R (R Z6919 u16 16) u70 70),Z1216,Z1216⟩,⟨(R u43 Z2225 43),(R Z7736 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3639⟩,⟨⟨(R u78 Z492 78),(R Z5761 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1416 26),Z7078,(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2514 113),(R Z4332 u96 96)⟩,⟨⟨Z936,(R Z6270 u16 16),Z936,Z936⟩,⟨Z1769,(R Z7333 u16 16),Z1769,Z1769⟩,(R Z2760 u62 62),(R (R Z5008 u76 76) u120 120)⟩,⟨⟨(R u87 Z1070 87),(R Z6775 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7458 u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u126 (R u109 Z3141 109) 126),(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5659 u120 120),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1299,(R Z6940 u70 70),Z1299,Z1299⟩,⟨(R u43 Z2244 43),(R Z7789 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3767⟩,⟨⟨(R Z590 u16 16),(R Z5797 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1509,Z7146,Z1509,Z1509⟩,(R u113 Z2550 113),(R (R Z4574 u96 96) u120 120)⟩,⟨⟨Z991,Z6402,Z991,Z991⟩,⟨(R u107 Z1827 107),(R (R Z7362 u16 16) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2843,(R (R Z5035 u76 76) u127 127)⟩,⟨⟨Z1103,Z6800,Z1103,Z1103⟩,⟨Z2049,(R Z7536 u94 94),Z2049,Z2049⟩,Z3322,(R Z5358 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5408 u112 112) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z6850 u94 94),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2076,Z7619,Z2076,Z2076⟩,Z3500⟩,⟨⟨(R u87 Z340 87),(R (R Z5701 u112 112) u127 127),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1322 26),(R Z6976 u70 70),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u109 Z2324 109),Z3868⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5865 u112 112) u120 120) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,Z7246,Z1585,Z1585⟩,Z2640,(R Z4940 u76 76)⟩,⟨⟨Z1017,Z6608,Z1017,Z1017⟩,⟨Z1879,Z7411,Z1879,Z1879⟩,(R u124 Z2975 124),(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5464 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1189 87),(R Z6886 u70 70),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2202 u110 110),Z7679,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3591⟩,⟨⟨(R u8 Z369 8),(R Z5728 u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1394,(R Z7010 u70 70),Z1394,Z1394⟩,(R (R Z2458 u16 16) u64 64),(R Z4090 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6054 u70 70),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7302 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2708 113),(R (R Z4992 u76 76) u96 96)⟩,⟨⟨Z1035,Z6758,Z1035,Z1035⟩,⟨(R u109 Z1931 109),Z7436,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u124 Z3090 124) 128),(R Z5271 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5494 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1220 8),(R (R Z6924 u16 16) u70 70),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2229 107),(R Z7769 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3684⟩,⟨⟨(R u43 Z519 43),(R (R Z5767 u96 96) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1425 26),Z7101,(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u113 Z2521 113),Z4470⟩,⟨⟨(R Z962 u23 23),Z6302,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1773,(R Z7338 u16 16),Z1773,Z1773⟩,(R u126 Z2777 126),(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z1077,Z6781,Z1077,Z1077⟩,⟨Z2018,Z7474,Z2018,Z2018⟩,(R u128 (R u126 Z3186 126) 128),Z5315⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z5665 u96 96),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1305 u90 90),(R (R Z6950 u70 70) u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2251 43),Z7798,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3795⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5803 u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),(R Z7173 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2554 113),(R Z4674 u112 112)⟩,⟨⟨Z995,(R Z6414 u94 94),Z995,Z995⟩,⟨Z1849,(R Z7371 u16 16),Z1849,Z1849⟩,Z2850,(R (R Z5046 u76 76) u127 127)⟩,⟨⟨Z1107,Z6812,Z1107,Z1107⟩,⟨Z2054,(R Z7569 u94 94),Z2054,Z2054⟩,Z3375,Z5366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5375 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,Z6823,Z1112,Z1112⟩,⟨(R u8 Z2059 8),Z7584,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z3433⟩,⟨⟨(R u65 Z231 65),Z5673,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1311 26),(R Z6963 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2300 45),Z7833,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3813⟩,⟨⟨(R u109 Z659 109),(R Z5818 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1521,Z7189,Z1521,Z1521⟩,(R u49 Z2576 49),(R Z4925 u76 76)⟩,⟨⟨Z1000,(R Z6458 u94 94),Z1000,Z1000⟩,⟨Z1862,(R Z7386 u16 16),Z1862,Z1862⟩,(R Z2864 u64 64),Z5196⟩⟩,⟨⟨⟨Z35,Z5447,Z35,Z35⟩,⟨(R u87 Z1178 87),Z6856,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7654 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3519⟩,⟨⟨(R u87 Z345 87),(R Z5711 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1327 26),(R (R Z6983 u70 70) u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2330 45),Z3883⟩,⟨⟨Z756,Z5984,Z756,Z756⟩,⟨(R u87 Z1612 87),(R Z7260 u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R Z2652 u60 60),(R (R Z4951 u76 76) u127 127)⟩,⟨⟨Z1022,(R Z6723 u70 70),Z1022,Z1022⟩,⟨Z1885,Z7418,Z1885,Z1885⟩,Z2999,Z5250⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5469 u96 96) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1194 87),(R Z6895 u70 70),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2212 43),(R Z7698 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3616⟩,⟨⟨(R u65 Z434 65),(R (R Z5746 u112 112) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R Z7025 u70 70),Z1408,Z1408⟩,(R u49 Z2505 49),Z4210⟩,⟨⟨Z921,Z6118,Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7315 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2719 113),(R (R Z4998 u76 76) u120 120)⟩,⟨⟨Z1040,(R Z6768 u16 16),Z1040,Z1040⟩,⟨Z1965,Z7449,Z1965,Z1965⟩,(R u128 (R u124 Z3096 124) 128),Z5279⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5505 u120 120) u127 127),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1254,(R (R Z6930 u16 16) u70 70),Z1254,Z1254⟩,⟨(R u107 Z2235 107),(R Z7778 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3758⟩,⟨⟨(R u107 Z556 107),(R (R Z5775 u96 96) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z7122,Z1466,Z1466⟩,(R u49 Z2527 49),Z4526⟩,⟨⟨Z971,(R Z6316 u94 94),Z971,Z971⟩,⟨Z1781,(R (R Z7344 u16 16) u94 94),Z1781,Z1781⟩,Z2787,(R Z5023 u76 76)⟩,⟨⟨Z1096,Z6787,Z1096,Z1096⟩,⟨Z2026,(R Z7492 u94 94),Z2026,Z2026⟩,(R Z3234 u64 64),Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5381 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,Z6833,Z1122,Z1122⟩,⟨Z2063,(R Z7599 u94 94),Z2063,Z2063⟩,Z3465⟩,⟨⟨(R u65 Z239 65),Z5681,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1315 26),(R Z6967 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2310 45),Z7843,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3826⟩,⟨⟨(R u78 Z698 78),(R Z5827 u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1573,Z7194,Z1573,Z1573⟩,(R u113 Z2604 113),(R Z4929 u76 76)⟩,⟨⟨Z1004,(R Z6500 u94 94),Z1004,Z1004⟩,⟨Z1867,Z7398,Z1867,Z1867⟩,(R u113 Z2928 113),(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5453 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1182 87),Z6869,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2155,Z7661,Z2155,Z2155⟩,Z3545⟩,⟨⟨(R u8 Z356 8),Z5718,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1371,(R (R Z7001 u70 70) u94 94),Z1371,Z1371⟩,(R u45 (R u43 Z2393 43) 45),(R Z4054 u76 76)⟩,⟨⟨Z776,Z6006,Z776,Z776⟩,⟨Z1627,(R Z7293 u16 16),Z1627,Z1627⟩,(R u124 Z2668 124),(R Z4957 u76 76)⟩,⟨⟨Z1028,(R Z6732 u16 16),Z1028,Z1028⟩,⟨Z1889,(R Z7425 u94 94),Z1889,Z1889⟩,(R u124 (R u107 Z3035 107) 124),Z5259⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5480 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1200 87),(R Z6905 u70 70),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2222 43),Z7708,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3632⟩,⟨⟨Z459,(R (R Z5756 u96 96) u112 112),Z459,Z459⟩,⟨Z1413,Z7069,Z1413,Z1413⟩,(R u113 Z2510 113),Z4254⟩,⟨⟨Z932,(R Z6246 u16 16),Z932,Z932⟩,⟨Z1755,(R Z7324 u16 16),Z1755,Z1755⟩,(R Z2755 u62 62),(R Z5005 u76 76)⟩,⟨⟨(R Z1065 u23 23),(R Z6772 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1981,(R Z7455 u94 94),Z1981,Z1981⟩,(R u45 Z3121 45),Z5286⟩⟩,⟨⟨⟨Z165,Z5656,Z165,Z165⟩,⟨Z1292,(R (R Z6937 u70 70) u94 94),Z1292,Z1292⟩,⟨(R u107 Z2240 107),(R Z7783 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3762⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5785 u96 96) u120 120) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,(R Z7140 u94 94),Z1477,Z1477⟩,(R u49 Z2531 49),(R Z4554 u96 96)⟩,⟨⟨Z986,Z6356,Z986,Z986⟩,⟨(R u107 Z1815 107),(R Z7354 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2832 87),(R Z5030 u76 76)⟩,⟨⟨Z1100,Z6794,Z1100,Z1100⟩,⟨Z2046,(R Z7532 u94 94),Z2046,Z2046⟩,Z3318,(R Z5326 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5396 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z6843,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u8 Z2067 8),(R Z7603 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z3491⟩,⟨⟨(R Z272 u14 14),(R Z5688 u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1319 26),(R (R Z6973 u70 70) u94 94),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u109 Z2321 109),Z3854⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R Z5846 u112 112) u127 127),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1579,(R Z7229 u94 94),Z1579,Z1579⟩,(R u113 Z2617 113),(R (R Z4933 u76 76) u120 120)⟩,⟨⟨Z1008,(R Z6588 u94 94),Z1008,Z1008⟩,⟨Z1876,Z7405,Z1876,Z1876⟩,Z2942,Z5213⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5458,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1186 87),Z6874,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2178,Z7674,Z2178,Z2178⟩,Z3575⟩,⟨⟨(R u8 Z363 8),(R Z5724 u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1388,(R (R Z7005 u70 70) u94 94),Z1388,Z1388⟩,(R u109 (R u107 Z2421 107) 109),(R Z4078 u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6044 u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1647 u64 64),(R Z7297 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u49 Z2682 49),(R (R Z4962 u76 76) u120 120)⟩,⟨⟨Z1032,Z6742,Z1032,Z1032⟩,⟨(R u109 Z1924 109),Z7430,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u128 (R u124 Z3083 124) 128),(R Z5268 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1217 8),(R (R Z6920 u16 16) u70 70),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u107 Z2226 107),(R Z7737 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3654⟩,⟨⟨(R u78 Z503 78),(R Z5762 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(R Z7086 u94 94),Z1419,Z1419⟩,(R u113 Z2515 113),Z4338⟩,⟨⟨(R Z957 u23 23),(R Z6272 u16 16),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1770,(R (R Z7334 u16 16) u94 94),Z1770,Z1770⟩,(R u126 Z2768 126),(R (R Z5011 u76 76) u127 127)⟩,⟨⟨(R u87 Z1071 87),(R Z6776 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7459 u94 94),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R u109 Z3150 109),(R Z5299 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5662 u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),(R Z6941 u70 70),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2246 43),(R Z7791 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3769⟩,⟨⟨(R Z591 u16 16),(R Z5798 u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1510,Z7158,Z1510,Z1510⟩,(R u113 Z2551 113),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨Z992,Z6404,Z992,Z992⟩,⟨(R u107 Z1828 107),(R (R Z7364 u16 16) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2844,(R (R Z5037 u76 76) u112 112)⟩,⟨⟨Z1104,Z6801,Z1104,Z1104⟩,⟨Z2051,Z7552,Z2051,Z2051⟩,Z3328,(R Z5362 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5414 u120 120) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z6851 u94 94),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7643 u94 94),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3501⟩,⟨⟨Z341,(R (R Z5704 u120 120) u127 127),Z341,Z341⟩,⟨(R u26 Z1323 26),(R Z6977 u70 70),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u109 Z2325 109),Z3875⟩,⟨⟨(R Z749 u16 16),Z5972,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,(R Z7248 u94 94),Z1588,Z1588⟩,Z2647,(R Z4941 u76 76)⟩,⟨⟨Z1018,(R Z6713 u70 70),Z1018,Z1018⟩,⟨Z1880,Z7413,Z1880,Z1880⟩,(R u126 (R u124 Z2983 124) 126),(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5465 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),(R Z6888 u70 70),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2203 u110 110),Z7682,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3595⟩,⟨⟨(R u8 Z372 8),(R Z5733 u112 112),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1395,(R Z7016 u70 70),Z1395,Z1395⟩,(R (R Z2459 u16 16) u64 64),(R Z4098 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6056 u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7305 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2712 113),(R Z4993 u76 76)⟩,⟨⟨Z1036,(R Z6764 u16 16),Z1036,Z1036⟩,⟨Z1939,Z7442,Z1939,Z1939⟩,(R u128 (R u124 Z3091 124) 128),(R (R Z5272 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5495 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1221 8),(R (R Z6926 u16 16) u70 70),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2230 107),(R Z7771 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3707⟩,⟨⟨(R u43 Z522 43),(R (R Z5769 u96 96) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1427 26),(R Z7109 u94 94),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u49 Z2523 49),(R Z4474 u96 96)⟩,⟨⟨(R u87 Z967 87),Z6304,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1774,(R Z7339 u16 16),Z1774,Z1774⟩,(R u126 Z2778 126),(R (R (R Z5016 u76 76) u96 96) u112 112)⟩,⟨⟨(R u87 Z1082 87),Z6782,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,Z7475,Z2020,Z2020⟩,(R u126 Z3189 126),Z5316⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z5666 u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1306,(R Z6953 u70 70),Z1306,Z1306⟩,⟨(R u107 Z2270 107),Z7803,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3799⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5807 u112 112) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),(R Z7177 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2555 113),(R Z4678 u120 120)⟩,⟨⟨Z996,(R Z6416 u94 94),Z996,Z996⟩,⟨Z1850,(R Z7377 u16 16),Z1850,Z1850⟩,Z2852,(R (R (R Z5047 u76 76) u112 112) u120 120)⟩,⟨⟨Z1108,Z6819,Z1108,Z1108⟩,⟨Z2055,Z7571,Z2055,Z2055⟩,Z3378,(R Z5368 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5376 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z6824,Z1113,Z1113⟩,⟨Z2060,(R Z7588 u94 94),Z2060,Z2060⟩,Z3434⟩,⟨⟨(R u65 Z232 65),Z5674,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1312 26),(R Z6964 u70 70),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2301 45),Z7834,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3816⟩,⟨⟨(R u109 Z660 109),(R Z5819 u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1530 26),Z7191,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2579 49),(R Z4926 u76 76)⟩,⟨⟨Z1001,(R Z6460 u94 94),Z1001,Z1001⟩,⟨Z1863,(R Z7388 u16 16),Z1863,Z1863⟩,(R Z2865 u64 64),Z5197⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1179 87),Z6857,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7655 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3521⟩,⟨⟨(R u87 Z346 87),(R (R Z5712 u96 96) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1360,(R Z6986 u70 70),Z1360,Z1360⟩,(R u45 Z2331 45),Z3884⟩,⟨⟨Z758,Z5992,Z758,Z758⟩,⟨(R u87 Z1615 87),(R Z7261 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u124 Z2662 124),(R Z4954 u76 76)⟩,⟨⟨Z1024,(R Z6724 u70 70),Z1024,Z1024⟩,⟨Z1886,Z7419,Z1886,Z1886⟩,(R u43 Z3018 43),(R Z5254 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5472 u96 96) u127 127),Z88,Z88⟩,⟨(R u87 Z1196 87),(R Z6897 u70 70),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2213 43),(R Z7700 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3618⟩,⟨⟨(R u65 Z440 65),(R (R Z5749 u120 120) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z7056 u16 16),Z1410,Z1410⟩,(R u113 Z2506 113),(R Z4214 u96 96)⟩,⟨⟨Z922,(R Z6134 u94 94),Z922,Z922⟩,⟨Z1731,(R Z7320 u16 16),Z1731,Z1731⟩,(R u113 Z2726 113),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z1042,(R Z6769 u16 16),Z1042,Z1042⟩,⟨Z1970,Z7451,Z1970,Z1970⟩,(R u124 Z3098 124),(R Z5280 u112 112)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5653 u96 96),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1255 26),(R Z6933 u70 70),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2237 107),(R Z7779 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3759⟩,⟨⟨(R u107 Z557 107),(R (R Z5778 u96 96) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,(R Z7128 u94 94),Z1467,Z1467⟩,(R u49 Z2528 49),(R Z4534 u112 112)⟩,⟨⟨(R u87 Z979 87),Z6332,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1782,(R Z7345 u16 16),Z1782,Z1782⟩,Z2795,(R (R Z5024 u76 76) u112 112)⟩,⟨⟨Z1097,Z6788,Z1097,Z1097⟩,⟨Z2032,Z7507,Z2032,Z2032⟩,(R Z3235 u64 64),Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5385 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,Z6837,Z1125,Z1125⟩,⟨(R u8 Z2064 8),(R Z7600 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z3467⟩,⟨⟨(R Z244 u70 70),(R Z5682 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1316 26),(R Z6968 u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u45 Z2311 45),Z3829⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z5828 u112 112) u120 120),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1575,Z7200,Z1575,Z1575⟩,(R u113 Z2605 113),(R Z4930 u76 76)⟩,⟨⟨Z1005,Z6528,Z1005,Z1005⟩,⟨Z1870,Z7399,Z1870,Z1870⟩,(R u113 Z2930 113),Z5210⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5454 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1183 87),Z6870,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2175,Z7667,Z2175,Z2175⟩,Z3546⟩,⟨⟨(R u8 Z357 8),Z5719,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1383,(R (R Z7002 u70 70) u94 94),Z1383,Z1383⟩,(R u45 (R u43 Z2394 43) 45),(R Z4062 u76 76)⟩,⟨⟨(R (R (R (R Z828 u72 72) u76 76) u96 96) u112 112),Z6008,(R (R (R (R Z828 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z828 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1630,(R Z7294 u16 16),Z1630,Z1630⟩,(R u124 Z2669 124),(R Z4959 u76 76)⟩,⟨⟨Z1029,Z6736,Z1029,Z1029⟩,⟨Z1890,Z7427,Z1890,Z1890⟩,(R u107 Z3041 107),(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5482,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R (R Z6908 u70 70) u94 94),Z1201,Z1201⟩,⟨(R u43 Z2223 43),(R Z7734 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3633⟩,⟨⟨(R u26 Z469 26),(R (R Z5757 u96 96) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1414 26),(R Z7073 u94 94),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2511 113),Z4256⟩,⟨⟨(R Z933 u90 90),(R Z6248 u16 16),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,(R Z7326 u16 16),Z1756,Z1756⟩,(R Z2756 u62 62),(R Z5006 u76 76)⟩,⟨⟨Z1067,(R Z6773 u16 16),Z1067,Z1067⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z7456 u94 94),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R u126 (R u109 Z3137 109) 126),(R Z5287 u112 112)⟩⟩,⟨⟨⟨Z177,Z5657,Z177,Z177⟩,⟨Z1293,(R Z6938 u70 70),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R Z7787 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3763⟩,⟨⟨(R Z587 u16 16),(R Z5791 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1489,(R Z7141 u94 94),Z1489,Z1489⟩,(R u49 Z2532 49),(R Z4566 u96 96)⟩,⟨⟨Z989,Z6364,Z989,Z989⟩,⟨(R u107 Z1818 107),(R Z7356 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2834 u120 120) u127 127),(R (R Z5031 u76 76) u112 112)⟩,⟨⟨Z1101,Z6796,Z1101,Z1101⟩,⟨Z2047,(R Z7534 u94 94),Z2047,Z2047⟩,Z3319,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5398 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u94 94),(R Z6848 u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u8 Z2068 8),Z7607,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z3496⟩,⟨⟨Z300,(R Z5694 u120 120),Z300,Z300⟩,⟨(R u26 Z1320 26),(R Z6974 u70 70),(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u109 Z2322 109),Z3861⟩,⟨⟨Z724,(R (R Z5853 u112 112) u120 120),Z724,Z724⟩,⟨Z1582,(R Z7239 u94 94),Z1582,Z1582⟩,Z2626,(R (R Z4936 u76 76) u127 127)⟩,⟨⟨Z1009,(R Z6596 u94 94),Z1009,Z1009⟩,⟨Z1877,Z7406,Z1877,Z1877⟩,Z2946,Z5214⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5459 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1187 87),Z6875,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2196,Z7675,Z2196,Z2196⟩,Z3578⟩,⟨⟨(R u8 Z365 8),Z5725,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1389,(R (R Z7006 u70 70) u94 94),Z1389,Z1389⟩,(R Z2456 u64 64),(R (R Z4082 u76 76) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6050 u70 70),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7298 u16 16) u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2688 49),(R (R Z4965 u76 76) u127 127)⟩,⟨⟨Z1033,(R Z6748 u16 16),Z1033,Z1033⟩,⟨(R u109 Z1925 109),Z7434,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u128 (R u124 Z3085 124) 128),(R Z5269 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5489 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1218 8),(R (R Z6922 u16 16) u70 70),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2227 107),(R Z7739 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3672⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5763 u96 96) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1421,Z7089,Z1421,Z1421⟩,(R u113 Z2517 113),(R Z4350 u112 112)⟩,⟨⟨(R Z958 u23 23),Z6296,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1771,(R Z7335 u16 16),Z1771,Z1771⟩,(R u126 Z2769 126),(R (R Z5012 u76 76) u96 96)⟩,⟨⟨(R u87 Z1072 87),(R Z6777 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1996,Z7468,Z1996,Z1996⟩,(R u109 Z3151 109),(R (R Z5303 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5663 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1302 u90 90),(R Z6942 u70 70),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2247 43),(R Z7792 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3774⟩,⟨⟨Z618,(R Z5801 u127 127),Z618,Z618⟩,⟨(R Z1513 u94 94),Z7159,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2552 113),(R Z4618 u127 127)⟩,⟨⟨Z993,Z6406,Z993,Z993⟩,⟨(R u107 Z1830 107),(R (R Z7366 u16 16) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2846,(R (R Z5038 u76 76) u120 120)⟩,⟨⟨Z1105,Z6803,Z1105,Z1105⟩,⟨Z2052,Z7557,Z2052,Z2052⟩,Z3357,(R Z5363 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1175 87),(R Z6852 u94 94),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R (R Z2099 u72 72) u112 112) u120 120),Z7646,(R (R (R Z2099 u72 72) u112 112) u120 120),(R (R (R Z2099 u72 72) u112 112) u120 120)⟩,Z3505⟩,⟨⟨(R u87 Z342 87),(R Z5708 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1324 26),(R Z6978 u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u109 Z2326 109),Z3880⟩,⟨⟨Z751,Z5976,Z751,Z751⟩,⟨Z1591,Z7255,Z1591,Z1591⟩,(R Z2649 u60 60),(R (R Z4942 u76 76) u96 96)⟩,⟨⟨Z1019,(R (R Z6715 u16 16) u70 70),Z1019,Z1019⟩,⟨Z1881,(R Z7414 u94 94),Z1881,Z1881⟩,(R u126 (R u124 Z2984 124) 126),Z5247⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5466 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1191 87),(R Z6889 u70 70),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2204 u110 110),(R Z7688 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3599⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5738 u112 112),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1398,(R Z7022 u70 70),Z1398,Z1398⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4102 u76 76) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6066 u70 70) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7308 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2713 113),(R Z4994 u76 76)⟩,⟨⟨Z1037,(R Z6765 u16 16),Z1037,Z1037⟩,⟨Z1943,(R Z7444 u94 94),Z1943,Z1943⟩,(R u124 Z3092 124),(R (R Z5273 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5498 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1223 u23 23),(R (R Z6927 u16 16) u70 70),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2232 107),(R Z7772 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3708⟩,⟨⟨(R u43 Z531 43),(R (R Z5770 u96 96) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,Z7110,Z1430,Z1430⟩,(R u49 Z2524 49),(R Z4494 u112 112)⟩,⟨⟨(R u87 Z968 87),Z6308,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1778,(R Z7340 u16 16),Z1778,Z1778⟩,Z2779,(R (R (R Z5017 u76 76) u96 96) u120 120)⟩,⟨⟨(R u87 Z1083 87),Z6783,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,Z7479,Z2021,Z2021⟩,(R u128 (R u126 Z3195 126) 128),(R Z5317 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5667 u96 96) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1308 26),(R Z6959 u70 70),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7810,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3800⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5810 u112 112) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R Z7178 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2556 113),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨Z997,Z6442,Z997,Z997⟩,⟨Z1853,(R Z7383 u16 16),Z1853,Z1853⟩,Z2853,(R (R (R Z5050 u76 76) u112 112) u127 127)⟩,⟨⟨Z1109,(R Z6820 u94 94),Z1109,Z1109⟩,⟨(R u8 Z2056 8),Z7574,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z3392,(R Z5369 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22071 ok22071)
