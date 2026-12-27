import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s36920 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 138548666662936) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 139651802185806) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735783) (lf 103366441533496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84122371432581) (lf 1134999476013858856) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228177935) (lf 14227767324) (lf 4228177935) (lf 4228177935)) (node (lf 974937) (lf 6936642381429482881036) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 114361826410556) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956873) (lf 7084234350616960499728) (lf 9731956873) (lf 9731956873)) (node (lf 136901614182553) (lf 8265069173412979130398) (lf 136901614182553) (lf 136901614182553)) (node (lf 193520556802128) (lf 93468420816916) (lf 193520556802128) (lf 193520556802128)) (lf 1720444884832075838)) (node (node (lf 10671579283) (lf 9371954874934276915216) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028280) (lf 9371873825534146887724) (lf 175926223028280) (lf 175926223028280)) (node (lf 136905372803303) (lf 7674674287159932289060) (lf 136905372803303) (lf 136905372803303)) (lf 3424585))) (node (node (node (lf 1089541) (lf 954852741401444376) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 9372062965723380514840) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 9298167932724164952142) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171728) (lf 1540156) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9597722763) (lf 1144008874291871788) (lf 9597722763) (lf 9597722763)) (node (lf 7852154917) (lf 1117015860944044060) (lf 7852154917) (lf 7852154917)) (node (lf 8120901717) (lf 129751768203276) (lf 8120901717) (lf 8120901717)) (lf 136905641238713)) (node (node (lf 1946329107) (lf 1134986279256293392) (lf 1946329107) (lf 1946329107)) (node (lf 12819259547) (lf 9372080983420424912926) (lf 12819259547) (lf 12819259547)) (node (lf 1990891) (lf 7010564470111323176980) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 10551816850382935736334) (lf 1080947480969052184) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 117111478853765) (lf 7600959383852160712768) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579048063176) (lf 101166210285606) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1335324) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 927833887449874460) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 78074452492296) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 134156257230956) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743115) (lf 13423370312) (lf 95117487743115) (lf 95117487743115)) (node (lf 7986470969) (lf 9371702681051725103134) (lf 7986470969) (lf 7986470969)) (node (lf 14564270233) (lf 81373390077966) (lf 14564270233) (lf 14564270233)) (lf 16980599019)) (node (node (lf 253975) (lf 7379472327789397770256) (lf 253975) (lf 253975)) (node (lf 68723839311917) (lf 8265096200508301541416) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 15101075609) (lf 92369177608216) (lf 15101075609) (lf 15101075609)) (node (lf 15503777927) (lf 9371873836529263165504) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787)) (lf 3539313))) (node (node (node (lf 13745036271623) (lf 878307491057238046) (lf 13745036271623) (lf 13745036271623)) (node (lf 130303739125901) (lf 12885426204) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898621072) (lf 127552476479496) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104933028069) (lf 7674692312553558081592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 711647915559436422) (lf 1117009268907638868) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825541145) (lf 9150449838557864919070) (lf 3825541145) (lf 3825541145)) (node (lf 137453719077018) (lf 9002866869972572291086) (lf 137453719077018) (lf 137453719077018)) (lf 139105067245805)) (node (node (lf 101715094462613) (lf 9371810759746200797200) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 109962706092076) (lf 8523358271) (lf 8523358271)) (node (lf 16577847527) (lf 103365099356196) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 3020234789) (lf 105563317338136) (lf 3020234789) (lf 3020234789)) (node (lf 128106595147913) (lf 113263120072776) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399416036) (lf 97867943788586) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 1080971122617221136) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 8265096191712208519192) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920481182758551622) (lf 138552693194836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140203773452495) (lf 127555697705016) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 92919001391241) (lf 878307491996762156) (lf 92919001391241) (lf 92919001391241)) (node (lf 1360147564766478350) (lf 16912449564) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 974871) (lf 90169349013516) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 134153036005436) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 9150269686876188377104) (lf 114908697043081) (lf 114908697043081)) (node (lf 136351858360472) (lf 8265096195010743402526) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101272273) (lf 9002776801278559600660) (lf 15101272273) (lf 15101272273)) (lf 140204511772910)) (node (node (lf 1269899) (lf 9298275985030361579536) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 9371900847131911159852) (lf 12953575609) (lf 12953575609)) (node (lf 136904835915945) (lf 8560136017098110894116) (lf 136904835915945) (lf 136904835915945)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 1134996726496591896) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 864777994168942620) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071971074416656526) (lf 9298276022413756923988) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107217) (lf 127556503011396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (node (lf 7852236857) (lf 1135039055815114780) (lf 7852236857) (lf 7852236857)) (node (lf 6510288921) (lf 97865930522636) (lf 6510288921) (lf 6510288921)) (lf 1121531563521933496)) (node (node (lf 5704491029) (lf 7084261372214724771856) (lf 5704491029) (lf 5704491029)) (node (lf 16845791403) (lf 7822284270745919422504) (lf 16845791403) (lf 16845791403)) (node (lf 1990819) (lf 6936804515414115024916) (lf 1990819) (lf 1990819)) (lf 3440913)) (node (node (lf 12819095703) (lf 6198817661073102192664) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579047833768) (lf 129753513033766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 123158389325852) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 1116985074618007580) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858284177) (lf 90169080578056) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 1998964) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 13826023502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544570687510) (lf 7822194193255813709854) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007709) (lf 101164599672846) (lf 1007709) (lf 1007709)) (lf 2089211)) (node (node (lf 10671546515) (lf 8264916043329066860560) (lf 10671546515) (lf 10671546515)) (node (lf 8389107741) (lf 9372026945722454507560) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 130851816718356) (lf 15906676901) (lf 15906676901)) (lf 3440927)) (node (node (lf 123158188507288) (lf 9371702677753190219800) (lf 123158188507288) (lf 123158188507288)) (node (lf 57729259986953) (lf 9298113881832055013440) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 101166478721066) (lf 1941613) (lf 1941613)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 927831144039825438) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884109) (lf 1080969471201902620) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308438262711230484) (lf 97865662087176) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9298276040563618513108) (lf 9002866893062316474424) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 927828394321764486) (lf 1117015865977405536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362543129) (lf 7600959365160463040542) (lf 4362543129) (lf 4362543129)) (node (lf 6510321693) (lf 90169885884436) (lf 6510321693) (lf 6510321693)) (lf 139104664527037)) (node (node (lf 12416393365) (lf 113259361976336) (lf 12416393365) (lf 12416393365)) (node (lf 8523341855) (lf 9150485875051465343020) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 774711505958748292) (lf 8855301930079440338968) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668906181) (lf 136352864600136) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135037413930598572) (lf 103365502009386) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 878294296514854936) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 8855446045267516456984) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920480632667160590) (lf 138553498501216) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144046262788374734) (lf 1507384) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 6198790635083801870468) (lf 13087637548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094107699) (lf 1117005965339246620) (lf 4094107699) (lf 4094107699)) (node (lf 1777815) (lf 93467883945996) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466033208) (lf 130855037943876) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10109040946669330530323) (lf 756683904920027152) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 12819341483) (lf 9150593953745941037086) (lf 12819341483) (lf 12819341483)) (node (lf 1892581) (lf 103364025614356) (lf 1892581) (lf 1892581)) (lf 1148555360443678910)) (node (node (lf 10478164998020038606868) (lf 756688302966538264) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 8560226089090658467876) (lf 132506789388457) (lf 132506789388457)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 107212987154460) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 954849988058529820) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412361) (lf 9298276029010826690656) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124990184) (lf 129756331606096) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7453250302387237781643) (lf 1008911880586788928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4093943829) (lf 1144052852273938460) (lf 4093943829) (lf 4093943829)) (node (lf 15101272277) (lf 104463000387596) (lf 15101272277) (lf 15101272277)) (lf 1121530463204868280)) (node (node (lf 954846693886673028) (lf 9150296708473952649232) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004373065121946) (lf 9298023796645367906344) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7047258181) (lf 9002839851673342902292) (lf 7047258181) (lf 7047258181)) (lf 3358995)) (node (node (lf 10671562897) (lf 86871619387416) (lf 10671562897) (lf 10671562897)) (node (lf 5302198343) (lf 123158187999296) (lf 5302198343) (lf 5302198343)) (node (lf 7449960523) (lf 8560090982201348735014) (lf 7449960523) (lf 7449960523)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 138551552344092) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 11543085084) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353737) (lf 91268592222216) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389599349) (lf 101167015591986) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 9297933719155262193694) (lf 1515577) (lf 1515577)) (node (lf 1007643) (lf 1163278) (lf 1007643) (lf 1007643)) (lf 68727732084845)) (node (node (lf 31337759285257) (lf 9371720687753653223440) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091053) (lf 7379562415175108132908) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 7674593222366639472676) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 319523) (lf 7600833261072361553944) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 9298167925027583557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144620) (lf 114360618450986) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 1135014319085289502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763674252) (lf 13422362652) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134705007206549) (lf 8707745983091911983112) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980628) (lf 114361557975096) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361898509) (lf 1144037463741677664) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 9371846796239801221150) (lf 8120639513) (lf 8120639513)) (node (lf 15101305045) (lf 7010501419716539875348) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703804)) (node (node (lf 14563877001) (lf 136349106503696) (lf 14563877001) (lf 14563877001)) (node (lf 140200686117023) (lf 116559775957036) (lf 140200686117023) (lf 140200686117023)) (node (lf 66528037642313) (lf 1343524) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 1026915284114751620) (lf 109961363914776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 9298167929425630068808) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574823) (lf 101167015591986) (lf 69826572574823) (lf 69826572574823)) (lf 89619861569552)))) (node (node (node (node (lf 1597579) (lf 878307490654584856) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 9150666008041444212760) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967751) (lf 139654083887216) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 127555966140476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7379454317793767399558) (lf 1008913530458210348) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4094058533) (lf 1117009263874179100) (lf 4094058533) (lf 4094058533)) (node (lf 135254427353238) (lf 104463000387596) (lf 135254427353238) (lf 135254427353238)) (node (lf 136905775554793) (lf 130857453863016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 927820693310242832) (lf 12013723795) (lf 12013723795)) (node (lf 16845873331) (lf 9298239963929923944478) (lf 16845873331) (lf 16845873331)) (node (lf 1876131) (lf 134150351650836) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 10200776728) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 11953940559313576148996) (lf 9298276000423524368428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 130852890460196) (lf 136905372803273) (lf 136905372803273)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 107213926793244) (lf 11074117765) (lf 11074117765)) (node (lf 10994736873683535806474) (lf 1134993975837704220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412305) (lf 9372063014101892137072) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506990739664) (lf 129757942218856) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 24740957921293) (lf 1135012670153392192) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950965997588) (lf 7600815249972386922526) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15101272265) (lf 134149814779916) (lf 15101272265) (lf 15101272265)) (lf 8389615723)) (node (node (lf 116558434312324) (lf 9150341744470226436112) (lf 116558434312324) (lf 116558434312324)) (node (lf 4362575917) (lf 123156577386536) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 9002857866071852417044) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 15100797073) (lf 9150296712871999160344) (lf 15100797073) (lf 15100797073)) (node (lf 15503794375) (lf 139650862661696) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 103365233573926) (lf 15906726091) (lf 15906726091)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 878294296917508126) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 1080958476085461020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670280) (lf 103363220307976) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8389566549) (lf 129754318340146) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301854223) (lf 17046986878) (lf 5301854223) (lf 5301854223)) (node (lf 991289) (lf 7600923336363444011038) (lf 991289) (lf 991289)) (node (lf 1810587) (lf 9002839848374808018958) (lf 1810587) (lf 1810587)) (lf 14020088513050675347516)) (node (node (lf 10330573028832560988168) (lf 8265006115321614434320) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532543) (lf 8265006130714777223212) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 6789167521225479897124) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 1368227) (lf 9150359763266782461976) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 9372026958916594040896) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091621) (lf 1392682) (lf 139104396091621) (lf 139104396091621)) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1008898686447255592) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449436199) (lf 1080973869248479260) (lf 7449436199) (lf 7449436199)) (node (lf 1098999269854716052) (lf 134149546344456) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 991351) (lf 9002866895261339729980) (lf 991351) (lf 991351))) (node (node (lf 1225023080250851336) (lf 1144052856904466556) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524279021593) (lf 131951999451166) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 9002749779680795328532) (lf 1843297) (lf 1843297)) (lf 1139544861982818492)) (node (node (lf 1269787) (lf 9298086833846011674640) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487820840) (lf 9002812838871671652388) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195205)) (node (node (lf 92370185240710) (lf 116558433779736) (lf 92370185240710) (lf 92370185240710)) (node (lf 8560262138234951729288) (lf 123159127523406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438291535) (lf 129754318340146) (lf 69826438291535) (lf 69826438291535)) (lf 878294295977984016))))) (node (node (node (node (node (lf 1106053) (lf 1008885487810928656) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 123159530176596) (lf 13893197963) (lf 13893197963)) (node (lf 132507192058063) (lf 104465953177656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 92918464454789) (lf 1135014319756378152) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449600039) (lf 15033171996) (lf 7449600039) (lf 7449600039)) (node (lf 729111) (lf 81373255860236) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 127555966140476) (lf 17114783987) (lf 17114783987))) (node (node (lf 114908697059465) (lf 83572547584016) (lf 114908697059465) (lf 114908697059465)) (node (lf 105565532782744) (lf 8855364983772758523934) (lf 105565532782744) (lf 105565532782744)) (node (lf 193520556769360) (lf 6567806583544469602324) (lf 193520556769360) (lf 193520556769360)) (lf 1720444884563640382)) (node (node (lf 10671579275) (lf 9150666003643397701648) (lf 10671579275) (lf 10671579275)) (node (lf 175926223011896) (lf 8265096202707324796972) (lf 175926223011896) (lf 175926223011896)) (node (lf 132506789404873) (lf 8707691955289546227748) (lf 132506789404873) (lf 132506789404873)) (lf 3359055))) (node (node (node (lf 872488965) (lf 954870333587488792) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 9298276019115222040654) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662138960) (lf 129755123646526) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403029131) (lf 1144021519279570988) (lf 10403029131) (lf 10403029131)) (node (lf 7852154901) (lf 1135030259721961500) (lf 7852154901) (lf 7852154901)) (node (lf 5973385241) (lf 130851279847436) (lf 5973385241) (lf 5973385241)) (lf 136905641107641)) (node (node (lf 1946361877) (lf 1143993478645252112) (lf 1946361877) (lf 1946361877)) (node (lf 12819194011) (lf 94569274638376) (lf 12819194011) (lf 12819194011)) (node (lf 1925315) (lf 7674647256766074994708) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 10671579279) (lf 1116976278524887064) (lf 10671579279) (lf 10671579279)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 9150666052579048063144) (lf 103365233573926) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 1597468) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124898341) (lf 954855485616750620) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 6051198663690790535176) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1933420) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743109) (lf 954873085252239432) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228276263) (lf 7084324430306089467934) (lf 4228276263) (lf 4228276263)) (node (lf 16711884953) (lf 90169483231246) (lf 16711884953) (lf 16711884953)) (lf 2072827)) (node (node (lf 10268893331) (lf 94567664025616) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 9150593959243499175976) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 15101075601) (lf 8264898033328603856920) (lf 15101075601) (lf 15101075601)) (node (lf 8486430125394151096454) (lf 8265096213702441074752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155)) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 900809546275553310) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915460010125) (lf 927847081589604380) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 8707709980683172020280) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600770206283894702214) (lf 1135023667417153620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 9298023791147809767454) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 104463134605326) (lf 1810525) (lf 1810525)) (lf 139105067245757)) (node (node (lf 10268893321) (lf 109960827043856) (lf 10268893321) (lf 10268893321)) (node (lf 69823350956063) (lf 7822320301741961707564) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911047) (lf 104464611000356) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 7600923333064909127704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 116561655005256) (lf 119311039013061) (lf 119311039013061)) (node (lf 9298240007368016167084) (lf 8707691958588081111082) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 1144021517400522768) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 9150539907251877609496) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322785372643846045710) (lf 139652204838996) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9372026984762366017742) (lf 129754720993336) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 110511187435657) (lf 900814488306286627) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 17046683676) (lf 1466419) (lf 1466419)) (node (lf 1540295949652901910) (lf 91268860657676) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 66528306077753) (lf 127556100358206) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14026940557) (lf 9297843639466133225488) (lf 14026940557) (lf 14026940557)) (node (lf 1116998273120665752) (lf 9150539910550412492830) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 123709823844560) (lf 93468420816916) (lf 123709823844560) (lf 123709823844560)) (lf 140204511772862)) (node (node (lf 33537050976269) (lf 9372062961325334003728) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559225) (lf 8855446056262632734764) (lf 12953559225) (lf 12953559225)) (node (lf 128108608430249) (lf 9002857874867945439268) (lf 128108608430249) (lf 128108608430249)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1135014318682636312) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 900806791724777500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1071971074416623758) (lf 9372062998708729348180) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 129755526299716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624270987) (lf 12885450816) (lf 13624270987) (lf 13624270987)) (node (lf 3825508373) (lf 1144046255204073500) (lf 3825508373) (lf 3825508373)) (node (lf 8120901705) (lf 8707691942095406694412) (lf 8120901705) (lf 8120901705)) (lf 1121531563521802424)) (node (node (lf 117108257235091) (lf 86871082516496) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295240175770) (lf 8265006128515753967656) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1597603) (lf 7010591491709087449108) (lf 1597603) (lf 1597603)) (lf 3457297)) (node (node (lf 12819095695) (lf 6346391613663047041048) (lf 12819095695) (lf 12819095695)) (node (lf 8412670170696942895236) (lf 9371846814931498893376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052578913616040) (lf 130853024677926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 131954482479132) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 1134999473395925020) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353743) (lf 91268592222216) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329415253) (lf 6936804531906789441586) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 94567664820362) (lf 14228414548) (lf 94567664820362) (lf 94567664820362)) (node (lf 11437512781245633052694) (lf 8264916051025648255006) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 761883) (lf 103363622961166) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 10671546503) (lf 8855211853688846254096) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 9298275998224501112872) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 134150351650836) (lf 16443547845) (lf 16443547845)) (lf 3473695)) (node (node (lf 123158188507280) (lf 7084324427007554584600) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729796874309) (lf 9371900858127027437632) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930661) (lf 103365502009386) (lf 68727060930661) (lf 68727060930661)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 1008895937332641822) (lf 40134926016521) (lf 40134926016521)) (node (lf 846771849111306380) (lf 1116998268757737500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771141) (lf 6936804508817045258248) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982863588) (lf 104465953177656) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 927828394254614662) (lf 1135030262339436640) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8120705081) (lf 8265042151815214858270) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 6567779561946705330196) (lf 8389369941) (lf 8389369941)) (lf 139104664395965)) (node (node (lf 14563877013) (lf 116557896908816) (lf 14563877013) (lf 14563877013)) (node (lf 8523341855) (lf 9298059827641410191404) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 129753378816036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 1026915284316102818) (lf 9150449835259330035736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128106595131529) (lf 138551887888456) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399366828) (lf 114360618450986) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 774708756306296856) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 9150593950447406153752) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858300615) (lf 139653010145376) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788341966) (lf 104466221613116) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7379382255801213173892) (lf 954857689941966892) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825623077) (lf 1135020364117164060) (lf 3825623077) (lf 3825623077)) (node (lf 2023623) (lf 97865930522636) (lf 2023623) (lf 2023623)) (node (lf 113643491687329514818043960) (lf 127557308317776) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10134659219) (lf 774698303697944592) (lf 10134659219) (lf 10134659219)) (node (lf 12819341467) (lf 9298167906335885885470) (lf 12819341467) (lf 12819341467)) (node (lf 1925349) (lf 127553281785876) (lf 1925349) (lf 1925349)) (lf 3227907)) (node (node (lf 10478164998020038606860) (lf 774702701744455704) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630403) (lf 9150666019036560490540) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 114360215797796) (lf 136904835899593) (lf 136904835899593)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 92369915805724) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 1008893184392282140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434569) (lf 9372063005305799114848) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587536) (lf 130855843250256) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1155085) (lf 1008913531800387648) (lf 1155085) (lf 1155085)) (node (lf 7852236837) (lf 7084306415907579953182) (lf 7852236837) (lf 7852236837)) (node (lf 14564368585) (lf 107761535320076) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 116558434312338) (lf 9297870661063897497616) (lf 116558434312338) (lf 116558434312338)) (node (lf 1126003272882405530) (lf 9371810772940340330536) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7047258149) (lf 101165002326036) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 12953313433) (lf 7822131139562495524888) (lf 12953313433) (lf 12953313433)) (node (lf 4899528711) (lf 131954281152576) (lf 4899528711) (lf 4899528711)) (node (lf 7449960491) (lf 97867675353126) (lf 7449960491) (lf 7449960491)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 139648916504604) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 927836086473162780) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085524113) (lf 93467615510536) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131093) (lf 9002857882564526833714) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080514063) (lf 16107724912) (lf 2080514063) (lf 2080514063)) (node (lf 532537) (lf 9371720695450234617886) (lf 532537) (lf 532537)) (node (lf 1558312547454107674) (lf 6936777490517815869454) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 68727732084797)) (node (node (lf 10330428896601853558792) (lf 7379562399781945344016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472877) (lf 105564659515436) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449944167) (lf 9002758795676143108132) (lf 7449944167) (lf 7449944167)) (lf 3195173)) (node (node (lf 352291) (lf 7822194189957278826520) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 9371954901322555981888) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104396091627) (lf 127554758180906) (lf 139104396091627) (lf 139104396091627)) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 1144021518340046878) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763625100) (lf 927851479636181020) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470204565) (lf 8560226073697495678984) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982748884) (lf 127555697705016) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 44531361898505) (lf 1135039060579942512) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953443865) (lf 113260301500446) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 7231862348601457147924) (lf 16980386013) (lf 16980386013)) (lf 1139548161054572732)) (node (node (lf 14564139161) (lf 138548129792016) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 123156845821996) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 6789203550022498926628) (lf 66528037642281) (lf 66528037642281)) (lf 3522881)) (node (node (lf 1368103) (lf 9298059816646293913624) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 9298239987019668127816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574799) (lf 103366038880306) (lf 69826572574799) (lf 69826572574799)) (lf 107212047613968)))) (node (node (node (node (lf 1335443) (lf 900827138058944536) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 9298239960631389061144) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 138555109113976) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946257) (lf 129754989428796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7379454317793767399556) (lf 1116987273641295907) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4094058517) (lf 1135023662652096540) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 107761535320076) (lf 1777753) (lf 1777753)) (node (lf 136905775554745) (lf 134155988795496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 1008885487810871312) (lf 12013756563) (lf 12013756563)) (node (lf 12684976283) (lf 9372026940224896368670) (lf 12684976283) (lf 12684976283)) (node (lf 1925351) (lf 1212436) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 1288063580369010710) (lf 927825091356753944) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 97926681115941660810297348) (lf 9372062976718496792620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 134151425392676) (lf 136905372803241) (lf 136905372803241)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 105564055535644) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 1144001175226662940) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434513) (lf 9372081032898448162936) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 130857453863016) (lf 1990771) (lf 1990771))) (node (node (lf 80999653353768227677749252) (lf 1135014321366990912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228325427) (lf 8264898036627138740254) (lf 4228325427) (lf 4228325427)) (node (lf 16711950553) (lf 6051198666989325418510) (lf 16711950553) (lf 16711950553)) (lf 8523833459)) (node (node (lf 1237015) (lf 9297915697060171284496) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 136350717116456) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 103364025614356) (lf 6778560549) (lf 6778560549)) (lf 3522841)) (node (node (lf 15101075615) (lf 9297870665461944008728) (lf 15101075615) (lf 15101075615)) (node (lf 13490512007) (lf 8265069192104676802624) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 8781505954281794551846) (lf 15906726059) (lf 15906726059)) (lf 3441009))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 1116987273641295900) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322158224) (lf 104462731952136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104933028083) (lf 130853829984306) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113809185431691) (lf 17047249022) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362543145) (lf 7822284265248361283614) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 101164599672846) (lf 2056395) (lf 2056395)) (lf 14020088513050675216444)) (node (node (lf 10330573028832560971784) (lf 8855301925681393827856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 8855301941074556616748) (lf 4362592287) (lf 4362592287)) (node (lf 16577798375) (lf 93469494558756) (lf 16577798375) (lf 16577798375)) (lf 3457327)) (node (node (lf 1400995) (lf 9297933715856727310360) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 9298276011418640646208) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 6789203553321033809962) (lf 132507057823917) (lf 132507057823917)) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 1008913530189774888) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228210703) (lf 1117002666804314140) (lf 4228210703) (lf 4228210703)) (node (lf 1098997070629994644) (lf 78074720927756) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1040503) (lf 104466221613116) (lf 1040503) (lf 1040503))) (node (node (lf 79724190736521) (lf 684626310076760080) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288604825) (lf 136350046027806) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 90169885884436) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 2089087)) (node (node (lf 2080612379) (lf 9150539902853831098384) (lf 2080612379) (lf 2080612379)) (node (lf 1441187619047702584) (lf 139649520484396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807456308923179341512744) (lf 97867541135396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227973)) (node (node (lf 126455112851618) (lf 123155503644696) (lf 126455112851618) (lf 126455112851618)) (node (lf 8560262142083443769480) (lf 131955220676686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523735119) (lf 130853829984306) (lf 8523735119) (lf 8523735119)) (lf 774708755769425936))))) (node (node (node (node (node (lf 1138821) (lf 1008885487811190800) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 7822347312344609701912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 131955623329876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203907735759) (lf 107764488110136) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 110510650499205) (lf 1144006675268616232) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449403407) (lf 16107044892) (lf 7449403407) (lf 7449403407)) (node (lf 974919) (lf 90169349013516) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 129754989428796) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940559) (lf 8264825971336519286800) (lf 14026940559) (lf 14026940559)) (node (lf 136352328261800) (lf 9298086841542593069086) (lf 136352328261800) (lf 136352328261800)) (node (lf 15101305049) (lf 6789167512429386874900) (lf 15101305049) (lf 15101305049)) (lf 14093884496544902529086)) (node (node (lf 1302683) (lf 9298239956233342550032) (lf 1302683) (lf 1302683)) (node (lf 106115691421881) (lf 9150539918246993887276) (lf 106115691421881) (lf 106115691421881)) (node (lf 132506789404841) (lf 9002839860469435924516) (lf 132506789404841) (lf 132506789404841)) (lf 3440975))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 756691601501437980) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071971074416656582) (lf 9298167936022699835476) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1657386792527921232) (lf 1556542) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11476770955) (lf 900827140743299136) (lf 11476770955) (lf 11476770955)) (node (lf 4094107685) (lf 1144037459110920220) (lf 4094107685) (lf 4094107685)) (node (lf 6510288969) (lf 134149814779916) (lf 6510288969) (lf 6510288969)) (lf 136904835801273)) (node (node (lf 46731190542357) (lf 6198817656675055681552) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845889707) (lf 7379562412976084877352) (lf 16845889707) (lf 16845889707)) (node (lf 1925283) (lf 9002812830075578630164) (lf 1925283) (lf 1925283)) (lf 3375377)) (node (node (lf 12819095707) (lf 1134990677302804504) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404162) (lf 8265042170506912530496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8855486620552901755048) (lf 104464745218086) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761))) (node (node (node (lf 1105927) (lf 116559171977244) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1008898681950502940) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 81372987424776) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 134156391448686) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 1135017070347386952) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437260579666500304918) (lf 7379472335485979164702) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 9150593986187708924056) (lf 6936714440123032567822) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 17114816755)) (node (node (lf 10671562903) (lf 7600833256674315042832) (lf 10671562903) (lf 10671562903)) (node (lf 4094009373) (lf 9298167911833444024360) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 127553281785876) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 105563720712336) (lf 9150341748868272947224) (lf 105563720712336) (lf 105563720712336)) (node (lf 1646665) (lf 8855392024062220468288) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 134151559610406) (lf 15772246187) (lf 15772246187)) (lf 3375481))) (node (node (node (lf 13745036271621) (lf 900806791725080606) (lf 13745036271621) (lf 13745036271621)) (node (lf 130304812884133) (lf 954868679756480540) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 1114120) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 9002857885863061717048) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927820697673220230) (lf 1144030866671910996) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120639513) (lf 9371810767442782191646) (lf 8120639513) (lf 8120639513)) (node (lf 6510321749) (lf 130851414065166) (lf 6510321749) (lf 6510321749)) (lf 139105067180221)) (node (node (lf 12416393367) (lf 9150485859658302554128) (lf 12416393367) (lf 12416393367)) (node (lf 516127) (lf 8265042159511796252716) (lf 516127) (lf 516127)) (node (lf 16040911015) (lf 107763145932836) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 95119098552453) (lf 7822284261949826400280) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152620) (lf 9002839863767970807850) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 107212584484888) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 9298113859841822457880) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920481182758551566) (lf 131956428636256) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144046262788374758) (lf 130854232637496) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 110512261177481) (lf 900814494413422636) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308920467) (lf 954876376337989660) (lf 16308920467) (lf 16308920467)) (node (lf 1777863) (lf 93467883945996) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164312) (lf 130854635290686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940553) (lf 9371630615761105649680) (lf 14026940553) (lf 14026940553)) (node (lf 1116998273120665752) (lf 9298113863140357341214) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 843877) (lf 97866467393556) (lf 843877) (lf 843877)) (lf 140204511707326)) (node (node (lf 10478020865789331144716) (lf 9372080975723843518480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 9150593961442522431532) (lf 106115624304824) (lf 106115624304824)) (node (lf 136905372803301) (lf 103365099356196) (lf 136905372803301) (lf 136905372803301)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 1144003925751349272) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 10603446300) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071970524325265550) (lf 9150666047623862812768) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856721) (lf 1605700) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476885643) (lf 13087801408) (lf 11476885643) (lf 11476885643)) (node (lf 7852204069) (lf 1135043453861691420) (lf 7852204069) (lf 7852204069)) (node (lf 5973286937) (lf 101164465455116) (lf 5973286937) (lf 5973286937)) (lf 9187586568371679461560)) (node (node (lf 117108257235077) (lf 8264852992934283558928) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004373065187498) (lf 8855301938875533361192) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8929278100447367282850) (lf 7674674278363839266836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 105014031999119) (lf 7084261376612771282968) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276495052932) (lf 113262583201856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 134151559610406) (lf 7449976939) (lf 7449976939)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 136352529055772) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 1144006672784883740) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573265) (lf 6567788562548890320904) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566579) (lf 7674674294856513683506) (lf 8389566579) (lf 8389566579))) (node (node (lf 94567463469188) (lf 14228676692) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437512784544570589206) (lf 8855211861385427648542) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007691) (lf 104463134605326) (lf 1007691) (lf 1007691)) (lf 2056427)) (node (node (lf 711652314142883974) (lf 9150359758868735950864) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559213) (lf 9372062974519473537064) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3490079)) (node (node (lf 123158188458128) (lf 7379472332187444281368) (lf 123158188458128) (lf 123158188458128)) (node (lf 44535120437257) (lf 8855446067257749012544) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 104465013653546) (lf 68727060930605) (lf 68727060930605)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 1008913529518686238) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 1135012667535654940) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 103363220307976) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135043461982863572) (lf 107764488110136) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1187857) (lf 1135030264486920288) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 8855337962174994251806) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 6789140490831622602772) (lf 6241820701) (lf 6241820701)) (lf 139104127525053)) (node (node (lf 101715094446217) (lf 123154966773776) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 9371846803936382615596) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 130852890460196) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 8412490009117514285188) (lf 9298023787849274884120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668971721) (lf 139651399532616) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 129753781469226) (lf 1957999) (lf 1957999)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 878296495538143256) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 9298167903037351002136) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967755) (lf 136355548954736) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 107764756545596) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7379454313395251101828) (lf 954870334929666092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825623061) (lf 1144027563506122780) (lf 3825623061) (lf 3825623061)) (node (lf 1630359) (lf 101164465455116) (lf 1630359) (lf 1630359)) (node (lf 13872496543862660726840) (lf 130855843250256) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094675) (lf 900799095143366672) (lf 10403094675) (lf 10403094675)) (node (lf 12685041835) (lf 9371954882630858309662) (lf 12685041835) (lf 12685041835)) (node (lf 1990885) (lf 129752305074196) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 10478164998020038557708) (lf 864774695634042904) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1663171) (lf 9298239971626505338924) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 127554355527716) (lf 136904835899561) (lf 136904835899561)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 107213658325020) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 1080950779503951900) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523123217) (lf 9372081019704308629600) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507124990160) (lf 134154378182736) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 15944059559947) (lf 1080971125838446656) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852236821) (lf 7379454321087469649950) (lf 7852236821) (lf 7852236821)) (node (lf 16711885013) (lf 129751768203276) (lf 16711885013) (lf 16711885013)) (lf 8523849851)) (node (node (lf 954846693886673028) (lf 9371657637358869921808) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372394033306) (lf 109962437656616) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7852630117) (lf 7010609506107596963860) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 15100797081) (lf 8264852997332330070040) (lf 15100797081) (lf 15100797081)) (node (lf 98531217785703672605851654) (lf 136352327729216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 7010591501604692099110) (lf 16040960235) (lf 16040960235)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 139651063988252) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 954857684640038940) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178546321) (lf 7231889363602151653384) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329300565) (lf 103366038880306) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 43432789811215) (lf 16644595832) (lf 43432789811215) (lf 43432789811215)) (node (lf 466985) (lf 7379562407478526738462) (lf 466985) (lf 466985)) (node (lf 1810635) (lf 6936804512115580141582) (lf 1810635) (lf 1810635)) (lf 68727329366077)) (node (node (lf 10330573011789929414664) (lf 105562780467216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138551351550124) (lf 7600923344060025405484) (lf 138551351550124) (lf 138551351550124)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 9150666030031676768320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057873069) (lf 129753781469226) (lf 132507057873069) (lf 132507057873069)) (lf 3375485))) (node (node (node (lf 79791760605869319544422404) (lf 900827139132686376) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228210727) (lf 954873077803057180) (lf 4228210727) (lf 4228210727)) (node (lf 1098999269854716100) (lf 114358336749576) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2023543) (lf 129754720993336) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 1144046259834699888) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023593) (lf 116558836432926) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 7674584206371291693076) (lf 16980353237) (lf 16980353237)) (lf 1139548160517701820)) (node (node (lf 119309428007049) (lf 139647641436176) (lf 119309428007049) (lf 119309428007049)) (node (lf 139650863194270) (lf 131952938975276) (lf 139650863194270) (lf 139650863194270)) (node (lf 62129453998121) (lf 6936777502612443775012) (lf 62129453998121) (lf 62129453998121)) (lf 3547567)) (node (node (lf 335911) (lf 9371846792941266337816) (lf 335911) (lf 335911)) (node (lf 7969930299079227113608) (lf 9298276015816687157320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523751535) (lf 114361155321906) (lf 8523751535) (lf 8523751535)) (lf 734173610343907344)))) (node (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 9372026936926361485336) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 139654620758136) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 130854501072956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 1116987273641484332) (lf 1006739467) (lf 1006739467)) (node (lf 7852236851) (lf 1144030862041055260) (lf 7852236851) (lf 7852236851)) (node (lf 6510288981) (lf 114358605185036) (lf 6510288981) (lf 6510288981)) (node (lf 136905775456441) (lf 134156257230956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 801725406134829203) (lf 1080943082922541072) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16845873323) (lf 9298275992726942973982) (lf 16845873323) (lf 16845873323)) (node (lf 1990887) (lf 6789203541226405904404) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1288063580369010702) (lf 954846689523630104) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11953940565910645915652) (lf 9372080991117006307372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789159081) (lf 93469628776486) (lf 132506789159081) (lf 132506789159081)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 864783491727163420) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 6051162634893771505672) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 1900648) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 1144019869408149568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825623079) (lf 9150341752166807830558) (lf 3825623079) (lf 3825623079)) (node (lf 15101272217) (lf 6936642382528994508814) (lf 15101272217) (lf 15101272217)) (lf 17114833147)) (node (node (lf 2080579607) (lf 9371702673355143708688) (lf 2080579607) (lf 2080579607)) (node (lf 8389140541) (lf 138549740404776) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 9002866873271107174420) (lf 15906709733) (lf 15906709733)) (lf 3375389)) (node (node (lf 12953264273) (lf 9371657641756916432920) (lf 12953264273) (lf 12953264273)) (node (lf 15503843527) (lf 8855365002464456196160) (lf 15503843527) (lf 15503843527)) (node (lf 16846282987) (lf 104464745218086) (lf 16846282987) (lf 16846282987)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 878296495940796446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059277) (lf 1144008871808172060) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080978823360086160) (lf 107761266884616) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905641320661) (lf 134152364916786) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113809185431687) (lf 1008922877850550356) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362543129) (lf 8265006123018195828766) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 103363622961166) (lf 1663131) (lf 1663131)) (lf 14020088513050138345532)) (node (node (lf 10268893333) (lf 9150449830861283524624) (lf 10268893333) (lf 10268893333)) (node (lf 8523358271) (lf 9150449846254446313516) (lf 8523358271) (lf 8523358271)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 1466531) (lf 9371720692151699734552) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 9372062987713613070400) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091565) (lf 8560090984400371990570) (lf 139104396091565) (lf 139104396091565)) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 1080971124227833896) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449600043) (lf 1144024264971190300) (lf 7449600043) (lf 7449600043)) (node (lf 1098999269653250196) (lf 78074720927756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130803) (lf 8560172059089269456956) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 5829855753602429288464) (lf 9731956877) (lf 9731956877)) (node (lf 136902151184553) (lf 138549069316126) (lf 136902151184553) (lf 136902151184553)) (node (lf 1585320401323098192) (lf 91269397528596) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1720444884832141422)) (node (node (lf 1946378259) (lf 8855446040869469945872) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047702584) (lf 7822347323339725979692) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487591464) (lf 6936804524210208047140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342661)) (node (node (lf 1035920284480454790) (lf 131951596797976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 136353267253326) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735787) (lf 134152364916786) (lf 140203907735787) (lf 140203907735787)) (lf 878296495001272336))))) (node (node (node (node (node (lf 1204357) (lf 1008913528579162128) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 9298086838244058185752) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197523471) (lf 136353669906516) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485263) (lf 114361557975096) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 92919001325701) (lf 864785697394393132) (lf 92919001325701) (lf 92919001325701)) (node (lf 1360147564766511118) (lf 16643981340) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 581655) (lf 6789140486433576091660) (lf 581655) (lf 581655)) (node (lf 1144050661371822310) (lf 130854501072956) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 9731940489) (lf 8855121781696298680336) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 9371873817837565493278) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305041) (lf 8707628896098669903892) (lf 15101305041) (lf 15101305041)) (lf 140204310388927)) (node (node (lf 1269907) (lf 9372026932528314974224) (lf 1269907) (lf 1269907)) (node (lf 12953575613) (lf 9298113870836938735660) (lf 12953575613) (lf 12953575613)) (node (lf 136904835915977) (lf 101166076067876) (lf 136904835915977) (lf 136904835915977)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 1080971123154092056) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 774706000279355420) (lf 128104447385737) (lf 128104447385737)) (node (lf 936862535504150670) (lf 9371954912317672259668) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192107241) (lf 114362363281476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 12885426211) (lf 13624254603) (lf 13624254603)) (node (lf 4094107669) (lf 1117024657037197340) (lf 4094107669) (lf 4094107669)) (node (lf 8120967257) (lf 1146892) (lf 8120967257) (lf 8120967257)) (lf 1121531563521933528)) (node (node (lf 5704458261) (lf 6346391609265000529936) (lf 5704458261) (lf 5704458261)) (node (lf 12013887643) (lf 105564391079976) (lf 12013887643) (lf 12013887643)) (node (lf 1990851) (lf 97866467393556) (lf 1990851) (lf 1990851)) (lf 3408145)) (node (node (lf 10671546511) (lf 1143997876691763224) (lf 10671546511) (lf 10671546511)) (node (lf 954873085387358340) (lf 8855337980866691924032) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9150634525732254580904) (lf 127554489745446) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 116561319460892) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 1080956277062172700) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595529) (lf 90169080578056) (lf 132505178595529) (lf 132505178595529)) (node (lf 1126035163149394098) (lf 1949806) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 79174300680324) (lf 1144024269602144328) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512784544570687526) (lf 94568603549726) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 761931) (lf 91268994875406) (lf 761931) (lf 761931)) (lf 17114816747)) (node (node (lf 10268893319) (lf 7822194185559232315408) (lf 10268893319) (lf 10268893319)) (node (lf 8389107757) (lf 9371954888128416448552) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 129752305074196) (lf 15906676933) (lf 15906676933)) (lf 3408159)) (node (node (lf 123155906756752) (lf 9297915701458217795608) (lf 123155906756752) (lf 123155906756752)) (node (lf 40136939708425) (lf 9150539929242110165056) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 97867943788586) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 13087522846) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739076749) (lf 1008911876090232860) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429617172) (lf 8560090965708674318344) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139104664461525) (lf 103366441533496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 927828394321764490) (lf 1080987068958376032) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362543145) (lf 109961766567966) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 134149948997646) (lf 8389402717) (lf 8389402717)) (lf 139104664527069)) (node (node (lf 10268876937) (lf 9298059812248247402512) (lf 10268876937) (lf 10268876937)) (node (lf 1040447) (lf 8855337969871575646252) (lf 1040447) (lf 1040447)) (node (lf 16577781927) (lf 114360215797796) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 125905692598437) (lf 8265006119719660945432) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455598217) (lf 131954818023496) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399415980) (lf 101166478721066) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 878288798956634136) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 9371900836136794882072) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758518798) (lf 136354475212896) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1080995317913796814) (lf 134152767569976) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 110512261243017) (lf 900827139401121836) (lf 110512261243017) (lf 110512261243017)) (node (lf 133052920774802) (lf 1008919572671741980) (lf 133052920774802) (lf 133052920774802)) (node (lf 2023641) (lf 6789167508031340363788) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164280) (lf 134153170223166) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 936828446616682632) (lf 711647907975233552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819341491) (lf 8855446048566051340318) (lf 12819341491) (lf 12819341491)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204243271870)) (node (node (lf 10478164980977407000588) (lf 711652306021744664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 104464611000356) (lf 132506789388489) (lf 132506789388489)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 1144021517937393688) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 927828389891653660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 9298240000213807661152) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 127557308317776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624500363) (lf 954870336271843392) (lf 13624500363) (lf 13624500363)) (node (lf 7852204053) (lf 1144050653250650140) (lf 7852204053) (lf 7852204053)) (node (lf 8120901657) (lf 103363488743436) (lf 8120901657) (lf 8120901657)) (lf 1121531562716496056)) (node (node (lf 83572884127876) (lf 8855148803294062952464) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126004373065187482) (lf 9150449844055423057960) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 7315726437) (lf 8560117993903508357140) (lf 7315726437) (lf 7315726437)) (lf 3522833)) (node (node (lf 855771350710796430) (lf 7379409281792660979736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1359910) (lf 7315742763) (lf 7315742763)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 138549404860444) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 900814488306286620) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595473) (lf 6789149491433807593480) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867093) (lf 9002839868166017318962) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 94567664820356) (lf 15033720928) (lf 94567664820356) (lf 94567664820356)) (node (lf 11437512784544167936022) (lf 9150359766565317345310) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 614427) (lf 114358739402766) (lf 614427) (lf 614427)) (lf 2072701)) (node (node (lf 1253401) (lf 9297933711458680799248) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 9372080988917983051816) (lf 16980123837) (lf 16980123837)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845)) (lf 3522847)) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 9150593972437638709312) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 107763548586026) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 1134996726899245086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062944631225090188) (lf 1144019866924613660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007206597) (lf 104462731952136) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 9002947957855609290808) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9346855575561) (lf 1144037461594194016) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639529) (lf 9298059819944828796958) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 6936714443421567451156) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703836)) (node (node (lf 12416393353) (lf 131951059927056) (lf 12416393353) (lf 12416393353)) (node (lf 17114341567) (lf 113261241024556) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642343) (lf 134151425392676) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 1026913085091496068) (lf 9371810764144247308312) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 9298086864632337252424) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 134151828045866) (lf 69826572574827) (lf 69826572574827)) (lf 878285499884830736)))) (node (node (node (node (lf 1335435) (lf 864780748853870616) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 9371954879332323426328) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300559) (lf 138554572243056) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 114361826410556) (lf 1974385) (lf 1974385))) (node (node (lf 7379454317793297612932) (lf 1008900885470511148) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852204083) (lf 1008922871206674460) (lf 7852204083) (lf 7852204083)) (node (lf 2023575) (lf 103363488743436) (lf 2023575) (lf 2023575)) (node (lf 13872496542763149099064) (lf 134154378182736) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013707411) (lf 9663905808) (lf 12013707411) (lf 12013707411)) (node (lf 12685041819) (lf 9150666011339979096094) (lf 12685041819) (lf 12685041819)) (node (lf 1876163) (lf 130851816718356) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 1302559) (lf 900803493189877784) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 129753378816036) (lf 128108474212521) (lf 128108474212521)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 94568939094044) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1116979577059786780) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 9298276037806919712880) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957392) (lf 1704016) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15944059559941) (lf 1116999922857476160) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852040213) (lf 92369580261406) (lf 7852040213) (lf 7852040213)) (node (lf 14564368537) (lf 130851279847436) (lf 14564368537) (lf 14564368537)) (lf 8389615731)) (node (node (lf 116558232961156) (lf 7084306408210998558736) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 9298059825442386935848) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 8560136008302017871892) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 12953313425) (lf 8855148807692109463576) (lf 12953313425) (lf 12953313425)) (node (lf 13893181639) (lf 138551351017536) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 101166210285606) (lf 16846266603) (lf 16846266603)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 756694358199435294) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 1008900880973791260) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353681) (lf 101164197019656) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566565) (lf 8560145031993947045938) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301739535) (lf 16913031292) (lf 5301739535) (lf 5301739535)) (node (lf 466969) (lf 105563719991326) (lf 466969) (lf 466969)) (node (lf 2056413) (lf 7010591488410552565774) (lf 2056413) (lf 2056413)) (lf 14020088513050675347548)) (node (node (lf 10330573028832560988180) (lf 7600923328666862616592) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 93469494558756) (lf 7449927751) (lf 7449927751)) (lf 3326245)) (node (node (lf 1351843) (lf 8855211858086892765208) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 9298239982621621616704) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 134151828045866) (lf 139104127639725) (lf 139104127639725)) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 954870334661230632) (lf 84122371432583) (lf 84122371432583)) (node (lf 2886000655) (lf 1008916274136809500) (lf 2886000655) (lf 2886000655)) (node (lf 990910679573102740) (lf 130851011411976) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523817079) (lf 134152767569976) (lf 8523817079) (lf 8523817079))) (node (node (lf 1225023080250851340) (lf 1135043458626453624) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 66524816023577) (lf 123155906297886) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553499295956) (lf 8560027921910960783380) (lf 138553499295956) (lf 138553499295956)) (lf 9335178535360133824700)) (node (node (lf 7969822186296669536392) (lf 9150512881256066826256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 136350985551916) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 7674647265562168016932) (lf 66527500509225) (lf 66527500509225)) (lf 3178821)) (node (node (lf 319495) (lf 113259898847256) (lf 319495) (lf 319495)) (node (lf 8560226109437932765320) (lf 116562057658446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584211023) (lf 127555295051826) (lf 7584211023) (lf 7584211023)) (lf 878288798419763216)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 9298275989428408090648) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 139654889193596) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 134153036005436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 1116999921515298860) (lf 2885787659) (lf 2885787659)) (node (lf 3422855189) (lf 1080987063388209180) (lf 3422855189) (lf 3422855189)) (node (lf 5973385289) (lf 127552744914956) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 134156391448686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220629) (lf 1116971880478375952) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 9372062969021915398174) (lf 12819259563) (lf 12819259563)) (node (lf 1892547) (lf 6936777493816350752788) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 1288063580368977934) (lf 1008889885857382424) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377215173) (lf 109964048269376) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835670185) (lf 97867675353126) (lf 136904835670185) (lf 136904835670185)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 109964249595932) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 11274616860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750363153) (lf 76974940848136) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 130857722298476) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652990688889487364) (lf 1144021520621748288) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228325415) (lf 9297915704756752678942) (lf 4228325415) (lf 4228325415)) (node (lf 16711885001) (lf 7010429358823966933006) (lf 16711885001) (lf 16711885001)) (lf 16980599027)) (node (node (lf 204823) (lf 7084324422609508073488) (lf 204823) (lf 204823)) (node (lf 35738221912093) (lf 139649252048936) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 104463537258516) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 15100747921) (lf 7084306412609045069848) (lf 15100747921) (lf 15100747921)) (node (lf 13893165191) (lf 9298086860234290741312) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 8560226090190170095654) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 1122313) (lf 864780749256523806) (lf 1122313) (lf 1122313)) (node (lf 130304812884139) (lf 900825483422728220) (lf 130304812884139) (lf 130304812884139)) (node (lf 1080987069898670224) (lf 114358336749576) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104664576213) (lf 7231970454783723536440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124972175) (lf 1080980471888609364) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120705081) (lf 8855301933377975222302) (lf 8120705081) (lf 8120705081)) (node (lf 2056347) (lf 8781505941087655018510) (lf 2056347) (lf 2056347)) (lf 14020088509751603462204)) (node (node (lf 84122774184073) (lf 9298023783451228373008) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592287) (lf 9371810775139363586092) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 101166076067876) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 9372081002112122585152) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590573) (lf 9002812842170206535722) (lf 139104127590573) (lf 139104127590573)) (lf 3539325))) (node (node (node (lf 110512261111943) (lf 1116985077504344104) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449436175) (lf 13825064988) (lf 7449436175) (lf 7449436175)) (node (lf 729159) (lf 81373255860236) (lf 729159) (lf 729159)) (node (lf 17114800375) (lf 107764756545596) (lf 17114800375) (lf 17114800375))) (node (node (lf 114908697059469) (lf 6346364587667236257808) (lf 114908697059469) (lf 114908697059469)) (node (lf 136902151184537) (lf 139648580960286) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556802136) (lf 91269397528596) (lf 193520556802136) (lf 193520556802136)) (lf 1720444884832141374)) (node (node (lf 1946378251) (lf 9298167898639304491024) (lf 1946378251) (lf 1946378251)) (node (lf 175926223028284) (lf 8265069181109560524844) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751488355205353373736) (lf 7010591500505180471332) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342663)) (node (node (lf 1035920284480454790) (lf 136349643374616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 1458226) (lf 132507192090831) (lf 132507192090831)) (lf 878307490117713936))))))
set_option maxRecDepth 524288 in
private def p36920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40d627a8478a0671f8c3f08fbca06313a47db502f8ed21dc43f187a90e8a1e9c7f4819aa05b3edc09e87ab03361d3e3ba874ea0570d9c37f5029856635ea813c749059240963e58760a04713a425490219f6e055c80fc7a3203b1f2c39b501b8cb23e7a80cc6810cfa14b280bcec71f753de67bc819aa02b1ad41a18fb2a0271b0c379501189161ccc3f18794a01f0cec806c3611fe9402e3b487710fc61ea43a287a70336402626584fea00f0a743f1875f0591401619d8f7a9f670d747d98fbc9eeb3dd43f04ff589d23fd2801c60508493f6e7ed87448d8f1b1c362852ca00300dc097801501993f3e36286468e9b1d347e7837e9fff1b241b987109ffb1dc47c2819c9ff71ea43d34ff9886238da7fbc4ed1edd3fd62548fd39fa613fa7f9c13f02ad3fc60c88f6d9f061cd2765c17b027a3db40cd409b9d96055a04cc0990006026a7f7c4f30de53e362c68f8c9fdb0b741c04f318ab214f47984feb81a6067a7f4c48309fd3f9e33f865b0cc21af47f14fe5824a3e4a7f1c7091fc317f4300852c9fbf3acc3cf8fdd8fc61d147574fdb8fc61e7a7ecc4ff0f3e1f8c3a287e11f353f361748fcc9f3f128c7cf4fd79f3a11a23b2c7750ec93f567598fd386fa3f463d38fcf8f521dc27e6c4a3027a049c0ab87330e6a1f8c3ec87450f1a066c26584689f9712fc2cc86ae9f931e7c7e3c7e30fc13f162cc86389f871ad4759879f0fc61f847dd4fc181de063a7dfc6b51f7b19ec1ae86fe9f4b04a47d24fbb8cf60da437f4fb98b3218da7dbc4a909fd3ed637f8fb38fc21f8c7d8c76906f93ebe2fa87009f5b0d8c2738f711f421f5c24087d90f4213fa7d5c67b06ba3e827d4c67b1f413e9e1db83fa8fb71f643eb478f8fb61e3c23447918f221ea43ee86da8f1f1f2c3c74fa589da3e8e24e84690afe3aca7d0c6b51ee21bfc3eb87d90fc93e7e23481571f3b1e343ec87349f373b5c0cd4f998d9219fc7cbc36f0e153e563c687d90e8d3e4e234878f0f961d040c84f918ab21c227c7c6db09fe3b7e76f87d69f1b19fc2c0852d0d8e17f43844f8b8b7a14b27c4c6490db53e1e32d86610a593e163d4874c9f071f6439f4f81892e1aaa7bfc6911efb1e9c3d487cc9ef70d6c75f8f7986fa3dde3a28f758fc61da27b9c67f0e153dc635a86da9edf05ec75f8f6d83223dae3a287e30e793da625a86aa83c700b40f14f6785ee12bc0ac4f65814a3c1a2b4c5690ace12627b1c5c10c193d8679f8641003a14b20ffc1d90ad207fa773c1d903f60c143408ee69ebf00dc0664f5d8f9a3d6e3d487389eb302940624f578a9611cc3394f558a7a168a7a9c53f0b451ede13487b69e5b157c79640cf8dd215142f440cb819600140674f098aca170478482009ea3125c0bb4f4f8a9619aa7a6c0e100a61262776c48d091e3bb27a5c5590c193d2627884789e8f12fc2cf86ac9e8b02a411f439d871e0e723dbc037019a1edc1aa4f439d5603327a0c00301c13cfe0ee8641051d3cf61dc83fa9e771ba41aa45cf8c32173a79cc4b309313cde29f85a49e6b00fc23981369e670fa42d24f318c4e16920ffc05b03fd3b9e2b484988d6300fc77346a98d52123c3584f2f8312061c00f4f2d80aa0802795c7e30f893ca6290860c9e4f015411f851b04013a9e0c3832e835b06b407047b78dda1b94755471983ae3a9a37cc7190e75173e2d685530b9e143c3db87d10f591bc637884d70df10eb61c883ac9e4b016c24c4f238ab21692790c5590b453c7e0eb803904c607a278ec00f026d17ae04f85eb04713c6e0eb80410a9e07ba2e8c7b70ba13c661c980570846158c1e14f178bc23c562db85b909c13c4e0eb854d0c8207c4003828e9e23190433547598b7608fa390c7590e413c3e1c880410a9e0ea2786c3910082153c1d547598fa21d62785c5bb0bc93c26006823e8ef71c8c3e1877a8eab1f0c3aa4f078b8208fa2f5c5d10eb21f443db45e78bce144c2f54f058e4a3c0e3f187449e0315042d04d898a8e1bba074c48b0e921f2c3cb40e781ce00340744d378c8219ba4bdc97b0cb2262267bcd3719ee0ad46c44d3785660adc69b4c5b98a6312c13a8c5a9dff08cc11585430b413bf605784e09df7190429f86689df3316c620827b18a53bde29686030bc93bd62da86149de719dc34a8ef187023bbe3e487cb0ed93bb6284870909b610922d5c9af136e15c44dc45a98b5614442d44eeb896212621f4c3e907b21262774c5c10c1d170e2e1823e8d971b34365852c830706040d78183003d0ff61dc83bb04010fde1fe848d07ed3b9e1c884730a960eb22dec5bf0b7a1382772c4c102ed15fe3d0857d8fb21e32286c57f0a1a15f2771c18301613b8639f8edf8fb21e8276ec33b05d60de276dc4b9088a3b4c76cc4d50a153b5e24486fe9dab0edc2154ed3876e11142134ed18d921c32767c6c30ded3b3617f82fb1579184e6258c57041a3182308c6130a361842765c7450fc61cca764c6ff1d8f1d343d487ea865b1714270432b865a137c1954181829206040d74ec586b2380a761c60701c93b0629f85a09d7f05ec75a4ebd8bae177c2964ebb8926123c04783f89d7312bc75bc2e50d213ad61ad8eae9d67127427284fe9d630b5c16989ea9d5f05040cd4ead895213ea755c0a3014e1382754c5250a263a9e01e81f09d4b045c1474ea3839e078a750c037018d) (ReplayFast.packedGroup 6 0x22245ad8b8d05ea401238ac0010f3a1c527ebc2db07012d6e5ad8b769e0f1e7c3f187451d7d3b9e274817b205936960ed8f06998f04f40ab4b5d89ea41ba5adc15b11122c8c17a835f21852d5631386f096a313d43798479066e047c0c84ac386d23aba444c88916b124fe33c82e30d2922265ae815b110f13a40bd90570f07129c27f4759876e400a13fcd1b02d238420adc27f02b62b1a397c7750e5d056e591815b05ce1d62394d01d0e511d7e3f187828eb306d41818e108e7719dc561473983b61d620adcb23036a272c170873916ba06d44e58b23037224fc03384f30976221c44481850d861cec37783030ebd054e0ad848302a51d7e35586a90d0219f429e84e10b7214b239dc6490cc62d5c09184ed09463f5c0ad4739830a13cc3618b23036a272c25782f90ebe1ce45af870b0e1a123c24b85ed0a1606bc270813f085e107406883ff21b62d5439d840d0eea1e2239ccb51036a272c17c84af0cee048c34a87cd0f521ce40ad8067037224fa5a8c4f30ae615dc5ad906d16a12d961b38ef28ebf06d44e582f9095e0d5c1b98b5f0cee04fc0fa82cd0ebe1f8c39990da958717d431187031f8e1ee213fc27f0392369413f8acb16ca2b0c59184c305ce07d47088daf02ca3b9a5c5c6a71f9e3e325b2cb2315860b9c19b90df159d09fe6d28b65198e0cdc59182e7218209fc3618b2313aa438c7b98b9106ba2e2a871c35706e62e445c5c67b027e07d41c182cd0e7f42043b4427fa1822c8c66382e7066e1b0c261827f1ee62e441c1876b0fb21cfc5c58fb32193134426481909717047c0949035170509fe26190c1112e2c8c66382e7066e0d5c1b98311172219ec0fa83830ed21dac3f187d90ebe1f843c690e3090606ac86487030bda17d413f8b8b21ba07ea864c6490cc62e0c2769094a183331c59182e7066e1b0c86090f51ee643247f489dca1eb0b9c86482e706e62774875c4a921d5434680e876ca1830614361814521ea3dcc0d790d1218143d6274833716460b9c1ab90d5a19a0df2860c8a121824352879c48309020b32878c4a121df04a432984ed08d143b63b98382a1d7048c874c13f21cf055c39b87cb21cb1db41c150e386ae3bca870d0511fa23b725b2cda5060a331c19b8b2305ce43845c68ec506e62d945c850e196ee437e82890d98f4e1ea43b88382998f2d646638b230d860dcc7b98b5d05de0c1486c8373030a05140d78887164607d48608da08f7b1efc3de4cc7998e2d627c0c4911f01437634085810d4d331e59182d5198e43664e58fe9824636ae09f9022998f2c8c0fa8887028a3fa45ae84c31b5e15a40fd427f9b3a331c13f8daa9fd3051459181f505aa2d7c33d88870d120c146d090a503f62d5c25b85689b4b3fa456390d90d860dcc7b98185065e07741988da506162c8c16d835903ea36d47848ed09b4b1b0c1b98185065e07741988145035e02a47938da4a1b31b0c1b98f7316b22d7459184a721b20b8c4e5813f21b61cdc3e587a32061436e0918156a1b30dcc0d886c3030a0cc40a281af01520cbc0ee8b231e4e0b8c59181f51b42368c0b48cfd0316032c6454fe99fd22dea86bc1231f3d43565af8da596460d646d24fe99fd22d4a869c3610701431637890c50d5540d633190349fd32dcc7f48b22a1a30d8471250c986ba43227f4c4e905b60d747f450cfa1021e7a82dc4a320b543363b487710fc61ea43af87a709fe432e24184811de543262748fe98cf607d41c087690ee21f8c3d4875f0f4e3fa416650c786ce3692309cda7042e184a862c5d90ba640626d2c1f51b49430602a81f89de707d41664b7f86763fd25b2c3570cee2c8c86087e30fc21c0c2f6875f05ea06ac2fa85fb07021dc43d487a720a22dfc5c581f5059a120c779857716ca3b562238ed4a18741cc82850c185ea42fe3b48380a17b1fa485dc7bf0eb542e60928190a13b19dc35a83611f691f5e348909d0fad3ff60698ffd06fd42de277812320823db40ab50b585e2048c32890a1895e4282859c4af09de049432790b188d242be8448690a15b192437950ab8d6a3e3a849c12521253e3e1a486511f1d42a632f852ca14f1a4415a8156a14b129c75986531efd428e19d837ca09b139c35a904ca143055c7ae8690a13f04a427686531f2542763ec87c6a13713b4092813d1f3d4266764819aa12f135c26c832ea12b04a423450938c9e11a2848c19b211f3ddc1c0508d883a039a845cf7506fd42262be87c6a10f020403b801ea10b194c3484fa18cee3e827c7c4a709ce3e3a841c02f019142063f1875ea0ff1f1c3484f2b9e561d7a83ecfc70f8941ee1d887958fc61e5424550798d061a1429650778de61bd42da85450bc941d614582c8a0e73f441c0507189a23eea837c4b708f141b6228906b8972142a3b9c7750ee541a63f487878f7e1e1a833c1250c9e3e7a832c6492025418e35e870aa0c301a40ac505f86b20df282ec4f3202541660bd9058a0b704940ab503986d240e282cc4e909fe415e3cf90558fc61d14829c3651d5d4146253904f89d213fa826c6ff1f9213fa825c4ab209315c434a4faf86d63eba27dc4a5087a13ea823c44f0855411635a8fbaa087163481e852ca0270d3c809504182460d240c8503f80d20552815c67b205540f62e986c10ddd40ee2a181eaa0731ad480bd0171d5d40de252843f09f9)) (q (ReplayFast.packedGroup 6 0x43c432990aea36f10248dac4cd0df946ce26886fea3630e841fa51af9e063f1c838d071158546b61788653024e42828d5c52d235310042ff8424a34f12bc178910aa34b1ad433b86fc86530ca42704ec981a60dac764819ea3473eec83e8eb89ebb462c7ae82f4a34300c4049519f824a4676172907ea337005409751998df21fb2899c0a91b491e163a487852265465e8c58f5d1d71465633b86fea32717ec38151038c92440a210c5bd0842101217ac2e505e946461db8426a31f437487786f2a31b04fc16b8158a31704fc1728158a31319dc8265187892a109a8c2cf85033d460e25d850aa3031234285517f86d63b9a8bec13d02f606628bdc185035d45e637284e0a2ef13a427f817b0f3e3c0c0cc5175811a12fc2cf912ea2e71054270517185ca055a8b7c149003d45b633b916b8d6a1bfa8b4d0c90db5450625f859f22820fe2339c54b075119b633985150cd941fe251864f09d611a47cf857d091241fa8b3c5331d4515fe27e857f08d145962b28200a2c716f430751618d7a1c328afc7150e6145768838f850fd6456e2fa8702a2b30b9482d51578a820ea28aac4af024a424c8a9cf9d02a945268a4868ca2a313c4258850aa29f192475c514d8082153c0f8514b9efa140a8a4c48507a5451e35e8708a243448438451459f061eb28a1c4e91d59450624986aca27f12d4354847508f21654820512d85a23fca88dc4930d5d410601f83a88e271c4c05f4fe58bea0d9c3814faf8b3e0fda7d1c6b51f5d3d862a083a48e271c4c39147cb8f9618da793c3b707e51f4e25a87d29e130b848964ef7806a2d962a383a896bf00c401a84768fc7014424c47d98c921f5e08f847a8fa713c428547d18cf61bf23a2c2e90e891f2e2da8ef68bd714dc2f547c989ce1f5a3e1c4ed16bd1efe2768fe48f6b19ec5b247af89ca3e8a3d6c4ef20811ea60ee8f608f3b0ad488d4759888e1d620f1c53b03c51e6e0ed8f268f3309a4066479783b63c2211cc1d304710e661c7839887370e3c1cd47178f521c5a396c7a90e591c4e3e187128ef31f4c3bc47538fa61d4a395c7bf0e55122e3e5848a8ecf1f2c3e4475d8fb21d72269c7e309a504463f18110876b1d9c1da477f8ece1ed23bec7670ef91c763ce871c8a1f1f443d6850e8e631ebc28744d38f36134a245c79709151c5e3cc848a876b1dfc1da41118e620442000c71700011c4e3898000a27b190408c828e9d7319e475c4f2d83b23cb27a2c1db1e893d960ed8f64a277153469b43fd83b20ff289cc5651dd1170e0ed85c283e3075c0f841ef83ae07ba1d2c39107490eae1c883aa83d7075c0f541ed83ae07b20f4c1d703d108060ec820083fb07640fe41fb83b207ea0fcc1d903f110161ca8404874f0e441d343a987220ea21e1c393078508fe0ed823e851f07741474ea583ba3a9289bc6bd1ee53f3e3418fcea0871aac35490dd0cfa410a89ac3b9093144ce0cc9131899e102a897c3b708920fea896c13f0952056480f8eaca25712fc894c5990d4d449e83e8690989f07d46275125821a0262891c51d0b453e463428f90a243199c32f8fe0a23f174c83c511d876e126288dc2af056e35f21f0c3e109311e3e32c878ea233049488bc2e11b55445632c91148f1f13bc1a486db02521e3a49fc573127d424e25784ef21254456277834916bd444e0bd90528f4f13fc3d387a90f9a443a3ebc4a70fad4446171910f8cf21a42886c17b2071442e33b86b509de0d2432887d78fae1b6a884c3672099441e09e819aa077075c81d43df87be0262882cf750701440e08f8478a1df1b0435f852c8f031f2c3c04b5596aa1aa2871c52d1f0e19f435347758bb2438a39bc7370f961db41be47438eea1d0a873c3370de5438e2e9852ca1bf0d641c04fd989e641b25b3c6950f8a1f863f187e10dfd274616d838292873df434a48899fb2120c240909885eb19e434a415b96461b0c0ad8197111213cc5a9894305ea12ec0e2850b089a041417389d116ce437c1ab8f7316f5437e09e90db82f6438c0cd4b679286273a4e8cb2305ce05ec1b18cd1212204f406c89d08f1b11d41cf85e48e8b0cec09190e685eb1d145918b5312860bd40ad888909e6065c86d84b90b522d9c5b48b930aea1e325b3c7451112056c0cb84f316a6250c86d84b916cd436e591850b038a043422985a916ce27645b48b9300da15d46304b678b522c8c17a90db16ce15dc3c6c30b1c111d165a9894302b62224279819721fe126c258835f21be05ec76e87690ed61f8c3ec87450f1a066c877813d13a5440609184ed0ca63e7a86fc33b21bd43fe28590fd88ae071217ac2f505e6276287dc4ed21ad437e4ec8b85024613b4765494396a622240ad8b23037e250c173835b02f6437c3f1874521f3034c0ce50f79f061daa3b0c7490f961d8477950f58b6a41e2871c7450fc6437e3b490a2a1b715cc71e475b8f7e1d6c14450c18ebe1c92837c6250f921f2c3dd5035823e2d4625a903491132c8c0ad8b5111113e4e357855d09312d7e0948f929397272c3534b598cfe1aaa5a8c2e72009272e313830f0de12226444815b02f61b0c5ac84e916a2272c7db8b5f0f3d2d460ad8b59111205ec36184c316a22d7e3f1874516bd2d5e094819096a313a439e879f1d662d5c3318b5096bf2b0c7578b5f06ae3dca5adc2a3053a0642444c15b1646) (q (ReplayFast.packedGroup 6 0x46b2030ceb30f4215f40308eb30f4640745a98125027e408c16884d3076a0d3c29cc36f0719134e759812520461e7c7e38f0305ca41c456743b5a2b22e6a160c34f0576054629e86f082232d4c0008a5124a204440db8b7309da3acc3d0857d212a19244e784d31d661e842be84ed024a119c3d287bd0f4640747c1879f027e445c1da905b02aa2c8c0c882d102a20cdc35482c10de215b4221921089a70dc489b42bb8d860d3c0c2836d06623c2c378411196e62b1c759879f02223f1c781907124ea19fc4ee41119d661e847c184ed024a04f4773902324420d5c168927e8003494452881110a7200045c28b8713a6019609f8679216900065a9800113aa2e3c8cf8b8c80033acc3d1901d00020aec4ed40019d661e842be800100c343c44ec40019d661e943de87a3203a1e842be8f830f3e13b4092909308d2119c567889b113a192c32a81b7027e25340aa844300ca01a4030800103221b5436983990c42189426987770b62143e2a9850e800305f40bf80010efa0e6229ccb530a722e0c5c392511f3244245c44539a4a22d4c29c89d513b63e6488489dc8a7304449288a5116a614e45c792511f322e442f8c6b50f1d14e609284ed16a640c43d087a30afa40742348649158a14e44a7813f222e408c0aa8b2305a201a40a88b6a8a732d4c7cc84ed024a40c43d0857d08d2192c7c183b5031e064436a85388bdf17bc3984539824a13b481887a10afa119c01584690a720e3c32487a50f7a1e8c80e879f027e445c811815516460b440a882c1088601a43108b6d11160e642f885ef0a1e1dda1dac17f02fa134409284ed20621e842be8467071e11a432487a3203a1e7c7e3813f222e408c0aa8b2305a2009c0a882c100d201845b6888b000219ec37e87950be217cc1da42c192a20b044a04ac589da049481887a10afa11a432484670f4640743cf81b7027e408c0aa911705a22c8c7cc815115a62b14160c67b078e1e52088d25114a2065c0e382c10222274c0bd92a71705044607689cf024a04445c7919d1719044609e812509da05ec773903120461e7c3d087a31e063e0c2be901d0332063c2338155013a009c0238111057745645cc4111871e0494849889b0576044438942c194a22d4c16089d317063b9c7cc836b17110b06528925116a60b044ea928113b549fe19b838c85832d4c7cc927f027a04945c8902305a20b02954c17b254f414c781879f206149fe0bd903906d23b9c5c742c1827a0494276819717223b9c8189023222e0b043cf87a10f462c8c3ca857d203a11a423381550c920f1c0a8927ea54b1ccc7819278a547471c20752a1824e4a7e16b8f9e96ab1af47f3867f226e1c241c4838716a934de2a28d36a53b07cc119529b85ae055a94cc0a5047d4a5e7599295a35e1e7a949d0810e654a4601a83aca51f0e542704eb78ca23ada946c0d903314a2e7be8eb29fd70dac7f5528989ca13f2943cec70e0541de35e8389071641dc386525d8d7a19fc89b870907120e1c5ac86af0dea198432d855924b94a1635a867b1d914a0e06980f8a21319ec88452819f863e644ee527f958a2dac7e18b6ca4fb1564363502b8d6a40aa93dc497035d3d760348f5ca4f30d947f552778d8e1c2293ad07113ba0dbc83152738b8a02bc11f5271827a049c16b81571f3e1ccc2658f03158549be3b190251f0a49b63f39070a4d70d9c1645269807207c2933c6770d2149962c585970a59498e37a854520c643d438652618a8a19ba92fc54524bb16d4296525b9efa3ae292cc6c9065d47de06a91f70819495e2cf86aea4ab065c0e351f581aa06620a8c05f02a247d48a0525386ca39aa928d25113a612a45c15251894612744ea524f8efa1d5a926ce2d08ca346a925c6090c0e14b2924c47908ea1bbc0968b64a48f05ec561524582f6066a921c3c3093149060948d3aa1134224346523f8cda48f632c923b825248e61a48d38a3f747ec0cc52378a7e3b0491ac51d0cd548ce2a583a4a463167422883fa9dc3488477084fea45f1f34916cffb09fd48ae31f866aa08713d43319042a4531d9c3485227876e1092912d0ef0ddd488e3d18767221f0b6488751699f061f6c8b451498ece1e048a4522182f6064290fcffb0a0101ee03d81472405447e2ec911ea087130c1809042a43b130c2cd83010d5d486e06e801ea433166c18086a8a42f015410045d18a1e174290ac67f0d5d484e07e8426a4231724312520f9fb613f2906c6bd241719fc3845209891a12540bb52078cf645aa902c5950a59480e261830102ed48062a783aca3ff19e485251fd8f0e1e928fdc487081547e62f9840f081a121c8fbc4cf033147d61cb8466a3e73f1c3af86b50be61bf4242840ea3e316d42f251ef809e08b28f6c13f22a947ae1cb864908e9450e80f9142a31701a48c55159827e45628f4c59b0d51479e2ac860ea3cb192423451e380760ea28f0c6451d49477e20490690df9477609e80d502aa476e80e8784a3b3111c8c85153a2a611a28ebc4eb024e19642345199a332416a8eac59f0b2a0ea28e9c6c30ddd474602580929ebb15c47ae51cf86e647228e6c0932397003c09751c98d921c2a8e3c7870e9547160938f9ea3871b0c27051c18d6a1bf28dfc2f102ae46f62448690a1cf439c0c851bb89e6142a8dcc03701893e767ce8152a36f1d7c7e391b6a15f) (ReplayFast.packedGroup 6 0x13cc33c926124fe26ca930c679024604fc955523b8cda49844d989bb159a48ea930c4af027e154c09187350afa43c493c8b0ca0bb25040bd926119e219b482e8acd255a283650683491d114ab633c927ea557404c953c64921414a962ee86f4a4c3250491c8a03248e1d1c2be90f113f148e60bd905d895e048c1b2809aa00f0b4417d82fd23ba0e2c1c489410376401c516905d0d9e194433681412472269c8d68a9ca4730da4747505d8cf2417491c89a5133a269c27984a124c2404a82ec6490ca6417291cc4af247213cc80992a524e22a2a952c4f3095e19e454e92618d861bd42a2866f0c820cbc0bc8ac324521d2291ccab124e22a6a803c2d105f60bf48ee838b071225040dd8cf10cda2a243289007131e28c4918c13f235b049c8d650078ca20d947474d21897248c2678c4f3170d30a60c3828e9283070c0dd8377254625042798b8718522a644d18aaf146e04fc251867b06d2055c9388d351857401c3994c2993fe1b0c09f86f30dea19242a2866f0c8230a46158b0b06d234d4690834505320004195825b19e130a62768f9e970f418c35e86830de6498437a4941a54619b495289412472282a4a0c94118520d24688494192822e1a952d2a31532268c4a08aaca5474a8c54c812713454a8e091812914154a7e322828ea2df052c8b7529b824a128c940c17b013548e650f8659247149fe25090aea0bb417454d52798ca248e293ac3710e15498e229808d09720fea86bc4ed027e435a92ec17b220d494e2ee86f0a31712bc8c55251824e2502912c40509c148467c28762a3cb4a8c0d051dd85f604ca8d6c4eb1f3d42561d890948f231e442344755994a09146eb47238eaa1c8a8d1c59d08aa0fda8cec5dd04e545768ae919d1b96093c646519d8486091464b515d9ac232141248d56a29f090c1238e1aa25b044c0a651179c3e32941248dd6a1cf00f485bc54d03e13a362fa8e8c958b2b140ab43ed894e0fb285ac5dd04d9026e09e809b220d42ce01f83aca12b01a48ee5093899213fa7e4c7031f9213f21f6c4a1095e28221eec3ed07ba126283bc55d0ab61262838c6911d72128450441518a7e0542814c2431bb12e0e5c1907120523952838c29d054236325c1cd9b17063a22564cac909f9406e2a4826703e13f0635a865123453e563288b9d8d6a449c37f4b998c863a925cac6411d492e3e002823e928313ac4a04b8984c21ce25c3cc29143e2c744c484a3027e026c93c4b858996132484c4b83853239725bec23d0a591d963b287ec96d704fc8504acd8ca6194450648a38cf242ca42dc3b7088e0fea3fdc4430a011e6e1ad814120160df2000c00116e11dde94883f28e2b0b5c85b45b18246408a2a9c1232535000600089ce89a7050493c41399f06064a000cb53027206ec0e18a5100022b3426981bb158e1e6c27981bb038616c4563817b027a1ddc2a945b189e606ec34484bb2306216c38a87430c9243742d886a916b2163431688a1114648922d8c389071644dc37886f31142228c2ec90ee89a72d4c26985b116d6049427687fb12822b423fdc12509da04f47cc87fb173916c609285b096d72e6c567894d06de3b4430280e716d30d940698ce2959b06ec0e1894b159a1d0c3248b6920ba2e525b4c17b0946445209cc139139d2b263f0879e82732b2452841338272001c0994ac996e604fc16b8ac896c70db41c64b55827e2b260929022958b40743d18eb293b747f4207485b95a6216c42e8b54929f193c3484947897e16641f94941827e1fea44eceb30f4215f4878489b8abe08023fdc2d720350aee8f48b22800329445a980010576274c3fd889a912b0dac8ae48938d7a0d3c1b7926320251fee27981bb1592185c4498b850ff62e2492387490ece453c80947fba0ee0b943fd489389e606ec56481c3128e224c44a91830c962e24923867b06d21d247c2901d0fd61c0c2f98b7d02460b5c222815300d22d8a44dc1bb1592226c5c4817b20722e1a44dcb8713a606ec5648f990ffa2e12445c00501251ff6257813d02f60b9485b47fb86de494a15dcb5300020aec5284777a0ca1d0e09e817b09460494276915308d21e2c3c98f030e863f040cc4655a48e3e143f583690cf6456a15dc2bb0ff6273a2a9c12509da154c32a89511f3e1cd435e87768ff7049427984ed027e404c324929e8f37128c09284f309da05ec56187470afa4794809464b89e6192a3bbc6491f06439a398c19b1f2a11a238ac4f303861fec3fe894d12a2192e25d925c85770aec4e745ef8fb61b6a15dc1250376070c15d85b18b6217bc8ce8ad08bdf04f495291588b631a244a7855320fd0aee0dd82bb09a72b1c1dac17b20722de215dcb771f322dea000ca5100020aea160c12305e2408a15dcb8313a6044609f812305ae408a030c7150bdd0006088800124a2294403089cf16a6134c09281b709da185c759879f0f421e8c2be901d08d2119c3248397069e16c41da864b0caa1ddc378813f05ca445c33d81550f2a2c8c02f8069075e0db416082bb16d20fe42a484910e6208c23bbceb30f464074092834f09da1e842be84690c92055c09d86c3030a0db419881af1e8a16ec37847318d86061419881af01521e6a32ad1591299192e75987a3203a44b22d8ceb3069e04943d1901d06e244b41c6455385ca2532030c06113aa134e5c6813f0cf2)))) (q (q (ReplayFast.packedGroup 6 0x20d45aa8810970f377450490630722148c1a7848f226e4bb45c3532581c20fe423084268f2712bc27681250f2611a2987c7bd0f494c3627a83aca42f002400b80cc9bbb076c1a781dd065533c62a3854b0de1312e98082150412312a504c6bd069e4c9428991370e1a418c3418685071a37741f6930f242e33c437986f11d7a28226d8cdb11c414c069808c469e83093c1048c8a9b6335c41278ca699e31af41a78513071a0fb483186850926123c38691370a8a152c37a8cf1261a0c2426a81b302de0fe46d8860f08c2109c504826d04e602947a080c694130d3c83186830d7a2822987c1511fc24c3a90bc6850d064ca437885b51d7a485a994c54d0cdd4c9e00380c6a1eb38646b482431ba5395e70c8c9f049e35a26eec4f521e936c6302845b0c7133fe0948cfe98cf37746d882751cad3136633821504123132633cdb1040e319a992c34f20c61af438690790b6a170495a86f4a647001400a8130a64308246b0531f8c4e3d5298ec0190016033298dd0970de9485e2a4921703d94c661048d628aff12742bf531385160d3c84b9312a62f0d3c98ac3ed07191cbe39787aaa6270d3c831848f0d7a1c3489b8b870dea16d498981db21ea0e44976c477069e418c1c6816925d94c4e145834f06554c462a681eaa61f05442d1530d871a06f4985c3ed061143d61a79063091e1af43869137170e1bd46c490f4827304e43a353098b6a152490b81f0a5db123c35e84f51b124bb2983ceab23714be66ff8e11052e0a541498e491a36439c6b84d8989ea199c6c48474a5db4be400c92eca60b0a846a5530383ea36da97cc4f50d7a41e433392f90ddd4c061078d4c9287129c2b9894309fd4156274817b2442415439e52ff9b8e37e41238d5ca5fb005409b52ed891e485c97a907900264bb297dd2fb25fa35e41578ceaa5fb0ab41558d24a5f7393c68e82b71ae54be624792b708ea151c97a52f7a5ee324a84fc4a1213d4bde1228d5ca5eb006c00e9078a5e715240f552f1806e04da90bc009001641e20cac565242d06360c684cb03294bbe2ad8686a5db04bc00f839108ed4bae27a85d90cce1bba974c40d25cf131c27e52e58e1a1c3c34286c6a5c7167442d52e180764b7e05080c6a5bb029406352db8c72107431852d9807a11f296bc03d008211da96ac51f0a46183a969c5130c1d4b4610086850aca1c42962c39f07f1452e1ab85ed1da12e160a08679094e0da45c2911fa52a13fa824c6f5223e1bca165c767203a4b120eac4a7087a452c82441d183a2075416552cf8696064a966c1dd03b60caa965c7490762122a964c4af02ad3d762578f5ca58b12bc9628eb8a58f133420452c5a206055a95dc4b109e24ae43208ea525754b0e32092c18a8a19aa95fc4b109e24ade23a92b708f14af675e86f4a57719ac2a58476a57311e423a8117256f00fc09752b589ae1364198528786d24a1c923507d8d2241f437e52b3a1de48aa958c5690401462e09f8679095e0ec4808918aa55f060495181af030613741df8426a54712540a584272517100c00f5279885610a424a926b89ba06ba91dc5b9080948c625983faa45332640c58e12a3ff08fc2e085bb0c69478601b803b08ed448687786f4a23f1af488f9120a3470cc48f0832aa28714f41174079810601e400f501b8072406a670c36519c142be8a1905aa14f45341174f978d923e5a838c77f0ead41760bd9023a0ae3aca810c59d0c6d3e7e248849507f12b3675c8f7d206125061df80dd084d1be69458eb887db1be41f68acd05a247fa3d9c5210cdd1e9e04691a287db0e2456687a70cf20bec4a083ed0df21ecc168899d027e40847cf8a9d0d860d3c0c2832f051649ac3b190811ff61f1427f869109c642b27cfc7a70f660bec4a086f9159a267409f8845108e19e41f682d1069e224c2718f9f1c4140863d982fb12821be456687a7133a04fc42288470cf20fb41688a310d860d3c8108a9d1126138c7cf83651cf5408609f836924de0b24145832f02f22b0c04d8749054648a23d3c2fb12822b341f686f905a2408432884e70f4d40863d98a9a9f3f13fc3d18767203a429a566c7b305fa2b3454c4f7f8cf64132566c6f90f660bf417d92a305fa0bec4d184e5093a0b445664d378cb21eba566c13f2041283614e82c88df31ecc4a082fd15421ecc4a082fb133e1ecc4a082fd05a21be454b8653024e2b34361834f146604fc1b681851f3e0cbc2718a0d20252b36168923115451be63d9894105f61be454b4a0d9a6e1bd237cc2d1024e04f432983ed02ae1be43e7867920e1282626c909706620a3c00a823e904304f42d847b390420bec17e87b325462504168813f2046303a410c7b305f60bf44ff47b387120e2c41047938f261be48ac457b8af601cc38ec71d0f6520864a082fd05f64174857923b24f2282427488210cda2b34506482185f619e44118821128228241f682d120c61a143418ebd0de213fc3248f7ea4f32504857927918054aae20e845ea4f30b447f45261805e031a91dc37700020d1471051dd851e0cba857d05d05f625048ee82fd05a20fb432984ed025242c46a5867520c619b282ec2fb128247741f682d120ba04fc2a987350afa43c409f8123204634fc1b38c26a0bb27e433c83ed05a242ba803c0071e7d25068ee82fd05f60b441c5838903762504803905d2476) (q (ReplayFast.packedGroup 6 0x15240f853fb8cf20b9490dc1412141036e06d921aa7f308ec19853f78a9a07ba7cac6771f294fd61b28ce2a7e73c0c269526d8e9249b29f8c3651c494fbe35e86f4a7db0edc79c53eb86de3b4283ad02520e947be8f78234a24f192489353e98baa14b28f7d1ef012542ce2a390b2a6f70edc9bd53e78a9a19aa9f2c429085a0edc23053e38d923bf419853e1809e08023d9c5130f651e36259878ca03f331c80f8fb6a7bf13440ce53dd867a0df47bc876b09a21f6c19e86510db54f6e1b0910522d9423e0a0908ea7b319dc2fa935f86c24d7a9ebc003000a03829eac4b9088a3e9a847c0d306be423c0cf506fa0de1a529e9c3810e7f1cfc16453d1827a19dc1b193d1279f3c0c7e393ce86730ce41c153d185ee1da41be82f7095e1f143998691056a4df23f0c67706c60e04848876909a21f829e7c363279b46542689106a79712bc17b8694a7932b4c5c080d512a1453e6b5914f1ba94f1e328865317914f161c98498a78713d435e8eaaa6a30304061801e9eab3d5429e9350a78335bc72082471bad4efe652846518fd4ef6715824d1b9d4eee0a1811ca7734bcc0f5854d0ddd387e70a8e1f08ca34429dbce771a66119473653b5877601729d9c3fb07ea15041d6508589424212422c845108e007a347c68f09021a5a8c8c44923214e3e341828ea35b19648d64553827e154a8cbc4af232d108626a84209ffb0d7c7fe4693895e1a4a995c2fd271d35de5f08d76a62710dc989522184264caa7f2c67b1fc915fe272857e858f0abc16342f5895e0bd2902c4e9244134b62a592048ef70164696404d809a1dea447c0a5111d4ec625d8b58a3af128c8eb41e3839e078a9d7c78b1e06441a322c6430a42147430786450e214dde2589376a75b13cc8c1506789de419a7bdc2df1ef54b1e2f992c70e013b860948ee0a51710ac21483bf25154eae27d843d0f4a1ef431253a98d0a1a0c3638fe10e19102621883b108114e9e270842181561082349c67905ca1a4a3c7d11509a21e3a770c4e5093a3b829d2c393098619fc24c48919122235a9d1c6530ca2238a9d0c0890b491e4632c87909123234c2e68890a73f1f943ed86d6a73b12c42788474a7330e5429183930a3e11349cc539b8722149c28b84b70cd611d29ccc60d08494e5e97d8d31052633e29cac60d0859137e26f86f4a72717dc2fd88f4a72312240cd538f8b3608ca9c6c32309c14e2e1238e0aa7131b0c37a473189da1cc29c3c8c9086223029c2c44f072a0e4c8015383989631846b482071b4d251e1c88393128d4e0625a84768e6304a40bd87309fef0cec7fb537f828a12627fbc1291fed4df617b92c8a6f7036c2018426a6f34bb42f085b70e113c9e2238f26a6ef13c423b520588e60eaa3dfc58924091b7e25187be8db31b6426486dea6eb13a488f537382f622229b8c4e726df4a54280536d8e9e1fb48c9536b8992134481653698e9e1fb4380536796660da4559536580764d8e2a383aca6c3000c00280ea971307740ed8332913302945c4485d8c8e14b240ac839102a21747738898a6bf0e047ba8702a6bb402c1c0535b8a8600e40f65359a1b23aca9abcb85105d4d562a18227268300cc0f6422184424d029a9c08903914d4628d85e4a69f2ab451c8aa3170a2ac29a6c90f123e248c5c2891aa69715940fd53498abe07ea9a3c05503f14d1602781fca687013c0fc5341809e157c0fe533f821a18da99ec36706ca2b025d1cec70e091c8e2528ba281771c8c05d533b89d2129488f48898d6a2222633c67718cd4ce607680e6a66f0ddc1ba533581da031a997c5c1265d4cce2808503098e11fc2055289893a4a22998c67b093a4132997c5650c294cb626186ae858f0a9c1558d8a858b0b1c24482c4a657085462b5329897e130c04b477b82be44b205ec02b07321dec05e532580b60154213402980523a8a98fcf0f075200d411a531787ce3c3a68ed3171a3a0ac46b9531785360a6467652df8bf61c02696c49722ca1c2267accf51a5a360414f8e4c81f700bc07d92de9aef2f9c2188bfa9a470aac14a8d5c99eb33d469182ab1aed33d6149829519e94c4e2198be497c310dc21e8be0a5db16d42f04103884a10b40818460a36f350c6c982ab1ce1446625a84f50cc611d283ec603077a10926eec53d0a8a1a9a6dac4a50a05173e29785ce98cf12941d884310bf6140c8db879e970f01549684b55895615c48a44a09894a10f456449c5992e35841298e1a87d700d42a083eb0751227e2dd854904b61792447c2590072033243ec25b25e521ee16a82d7138921de0fa83671b6920d626484e9151619dc83e45778d7a418c342834f1bba28242bb86f50de2145c29187a9212d15de1a78b8709ea4c546ee8a090722418c2478493226e1af43868685263e15dc5c38523069e004c00c839509e620d40d9860f071a06f40b793248aef2e1c27a8ddd14120e440058523003a006428b801326260d3c83186830926123c35e870d226e177431393170c524b4411f80cd03da0fcc8ae888f051e319c44f8577164520d65c384f51bba282400585230032145c1a78377106a03340009317047e07b48ae4835970e13d46ee8a0909e6138c009834f20c61a1433a86bd0e1a44dc2ee838d05a20fb40fe931f11aa20d4473887b0ae607d46d34835906a237c413884b223221f241ac94310ee) (ReplayFast.packedGroup 6 0xdac76b8feaaa4f1a0435755258f3e14027edc4d31fb61402a91c5430e3154862a28670aa3f1b0c198551d8d6a1b726c8c36b1b21546e84c8c3aa58f1c0c24292c6a5bf19fc5ac86a70b360c0a6c8c6b525be36443f584831ff6521a6c8cd9125bd461625482dd0f3536463f580d923092e9e17087b497432e846c88ba6974310f45d055158f7e08d29b5c0672a29441e3f58fb79ff63e147db84cb220d4266254813d06d219ec88f936b09964262a8cc5cd0db9545e2cc83f6a03f12a480f521fa43e1faa784c06d1e1154561708158aa270dac96f5511802600641c980e1084d543e2c686a8a2631d7c78180d5033e06742439130a94b04f40cf4f9f811e3e7a813c4a7294940269b5813d094e19dc8139008aa1b1584343537b88924deaa85c58f2a153d6601c8f589f3f13047cf8176aa17160c29654bf85be52fa848c13d212154261248dd8aa0f059c11955058886140a4adc95b12a6110c5d3495b887e10f44ad550389ce3dc203ec07d1dc93b7e76f86dcaa0316741f954ff81b225e28fcc0d523f14a9e08f92a6a3ef03548fb8487081d4b9e3a58f030f0e1e7c973840aa9fb41f4a7c54fba7e61e7a8fec7090e1617b41ab94f5033a132c26784fd23fa1032a7cc6cb09c153de26584fca3f703548fd54f58e963c0c3c3879f25d1400e2279002a9e7042c31c54f1877a411a67ac43119e9535e21e8dbf82f613a482b84fc9b2310f4a6b4c7398e636441038dbea11342242344ba1886e2e82a77c649221d53b60f08d86a9d719e417194baa9d304942345101827a0bc488054e78012006c09754e585ca0b2c93654e3894e4dd2a70c6bd25d64ea2a6fc64924cd537624587a2a9b711e423e84b31e1d4ea69d4870aa9b310f45cf54d788622ef2a6ac2f105de26faa69cfb529960df2760cf9128b63b043774d2d807e34b2a52c7c5294a1f329e7c4770ce611e2917d22d0ee12d9e33b8b670d2a13249174b678cee2d9a7b3c03d03d10f2617b813d095619dc9e783630f8a1ccc88386951ece0f243a454cf894e533aa68c14106b6067aa4bc4c1025a525aa67c7690ee252967e38ffb2949533633b90a4a9971dac7c190c8a9933f6c828530fa61e188aa63c6491e9153160ca822ea91705ec091809aa9130bac253835b0f365224a4554c3824e2a72a60ccf1075952fe1af8380a97b0dac0ce54bb82820d9477954b98a8e151423a54b7894e521c3d1876729691d860a083650ec2414aa5ac651221d52ce3c4874f03312eae1b58baaa96319e40ea54af8a36178aa55d4ab0f9952b63b3868ca9573feca4854a98bee4792a53cc95049a37223c8c4eb0f2140b6273902ca03f139c80f494f8942253a87bc37f21ee064aa52d0932329528e26381929e0f3c1c8284f059e0a0672a50c64f28b9527e05c8192a93b3aac202549b8b9a1b62a4cd1e1018d525e1d08b5f23c24b5c02154958e9a066aa49ceed0c0a112c26a84d7084a124c38450098f3e402484c5491894e521aa47c2f70135522614e867902820b243b18ffb1f0a5222a46ceef06f9522ea2e87c50f9a3c0c7fd9489a0123ad2a43c4e709fd52163b687670d1d42461af9090a7bb0d7c9ee5483a1da1f3a83fc12720fd4f7619e865105d60df43b68767237a4f742658f78a37b120c8de50e587a64392a40c41909313d3e23b8f4f08f151fe22a863887a715c4255876707a612148254ffd82f63ff2a3ec35b028242427bdc3431ef551ee25382df0f351f861b187e0a8f3051ca145477994e31940778cd0a5c7023c97147e18cee1f842418ef09eb309647ac54758a8e0e929d9c3b708924eca612c6510ca63092a39c40120f151c62259150a8df4e0c591546d897251ae222850a9de33bc434854698b8a1012a33c2df211d0bd62b882f49e9312c47a4546589720edc22283f487930f242455463875e3482a2bc4b123c250ba8f5d0ef28ad1dde22283b709721ddc9ea46978a8e14f41f943d38ece1e0434b91eb07a551863b683809e0b3c1407b4eed8c0a112c776850aa8bf11344a04791824e1e42a2ec67905be1a42a2dc53d0b411c463428710a8b30dac8b653cd8cce11e2813cf031f8e4f32757c13d01363abc14d902680bb0efc02e54578dea1bcc32f8ebca8ab1464294866aa8a700e49fb52358a2248d2a28ce650562361268ecd1d1afa392c14f8d28a89f145c293866aa89b08041de85650859512e2b28232a89315a40fe54178a22505aa23c51f0a4e1a1c9e24f2d84563cb411a53958a3e0e4c2918395272942c625090b0a88b012c070520180824802a21c6290e111ca639480f8a88300f40f7543fa4de0da4164543d811a08caa1dc03d27f950e605080e080ff47bc03f82348e7715c439d54379e1e4e72a1ac13d1d9150ce3218686a86307e40fd80590ad150be2588f490ce64ddaa16c3e716be0ea2a15cfc71fc950a61dd8f38a84f075c0ed826aa84308d49329420a84b3804a11c29b1be1508611a822b0abe3b02a0fd41f0a8e138436685e0a2af0f948ab541f8a8e16e42f0541d8a9207baa0dc5bb0bc1506629e85a1282f146c2f054158a261484335541381aa102aa08d4012581503e09e82f10cee4282a06c04b0121501635a9404a8170bc417789c2a7c308b49f08234a813152c01d83aca80f04f48fa5405a73e45b2a01c64127cd500628a85210bc14ffe16c8f94a7fb))) (q (ReplayFast.packedGroup 6 0x14c4aa94c73830a1b241b9833083bf077c6a8820f18e5077e0ef821518e5583633b87028e2307ec9a587108d8b1b14317560b82d23d22b04c4ed024a42c632982f12161581e1a786c3144e15dc569867b135604fc1bb800109ea1bcc324866302460b5c8508aceac0b15cc31156038c92580627a9012abff1e8cafed01d0aa557ee16f8fb2abf3028c063505f85a6417a586c1dd03b60cd2470d3a311c102ae05580e496172c3458e865916152c363288653161901c63be871f00e102f61e780bc8fc7051c3f1549da93a1382a57c24d1aad4f1e28894ae92f725ec329896a91ef4f1c5ed8659178d2386470865911ed57de33b9084abeb1ad41a18fb4a02304fc8088552abe7533c1bf55f1894604f40bd81291d96026c1548730aa9b50c46dc54519d121a2c741479daa9a1e74a284e4b856635ca6bec29d1c9d35d66be8297055a35d26becd7d0542392a2bbc36f0aed4fe600f8f2f27f147961d8843501aa4792af7c33b2a892d5e2768b56abdb10ec8fb55eb89860c0492b4f6f867613a47b755e98c561b12af3c17302ca1262adac4f32b695796254904cabc7194473b55e186ce39aaaefc2e30ec15466277834b2a3157761b59008abb719c435655d985aa52eaaebc1331a75575633e8ea4aba750c46de50a385a6428aae8d42b0f3d573e1b99136a313129c8c455cda45e0dfa916c481245952560bd8343292956d6ada93acab970d0cae4c2df20bd571e1a195c58d6a37a2ae1c2df21bd570617b93d8ab7f0ba4091833b2b7b19ecaddc35d29a556e602d81fcab6f19fc8e755b58d7a19fca218fe70ddd3dde1ac83791eee067a8d9c67f2aad1b167c686c524153d1e1808f46a05f55cc3cf4ed78ed23b5c8178fc7090246ca849c5f5212545c609f91709bd30b747d94d8d9d0a36341238de8ab6713ccad8c5dd2b5f1b0c1a886f4ab5b3fec82855ab89e22d7ca1755a98a7a1aa2ad3c67f0e1d0e661e68398ab4b0f941d255a38b5214fc89e86410b4641dc259866eab4309042f24e538922362a11cc09f0b5e08e26c5c1ff03fa016424c4d7982f61d82692c00d000a025268fc25b26a933ae6758e531a3e0acc14c8d2499d733ac6bc8d8b054635d26bcc29b056a35e2675cceb19de0a7467c4d1f9ca6347c1508d389ca70adc158829f1ca5567e0068005012105d60ba83f101313fce16e8ff2833f03640a0819eab3b114c8355061895a41828ebc3710aed3e760938f9d23ad50fe33d943eab37566c155829f1ca1566e69982931a4d56661038daeab2f565cacc8cfb053635eaaccc2b10532349aacbcd8d1a760a7c72a559587720fe2ac9c01900160322ac8c53f0d3219aaac7c40108595636007801501c956260029588ab1713942748a80ab1302a4a954fdf82f63f7aac3c6790ec156162778c10ab07129c8bb472f8e5e03da7c4cf891e9156061b9818523923b4424b9133035d55fe253857109f63df4346557d806655ee2a181eea2f31bb48bc55799c7a1a2c72452eb9c7a187471b50a989ea4bac85486eeaaef10e4a9f55698096024c00280e4849f093cab4527ba74e49ea1eac483090e0f525c3d2d1170e052c0d74e6583820002727ce651af2394c1528e4e9ccb55dc6c582931cc955de14882991b0955d62538502aae71d7c7e3840ca98f047ca63428983ea0a22a87c6810cfa14b47c3950eaae31814906556f8b7616dc198556d884a10a41df80e0aad7130c3554ced8ce24e0433549c599da0a8c6c2424faad6328412789c4aad709441298c96aad335ac64282551389559e2b49242aacb1af47f7556386ee0b7c75855618cf60b32765c1231d9547ee3af8f0323f5557e27a86bd0ddd55766a58e770556366aaadc115025d55661b0915aa36b023c9ea440d881e103424291b4a6bf17ec9af553b8f561dcc17b90d2898f10e48fb879f2a76131a834c19f033a121c24484cf09a210448348704a9ef1e7ca7b4dbb86ce07d46dd55578d921c22aaac6a10a7e48d42d34d9f85620acc14c8cfd1b5a2e546cf5553879e0e62aa8c25b27f9487e90f8fe4aa9f03b44ad8ba508822f32aa6cd291a620acc6764c8182520d14640554b89ea198c809554986ba551e8458fbeaa8b0d6caa1c14102f65252a56c67f2439436686c87fa9e8b16ec7a242c1827a0b02a02c4e7094e19dc8b68ac9280a1f9c30f94acaa830b4c1bc553d8b26161c36354f7833e067424194f6a3ef1d7c78191f6a9eb1d2ca7a878708fe103a263c5010a06131ca9e553f89ce1402a09c439261744c43cf9412a547004400b80e0a4e34c2c183442189ba108241ac4a710690b2e17282caa37f12bc8df524989ea49220a4c14925451c5609f8714a29312ac8a45153894649c22f5c4a322a5074e0e985eaaa6b161c35352e7894a10fc06a92e6aa53190433853df86d64f7a88dc48d22354f7e78193df2a51504e06a84392a6a140c26584c708fe06748e39412aa7b120ca5953df81a64f7aa9dc4cb0a0152ce06a94b308191d6e0fa875b0e954b9e1d892e6aa7310e48985537887e36d2a9ac4390a0244c43cf51fd81b247f2a99c1270afd1e6e169879aaa633de41be84d10bdf17bc3b553918b361aba849cf031f8e1c0438184d12721402e2a686709daf0d8c3b4877120163f1c7fd90931dad54be35a833d2a5b0b4c7d953ab8aea4eaaa95c271283a09aaa94cfc71e06) (q (ReplayFast.packedGroup 6 0x224c22281bb1fb206d44e789d3128a252c2fb8e472b9e18424e9cb5313a62dec89b81ab19a2035c5b749d385ba2dbca5f8b74912706ec5a981b51126264c4e689d313ae0b4419d81292b9e56f44ee49d793a6264c5a9813305a604a46994893912627363619636912706d452a888d8266346a165cb79158e5b2c0e08377000212c40e184f3059623fc446926d12992236a72857712a10b2e0e08377000212c4279888d0596275c4e68b9329ca15dc5cb42cb838213cc0e1969f111a224c1bb80010962112c4e7926d05962dda936c1c106ee552c00048939326296416b8fd90896293c8ed8a52911b07041bb80010962070c279969f0c2e27344468839132620dc52d94e5112629724e6c1c3038213cc1bb80012d4244643318073007e0e2cb3b8b650de1223621784b1038213ccb6684452d2a2ddc16c888d139a15dc1e9926d13b922367ae94e511195b365bb84b1038213ccb66488d911a224c5b656cd939e0b2e0bd814105961d248fa8b6ead972b1c5a995ef14a15b2633186f2a1230b7484856c3829e0c1cb6156c787024344830546180d212b416e946102b12b460e08ad0a97f0d7496390be9ddf19e416f904b1dde52fa760c6bd1d815b16091833b2c6158ce19d9632a12305ec84856c394aa5b060998d32ad7f048cb5b569fa2a25a7ab5ec2051c115ade33b82eb2d6d5aee7639618ad73184472356b78676534ab5ac5710c455ace3b990dead630b4c86c56af86b2428ab56c2df200945de0a09176a9cb04f4a7256aba9f63aca8bbc0d322ed4a0e2209282a72312ec9c856a588765a92963cfc70ebe17cc21d92c6ad531ad4afd56a786b60504a4a56a586c617cc20680d520d14ba6845870091470bdc4514ad183764ba456856a388ae4eb2b50cb512d3f0714b4ec37700014a4625d906d08a216647e584f10d52124c948503f895a40fab4dc35f2535476e06a8435076204f48ed90609ddb4b5c85b472989e63bb45298fd9149e244c21a899305ee04fc39450b983b2075c1164eb589da42e209cc1391d695a660d580e6a5230fccaa9854b252146ae249867d2355559e7929566ad2f0b7486b46df82f61b7ab4ac01d001604bca175157a2a23d249ce803f22ad5a4e2cc9692a40b05ec9028f6b03355a4e261932d09261aa41f983fb0cc61984948553987de1182a7bc32d06694b9e06a92e72a7253dab48c6810b021abab47c6810cfa497a772c4971d76023c3588ee4a4bf18e492f8636974f04fc5d3407389ea44643318b510d523da41c88541007e539c340867d2ab614b48778072a39b00c48e6568d81423a82b45cf6d20b535460138d50ad13125c35e9581030a0dcc0d8917b0e1a0cd4302958d271d5a1e009801d029a4f12b42c4b50d5d11a624f8468ad070d940cf568183321e7c24184fca4fb19fcad3927d0e1559fe1b28ecaacfb368c66582771b9559ee3529382acf344742d25677a232198c5a883a10de2556c78a878caceb12a42a9536b8952484609f936aa31f446433184f519e2463a7f5c13f174e48447f54ecb89de0d247655673a9764844269567183f64d2c2b3870eacdf19ec6bc511582f64452b36c51d0b4d581e97993110de14ba60dd96068e5712a4033843901ae03e4392872b0ebe1e9497450fda1fa4542965c4ab2595412627a86bd209159ae22891508e5301a483080d70e5159a6332956d8cba3f82808ceed0c0a2d8626b920a94ab049c0918a548e3b2d842188b728a6f12b4286c3b1202101ce78a86ee808f011c1e780730e3a14321ccd56d01cd01c602380270a6e0f341cc80f300e1599e25b8474accb09048a6477d84821c7e01981e880eb1df438f8074acc7124c35356618d4e597e33e828eacbb1484338565b920602e44cc56598dd250542f4565792e202e454356558ca22482b29c5210bd111ae38c90b70ce233b423592d6a9470904065548f8f022a2a393c0d502f602e407b87250e4e47ec7c194a28f030b7c3c0900515fd4df61af948e8817102c600478186b2594c5018a8b0f021db480e813f26f91e06b298a0305ee0e021eac76d0f0240741ea9060aca72a2c0da90c3182559463b695c8ac9f0edc79393ed23520e7c80c564d9dde51729bec12326f9592e09f82ca881b1d3c3f6874b0f0e03542f9840cac9312e42228ed9244d591e29d839b249f493c0f152d980824b62b22c3532549590e0e681cb028a45eab20c35b05ba4a6ab1fd16f09314a0e9ef872525054a261d88435081d40be2fd902f25112e2e33f8b8aac7b533c1c04b9d8942193c33b8b9c8dff432437f525ba4b61e0a861c2df06b2430ab1dc33f06f558e60928466ac6f13d45a8866322321bbc01f8b64865319fc8e44327864e0ca2b1ac4ed29d150d635a9434ac67048c1749633031a3e0c3b58382ac6703d4b18c38321a2054ab17c343070551ae27884b128d558b601780932c570034063418f89da04940c756298b3e554ab13c3510de5589627a84e0ac4712f4279850b0cc644645a8812d2c16455c35456219e064912b0fc48109fd587606b9572ac371a0433e8ebcac33034ca5e561786d64912b0ac32b0662061c79f472f8e5e1402967c0b9259d584e24e87c2a1f30d7c87c409b824e026a4a7c767129d16fe2df8404a8c34074a30472d8e5a1dc2b08c5410d4d583e28885590ce21a9aaa9c4bf07f551062a694409aa3) (ReplayFast.packedGroup 6 0x5284415539b86e6061400c8013228305140d89140a70f1b241b98185239e125c0d7928f09c6032425384ff0f46407427a80190026210c4669159103e06c407252c791924e1c20783b1118147f61a786f0a3cb0704b4348118a46147c30793ea833f12e41c8800b0726004ca80845107ea070c0e080908193067c06488668ff320443fc5199851e425a064d199019222b28ccd52503825a1c46688432a4a004c0cf80190386038c4649199038607043f7812500160074b43813101b233028ccc00b2a4a070400e96870262004c0cf80190386038c46480d52dba207a7d5c4a309da1d1c3a4857d203a53a4b4a905a997f0e5427991c291e7183caab488382f60672393c33f0e4d21d627588f28193210c46480d906b605041bb817b1d7e1d2c781874f21761da43f680c906863efc4e888db11aa549425d88c90a46147c33f9557273617b4307921d037e5b2c3fc91e510e9032646a95250976067c291851f019232fc33f9557273617b4307921d0512220a65fc019002603ac46485230a3e18541ba968111f10326009851f040200640cf80eb11aa23241c8800b0a46007488c8137019218541ba9681197e04a4b5f40c98d860e54a9284f309c223549d684bb0cfe0ca490696d927364f1419183130c5606fc9528163243a0322756c6b517470da433d8ba3248d23ce19e8faa8e4b10ec206440986ba0d0caa3419f833e234475688d5119210248fe81b5103e210cb4382dd027e1c9446f905b0e663f1c7df967711e51c96b4396cb119a04fc16e867b0946416c3998fc70f2a3efc1d896771189102646a81b52d0e3ab420488c90a46147c30b95b70c1655cc2f9872512d61fbc3f9835d0cf60b7409f91990e051c962f9800b036a0074098843b1a9252fc406835d258e1da4392837f01ae062c07b5573ad0e2154472882f0246128c16e8ff3203a1db4b17967711f152fe16e94be9d5b3ab4a92c19f11a14b560058019018d3ab60dd88ac8813067c0dc88d0833f23547568409033d234eab99524881310244648437270e5b1c4694409881247f6adb88da881323248fe88d32d8e230420481b7115910266da879f0ebe3f1c2fd8408a3fb487c27184e72c6e235a0cfc8d523fa219c46488d3086e17dcb7992d511b6036433f870f06ae53d40cf530b81160fe28fecead11aa2324b6393872616219cb6b84a52de647f2b6bd6c723665bcc463530b90ce5b1c46084a5270e2324291851f23fa1bec30a51fd91b619fc36491fc9d5b235446488011d5a4c2c2f688c9098e219a985d6d7261646cc43956d788725bcc433561d8c5238da756c8d52b6e236c46a8ead07224464ac58801119210e4280879f2dae5872756c8d511ae3ab445688c91002139c21c95b70a021e7c7e396f4adef12fc1fc56f59f7e236a756c1b31192200440f84e708723ab43d1901d2cea210ab79c0d90bf60daca7a9068a61710e41b2930aa3270d748c947d18be61f42369c6d321915bc61ab9244addf0364a5e56eda51a20ba204c409099a3ef2b75d1450f414a3609e817b25195ba61a190eb85ba43aab40c5fb06ce337a8fbc4e902f610e406a94f523ee5a02b73c28f06695b9632788dcadc712cca37c4f50722002c00e812f08ed032600580190a2e03240f6915d28dd5b86411864f10555b7e32788c4a5f710e421b88089bdb0b748304d979b2e32d41228dec99cf03546734811a5f620424a7c94f0e915b760928cc0adb74ddc873939caa030e441c984b908a2540297dc06900ce21d292bc4bf05fa495a8a0c0e5035d361602f82d1228127166c292fb052e0a844e256d9a5aa4832b6bc5fb1191323e6478d629c97393cb6b8e4b1ae95b5e72782a91ae9483e9079244ad435b3c42484ef09da5a82b6ac3911186446446256cf89ce5b3ab69c20b1b5d5b4645681c310013eae32c8faaad9f13a4272969ead9b05149d256cb88a2251ab63c455128d5b0e09f82dd02b15afe1c888e5223223e2b50c39111da446446e569f8722002c00e80190026211488c8850ad2b192416893b0ad0f0e44005801d025e4ddab3bc4f32c6f1b0c94755bb89460cf43c8557d824a3fca9cdd1cf2d0d4a3e0c2928ea72f13c49cd4d85a5f64e5c14a829f1b0953b6276836b2be14f1625d93c4a6e7089cabe4ac5893a049c09f82d715893736254910899570dac9b94c8f993209146e64c87990e323c1238caa89bf136426f531b8d864c6aa30c5f717814fa627a8474a4db0d3c1a685e6a31f02e44ba4eff8bb64fa26a0c4bb0d4d32ce73f8d41031632ca6c4c54d2a512e4e11193f696eb4fdc3534a5594aa0e4488c4ad1a90e12048b54a598b3618c252ac4b5231d294e16a94ec8c8b1914147489b8456226c11a494b84023bfa4a2c2dd21bd224e2cd86388f030b2c0dc872985962de4394889303762d4c0da894b0f022764b6186c309e612c46c48a53128a2e6c19d81232b751e060da89cf112606ec5a981b512965b0c36181bb16a613cc2588d8914a6293c3c04a53830a4a3c1b991cf0e1a2c342de9078949f0d74b5f49d78eda437a394cb790596065c3948ad116a51ca6394891293a704fca30494b85ba0b7c4ec49458cf619e45cd4729836a224c52d899305be04fc4a28a591fb21ca45278a5d06ba5b1a4a2c89314b606d44c984f31eba293c25c850b088a294c1ac80d71c4a06ac6684893a75a))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc95248c989e2515a461c03d025d0e76016839c918308b40b7822e915f1a042af932c9147144428e86810b125a14338486789d2483a423c17b259d209e3b888259ff61fea40fc33f293d206e0a092049023346c5ca8dfe901708949fb480180764d949188b648fdf0a7c1518d9a8faf493472446138fae184c6d087d78fae315c1078e088faf08341058c608f271f5c3c98d5f041a35a23ebcd4d1b42084c6d3479384125af23a1c2c31ae51c9e2dd80ce8c17144cb2e4509a60a33ea0cfc25721cd03ae28a912281c7022490140c98a12050446480c90a12210c43380c90a1203ac421819f02f6038c37c860b117620ac17b87272d36238a393c82b095e0e449bb811f26f9182e06485091086067c07186f907221c9c40c860b26ee4e7408f864927f5182e40c88af0c9e182a393c0c90a123dec42146f9832e0722071c0c90a1203ac421819f01c622cc7bd88ec81c72324064850901d6210c0cf81970d12149c00c851700264e5c33481bf01c61be445d88af0ffe193c67346f99ef6235a0cfc509108603ac06488c9033e1be4393817b11a241443cf8f030e865bbc47c474391a21a24a2790510f423e0c1c8889d1f1e0d2435a90c911ca12dc3eb47278192210c39390510f3e3c0c88985088e4f1be40de8509033e0dbc0cb88c90032004c071880701aa4fd237cc8c9019214240758843033e05ec37c8727114623b481c88f08e4f4d5c41246f99192032428480eb1086067c37c86891f2e123c46246f982f61c9c37c88252046208a393d6e111465b9447646f98c16211c46e419f8386149c075851701921a243938669272e1424464819f1022210c284817b01d60324464881f027a20048fa874f11ae4e4c46d87ed2349067e1c89377023e067c40f84af0df11c9e284884301d603240e08391273a4e8c1bb8727103e1d0cb68472787224e7446646f99002207c46082cb886a4252075c2cb01d6142406488d1115a15dc5c288da859703ac16584c7838622b2165c509032e131c07580c91192006400980e3108656cc98e81970d9e0b2c40586f901aa31f237cc4f30ffe070480996870fde19243c9896a81d7131c3678509032e23241bb86f9108603ac404842f2b660b2c3938800901702e44004809a3760f2625e81c481d7032428484c70df2210c65f81791fb2115c0df915101d6523c1b183c910360bdc40443c98792207a404c8c32536206a075c6f9098e115c8dd848f09e606fc064850910863f643618cbf0d9e065c00580190026418c16f80eb06260c8c95282cb263a0cfc087915d012e088c70046f991a21424a4480c88c170b9484d44c781921424263860b0df20b7c65f817928f91be6b568848898f131c456460b8a120324263860b116a3c1c425460b898e142406484a7119210dca448dbf1079131e28480c91192182c26388090df2212a404c4a702f6413c3cf8f032ddd131e06485090c16129c2bb88c910aa413c3cf8f03098e06f4b7644c78c1614242bb84c71191182e291851f0aee182c1a786c30a12202463388f109e607040e188550de65a1c417880b0c921d0c472480991ce13cc0e081c30de65a1c413884b101219243a188de98cf14240cb88c90016007400c80130be623440e081c32d0e038c0988ce51a9203543f787f3024a25aa263cc6710164e4c2634c67a5f65bca451c13d10cf0364ac146f9886e5bca284c6f90a1223423ecc2e521f51426064886711921f6428484970276061465f81bb0352319c8e488a3105620bc33c880d05be0d74afa48a387220bdc74888a326ee4e7433c92a69d2319dc17b935e98cf06ec0c28cbf0722206445d883d0cf20b9483388af26ee4a9c9ce450990ce0064009850906e645ec0dc80e48a13219c0c28cbf0fb203243449447097212c428481b903761ffc40c88bb115e229441e806923d91426064868910ce511c25884b9037214243ec800b0026024c1bb8867030a32fc06488a30a4e1a2428b866911920e44291851f0c2a17ec63b8e9f1d2a3a441e691408fb3219c0648689028a1f6463384bd288d319e37c88d08fb34e6c43346f990ce1f640d980c9030a0db47df8c670df23efe9e281b706da03243448019002603948bd84911189319e293801d27461b0c1a791dc918b0e44005801d025e513c23d46f98192207c42386f90191211e56688468fb3219c064868911921f6496388c5117e319c40c93c5107a40c43cf8fc70bf64a3a462c7d9118a236a633c145096e511a462d2c7278a1f640648689118a12cc6338145288d319e633879f292241444284c679f8e3efc428882b2a764142462d2c7278a0324633938711894f1627a963698cf232463380c8a70f0d848c452c78192210c44e88cc914722fc47288f910aa228c417528f8cee4694381836111754506b6f88c28fb34e1c364928f09c6032425384ff0f461d9c3ec94b510a11f663ec92c7270e0dcc0c280190026450441552c781921f641b981850032004ca7486c9251e138c25384ff0f561dccae547d9a78a1b2494784e30192129c27f87ab0ee61e8c80e87670f3e1d7c9c383912a024b1c75c87d922e14b1e1b98185091e12442598fff035e17b406892c6aa03238cae588aea78b1b2494784e30192129c27f87a3203a45641b981850032004c9e294e9a28220629e2c6c9251e138c06484a709fe1e8c3b393872736) (ReplayFast.packedGroup 6 0x17b420386312df22a42411c823134e20344c78b8513465be431c842f089e5bcc4cd4823984e283c4d98823170a282cb7c8639085e113cb798a04984f192424e8c27137a0d940a08730984f26c424e864902820da43984b098c92309c4fd8649275e2c24519961785ae435a9d7c649150604f4b0b87470afa3a446014c27962a309c50b8aa502f60d949d78e9096832d0455d8a452536270aa85c4af291537ae31a85590c712dbe27a86bf0cbe1bca38ec0c92a161c746f58e9504f2370238ec71d16dd5c766d182431b395c361c9970d01915c6e27a9389869e4e229cdc1dd27355c6654c95dd13395a2e1b58a16831f05ec09e968b031d1f2e22787caae2f16148775425a84a37cc68754259be65092b8ac10d26e618e26f9d715054e37cab8acd1105223432b89c5c10c56512c30a57118492329a6e5cdcb056a3402b87c4db20fa43bab83d70f2e0e372c6e3829b1a015c3e64a8c7f99260a5463f5707849238046888df3852a37cab6fc0152e0d4fa668096df19d11b9637486e527d15c362278426ae17002400d8136a7d3191c3ba522589865a447c3950f2ad537960078003026d377e9128d5e9bb712dc6824d0980664d5485b86a89a0b13d48a68eed27d111f627a847c9a07340c6828de50546376a681cd031a120a546ef4d03855e0a5c681570998fe093468a5703a7fa4a9aa57d7031ae13d2e2da86271e95365e6cb970904a652bab84cc85048e3232b83c0070199566e83b85a69a47566c6af8d2319d15c1600a800701895c0e6ec8245194d5c067218253194d4bf600292fcadff02947af56fd82ce00c409756fbaab61382b6fc2372dbd5be62c08f86adeb041c06256e5856e343aaaed55d2dca0ab4b76c2af19f55b9669982b71b0d5b862a69268adbf4894155938b9a02091c68a5225a71637225afd15109e212c45af809328da0f9c9bb8f21a336556c91245a39f320dbc2d18f210d0a1c3a433c13d0952219ab6ec04b01ce03940d9959eadb3061419856d78c2249343bb5327802a4c9ab68ca4b2d7f19ecb5ec6b52d3705047644f298a3a3ca294fc32b253e0cc2b42cabb06d62d1ab40c4a7221d597629f83f8ac8f14540f756398e9e1fb47f2563586ca2aea03ec14700f9174615a910e8a6b14d42e8562186ce4622b08c6c9275144be260912eabe357c490155f582ee57c60a281ca8e271b2419a4063831a06440a9802302fe05f403380630e252b467e38ffb15a14f4e1ac93d2a9070b7ca418694a617124c247930aab9708fc939818909c1427e0bd909e8b2f165c75d4d59990e09341298d58ab573aac7af55a5a74e06ba71ace351abb35746fe82931add357615682971ab938d67078d5f054237c26facdf51c0e0a5c71a53cd89ea4f32894c4bf0cfe44a2ac8d1e92d1e1aba8b4c4ef22d156269ce90411e91275e16e8ff3203a275a8a0c3732281561605480e495e30d841af8af09d4714cc10a8ea2aae7196c323485d83b60c7c42e5547896a12620d6c49900a606b2a9dc6f10d321a7c24c47198a92099438c5525a56e04caa88c73d090658828e5c003239554060b88234a72751049c954ff8252048c4f2519b800a466aa1bd3e7286d529e25a94a6a9d3196436f54d78726032467392490c0a10b2a6ac3b92bcd529ea2b86650d4d1e462518790a93f39ac1c58e7a94cb049c532546985e2049c3298d30a8af150429f8474a89f1294a6b543f9e061e7c827542187224e940ae9380a30f461c0d7540d800e0252a02c4e9206d209e413837ea7f719fc25d93b10a7e1aba9f1c4b11e9d4efe2b183c2a74712dc7a7539ba9ce565a9ccc055256117be2f78382a20713bc35984d71f061f6c0c891030db54e56ace81c4a7273c6c2a68ceca71b00f4abd51438a92450a916c37d1f6a48b43b85241826649029c2c2a9054e1eba9bec1ab020a072a9abc5412b494c16116879316451c861168235009e459205fc721017d4bee080940ca5cf0894abd52e1806a4d8a963c5b50c1d328665092c7191a092c64b52c784aa09346e54ca1994237541248e1aa54f529c70552a59e1e510423a528f9afa2ee292cd53717c5493628885130c192f9e21f844317cd492e6e28e9b041e31e2924c01300320382918cdef04f23712907c2c7061e2712727c4c1011e3e9a5f2c96308862f92383c4930e0e109220fc41f09c135f6a478c1c99f302a40704cef87023dd4380479da9260dd2163c79d19f20b1c67782ad1a7135d66be8d751c9d47e624f87309c97003c00a80e09afb35f47254cf98f3a0b1c15282a919f147b61e28b64a3bb13cc97651a5864a4e3276fd3bf1935140e28184e71dbd45c664a8d5f048a37228a0c18524b1448e06994fea12b0e949199610a113492c906439b879e0e6a76bc3631dad394e24b8e52a04713b4af84fbf814256227c7c6b528092d9e2538b669e0f12bc8b842cb895a0b2a75bc43525cd00b601696469d5f128cb1c453b896256aa0e9c24d03a50e7629d839c9a8319fc6a040ff81fe4b82748c4a32c6905d611481749b7f18f4ac84da789d2561246ec39511b935ce9ca80c89ad34e640644b9380662e4a057c0af28d1339e9c280c898cf5454a104c5785ae3aba47cc43b23f1239e250908880ff000c03f48e5896e4922471c4af1d6d237e0a0943e8b5f06249f141d38b5e074a46ed5110191236e17594d491af)) (q (ReplayFast.packedGroup 6 0xf441e791e31c4d15ee02485550af52d0610482152e3a4d0c584cc590486314a52acb231ae238f410482151b5e3194084804f0f97459431b44c582a22c241f68b6f02364004acb96df051d046e0a88131098a457408d969d16de29547528b412736466c5c1866708da51bc3e586e12566309c31881130aca01e411747cb898a04c48ae811b02a25a745b78ea516822e0c236946f0cce4e6c27a86f50ba61f2c3ba8f210006001c041822f0ad206dc0a64c278dc24acc31885630ac212625a0c151098a04c48ae8b412d3a29541844b41a60a2c249a58b230c6e11548928a04823704c4262915d02a25a745b7811b1612384416a8b22961308b411a804f22ca4cfa08dc3892b2e0a3c08d951e898b131478990e702620cac1c49424898b4534378943b09892a66abc8e10902b1b0c199471d9c4254246534047804e011a262d6070f4e1bc40a8847d07da1aa40e181b7098a1c7440a800327f920560989165040218dc2b3844f0d86404c26c9567066604640a6471d8de2581c0a8823301064ff2110c3952e1902c626a84d901610546110871d02a10fc626c833282a308841f88151026207c49348007007a205488b8dcb2e22388240acf3f2e0d0fc611081b703ae05441bb86cf0f02000427a8b6f0e3a0e341ab881503d60fc42c287750de91c76112960684431c7411081310712101a52ad39b14a9101e9a484068e3b0884098821f0712101e6ec8daf04ea3892110c131080e4574367878106ee0e340db800106ae205427a8b6f040a2c8c38e81010442376466882771b5d219e66d82771b6d08166b88867044238441028dae880f04c41bb8407263a041c349800109ea2dbc38e8a0f964628166b8886798ca0844708471d82a2161411581d90eea4482203c131080e1a4e71090291ae1101e1bb840716de0002203c6930d9e1e0420385d30c4e485c4118151026214b42ae855f01fa411c38e482387260e5421280c88d271bc435083092e360fb2203c10b080d17ae6c685eb1ad6092c6ab45eb9b1a09448a744078c5a04c465083772e3600021f8c1d72e2e07aa098c5eb02620d3c0e181b70de215dc9c484f5161104c6203813109ea1a4a098c823069e0e3418f81b70ba6101c11f8015001a053405480051132070c2ec871703b604c44338a050c5a189c2c2859b021e4a2c2968d1f07e218f44e24a058ba6101c411823f000a219c00685d903e2226c116810d0f2e18da433c34f1132101c1bb80010ba608fc00285d910cd208e20385d30aee17642f5837705a2226411f834f0d8606dc0068005002a02b40e18389065e3cfc37984f507da000409881f903da20e44118e570c5a101c2e9823f000a17641a786c3002a02b41c4832f1e7e1bcc27a83ed03da0ddc00088990bd615dc0db81c3026200340fc82d11072208c054810f012e2a649384839ac6a2d02411c8391e82208c6744839a642368a411cf41190a062c5528a3306d6358a38bc393072a032422793ae8d274e242e986c3069e1a4a2f5c34f080e0ddc38b84f510721bc441185eb0c620544000810b049e581c613859b0cdd17ae2e085ea9047101c1bb863522663d940879715140917ae2bb81b710721bc438b84f50bd6076c4114839880e1c5c27a83770002176444c883903e236c241cc5d3080e2e3a38bc6c30dea101c2e98693847e02b400a80050dea1764379919b03e23cfc19783891a4517ae20381db095217ac1a781b7027e1a4c2ec85d30aee283c3248843145a2a2c95083690cf62a1c80c912b107229fc227970f0de6135483e87752ae60a2c9d7848d075e1aac38b82d10ec60b229d7cf090849283e2bb85eb036e283c950ca2d170a2a2a92dc48d2cc53c268999273084d2a662e985d903b60ddc52a8599128e000431b901924ae21f47b28e56941f15dc0db834f0bd6076c5438a2d151629548a98a8090732a1c5388a8b14aa10c41d8867b2b16537427e4693869e17ac25484070de2192441c842f08aa113c085810d14a203241278a0f0c6215b4613925b0d821bd427184f509fa1e8c3b386932a6629d454c8f090b36290a92dc6f10a9a076c296858523fb2e3c0f64c278a422e3c85b4a0f8de23c4c2e085770de2153498d823f07120014b8981ec9073101c0ed83770c6a18e46f585c1226605447b2810f26aa093c000883916de14b22f5c34f0bd5219e0f68db087e3076c1f880970b0a1dd41e18b6f098a12621f8c3f107c117ae2f588670ba6101c27a8a0b8d86572a433c4070bd6174c1bb823f000a00540988001068a048c68845eb880e0ddc2f5971b069e1bc443386350b8208fc7b280051415219e1a786f106ee10bc433835726363c4c0858a04941742dc502c24f000117aeb8d91fd09d212a42f585c10c6a10bcaff84fc8bd717ac0db8af48bd71924092857f085e18d4203913309d2049409f85eb00be4a64087440783b617741a986f10c9206dcad985772b5e08f426a84e309ea2c244118407140a585c57a4a0589520d4c2ee86f10c9226cc60592472bfa1d224d9c13d21363a44168878b071a3c0cb7844078bba0d4c378882315160d4c2ee813f0de2192420392a11461101e378864924b604fc20386350c7237ac30a894113660e4c00e884d029a54ea4d9c6492df2454cb8c440786d2192492d867b095210bc22784fd01921e7c7818fc71586529426887950e0a) (q (ReplayFast.packedGroup 6 0x506a41bc0af2349207627884b1246e515cac4431d863a1c7e18d85b1815e138220fd2d7254a4fdca6d439d8a325154ac441a589625044a5c95888157015c270841f015501e6927839c80bb40c43d587731fd9011e30b80ed089e037c11085b1036206dc38f805d040620740d2939b00f2043c41b8627113208d445085dd26a225041df830709aa136c26e88010d124e041998f3f119e20ec4588d4b19ee0acc6218cf3008e32ea458c8b11a71233e46788b11d11233e19d833d151122c668882b71ac1228606f822100f208bc227810f1026309c100483781be113c0878813044210a494584d509b6100406188370a5a17a437986412b2d20de28a854503ff0a3c67541a583ae406c03c810e80bb037c38f81b7036216c4110844f034a0c0c40e81ff0c4e4d2c41b805d116107fe22780df103a06dc181822124f2411c0d481ff00ba228441b88b186060b1c4778f3f1a39228622780df0442411c0ff805d0926123476a83030a7a566c3558f3f1a3a0b9c477481d825e5bf401b810e80bb075c02e941c9027180ca78405da5e600cc02e41a58b6206c438f81b701be08842278813103a2d4c2ed88a124f210a476a90470c6e06940d484db091a124c1df83bd2b361aac0fe8f3f17120ccc02e825b2dfa321c68e48a181be189c5a985dd119e20dc51e8b3111de0d2470048378f26184c019941c903b16c438f844f04824bcc8ff8692902706c40db83028e3f06c42d8881d0e3e113c31a881301be113c0878897036e088430185ff14ca293c5918f652736281418687cb106d225e01c957a906f180c0db80df089e29945278c2716a62de40fe88b0902706dc0839373049e09cc18181308e3f20740db81b10b62037c110871f020e5bf403c93730452093c13981dd10262d4c1748d1c8e3f20742cd81b7036216c40dc871f03b2075c0ed822b14ae17ac13682d11026228444b8837201e2d4a38fc0df089e043c40e859104421c7c10e805d24d1295e06f8a568e3f1c7c06f844f103a166c0db81b10442037c183889b00064abc097920e8e3f037c227810f103a166c0db81b10b62293c38f8a578c0a411c1df83071135293e12085eb24e63d94214471f903a166c06f82210c92113c087856d036e06c42d881b9149e09b406192af025e1c7c18f8d22949f2d4c5bf8b9113aa295c5278b8c96ff2dfc4ec89dd05d60d845b34b7f96fe2e6c5668a5c96ff0ba41b08b6716fe296a38fc1b70362113c38f4d0383ba075c6754c8785aa23ba532c0df0442113c139826d020e076c467805c91630cf4b3e483ba9fe29944ca481d889e18e23e5cf870de11c7e44983068b63321c3e581b70e3e0d5406f81b11076207419b8221089e06e42d88079021e01744588269043e53ca2d8c5b1166226fc5998dcd165516c668185b1169e2d148068a4a8b6304fca978a4d0b622d1a681c9c72a5e2722643c7cb0e3e037c0d881b71076207411082d1116201e4477c2d311dd22c61aa80df089e043c13188b091df0b5c4df48b186aa037c110844f021e030c957812f02930c3c691405d81be043c061935102920172433c2050f251f2e06f8203119e06c40db83030f961c7c1aa883b103a088422788b11186098c0878033255e4fdc18782d510ce340a458c0df0406233c0d881b71161233e9a581ff208d22c610183030f26080c18182048f9706dc38f835501be06c441d881d0442113c12e8257062a043cb7e80790606348a38fc0df089e0d4438f823f24e617fc214471f86a206c40db883b103a037c110871f020e309c00f8039089e0d4461388b111360c1c2cd87cb045d22c61a880df0442113c18188b10c0617fc50788cf019e3d7caae48cf86061b0c6ef863911b65be42c68f812a1e14b48bd830f2ae522c606f8221089e233a38fc35101be06c40db883b103a0884227810f00f24d0c38f88b1119f49e4823830f09260ef4372863491630c0c30185ff1162236c8b88b23040a4c12458cf870d52189c6cb813090a7343c70782a31be120ee06f844f0c0a0dcc93c481d836e06c4643818501be076c0ee844f0372043c42983550d860cd441d881d06ae017c19b88cf05d212a439b918c90a70cdc1a88853107722c441d88171a3e3fa2429cd5905d2358c4298fe911dd358e174835d2a5e213c7fa88ea9ab320b4a978828990f06c40eb81d9020e321c117822b1aaf166c1834d1f85ae205a643c30329ce075c0ee8d22848b35646f18c87048a360a46dc8db1d61330eb6f92f0823706f408d4c85896e2e0e8f08f42848737446b382431c2d1a1e31e86869683365c9824b358a2a59b22bdc57b25fd04c61028b228237046c09883530bba09c406186f109be42d436195af066613d489d93f714ab042c449411b869e046a2ecd2f71b8d15ee6ef829527d105462ec9119203200fc8958b648237046c0a88039098b4ff485b86f082a3054408d84c50af6042c31b810727061594642457b826215ec0a8811b098a29542f585d921ea041c6238b4108aa478c59a8d64968315ec0a8811b098a04c46ab863701fa330c13b934b1a9915ee0a881310236131452a90f50bd617645a08107161215ec22a91e317062cd61e78b34970738541218dce8af704c40a8811b098a29540838b09004a43d45a085330bd6176430b80ed0c6e2e0c2bd934b2e3932160fe8c27800600340664b83878a) (ReplayFast.packedGroup 6 0x17b41948357036a130c93c86af0ada4a2c9d6842f0c461f043b990a2a5170ca41ab833b06fe1dac9d8864915fa04a48b4528396ae54443e1524f9fee493a93dc4f30cc21bba290c51d0a4149e60b49144a49f06d40df892aa177555c2f6832906ae3afc78187690e961ef40a094950c463f5c2208beb2bd62cf2436c6c7241508de4368ff3046e0a1e1bb81ca846f05141bb84c30cfe06141b98fff2c8617b4068924f0e2608dc19d835920be0a1c85d876ea49f1264211958d0c8921b64368f8b893a13b427f87ab0ee65aba436cff30362493c19d83290d92551490584c310d621b41698f8b06024d2c55d926783ea36ba7c5d20b0cfe1aac3578e670cb619847c886eb06263e2a927c33b2a8a06c419d924f162549663b5905ea49f04a41698659070645a43b5512f95762afc69bc1291a6d43a616e90e88a4314843074ff3ab6e44ba369c343024a128c276813f05ba3fcc87d87351f061f6c36986dca45f13dc9d3512fa25e44dc1ab95ef13624346251855321a2428a897d12f13625a9c500518d8f56453e3b9905ea25f128c092964115fa0d0c89751458252346a4ebc4a3024a275a897c32906ae1cde16e87371fe544ae2ed85910c71449636795b30f01448625782f706b204fc33c872d87024f4c778876d203a0a8c7f940f980d210d407c40f78e5a03da882c0d7251124fe0fa90f3127d37461b58dd0a1f30dccb2150cd8d8613cc5b84c6784d608f463350c38802171a85ac35721270d341c650738982022c9d95047a5ba09b281cd029113540ae1f983b90c29163e2ed858f0c7140a6001962aa01f19fc6ee9378a01b0d9c65848958cf622527facfc720553fb626d84dd065d3f6e26a84db0de53df69088f41a5262e9a76ac6a90cfa19c272bc4ad0e29383e0bd88949be305ec6f4d6191d8e51626f1c5590d5d3746b5d915a8e77110439d48cb894e232a6e5c4431fb5363627487fa9b0702e487b45f9811e57c22d6c08b274114d62fc85ad0a6935ae16e963a9acf42048794d6586760d841bf87690ee23f1c7fd961f22b5358e7be945c9ac3091c7214d59ad12473a69cc35903ea0b6c67b8fd69a3f0d6416990cd214533de3b4877121023fec87984fe99e736c4675c8990d25338e15382b524cd32ae21680c898df02e43974c43aba24142605d68f0d51302678190f8980f13a46554c05a59e1344a8c4c03a8561f525fbc36d17c70d9c73d4baf86b20b2202ec35d00b9274e1ae84a906fa274c6f44b9b8886487a57ac34d2b01293e05c818c93f30d94940481f81720d140c9440d86d6424a1eac3d518062a0440f8baf081a2bd40d989f907aa0444601440d87aa300c540881f175e1034605867b02f640e46048a4f023606f4602889513f1293e1ea8c031502207c5d7840d18162e14603817b20723024923874f0fda3c0c3cf81972b1625ac0e3940505fe2f8c2068c0b07aa300c2808fe5085e5a4c60249d3899248ba206c3d51806103457a8a4f175e15dc6048f99180e52443cf8f0322262a02465d0732a09103654083d5081a475c27b8696881b0f54601881f175d0f562068c0913a62bd41ea8507173627e44658baf1502571c60586978d922dc21eac40d18121a5c60288cb175e2e6c4fc89d315ea2a040dc896b17ee142c25d84b9180e2f8c17b857108820f525fbce37173627e44658baf13a62bd42068c0915020b740dc896b027e1a5c602834307061db480e906117c6135421d8bf71da6309e0d588cd86b23892465c9d303762bd234bc9d315ea310c34b89d315ea06d44fc840d18122a040dd8baf2b8e302ca498bf701ae0d641b98ce28d2f274c57a81b513f210346048a8103762ebcae38c0b119a232c0d58c2717c612e4228906d09ae1c2c9d484930b1e1a5c31c4c2793a62bd40d581b513f210346048a8103762ebcae38c0b292603b41e280692ad20d6463749d3949e2ebc4e981c113f1274e4e9896b149e070c5d749d395021034604817b01a6274a5bfc59b2b21274e8be91450e8d10365cd89f913a62bd45278baf081a30147ec811b17c625ac5bf8c07275a112c5408bf702460b2a5bfc9d315ea293c5d7840d180a3f645f18b9b13f213cc08d896b00d2404c3249196881b274c57a8a4f175e10340e1896a881b274c57a8b9b13f22dfc605840d17c601a4941440d973627e44e98af5027a2dfc60584f3097251b48dd8a8117ee10bc0bd840d23e9274e5cd89f916fe302c27981b9037625ac5d7835d184e3014a5f8bf713a651b45f14c2796fe302c6138c070cf62e6c4fc8a81275a3f642258be30a6e2fda613cb9b13f22dfc6058c27180a06e47ec896b17c606ec5d78cbb86ba274a621c1b912d5309e5bf8c0b173627e40dd95c1175d2e6e0da81c115022bd4af78bae96ff15dc35e84f3175e293c57a8b71830a0dcc8e7927b1da1207e27c8b71103e301a5b8d0c31805299619d95c8903f300c2748a4f15ea0b4c19d8a6512d6436460295b718160d7433d952f2a5a302485184d10ed21dac3b88fc71f063fec381881f24b214042f68b710b3210bc2ee862e94cb29946048a811806293c57a8b7f18160d6487095cf180d2dfe540833b05a6300c5278af506ba3fd40d889f894cb293c57a81b1150227e4b748c0294af022c8974a4fabde2a02467c3610d6a22c67de82dd22090f5603483d52c5d2286139826b2972)))) (q (q (ReplayFast.packedGroup 6 0x4673080108a1b13049714011802214346be4f8b847a21a27b6c3611fa93cde04584552aa5397e340867d1dfd143628680111cc2397a793d5c71625397e7fb8afe911b4434500450d8022223428649d78b363b92446ce61036a3e2a1bfc35d21ee40cc1bf472986ba19ec84591928da307d45a3450d911a004436889d70a1a1b3c0dc95b31406240c09490948a1b223436889d700224eb42258fd903721ca42518f6d12c625a433d850c8e53118c09986cf037256cc39480cb024a463c6414d6b8b323c9a694c3430d6a3cda368c88d0da200446948d6b13f604a475987a11f061e7c7e3833b1f7935ae3688011111a4304694ca030676304c0948463026604fc72f82dd215e4074217876d05ba0d646b58b7b0bba0d4431c86f10d4234a2368c0111cc21b445118c351c0b0ba47f446d19a6e285c36895ba911b004444692af1cc249ea446d0112512004495790d1111a06fc7029252a55f4abc9444d499a92138420a8610a55f06d4446c12908c622327b6c6c309e61b3cb4b8f6d0c92589a952c23d04e14a2600892891cc23062945d4311b414a2686880111f173e2c60952878cf64a1a041c08311354a0e7f28f7520bd425619d90951f061dac92c527b9fee2c6a92cc35d2a813db607681251cbe3db484a4e0586761b3c70283511c41381609480ed1c0a4252929cff71269274e16e89d29f7b43247de5011a022305c8088011183e434609490d0a48f1954499518da21a2492897c4990ad256e2868c33b0da5275e80889d7140140ce3b484d12065275e80880112182275a179c2f300ce58c2860c35d21a1275e4eb8a22a12b32cc5278728a0230d641a1837f0ed634960948d249fe7017cb144fe7aba23aca7d9d10d12593e3616d8abe9e6f0b6c7d94e858d563cdc3574e6383b2075c11546d386c21b4ca65837e81d319ec923814101d139860948e558676395272fc4a32af9395616995bc981317d41b086b525d1283e1ae93308da717d41b092e88da31ad450b86d30da25a5a008cff71812283c0da801115f538167c192589b730d449294c09867630248c68eb29a4b19648b44cf5aa8a2c5a66ac343183532ce19f83430f01328e0858272981300446074b618a2216449f042839932328c1418c8a919b0dcc46642bf857e370207cd289218203e2507c01102520ddc183956308c65b02431c35124e508de0c0828e8273451c2eb907882630dcc76840cda39e0dcc24b917a80e30dcc0c2833480230ddc23182371fe652b409c81bf00e21464294970b002203346a040118012005c06381db03ae0044364920b0b322d843158a0f04de4eb43508fe680e308dc7f98139036a1b2490585fd06520d5c80880c9295a19fcada80711a824cb49a5864910c615142f4816f02d204c419b826527063022431cff3027206d41bb82370d9219fc0388d410c9252b4905934b265a404406495b50c020ca41ab81bf0c721144431833706220d54604928304de4e0c635c02f1a4a031a604cc09156d218e09c82371fe601c47f9867f265a05a4098c12906763442038d011019257a433f84c306ee118c0da86c9241618042cc8f8d248642545b0858d2b6a06fc0738329295a185c67a934b02624ec432080710622218ca2982d3192a38146e481d31c15218e231826f25e2348a038c14f10d208ec431945328824dcc19d8e851d0231b4659807119b9218e0a78273018e00bc19d88631caa0af46dc486398d6398c72f8e6100e2335209cc2371fe6218c231970b0a5214641bb94ad098613b409c80cd819a19c27fcc4df171103360ed81d70012005c7fc85dd0dd203348ae815a9ff3076c7fc835124f13fe60ed81d71ff104e60ed81d706ee1b24905867f0d4e189c09c86f106a23fe690b8d9702b504e61bb86c9241619fc3538627225214a40ed81d70a3218047fc817b1fce21a41378337016604e27f3c3551a05218e7f382371fe6130c33f94ad10c633d4353864906520d5c19d8c089fcf08dc7f994ad0cfe473c1bb86c924161814261886319ea1a9c897945327ee2e4c9b08fe72886043c0e54fe7846e0ddc7f986c92416181406484c30cfe52b44318cf50d4e3f9c897854d065218049a591cf254a17f4231927aa25f08dc7f994ad0cfe473c364920b0c0a0324261886319ea1a9c7f3912f26964a2a952d12f26224a2e0b79382a5074fdc001924f8786579a67ac6c924160ca430280c90b1a1a843138b8b061e0c7c378886903d617ac5bc83431c4121a6136889704e1218e364920b0c0217f4302832906ae52b433f84632ad64cb4324862710c621a40eb81db249e0cdc6044869832e118c94148638d92482c33f932d0c563f2c30286010bfa0ca4a5691cf250607740eb886b2e16218c67a8868a5074cb4313858d2ad603241bb9225026249ee93d81caa487003c0a19242a4f7032427b883724f20c4ca7c8405000a03040f7826ea4f309b4a29827082630d540f5924f02623d94127524f84da17ac0984a0f818e02546cb826f141d3fe633f91b3239e18142fe862b0f7214b443588691ff2218a5b0c62d0c4e2d848c147b9872a535a11bcff3046e1ee47fb90bb836a2be23dccff30f7208da604c17b25051f066ee927a8f731f040bd924f0cfe1b2438485ed098649e4357856d21764eb4217862318121ee285dc67f217549e60bd82d128f91f0633f86c90e12) (q (ReplayFast.packedGroup 6 0xe54655401180221c2602e95ef15f50afe02e8cd48023017460a83730d9206145868709028a45ec0d8801107aa12dc15f84f5278a138405584990d06209c9c78ea508124f34a3948278d9201c44319140857f017438481b112f20dcc0a2917b030a1b240988b87255633542748c010886209c15f90d8980301744b84b0780ba2bea4bcc05d181d1c2602e89ff1c0a1c2402e8a1321222c42435c6671d9d1c26384897910d613a402e8a211aca28624bcc37700ba0c1c75883731d8921ae702870980ba284c466805d2b7e30ca0a8c66302a10a1e33f886b0cba305a02ec01100ba0a1c3848c0107aa2c1c4bc833b06c6550a4bccb070df633dc331897915f92c1eaf7915108960324278906d037e12ec583841f19ee50c432e866515fe19fc364920b19ae3f8c315816f2706215a66bc6c9241618ac90a4b0781ce0ddca568301126a2c1c1ba835905a6035c66b4cf7a2ae582c3544c179fc246ca600c37721fa0f524e6c6cb29ee14b2384c28722be01744e695ef15f21c246009623099e2c82600c9790e13058457e8c010c92454433f84f10d921c241948357067606fca5384bb09de305c7c187db22d21b6c08f84d126ee064c059908d125650b4a3b4c29abd6117260bc76b21453006b0593b0939b57bc143915f09e201741bb8c01272a2732600d15f050e01746008c1712f22c8260bc37709e24e5433f8329294e0d5cac486490676305c4dd8aef095a048c8744c17867626c416e837d0ed6048c0c64c01867654bc92989ba8bf319fc25d8ddd23b90fa688c86630722054625a90dd09ea40f45a881510d8642a2143c05d050e00441ea83e90bf22d4408f8f6e8bf317e40b08afe87d305845a8811f2bde395458a4161a2320e445a8866309ea12d433f9137241a1af4aaf8b59294e1a9c37985b51f220c3cab9852d29ce0c040b083e91e612fb632a8a108e0b19fc8d98bed22510a1e02e8705050d2fb6435956c8e0b0cecaa2870496370324227882290d712d4332858d0d4d1c1602e915f0e0a2c6c4358bed00ba13a419d8c01182e30a467b8f8d21aa2afa67bc4e90d6a0b4c9164c2986c2305e60084e91a3e2b02600c59b0602022411981f309d20b4c1ac8cf721452fb6589952f16292c6e43595ef16360cec600952f17d9300670289bc97db274c4dd4b1b936a3c9c58a486babde21aa458c5991e6d21ae1bb81c9295a0ca41ab91b30c0217f4673833b10d613a4169837d0ed21dc48408ffb09fe129445891290cba199429690cb10ad22c68658ab490d712d455d886b05a627440fa876921020b14145966917151e2630291b28e0b01748af87050f1257bc458833b163625e45f64b1b963654bc58c4beda5062c824bcd52f15fd22c619d88b109d22adc16989d106b2359a458c33b09d222c419483572b9a129457348b18602022433f84e9096a167ca3c88b106ae23bc1fe83fb085e3ef428048ef811208ca458c6c925a208ca42dc32b18520cc23c4c05d2bde2bda382c05d2bde1c1470289b08e0b2bdc382909114291c16b538af6831b0d0c8b4405d802201740c683d50a6f2d440da968710b5102e1ae88b085e7032c653418d802223bc02e81b507aa13c40c682f30a6e460c836844b0816280419d835d0cf60b7409f812324b21db4382901d0bf641845f74537ab7e286c267c33b2505102e485897912ce19ec29b4409ab1a0602179c409031b06d4adb8a0307aa1e24adb8c1f030a56dc09184cf2c66048c16e834309e212ecb1782f321d25b143b4876b08fe2cfc02f875f1f060ffc2cf818d27aa03bc20544cf868643a42568bec80bb133c008805d07aa17e65a8811f1ca9017626788ef18020174a978c1706ba13a41bb8e5505a6428c08f87690ee242047fd903709fe43cc5f585f92115305ea97835d09d20ddc72a82d32146047c3b4877121023fec27f8483094a1ed44b385f9127501762678c01182e01745004c17aa5e133a600c33b2a92304246cc6052415133e00883d5099e4f14ae788d921a1216ea7390d0899f133c1a195b7183d133e00888ef10b6133a5fdc4472c9d216e1ea90950f1213a4adb84b517f6307c1ac8d3920be573459f8771094a166c7fd8bed2aee023c42d8c0097f756dc8758a028f1356dc4ba44cf802223bc1ea878912ea304c27496b118310ffe26783ff220613824b4c56309311e2625a83770cfe43e47ff80d10bda25a4694814509320ebc2118da70f125ac460b8bfb2aee10e44ed478997f2303421d840f229e1e22694c377039925a633f8fff0bda0ddc87c80d1096a34a40a28499075e108c6d3896f12da25a421b89db0a0134a64b690eb120523be0dc90c100220f5493d9289067606c486f84e906ba34a447789c705a6359c8514d2986ba19ec274952f21461da43b88fc71ff6464c27f8a07094a45d44f948ef86ee405469488eea1bf06c42048a149eeb0b747f28f7521bd4a269e290f6a4f756fc86047058ed21dac7e38f8321921c12929c67b06ba0b7409194d2a18306e4860518fa9723c5a8afc01107a943de5a890d10362539a868cb510cc613d40c286c3139a1bcc37783511e2a05443c650c1ab6e06c46098e05140542be09593ba9acf07d43b48d672b994256adb8c12a11707d459e503383ea2ce20fbc1f722bd40463b989449fef0e7c23d4fbd9fa2428a730c49900b608aa6bec11f0319) (ReplayFast.packedGroup 6 0x176466805d1a3d056e06480df044235ca02ec0b502b601740d8894880bb056c6b3805d00220b7c1b08351002202d49ec83810ed21dac7e38f832c1a465426884c90d760cec0c980b303621b3c401880512fa17741398e011c36079497385cf1c3101760ad8d6706ee01726b3c0b50676004416f909d036225fa0adc15b00220b7c1b0833b016a2dcc00886771f6a1344264837d0ed63e0c0c980b329a60d4491483511c0205bc0d58d6598b203bc665415b80220b7c1b0833b1aca0df202ec15b06760d4402e8377060a004416f8e669acb004405a83610ed23f1c8b68c1099af02e44b64cb3a86236ba648c409271d32260b4950687a711041e94b878c0a102479f48cd919a2e1a432c8650f561dccae48010990b0b7c4654be986c223ca579c2df17d11c7e22588088adf0d44ad792cd1d7903ae07592ee870719e416f8ef0848f114c1f941f7a90a0e0a07bc67905be07da05ac01105d602d495683d4816b57bc05a8d1f1aca06fc66b40b5867612c427880b50a1610bc07680111aca0b7c12386cf0ade2b9ca368af301ce03dc06b878106a2337207bc0b915e60d64b1d80d701ed091eaf780b5048e3f646b28af8848f57bc68f80b50d86239432482471aca0d646b342479aca02d43618d1f0d9e12c427881bf28e256cc47287811966341464282470172335a123c6c3195e32243748cb5048e1c7c6484d6780222bb485184ab2c9935960da8d1e9a532df41984d1f80220bac02e837717d115be220856e8a8312c427884752b123c3c2a0822e8a77473429d4cf5896213c48f080c723362322298c6c31ff10e6e298839a80e31b240384bff84ba5bfa5f5c0251d452dc633e95728e4f097c3934a6589da3aba479d0e100212196828801080bb1a2402e48478c0217f430280c90a591c2690685fd0c0255c40648f868d8b398ca8a46b98d0246aa35bc8230d89026e251809a8bdf1a84ad1446b8a9a11aa0efc5452cb1074602f81de831b049c858412189de211a07cc4f1096209cc13680a5293102d607c80b5031a06d40df812103a224ca090c0b502420d8c85193df0ed1048607c81210319172e7559498816b02d45c34343a10255820c6c0112242280407cc0b500220d0cb548b86816b063405a966b292603e40da8afd002219e475f814117fe4b2c5f5418d816a59ac00885cb29261a2432885ef023e06343b58a648bdf13c425893771e924e8c9e78f0f246a1a0c3208003249e348a2e5c6c909e20ddc5b890fc83a30d8c00882eb2d6e3b7486d811f0eda120c7a4876729bd02d638481b5016a0744af78b1883a3004405a8f7b21761c2205ac709016a074400840b5816a33d22b7c01109e212c487240b58e1206d405a80112d5a2bf20fbc3591de10746b568121836a2bf205ac0111a3e1a2438486c9036a4e5c278865114ca1dac0c6811f1e924e8ca2a9235282a1a0c32080b5292e51e479793bb09c2007c20188f2816b00441a184ef05d619442f786b7068613bc00883831a5217bc3b4876b0eda134435c90811f061f6c3b381930db246f434780b5016e172c2b785710cf23dec0e8886506b204840fb82cc9a530d0c00883830ed619440c64d1f8e1206d40df80111ef624aa66bd5ef12551c2600880f919ae1c248908a1a8e13335c008870914460b7c9ec80108da713c43694cd780220d0c67a8cd72242004267ac34300223024a474cd7ad52287266acc1703892e1ea478010960f4534b6d40f989e20ddc07c89658d2e071207cc01103720b7c4b281b901f12596384900513751c2600884f109621b4eb25876d2b8503e60088f7b136200441a184f10962592cb284011a2be2c1c384801100ba33543698fd928e225940da80f918391b4e19d8cd50022335c0da86d319aa2e1a66bc05d2a8a33d49418b1e99ab347c583cb07002206d402e8c1b00ba33544ff805d2b8e307266acb070022305e2788696960f017466a87091ffa2c1a384c01100ba1c2460b8cd7036a242266bc05d182e335cadf898a99af335c68fc709002213c435e8b70982f305c3844cd78e1200440da8709002213c402e8c1713122424ae386971315305e0dc801097d30c1c70849799f061f6c0c894c70db125de27789768b8f08f42e349779f061f6c6be8f888e8b11348a846d380ba1b4c4bb92590ed23f1caac848909021d144ff497782462862369c05d0da6305207cc011037201744b8801128e23f6402e8bfd00ba17ec06b89ff01f22fa24b2c05d183a0d8458380d311061d2c3c38be917fa24e62fd910491a717fc11e90c28c6710e42fd88d2857f478496b826e80231c2415f86fb182e457c25b805d028a511c0c28cd7002219ec1ae897909d2347c27a86c306760b4c72a90a32a5a047c3b4877109a24f3423c90811f8e3fec32f87030a0213fc2f6842f09061294164828b1272360c5bb85dd06a22e24199823d0a5a41dc31949398cf625948c987b512ee4b8c49c4d1f80ba54bc60d42bf99ae0ddc0e58cd7170e457c00882bf161b06143648373161a4f14a7042bf92f213a402e8c1700220afc4b88c1b06b234e482f95cd16761dc42528ffb17d21404abb859d085e393c5fe4cd7982e06c43844cab894a521a60bcc1700ba27fa60bc11112f1300650f8ee71639133e1838e028023004402e8c14802300442678b8780ba3072431cc331622443461848278726))) (q (ReplayFast.packedGroup 6 0x18417981c10482070c065965b194d1c561a78cae8dfb0a4c64942f380c20bcc0df88cc85e709042d582f28b9f173c0c945ab802202e44aa4535849e4574a5c8f0a82ff004456b417d98261bf45d7406180c205f429a87150e8200445a9814f02fe2e342d58b79069e27a20bfc12300222d4c8d3817f281e2de4b0183d48e8316ac3c0471580222d4c09e817b032e2e443c081230f1e1eb41ea873d0e8213c40e18f03203a25448be903f279251b45b6453580c205f429a82d7069a155e1b286fe8a6b01840be85570a6916ae1b58eca8aaf048c392453582fa053c030801117a6048c1bf8bdd2cfe2f7c27986c306a214d21bfc2d7247105f61bf85ab02fa155c5c88061221a1c945bc81292a960f522abcbe90b550dfe2d5817d00c20dfc5c88b8d06d20b645b08b79069e1bfa1bfc37f07aa05f4030909f0e2a30ca1bfc5ab00c205f42ab87d1069a0dfc27a86c32c8a0dac40c8e6705b219546164819871239ea1bfc7d1069a065c431836b02f62d8416c872511be0dfc08f828b05f650923e8cc3305b20d340bd95871d462d1a2abc5ab02fa018450b855709ea1b0cb228bec8aaf284c2ab8a148f2b19ec7f287652bb11c960bd8735235e1cf486445ab9ace05f603085ab0d9e1e040be81c106a627a4392473586d2405a392c3530382280c4ff836905b21bfea4f83891ccd05f6367878102fa1bfa38ac17b0e2a2d5a0bed5b30caa05f237fc01113de12f400888bf117a13cc94796231caa2f2a2d5c0610b561bfc0e0888c8e2b46bc39e46ff80c216ac37ec1c1140517ce33c8cf68b9f4f7c39e45ab975e00448868bb689131c942f991f511f212243c387e92381155e1b48b6080c316ac03085570b9e1bf440c8aca8dfb16ac03085570246053c361834f06da06141978d251a762dbc75245cf8d9e1e040a783531a4a06ec0918d3b239644b425881bb29ce472c1a98b6f03865a1c27986c3202656bc23985d71d7a39fc5af907718da3a0caca83cf15cd155e0088b5300c216ac0a781230aae2b7437e85cf002222cc183835121ee575a2e7c2d70b9d1bf62d580610aae053c0e645578022155c5a946578cae24dc03689528caf01a40338b248c9b17d42fd8bbc8aaf13cc091814f0d860d4416b8e67060e14d63798d3b0cc604ca1ffc14f10bd0ece3658d2880c301841d983ff16f22c4c29a8c3487ff0ffc2d580610766155c5658b150c9a0b4417e8abb027e0d345f18357240e1f9c81287b48c9b0b5c1a68e668aaf304c2ab864d036e2522326c36d02460b5c32682fd1646019c7a081528c9b0b5caf045578a6a304a041c00303ca020a29ac36d069a2f8a1ffc5ab00c20ecc6088865181d0ece0dd8be9158d05fe33b960880c316ac37f8d670022018456b40b782264ada030c06100c62ebc35a879107a90186030806380222eda030c061002206e44aa4061975e1ad427784f1024612ec008853502fa229c455867b05ae06140308b9f016e2eb422283b70bea1bf43f287e71f06407403181531fe62c9a05bc67b0d6a02da030c67b027e1ad409184ad00c105f60088bb2816f1f442f9843b0fca1f9c1ff901d23be11fc2a940618aa61c54399873502fa05fc7e3879522d225dc37e85570766193432b80b700c114d62788617230641b422586b5024600445cf88a711562eb4256867b0a6a154a3c7c4a30f1d1bfe2d586ff00222b8c57291a715c12196328812322d21f1c39a91be90bf0b94758453589de1ccc39a8fc70fb645a437e86dd0c9a14d237fc85f029e0c1c091813f0cf60b5c1b38e671cd61bfc18881ab204a379c66d827705991bfe3a087e70dfd217e0088bdf00ca2f722d5c8650b56217c49f8d831d0d24fe00889e71a92275242fc8650b56217c74381b315962c54588867706a60b6467b83d50d8613d4b228b0f16220d9c7f287e70ece409449f8abb1d470bec700493f85c624fa743c8650b56359a42fc8650b56275400889e710330d4c71045ab8d9e00443c084f30b5612ec40c81c1036a218442f962315b6395609486c306a256bc3798d3b0bbe175c0b4815d20323e4c7c34819903235261a989e9aa96349240cc011135a004440b89ef10324eb427995b30d86061486889e9026620ec2fa8d488b571b3c3c085ab0d9e1e040da835100220704572837517c516ae0088e55135a0d4c4de84f32b6656bc4db85f51d0e18447a5946d0b563a0a72ac1bb11992196008886516a639544ea81b315953956432801116a607040088b53037626aa727c0111c0b07045a94d7d8cb2194c61d4bf789de3dc2432cd7d10ca0d345fb8d8383662bda5fbca1717ee26d26bec8651acf00445d84d25a4820f5268fc4ef1f4133de16c927e90cb21945f4c34d1c412196432801117d226b45718ae515c219ec277836722d61f943ed8d251ee22b6c3248cf697d306d44664baf80222ee2466c01113c1219646681bb038226ec43289bc919b23340da801115c621945724b6189de19447d448cd802227b44f7886589de19441b38fa8900b19e409f8bae9007079c5b0476b8cf20b7c34a46bba3122b0219dd2c31a45004619d88650021173e1a88e6680230cec008437fab0e2d1205acdff053e35c2008d545016a2bdc4668be900210cfe0f982c480bb0d442ee8ece8023233468f805d0362004405a82df06c20cfc1bd87691f8e46542648cd706fd) (q (ReplayFast.packedGroup 6 0x405c0ac82cb150a070c48b8337069e2a242448a7f28da13c40be83d4891305645448c09145a0cdc21d80d5091247cc26587d5069a2064a8e42cb82b20b2c1c59290981306ec0ac4729a4663d843544159a02e2a2c530872903720cdc16983611f6246bc516406d85c201b45d3929302b121d622584bb252216640b78fa68e531ca4545899914c2245c0da83371edd1ca60a7872909e60b2c25d8917151621d4538806918124464331853b25723c3c63c8c6905423122604c14f07aa04cc0938d1a90eb245c53093ad1fb2111454294bf14fd1ca619b887507aa2a248a88a6115163024542844b0e5229fa43aca8908c621d4545417d82fa2a2a579c011176929ee231801110750b2e80b8a8714f60b2c548c1c3122d29ee1658a7b122e06fc9478a61145a4f444cc4a7b859606e448b487587aa21d453042cba02e0b2a3f0c4af02460bc494042cb8fc22bcc1a781bb038242445568a37069a268c8a880ed0196296c5839657196a11442258a7b0a762a4403482cb23b60aac61e50918fc20e2c0e08999207f0bc47084fff869e2a2265ac6cf19693d361a78c1a95e71f840e08af2996b179c4468cb495e7405c3f0834f15160f5419b899902fa2a223f0c7e1176a334c3f0c7e1212123961ea909f15ad1f86a478af3207e3d347ff81b50d8623943248011145a0bac3f04fff836a4544228844521293d365798fff036a0cdc7a68ae2a07f523c57981b5066e40fc7a68a30a07f004481f8a2ca12b00445168a852d4a29fa579caf3212313e47b4c3371ed1334e0088a8695e700445798a868f77334c3dd508fa2422692845c01114e141c649c91c72ddd34c62668d309ce703541d8478582d239ca1d8c3b10956050433c848b0f09417e898914b2bd940fe1758363291a57da81ecaad00222f6a5dfca9300222efa663cbd700222aa2571cae3002228e25b6c733198d0ed61da8b6ca06f0b947c6501789f2405619b8060a00b123c7cb4fff8d6a0cdcafd4ffd89d60f527fcc37506693fd6b8191709fe71e1c49c4ff18962592a7f1c4a31ef90556251812502a93f861a8878092f313bc4bc4fbd915a3ed6008884295b722a4008884094632b6c0088a30925324a4008890e9f6711045cf4fa985ae27b27d0c2d91d61193632694609a6310ec8fd87c5237a1a3c30c94b291ef23dc33681331a613e3609e817b09da04947f8905a9f130b4c8474f7b80224f745164f7180222a127b7cf4d145930260088c0915151eee32891968c4b1eec3124f698e2a298263dc36927fd03d607a8c7a9e9b4f7c3b492588f2f09043cb4f41848247c279bd251126507fe003803703fd146e288851a9e4f152413385e88a37146c2f4439b804e0e6a792c48d092637726bbcd7718192f864a98adc8c8f43bc3238ebc927f2f8449f4e179c2e325a785c03303dd014602883f29ddb12d432e86a69c2f332c0788e16941716ec505488b801a222a20bc417015d1c1e2128707077a49da76ec56b1f0d3b3e2a295a88273177c09c4e0181fa3802762c63d27cd380602a81ab2871085e70c8e01042e316267bccf718b101ee6f2807a9d7f1a8c3784957848208fa315c62b12ad3abe0528ea3820e498267bccf71c2d255e2ac89569d0f0f142304e8380222c9a5dec03327ed0f8634c869f07c22ef273fd3bb210d395689e8498971f07ac0f48513171d23ce5428bb311e63032317c45b0c5d2cb65968011148d379e5e68011153d369e2a18f229b1758fc7a64be588822f926c1d11b2c51359e26183028aab1554299857920e200a26b2c10b09ae142a6a4c5c123cd02f604e80ef017934a66b28c9699ef03cc6654cd3934e01a453e417182e2058c24c4cc58c56225c9b9810e997b19747b44caf8a3a583a3bdc22b11361dec7924c6d91461aa25fcc4bf17f2010425f959500662fe69fb90dc97db15642a185a697d73314669829f197900be017823497c748041f29150977b025404c84c30fc526fe2af86a5137d2eae1e283a8973b03b40704b6182de073205dca850bea2a2a012c02501762faa592ca71087a2a124b7c62d2a71258e31491f08a5f2f9c4b140bd8a5e02f24b1c96f087a258a573c54723c52b5653f80d9145927a651680d514fd26fe34e8d8a92ef2eac56a4413882612624b9c08d0f4e16748534957883a3ba24a9c35b06d22f4a4a8c4f327dd25262fa88bc927f4c4c5fc49019202277c03589be926f24dc06980d912ad24de49480d715b124665448b9d150d23e606980d9123122f655585f7152922ae32783d4914f17d44d3488d950a206654485cd14a11e4605c89728f1f00442778bb68e4b4e2c674453584822c1c29a471580c2388229ac4b109e2454422b810b0a6900be01791ee8dbb0c5497c417d8d6a1e42030c17d00c20b5c1ffc38b1c210186030817d1ace048c00883ff03722ebc3928ad687ff09041aa8123029e0ffc0e285370266032c2d58c8287ff053c18383ff0482032c2d58cac82fb1e3c40c81bd02f9173e35a88ab0db914d6120853485e71454b29417d82fa1e3c17980610482032c66b871482fb0bcc0be806119ae223445385cf12fd229e66b85cf114d223640c82f3111a2bda455cff50fa9229e0cb8fb2911b06cc3c745cf9b4e05ec2e7485f896e4534776966690330bcc4fd47d1825e348a3d6c3671c491e3e1798d668e830dac9b696ee85e7) (ReplayFast.packedGroup 6 0x129ca5040d589de03520c8c27b1bb104862598ff681ab36343d08f830fb63012034c12100d23e6406a417d893e445206ac121038604841a78121038201a409080d502fa454425884f107160e1c36485cb0e161c34249868327c6472c0c88445083a1054a2681a5103a50dc270834d06362d020c8d19b08ba16fc2708115256e5bf479a965d0cd505f609081bb02fa0cdc1ea81a1099e306ca7489fe824305f40348337032204840ce81b9037e058400889e115ae09141ea419d80d203540c88121033a12ec364867f0f824eb4905832909e61d341a8831306220c3c0658963197e2dc46cb81d727724224614419dab6e0712090c17d032204840da81bf097a46ec217801112aa2b5c0bd874d0b56034c1b28f04824306440be8337033a04847d08307063904861ea81b906f200440908ad6833b0644279896500d106460be806901aa0cdc1aa819d03720dec1948313062206fc19483570d92482c25d900f0f1e0afc1d8839d03220044b3f89e4832305ec53d81911fba1cf21cec01113da408c5e4437b837e06e40088fa1060e0e741ea915108a60dec0bd83d3207a27ac72b8ba887a700444f087fd176d0dee0088ae1135a2194571419d80d205f436480d5066e0dec25d867f0652482cadb8313038a05fc0ce915109e213842de841508ba183c2c383b92bce1aba0cec32906ae00444aa83d501a606721d8c011135a2b8c9288a3086f705f406a8069066e0ec40da83b1097a1e3c0088bb3176a2edc4aa82d915ae19441bd814122a213c436d8bad088a2e7c1e9874909a51b6e8a8842f02f647d482f87470faa25e469886da87633e84183839d19aa0f521cec01108c629ec47b42459f1a5a5436f4121802240dc4f040d581aa07041d8806901aa048440c949301920e7412243b181aa01a41c38328848b03540be83d5076201a4090881903760cdc2678245069a273a267c9b124a22bf21cec4b109e2070c1ce43b181aa070c344806902fa035409088190376524c06481a107aa12c4278839dacd614ec1ce838b070e5844288851528ae50dc11a81fb069a4c120d0c4a10342440488a8a0083431a2426789b0833b05ec5ab8f6b110503561d881a1036a01a40df949302fa00445d6895515ae2ed406a817b065246cca5683570bda2c9c3ad819c876306840da8069037e05f419b949300222eb44aa8ad706f603548a8966b085e0ec45cf437b802223921bcc01115c227ac7588f8c834301a4a4980c902fa004456d89e103422ed433f83292b6a0d5c5db8ecb239e2b5a0d0c17d002227840349493175a0de41ea966b21fa06e40d08b9e86f31a24090874d099d06868c58954824301a41bd8f9900d205f41bd86e510123d341b2949317fa03640bd814103421d1c7c1967f02420de2404c37b069e01a40be837b1f2e4fac33a8809038205eca498a0113ee03641b2814103421d1c9658f830afa27c409090f1038659ac4b548098bfa1b24120814f22020f548a884f103862c1cb358cf50c52572c6cb46e586f60d3c1bd81bb15f60b6437281c113611b96034837b04824fac2fe86c9029e133c1ea84f103862c1cb358cf50716572c8b844cf829e118c336813324e251a21bdc17d00d209041aa84f30d2e3f64a4980c900222b6c5d68b9f15ae56d40a080d906ca05ec5da81a10cf24b2a1bcc9ff037e25c2122c17b29261b7c7c686491d6a0b4439e93b11e064a345fe417d82fa070c530817d037e26640be837b09e6133c0dc80690d92482c9d6844d048a058451682d306520d5c33f84bb0f820cdc1a891f106f21bbc3b486491e063f34a6880d91519133e034824502fa0dec279959d1d8206fc18384cf14d60b645348a5f063a15c4099883b1a5d133e0be837b09e6567412281bf066e133a18ec3510e9a13cc03486c922a212c46828b83089a0c748b844cf950a2a1c4cc8a710cf212bc2b89482848b01a4a49837b02fa13cc0df81b921fe123c83186c9228e20dc3008457275a43f4673874d06a20c4c187927109c216fc0028017014e1b9437790b714c20b4c122437b82fa01a419b81b9099e0ca41ab880915120dec53042bfa2a213c4229844d0b7a0afc3a2cf21279d0dee169837b0ed23c0c3a28841837e26623a2d251294a0f543a28ad4901305f40dc8a2c899f06e45308a891ef62a1a0bec06902fa133c404834d1f32296a404c17d0e9a245c03484cf101229847c48a2c901306d4adb86971d62268c55684f1027e46b41ea44cf82fa133c40488198d9e0d4c3c0480980d2133c0dd817d069a0dbc16c88090bce22341c58e749013289ca4988f901ce4fd2267c17d099e1d363678fe0899f01a43448a6115120bac7bd8359036a0dcc26742cba2ca08ca0bec24100d2245c0be82cb150e1d347cc8a608e9b01a41948357066e0ddc1aa95cf145a12263a684d285972a141658a6100d215dc936888d1c850b2e48b8069066e0ddc175835509e61a5c516880906b63bbc217837b14e21da4a36905f14fd05f64218841048201a40be8a872b6a0ca41b7835482fb01a4a49817d14c206ec5168ad501ce0d941b78ccc82fb01a4a498a7f04820cdc1bb82eb06aa13cc34b8f7714590566adb8a8680d3405c5459017091205640e08999103205640e080ed05960cdc538806902fa0f5429d8c6490333ffc0ac448995220562165d017059605640e089988597)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1914397875b0aee127444e85968eb7000444e89308e5f19142e283d512f63e92322c6450b8a0f5400084f902523b843d793850c920a740e382ff2ad634ccaea8e508e27447c4c646458002171449545f1855228322e2c1bd026645141ea4597a6ea262a2bfcfe5136d0e7e7e5859918150c7688f8986857741741ea427b85ca36aa02eceff0d9a293a000c00104f60dc40088285161a2edca5b857e800309ec00082bb00ba1af40c28d5906e606c40988db906a22e1c197405d863a01741b8801117ba22745e542bb85760dc4008889d296e2f2215dc31d06e200445e38d3717b509ee00085f1096e32d41b8828509f206c487c80d1028a004413d831d09d20e7c2cb8b53017217145ea84a720a21e843d18f830ece0aec08f94ef16b91716221872e8b2f1b240c2962509ea0d440558c7309321714342868310d50e7e1b880110afe0e7ca5b8bd6873f0a1400086450be215fc82887a50f7a0dc48e78cb516fe004413d81310c0e41e42f684432c0a233466a839f0b2e2c9a322c285239e1a14098800103620dcc0c28ee90c8a1c4a2f8c01106e22ecc65a844307aa127427484fd0f4215f4878857f86e22bcc18ec05d06e20044adb8bb8850b01745d7415192ca57aa02ec00100ba0a144798cb5063a4f14260837109d200444548151176a18cc5d6850d164e0c1416c81f525150c7637d8371002222a42f8428587aa3acc3d0857d00ba32fc1db80010eb60dc40088c051766111c286828521e22ed2142c011164e1664aa99693268605b463441a182520aea02ec285063a13d49e28cb500220dc40d08cff094a13a428087a30ece1e847c1879f1f8e22a45cd8bb302a22ed41b3910f232a1924268805d19790c7637d801106e233fc25288b8850b0dc465a800100220c740d08d05028a45ec1ab88f3199a13a433d8ac91f9213441ea801106e20684274831d09fe1e847c1879f210231bc2bf828516b6223415482c49a0b00441b88cb5034223cc66680d118df0dc46378db90c9215fc1ea4cff80220dc45cf4cfb860248922bfc1290afd33361b88011063a1bec45cc8b90be132f640f8b5298df13a40088c6f16a50a261448fe497f715b45b345f186e22fec2f8928e97f70dc40088bb70be258841b88af2914b57ac4b292188be30dc40088bb9197a0dc40088cbf0be20f545db801100020dc42618145114a33342cc8bfa999b333466ac011173d33362529108914b0e4488484a51ad6229265fccb509d218cc1b88011175917c61b88011176e12742f840d78872035c8174baf86e22eba3adc37100221d6c5db463381ae18ca65ec37100222ee4479c37109f230141b388f2980b301465ac371002225540d88000911b03b41ea801116ae3e0c3d0888c993341dc9c14c8d8c924312645c01112a931e621b8bac98db411c1394c6983ea33fa2bac4fb087a15d49874c67803a0e4488c8136989318647194c3d8d0244d2466c4432d690dc60d9800182222334088800081ab0dc493a870d0c0a10249c780d497ef123c3418f4e97d300e4063486ba78a13d475e886b0a592f968f4859b27c215340f88d0900062bd6100932a949f079c29649d984764a7a15dc345149d03560388af5228100061b6800123ae1b245f280d5057627648a08c7317d249d438680cd271e1814007958497d352dc50d49d985760b641ff42bb80020db419489fe81ab00041b6832923ae0aec06a8e2106922802322c4090c8903561a689d9120603545004903a96e2de215dc36d00020ca48eb8be5121652dc484400180020aec4ff84a720a21e843d1857d0ece43c41ea84f520ca443a15dc0010576288ca5b8a208577000450090ab13fd00061b6818500220aec1a7954b0d860f5409983311a4a04a41a287af0c920acc00086f119f636e444f42bb8576288c1b687ac85770d244818c3d13fa2fa4501834906da31241b387231cf6527c5fb838b05aa192415d4c4997ca02e4065900c987b36343cf8fc71fca280a481cbe5120530a62538c09a0a219249114c0589d22e6a601c6030bfe1f2a5fec10d07e52f9608881b711992f8e2cc947e97bf0d9c7464ba98692288a5c1c59f011a58a41fe943c9173442445c4b7f802222b243bc2e310ed2dc6a288e6696830dc41c649d993b2035450f464d8c2e1932572c2f120fd15561048554937f087c4df4ad18b1231b2548c0691ccd24fe49f8d7694f703b45f2453580d214d2469cbe31e1d1b3636688d294b719f47764a318cfa32f246bc06911ad27de034956493e3509c633485d8b8221724f5c24125f1279617e8b7e93af1b34a7b49cf855a5b924e4c6811f2525e60348e7a92cb0c044eb4963a78a43423e0c4bb0f8123de0348e209147228c91a48e5a2b20f52144d0bd0511052e9a381f9029645ea10bc9c903ea368c9a19349042d22ce2cf8d82911b2554a028b9e8dbf0d8c36f486593a6269240ec2e11b6d206642480111165202651d801115c91f560088a8a8f1f37344ca475b893e0f523a6d7011ae11c8e3ea8ad10fb91b9656e801114651b7e3b48ed71e063f1c26584c91f351b6e5ef80111561133e0088a34893f127488443d3980654721d8c01114590e760088a8886f743cca4343799a2a38ac2328e40863b127439142bf991a326413a8c8a84f707740ed8070848b12d435341a585c24c0a0d0c43f173d0676a4887a30ece) (ReplayFast.packedGroup 6 0x1eb4b2594e50fce3f9451a47ad931e5af44d240d5921e539447d40bb8a820fb417e834d05a220840c2836d01aa13d42bb86c32c8a0cbc59d8649227a56941d180bb155e2f7c55340bb8cf202ea1d1caa517be2a7a05dc4a70d221f347fd84ff017620d206ac8210a820bec17e80d507462abc55689a31b9a2a821d1c82105f603542a082d107462a944cf8aa3095e2daa2e8d4ab11c50e8e16882fb0a82208406a87ad0cf2129c1b694b715620d9c813949f0ba22d6a06ac36d07da0d34364914118e608ec11e869701aa06dc93a848f0d064e3c97a8ea503ce0e8c579847a81ab1b2406a48218a820bec17e88210aee2d7c41083ed09ea1b0cb2285770a820bec168867917522a9454f899f095e404c8938fe4975315dc2a092a09043150417d82fd10422ea25d7d51b143d2ea65af82d1161e263c5198a39147612a45b5c3671f292d7e5578a37134642645504b0f961a129c5859099296e2ac2586caa5133e3f045514b0b934e31ec4d2482190421504516482186de4fc23d6d4b7134915061f682fb069a2c2c27a86c30a8212c4b4381c303760e244ff454187da2c2c27a86c32c8a15dc2a0882105f60bf416887ad06da2c4450687148f5b0fb458584f50d8659142bb854110420bec17e834d05a21eb46168c331622284c7f2867b06ce061409f87e720ea0cba3d6cb0b0aee208417d82d10cf21eb40918b3b0c922daa3d6c7ad142d283633c89b5162a2c3c09f83671fca1f9c3b39025141a3ae2585c389069a150441082fb07da0bf41688b0b25760cac11e85570e2a0d240dd8b1d1376048c0dd867916be2c822abc4b1118a13c41a692cd0d922c348e48ec50aae41e25afc36716b704fc7838c2b214103560db80d496172c2c410834d05fa2d6c44a8c3096b701946084b0b90420bec503c34d142a22561a48e208a830e242a086c307da13d40cb82fb069a22542589687038627fe5868b6f2b5e15bc42d85d704b627fc1979597030e472cb7e912d256241dc11749ff89623cfc89e800f0ad241dc5af822e912b0fb42a084f50d8659142bb817b10420bf416889ff02462cec3248b5b185a225461949ff87da150427a86c32c8a15dc41082fb13e7284432a8a168a830e242a045af9446242c4f99071140d15061f682fb032e15044ff882105fa1c541a485af03864544225912301ce33422d7c34902f616ba4ffc34d259a1ee4b0889ff0bb6079c0e180f88aaf13c40e194b901f115060bd882105f60fb417e834d05a2155c38a83490b5e070c95d8fed1616048c2a08c3b112a30da2a0c4b10282065c33c92c924361ccc3248f03257e3d248be800f0226392c89192b11da647342a04b0b9752195450d45af986a30c450a83690cf612bc62b455790420bec1f682fd069a0b442d784f10aae48e45e545af90420fb417d82fd069a0b442d78b0b0c922ebc25881c323923b144504baf8aae2ebc5e5d67f18612ebe0918b5b827a19e48504557942a0d242ab4b0b8d920bec5ad83ec90432c2c17d82fd05a22e0c17d82fd05a220824ffc7b9175d20860bd882120ae41444ff4bafac2244ac2ed81e71946071a5c1c0011fd22dee4dd94b713712d6e8028b0c96170bec1f682fd09ea15dc3619645161615fe000857f20a240c44dc457f80021e7c3d18fc7203a59d42bf4b3bac020fb2586d2b91d4e4ada585c3ed09ea1b0cb22857705f60bf482c84a709522864582c65514412286a4c88a095e7425c95a8f3f0476001c0638c6d0a8a259223bcf1b28824fdc23b80071e7e425a564c4b7212e0e8c23d812d1d4a500463643a395920e8c01d89649593031c636854712c9293e25b8f1b2cce11ec84b812d2c8e3a92416d2b5096e599c23c8f1b007e468cafc826a8b2f49246b9439f869a165c29c909306ae05ec816839e8b2f085c27dc34d0a71085e00084f9038e085c0bd8597180e52dc1b284fb1441085e1a6817b0692165c60382168b530d2ca4d45a383ea0d946de41218b52168c2888120873f05ec603882d20a620bc781879f292254fca438a21085e12941cf89f4930f0b9459d497ba59a4fe2090c5a31ea604824b2c26b04e608f42f044fb82f613a48168c0720a62874781879f09f654fc4fa842f170523ce8868b7a919b023c94e4597add640c215dc3d5093a13a42cb84ff0f4215f415d896511e643c424e84e909fe23343cf496587aa127427484ff0f4215f415d90f100022bea441c79f1e06220a479c577034123369ef8c1c8eb72e6c58f457f8afe26f215dc1a107aa0aec1a788cd09860bfc094875a9107034c44148cd89f200042cb80ed038d1d6e2c687af2e161d6c64648b9801e50323adc00b18cd194eab5961b0de116363d78d33055234ea15dc2bb034215dc2cb800109d21d6c57c41a180020f542cb8129117223340d0858d0cda03b4479836f27d617b430291f701ce448c611865319c123ce094849d09d213fc3d7879f27be35f22c6cb0b0f5d06861ea849d0b2e45dc466800110de21c445c83d50252165c076849d09d213e427f87af038e1e8432484c305fe48647c196910d561aa40d0867d0b1a2de477f852d069a3e2a466cd3707a922e615d83d509d204a42cb8d370f5e00045858f990b8922a600084e910d61712446cb210c662c12435d4fb09fd1d6e5cd8afe8e5f111c1cf464585c638422e2cb1917362c822cbc3d50b8a)) (q (ReplayFast.packedGroup 6 0x3f6c37893e504c20a0c1ef85a3218e15ba141c2850e2a0a0c0c5903319f9168e4cf8fe3154915be4d38a95117a1caa1efd0c7124503a61c480670aee35cc36180bb069a4b34074954b05fe071c27993ad0976404cad786610d42196c34d85d721c6216c12d943127060f7cb6b809887bf4e0c1ef856a81d3019c361857701760d341688309038215bc195885b058a1904794882d01d115be03380bb061215dc2b78f292a1a3d8c2b195e68adf02ec18480670aee35cc1a685a3212e17bc25b89ff28622dbc0b2816f193215ba388d5ad0f9917be03380bb061207042bb81732862163a2d1c06701760c240e08577069a0b140b781690b1e27fc5ae85ef2705163e16880e987aa1c44956858f0cf236ec074458f8cf203a485285f5153d03a655288211555019e03381bb01d1019e07481c300cd11de27c88e288eb0f54099923e883f0d244dd406781d202ec1a682d1071207045ef8f9909762764033933d083e11dc2d184f122a2228423a858f0896526404c892501ce2b24694447589760d3423a4925827a49743a4901d20c259fc59b48a192763b2c49245a387aa04cc092929b159234d223bc0bb17be3e640338a4d12225b44512441fa67a264460289c680cf02ec0748bdf097650c47cc81c107120b442d184770b1e026420f83d50266228409289f900ce3112450c13f1141107e05d834d083d228625191ad128511de2d180bb01d22f7c25d9431069a0e247cc81c105a211d41ea8133169e049468d447593b213c44508f1b08ee11d24fcc125094627e479b4b4f969e2daa20fc4f122a2107c5ee80f88b4702ec07481c10712168c5ef458f89763e641a692cd20da5b2c228859909e24ad47e2858f0c6e08f472f8777195e1852602c3491c25168e25d94310b4626c25fbd43117512f7e07481c101a92f76316938297533194acc8d7096d724442d1890e969f128c4a180671f391e564d0898f0f2a269a5a3d079239127660c489d896873efc07049d9802a2762579c515051d1ed66cf8d4c858b07ec0fc851d001e0a3a090c765163d03a63da82c501d20db409080bb15e61c540a58349218e2d12579c2c50242304a3dac0e9058a048405d81b306f7267c5528aa30eca2912162c0e9000206cc05d82d1058a0dec52589a5027e1ed43b18f5b26d606dc490437b817606cc1b68001029637348638990858b03a40008121156202ec0008a4d000206cc4d384a9290e1e8c80e936b036e248a14dd4b7155d03a609080bb05360b1441a82d101d10b1614d812101760b445228a3315462bcc552429b86f6048405d834d05360b1499e82d117522b0455f8dcd13510b1614d81a1058a12d41bd80bb069a0b445a187611fd226ea5a1c1f516d50b161bd80d485370dec09080bb069a0b44386829b1476263c3b28a3885370a6c558909913490a6e57989a703ea0d9480f86ff1f6e0a6c3b182c48ecb2e9c1b38765240d0dee09080bb05a20bfc1bd868301d22d1a341c7bb14890dee168834d0176048417f868306f64cf45a186ff1676301c5c28b4a96770d245a7437b85a20d3405d812105fe1a0c3b08b3b15fa07d41b392070fce1fac8128ffb06f52dae1a4954c96772254590476182f61d848898481287d1a0e59d8683146e28ec51c84a716d52cee99e8b3a8d072f745798aad037a1a0a5eecab1155e194425394eb1e5644425edd26f29d52f2e3ca8a9e97533b9c37f8349138d2d6e7f489bc90d72ab4558886b14712d1e4718b4496873b3456090ab157d2cee5268a491496129c7ca4af38d6a3eec33d87e7204a52ea564c349157d1c36526899121322892074c7150e1a1c546bc8349090212140748c3492f712bc7be47bb8f762a824a1c92115623df44d248e386921c522e8c6770ba121aeaee89a4906b2d1c55d8a45221a2d123ddca33154620d455290250fce5162389c86b0e251a0e25386830f7328ec8848a388d0719e425385570f461d9c34896732ca9155e25384ff2922132c26487351561048605d8f990f763e6405d8121037a0c22090c12106de47243418685069a4b347cc80bb11c61ee477f8557038d238e1a680bb06de3e648e48121091e0c244ff86c912f6250a090cf9901760c240de8f990cda02ec18483d506de472433a8121069a0b440b488e30576292448f9673146d293e5a180011491238e550923d18611c4638888e292f700644bd49ff896e11dc527497b801a001400a897a928722845798ac891c72d0c2d18b108e230f5415d84e5123e2a9c6e58a36824302ec09082d10e2120d6a758a328e230dbc8e48f990cda20d4612836f0d921c448198dc4906b19d485283d4904313944a141219f3202ec09087bb83660c22386c349162515064e18a4500ca2d12090c541069a0dbc9668f99017604843dc96112392176c0de855782d22fdc84b938f000e155c636412186de1b2405d8541096e3e641a681bd02de05a438691c90242124c342868317ee216c26a9097047a3ba49c78e4b25ea109c96284608aaf4fdc52745419f32035618480bb869a0fb417d80bb096213c40e1838901aa1b0cb4381bb13fd035605d838907da070c2a082fb05fa0d3495d832b047a155c0dd80d5155e28dc55689a3123e19eca1a40d5a2a2070c27884b1104241b42258cf50a76039c3dd947701a91eee55889a70f76248a410c67910424fc451d482181aa) (q (ReplayFast.packedGroup 6 0xa0459e42e180ce0db4849428181760a040e081bb07de069417043ef92222644512813f034a1b42140c3ef034a019c1408371202a2d8a140c2810a8202ec1f781a509de019c41a8795069a424c06b83570aae21645608f7f0c66129455c872f1569155e8868b3b1c41150605d83ef0aae06cc1b88541149d155e05d83ef034a20d43ca933d0aae1aec55e4557a21a0504069958316990fbe05d8067122229140d28a4d0d6a19ec1f781b3132242d4af243ef8cf65a6c512428181762cf42ab80bb07de0a040dd82e1956e443459f428187de155c17080bb00ce3e640dd836f27d659c4140876115790a0609f82e520ce39ac6db83d5050245448468cda8ec30d944c38e6a8da34a14526455785c20fbc0a781c701760dc459c43ef817628fa170c0bb05c207044e042e181760b841f781b306e2270a1f7c3ef01762ada1f7c4ef0176065c0bd81a5106a4cf4444893d1b962d22170c0bb132224445238a450366139c6e58a24841b1aa43098bbd0f2506961a68820829712ecb48968714623bfa05dc34d029606ec0e080bb00ce0b847cc84bb034a1e2c70894311966219cb69820d18ca38f404c959f288a00cc1f78cd1018e38dc0788ca685c3052c05d80670a7207040dd81a505c2288c4dd8bdb143d0b8670882e31372443451041a585c238420a5c0670aae06cc05d8371034a3e641b6814b0da20db486346d1942e1b4440e4557834a071c26185568c8b019c16a8e1085f30b543b041a58176191417c806706e20db40d98a130296069217cc82d017619141b881b305f225fc61a897b14290be6416864501760dc40d9806706da052c41c82f906da052c1b880671b421d94368483990ee285a416c82d0c891eb6033838c8eb71d6c58b4645904202ec03387ad0c8a218a3d6c0bb038e0aec25b855783ea32ca05dc8210aae06ec0e080bb107219ec3d687651fd628e241cc9a7147607d4170836509a61d2480e902521e648422abc557038e1ee60338b628aaf06cc41080670aae130c3dc969103f6499a3dcc839122e1ee45198a39146a1eee2738b9a8f735afc55480d30511155e2ab85758aea28da2abc7bb094e1ee41b285569073163c558482d80ce2d02410c0670a711f3609e8749203a05523dac90f1242246c491891d06d6441c7d147959276463449e478b921a23f4886890a8e57000403389a9073e271a388c36706ca2c52144c3670bea0a222f7c2972a05163e4918aa51476163c55545a3923e2ab45508aa70b1f139c6e54575955e247cb5f8aac8adf05ec20c45578d06155c3cf90810cf205041718ef2883319e4aef44098bae3af480c9534868712a42578aa082af12d427a866322322d445b7946f02ad0a0e1a986cf07aa5a7c25a84f50cc644645a88b6f02af1bc495b94e7007e3af45b28113187903e62538711221d03a6250911481af005c00480c7284d035631680f881772484491876511f502ae2218a8480cf15bc03380ab0aee02ec16880e901aa552c0db81c301ad03a62b780e90c9202ac03380bb05a2035414181c302ad0a0e03380e901760d349fb80071e7e0e24361961504b64c6a0abd54b02660f540db811b0aee055c15d87150686435c141434382520d0c5088a17083217d49a58d168687426c7488b150f1607d409f834282af1e54204813f02ae3aca06ac0d50adf06f405540e9871203a220cc1f50f6910265198bcb154903a6033901309ea02ac0e181bd036e15dc05d82d101d2035a0abc4a30f464074093815681d302ec1a680672026425c05582c5037a13d409986f1256a096c07483d485075a2c4da42619342265c453857481af20e406b870c81d32ea497087d681af0f5415d8abb13865a1494d40ab80ce1b0c05d834d01561774b228db901d2001c79f909706da0d3405d8067015617746dc80e90016001c0019279047a14c4ad980d705fe1f2c35086a30d3605346f58c3d0c62126420c845a81d34fdc63640d780ce1b0c0559645069a17746dc84f501ae0e2484b40d79e7e44ec0038c6c8157019c3618577017603a406b8283030a06ec130840901550986141806704c20d341b686c3030a0cbc07480bb0ade1a8c34d8e548adf06ec2bb90130813138c2048309922229345238b9b1489098605d80e900ce15dc18481b304c1035e07480670d8615dc05d834d050606cc0c2836d037645ec0c08309065e1254aa5913d051e0f547ed8f29085a10244888a4d148a035c5204409850a2ce2141c06701d202ec14143df87720ef422e42838aee09861c480eba67a3892074c0670d8602ec1a680e9268e03ac0d9818506da0c24198832f2a9604cc0d3828307be001c1478f3f0a2a147432186f104b609849c18f3300850f7e05d80e901d606cc1b6830900ce1b0c1a68185065e069c1418b8906623efc9a380c707be10242ef825b27061a9434e90772cf1102637893f704e50f7e9a380c90812561414780570a2a190c0f7967b1b150a0e04c92fb2dba12fc88e80072cbd03ae1a680bb01d23efc9a380670aee4f5c5a1859700ae031ca95823d01d60bfc0e392a309e64eb4809908d0d421a6c76e40eba68e511402b80531c960e2418481c10aee03ac2c78f29249a19bc1479097202503ae25b89ff093203ac9c140e980ce1b0c2bb80bb069a03a40d9818506da06ec0a5818106120cc4197954b051e3cfc1ea81331e52) (ReplayFast.packedGroup 6 0x36348288c1483e7052c0d9802f03820b340f986c3053a591427a837fad560f5212cc4c90e690846498892f121e310c49a41f3842209620a9d34d09d2054c0f98982867f22bc0fd431d805e0d4c03387f70fea243c329866305750b2e49182bb13010a765558a9f170a2a9a12cc141155e2a8433d825917350a06b1c84d28423110ca7d957483e7129c18e415382a607cc5c2897483e7260432a891a82a7262c32a891e829715dc01740bb97ce02ea091c4d11ba102ee53d8c0c81270b5c708405d9b6e31441088d54805f017414080bb00d2019c1c681c109760a740dd8539005e052c4dd887110de048c16b809325224e442cd89e50896397c28381f281272c84568806901262c640f285f51c1a343c7b1860d0b6a466c0638270829702ec02e806900ce0a041c6835703820a7429c802f183e0cfc81183d509e245440a9929101ae166c0a5844b03e720dc16541538502017403380bb03820a74034838d06ae00bc29c8141183e0cfc81183d52d0e28c42788123248a1d24812901d15a212ec04981d703ce079429686cb0aa60b5c11e85cb21e6054c13881f300be3c5c119955b11a64dda19fc17b097620a4415867b067e4a4420089e4867f242c0bd8dd114350a06017805d00ce01a429c81bb053a0a0419f8c1b15fa0b64034817b02820e341ab92450e8e1d3c2be87ed21e20f5427891512a160dfc8368401889616ba1bfcfe514350cfe61d8a2306fe2c8214ec02f15110a060e0805d80ba054617081c680bb069401780bb00ce06cc14e8ad1067e0174475897f11da30d4589817b0caa30bc90e91e91006397c80c81510d9a2fc48388c2080bb0cfc05d8067069a0e341ab81b3005e0aec2748463146213bc140859b01ae4f8420088711266017444644018e2612944b396d5282601745f7428189d20a042e288a9094a1002277c59f2bd6023c75d86a9092e11cc901433f898602ec03381b3005e213c428892115622a8c51c84d30e9e1fb47f28aa9243a166c4f2867d27c210bc02e96f315250a760178c11005e06cc0d2934f0176019c1a6838d06ae14ec27484ef16422c7425382d9204e1e0c7338b6719c6443c3cf856d1a660a74840833f191114ee27482811152129c61b8b9b187513be1b28713094e12944c48bf52826143461144698cf6383a200cdcb17e50a064c69247130909662648ec8822714742c486812bb5024e25d807f27c2167c034809304b101fe2c49526805f0a0401780670176070425d8ad100fe044c2cd8803263e03549bb853b23960804119411380fe0a0401780bb00ce2b440dd81c1097601a429c8597022613c48a88a310a7633d489f845d1cc627c433286cb0a5a079420096fb279d044e05d8067050201a40178ad10976070403f85390376165c08982590e5204cc1ea838d06ae19642778d891be61bfc190d4231a6509669f0859512c9044e568962d012640a473181e703ca096479786cb018e0ccc00a8d89051e19f435540d59daa1aba03fc281005e02ec0338ad100d20e340dd81c1097614e4948859f24ae165c85c93e10d5219f40f381e50ce214b436584f1047a172c138918f0642556ca12402f88d2019c1408069017614e403f80d7100603542a0802f03ca163c25884f1022623148a89235282a4acc2258744859718c4138962d20520b2a017c06701760a04034853900fe200c06a85410f5a11a4390802f0c6e141c22588368a8341b425c845109e2408431c87770e4216d4900902a81ab0a04034807f0f5a11a403380bb0b3a03542a084f122a2112c3168cf5106e09c22a0cf0d026619b41ea865909df4edc7448475854e352a06ac28100fe01a423a80d522a111d614080690f5a11a4033866d0266483a049d62d207100be017826a80ff15d414081bb08d2019c03480bb0a7213bc03f81e508ea044c91a8093239650ba03fc5a309de15d4234806701764f8411a807f1146468490744ef8aea0a040dd846900ce01a405d8539246e15040f385a10ab6157427784748a8315d4140846900d202ec03394190a8209cc001962d113515d614081bb00ce01a429c84f90b1e13c42d1946d2d32238c2ba8a2d11f20b6466d447588ea0f522d1c28100ce01a41c6458f88d20f54033828100d214e40dd847588ea163a2abc6cb1e5e155c00f458f826619b42ba84a128d22c2c4c74557865e0a341d940938126252a089c4b1257e3d240078113239a4ac41194541a83231b2277d2bf1e92044c775446983820a0614083ef869a22521a1c4ef02521964234428185c20a0214dc29b059f58844d1836706863dfa140c1a5050202ec03382cf15a2019c2cd90b923d2424c1ab93e1038e48740a886750cfa0fbc519884912362a9453b805d09a62a3c7f9874a87df0fbc8b5904d0fd612947c28a2b09a624521f7c92310aa28ec53e805d1d6e2a52167c1a5050202ec03382cf14662a94550904506d231ec58682d90fce12ac8128a7721e6167446642cf834a52dc2ba42cd921e248c5c2891e85030b84140858f059a28cc51a87bb121d0b36140858f0176019c1f796bf0b1e0dac35a891b123a1ed427381410cf6481c47d8a090fca1f9c48a87db204a023c2cf823303e60b3416782910bdd0fbe140858f06d61ad42d191950fd63fec7c284d32922246a140cf99050228cca5b8a3685030dbc03385a306ca0b6470140bb8176)))) (q (q (ReplayFast.packedGroup 6 0xd34033802f00e614e408d821108d22c3c557412185b22a1a036c46900da00bc0398211023604845a289c3148a59fc1708aba824311a4036802f00e6084408d8121154628540d28c3505c22e9c1b38b1305221d8a090c1a508d201b4471802f00e6084408d837a80db055c0398067005e046c0a8909306ae0004234806d0e563b9c55f406d82ae01cc090802f0236054403381a1096a5a440fd834d21260d5c00081a508d208347108599036e12a4176948b16422bbc09f806c836f0004511841f05aa59ba0abc3ef02a30b8423481a50c8a1c32090c151042200bc039811b024211a40ab8c31281600bc039811b0422285491c834d0f722c4a0abc121034a238c0a84121805e01cc08d8151069a019c29c8001042211a4090815718762c745a5887b2cdd055e000814b033504862348151069a019c29c8001073e055c4dc81211579055e033839f069a14e4253800105b2442c5ad41518422054401780730236019c17084fb0d050546017807302360694234834d0f720a6c435407385060544297802f00ce06f403983d506a60e341ab81b70422055c2a0871513f6128c2ad8b1505ae154c09f867b185643ea2adc28302a20d4c033838d06ae408a2a0c57702a114be14181510422055c1a985770f7214bc6168c330caa2c42297c28302ae054410883530aee1c543dc84690a5e26d41788a0c8a5f11a40ab81510aee08441a987b905060b64388950b13e50a0e1088157150508460e1802e82af11a414186fb02a2055c15d835300ce552c1c683570afe14bc77382108a5f055c14181510576552c23486fb170a15fa0c4c18904762052141c46902a2055c15d954b0aee00042978365050514ee27482c10cf22874abf89f48a5f2c7c16c8b5a85073b9c501415782a20d4c234852f0506055c099802f00ce06dc272849d06a61634093898f0aee447c4d3452f8a5e11a4017853b134642640db8a368a7700bc0db852f0df64a82297c1510aee2a2a234c1bd005d085e4339343140905461a6802f036e085c297802f038606f40a88f9908d2054429782170a633e6447142178a5e00bc0de8217140240c43cf8fc70a6214ec7f28b188a7714c4297802f037a085c8bf8a008a6314bc0a8802f037a085c7cc8530842f14ec6e680670a5e05447cc802f037a085c57f453b8a5e05447cc8067005e06f410b89b08a5f14bc01781c3150514be01781511f3206f42974469962630bc61a8469142914c659083650a610c76a18879284c3139c18e86b50dae1f747fd948709520982298ca231dce2c82297ca8b145a42644cc426184c226421bfd251134d0dc63e6925c8513292c558828915510c765558a7d27562932148cf8524b9066e50a8a2329c626ea0a8c02f00ce0e341ab81c3037a05440d28b5f03363004618419b805e019c0de834911c6399c1cf82d7137105460178067071a0d5c0e181bd034a0a4418e819b02a228520cdc14b03350c76033834911c619440328d1f073e26f2148c02f00ce0e341ab81c3037a0a445588a39154640244d24291805e019c1c68357038606f43288b0f146a28ec7c78a328337019c5bd839f110e287a0a8c06505e248e4589414b85e20b045c140bb817614bc4b641298d02378a091c4f523d5035e42a82bb11e100be017814b1f32552c0cd806707aa035c0e084f32b6604cc8098649228a06ec09481230126263a091c1410cf6454c09141298126269a06bc14b005e552c7cc819b06a6019c09482e101ae05441488a83063a17b457b928718250c762ee86350c62166422d86cd244a4924413429187aa0aec759879f27e628b2094c151029600bcaa583d51f32066c1a980670366165c1b8837f14660c7438a8e1102520a44408437f857602acac58a3b243e28d21b8c37f1506304c0bd96190e9e1fb47f28c0c863b194cb858d028597050c79f419b805e066c16584f30376404c324814b005e552c4b58f9906a60c74b0b890e863b26cc8a989228597066c0a781c7122e00044b6419b8336065c0dd81b306e1066e0a5802f1f320b2c0e095b3033623f2165c14b059624b418e83708597052c017954b12d61b0c7cc835300ce15042ee95b10a6213540e382cb0a760aec4039287244a17b42e3454192d60b2c29d82bb0caa25f229dd297123513be87792bc83e712dc78d92d727ee599a0a9d2d723c209ca0a5c14b03e6054c27781bb15f6019c81f802f037613ccad889bd11fa26dc1b385f50e7626bca3696b889df054c0a8437191fa24141b888fa88030b940a0924525361d247f883d48423286458289a283e707cc0a9802f00ce15dc361925511ae10040498a210cf60842200c9091316260c234891e83e7054c0a58679005e1b0c0f9925509e6235c809864904223ae49f987c4842305040918a03250e17d44fe4123934e26840918ec883e700bc361925509e6235c809864903363ae43e28f03235e414c0bd89228337243447d8655120d054e0a9819b0366070457b419b82a6070460781f302f6052c0d98153005e0704388814103361d3c3f6840109ea56c46068679042110060f982cd8be60f52108d15b182507ce0a981c11505054e0d9802f02a6052c0f982bb09ea56c410884e9057613d4ad8875b20260b3432487a30ece5a020f9c153036628b20a9c1b3005e07040a581f3057613d4ad8815306a61eb41ab8883059b) (q (ReplayFast.packedGroup 6 0x19a44708e9c8443056c14c85270a2e14ac110884727d508861ea849f10a9056e14c8851002702e40ad827d0022004c47482bb116d004e13e801102b6004c26384fb1032218445f905102f61e7c781840d27be52f445a842d01a2088227dc27d02b60a6615d88d084fb056c00984c7017221544268831170a21220adc4c702b635a4009859682b7004c7da815a803b3764723827d1c49004e009802f0032148c1a786c30531004e00996771031004e263800b003a0064009800110aa211405c8001109a20f475987ab0ee60b7c86944c7908615dc5bf4299847e0db4b6c415b8192112c26388dc81733ef401780190172148c28b85e5263a13ea06bc02f0e9a03a205cc0b90192339c58d8221089e056c2f680d101ae06fc0e193ad115a0044406883110aa21441b186b50531035e28f80b9115a00bc08d8717005e148c28b931d0bd2035a28fc0b92d8e004441f80110172339c42a801106ee02e4673815b10321294b678530885b1fcc00887fe8173210c00880b9115909461288d70817302e4291802f003208fc28b85e5005e002c00c80c501ad02e6017800b0032031406483950a460e4c11f80b911ba49242a0842c8173148c0178019047e002c062836d01ae148c0178019047e3e64005851f0a2e07c405c82fd17c902e605c80c90016147c009809103fa316c2ad84470c5a154a2adc0130a3e07f400580b90122208c4a38f4b0aa74e0c3fc45418c52035a27dc23f01af00bc074800b0a2e07c46cb40b98986149c00e839301720514b6681b50366126440c8675000220f442a835d01ae2144b4f8eb30f3e1eac7e387732c6e1c0c2f692591046209c19b937d2331035e00096cd2a5e215205cc4fb03825a8401780e925aa0e440058f990aa644641a783d501ae319c2a08807109202e4640455389f64b54297454185761274298d11f106114be28b802f0a4617a4074800b03e21d3227dc1cb01920e5429183930032147c009806901c22374216844b0a0e18349d2942102ca4e947c083950a46149c28b867106524fbc8d285e525aa002c293801d09f60c041478c67284913ee005952a88d3130c7a8932c84e3328413880e8883f38846ec824b1c8510067348d3d054e39e21f7c35b2a610ed62538d6329210dfe35e96c886a71154a8b434d8dbe0d8c1be42f185e219443e44299a6d2529207cc33d1ccd03a607c8b7314a200445a980e90576552c5bc8f9911e6100452840f98f0229440088b5301d213e429840e994a203e414c8b7911c60dfc528801116a603a41da846303860d4c1a6894c876b00441da40e994a20a645bc837f01f22e341f780e907a90fbe07c837f053229445bc8b8d0ffa27540088b53171a2de41b7865106ca3a3c1b28b8d05b212dc1b78f971cd636fc76282fb1d162c8c98c95d2853329440088b530aee03e43678781171a0dfc528871517220b642f9836907aa542c27a89d510be0b6446f82991ae10dfe07c8a5100222d4c1bf83ef17190dfe52880f90be60d4c1bf8aca81f329440088b5305762ddc48184f50d860d3c85680f88803000456343ef83762b3a02ec1f500b90ed67328b52873f544c763906886ff29440008b7286a70f541bf8353037206ec5a9801112250d4e1ea837f06a6249c51381c300222d4a1a9c3d506fe0e7c5a981c3038223fc1bf81c3122613c41a9439fa7ba1e021bfc37f076a289c727839e876b06d41cfc39f06fe305c563439f86fe0ed456981bb073d0ed61da837f158d0ed61bf83b50f0206ec5a982f727b50ed64d583b503762d4a1dac01113250e7e5a9801114b90dfe1bf94671c090dfe1cf817b06fe12c42788781221a2774b258749280e2e041da8b970896142a1dac4f10962592c3a4837f0f0244340bd940717021b3c7ae946b07690e7e1bf84b109e2264ca728a5c86ff519c1a6435386ca10021a6cb5306de4fac25880ed09e2142c0cb908d16d10bb63b487710ebe3fec99942e786ee0cf466342e185820b3e5d8801115050b0621b8c790537004453f429183b62df2141cab300222892108c25d253108361068e2f1c72186c71d420d841a187c30e8e3e841b312471841b780021c520d2c2e705d629220d0ca6f06d628a20cdc11b0195055e1248d0108ca373a0a8c2551c85052e08580a523fd024e05492730b861382039c24d1bb101b65fe83f880cf12a42528996805f00bc0338092805f11a40368211133e01b4108802f00e6046c503406d88d201b401780730236019c1a685390f7205440a5859b23d22b4484981a5217219241ab8157034228c477f882b1dce21c20abc073005e046c03389a51562214451c8eff22a628c41ea414b805e01cc08d834d0f72055c0cd89bb02962c720cdc34d00ce00bc03985390f72084408d8baf0582066a0abc34d0f72019c01780730a72046c4354151869a1ee4033802f00e614e4234806d023605442cd91e915a2424c85c864906ae06942e481b702ae06841cf8a3110e63bfa0dbc4e70d6a1c8c36b41a580ce01cc1a6802f0b3614e444994f30c6204342278271265e4caa0abc02f00e601b4033811b15a20d342cd93e123d2153485c853908d221541bf83d5096a28c44f28eff0a5a042c952415188d205441a68067005e01cc3dc811b073e2dec16b8b8282a30d343dc80670a7211a40a8898f1476174451b415182a2084423482ce82a3) (ReplayFast.packedGroup 6 0x27322e2c00b0e090a1e00582868b87002c72f4139801604e22dcc00b13c916be00587ca8b5b002cb7c45a3801640622d0c00b10b9165e00596108b1f002c844458d80163bfa2bfc00b0ee915de00586b88aeb002c93e455b8016497a2a9c00b2091036e00580da8a83002c8b7453b80162e2a298c00b2b6914be00595e88a5b002ca9e452b80161b12293c00b29f1149600594fc8a47002c9a8451f80161efa28cc00b0c95145e0058f2e8a13002c95944fb80164992263c00b2085127e00590ee88fb002c843442d80163e1a1d8c00b20f10e8e00586c6872b002c36541838016060a1a3c00b1d790cee005852c803f002c00f42f18cee1ad41a382f08613032455042f59c72386412a8c9e85d300bc6d880e88597002c0b68e7e84c30ec456b414997422e945dd8433179901b61ca8149096a01b20a4c42d05ea032c1aa8265067501b6005842d0a8a0e54004865d00da16d4094852c80db0bd4065835504ca0524ad3806901960e54216865d0a8a0bd41aa826504be09a42e494170bc216e423e8ced09c601b408181cb066e06dc0a2817700d209941658d231e7e001c13082e91f3e0c22165c461017646da130c96f07c246dc2cf80ba820701a40e6406d80d2348c18b8649066e040c0e481b700da36fc165810104c10b2e0c08f3e84c300240218a0504c212540d780df00ae04141e18faf147d098600584992c7e069c771406d8d5e446c24b81af05d201b40808f2d0746098452541039a4601a416586af08d2446c985810d020624fc8db42cb8b5a0b2c0bb447d81960bd41aa82651a460c5c216839508df11bca0f442d85ea032c1aa82652ab90e5617a80cb06aa0994aae8d2307271514a9442f5872604cc0b5839305ea032c1aa8265072a10b476780d4885b19b45cc8e34881b1ebc522439581960d54132839305ea1abc33682ac863b080c18e439387260bd4065835504ca296c75282928727032c1aa8265280250441c8cea51c690e164ad954f12b10a4e6b88e11052637fa17ad40105e90bee0348337144a28f45268a4b1f5a291217ac00b1d4a14f4065835504ca097c00494170d960bd419a81851c6a4b04a9086990d3e0e1409682fb1e5e51e42d2438581960dbe03481c885f7002c0968f2f028e1f8c73042f59d4a032c1aa8265062638d496095210d3e11c48c742ad9ae238441568e4883b345c40ec8e35055e0ab47528ce885d3080c0fd879280c30cdc15d806085873a94aae42bd95e225da14cc00b2d223bfa13ecd9722e21ba40ec89cf2dd909ee00593c70bc614942da886c847f08fc6e382951a0108feb84824d052a324a110d2a71bf20a5411040cba4da390c017838b019603a411f8ca724d25b7c28a828f13d508fe01780e9049a1b746ec4221ae12341a065c221005e08fc0de80ca844349b41c5822104db00bc074874d2002348c18a8d7105561c92110d26d005e03a46ef8d87062a0882129c47109ed08fe93680d68443348c5ff822104a61bf464a42219bf20a4c70541dd80d23fba0ecc7551add06762ee80e882b712a41748fd28013002456d412f86ae0caa062c7ef0a11006e0ed81d7284e4574074401784da17ac074400982b60d3c01780e90a52076c0eb81d90a3207740ce801b0012323c2ec8221047e0b0c15082fd0cd636b2004c19d02b614a400480170a32031417e82fb0cd61e6409740c5833a00bc00480172dea398a00dc19d02b600bc0eb801b0012005c0ee8385047e03140de87d0847f075c0ec822d005e03a4294852503b6002428c81dd1b2e17647fa85e305260af414b859b0cd6354a110c1db03ae07640ee8c8f0bb20b0c6a6419d82b600bc0748221047e0e2c0ce423f8442056c034888110f220cc0008857180e52dc442832910fd08860ad8069005e03a41c28221047e21e41b7836d106622146038856847f075c529422183ae294c440412f805e03a40ed81d7003600240ee92ff27820a8c0978724833b075c0ec81dd03c20b546bf87431a9d056e01780e903b6075c34940b98a224b4a00cd2f303d200e41384013a1322aaa005c01302b613d4005801900163ef40ad80b9109215dc42a8b850531002e009815b09ea0a641c8819d094e002c604966680170674000815b0532004c1c8823f023e11f4324800b159a203a005c22102b6004c1c8823f023e11f432496e3033a00047de857700160a6429d8872847f004c0ad96e31f7a067414c84a70aee002c11f904f04421e8c47a88c7105e1d9c17a423f833a000414c827b101d08860ce94e3053106760ad8fbd0aee046e01780e901930d1438a4019ac6e20c2005c15b0016046c7de400b8016056c064801328e24f141a781ca80170064291800b047e004c0ad84f52b61002e005801902b6031c0ce85dd04e106760058019018e1c74074415b9f6a22b4017931d0a5d02e68f280139f6a004c05c88bb02b6070c00980b9117600bc0ad806901920e5429183930a2e067422593af0bd2564c138419d8172004c45d802f0a46145c2f1889104f902e6110815b00d2149c05c8517002619a42918019115a00bc074823f0bd23a246f7824b1d39056e0ad819d1159088605c88ab11a90676008801310a20a64110819d07a90a6605c88d4844320640adc29910920a6401780e902b6088420685cd1095103601785230a2e004c11085e304fb149c05c85170026))) (q (ReplayFast.packedGroup 6 0x2b820d2c01103490d3619b89d085930b241a642e780f60802170c59b060223ba164c7ef002201a416482e115424f741a88aa285c30cdca3d8cd3059300440348a8306b60b4c3f7814106a20cdc1be87711ff61da48408f79099600448c285010fe6266400483370f36126c1ad814105a61204164828b0fc612941bb801100d20b9c3fd8a7105a600441bb806905c2245c8ba94bb147d1fce1ad82d3066e3f541ea47ef85a60d6c0088377066e1fbc3fa87f3069a19fc1aa81610f360df47ea8481094a1da453a90812bd652ec521434d866e0b4c3f7834d0fa91fce19b87ef230a1fbc169835b066e1fdc7ea87f28fef0cdc16987ef069a00444d347f38fee1fd400887f302c226723fbc7ef066e46123fac3370fde51ec66947f386ee0d523f7c3770fd701a416747598eb2136c46c47e3850e14ea3d0c3612be503be66780ef19391c1e3838c728f1f0b4c16b89948e6b388c6d482751ba91cc64eb87348def1bdc547843314ed1bde21e843714e518ce6eb8e41049a329230ecdc71bf20934649461b8b46551a2f8c2270c71140e533878f14dd019e2818067133e2a8cae28aa480cf019c272948709ce1e843d187db203a5474b6189a68a07299c5378a6d14c6297c03386b50862140a272c86515610db6008800117a10d162c2944a85e732a464182a319710bc668d8dff0546392215dc51b1de90a76a5c85e8850b4d4c087418d91260c0a08dc4b5231d02ae33e8681093e0d1c37b401385e6046c1428aab00260f5405581b3252e28d2055c28505e6004c1ea8aab023602ac5548fc3068a28d2055c2f302360a1400983d5155604cc4d0812705ae139433d818d154e34cc17e861a80270a1455582f3023600bc0098a35036626840558aa705e22aa41b681850d860d3cb128705066102ae179954b05e6046c1428013057628d2009c2f302360a1455584f9053a004c4d081bd123a552c55484e701564dba009c28505e6004c08d4345850a0bcc08d82bb95522aac0d98dcd13410a16179811b050a2be4179811b05763064954817b09d200bc8d7910d0e7a286c40f81bd13090aee179811b255205ec1a284e9057600bc5a885f1235e2e1439e8a19103e06f44b845f185e6046c15d8b512552287461c8c2916b90d16179811b023e0a1457c82f302360d1401742f39ee229a41798bd706921c547b88a6905e62f5c3198285180e2b7a179cf7114d218cc361867b0c3a0a1456f817b02822b0c1b48b850e8e1d245ea8f83204a09045e2849d0e6217c45ab424189ea2d44331811f0de60cdc40d41238482048a14cc24105e509ee120827a81d30a640744019848200620c4c18901d1024e120809282a7054c0744083810603a2005c00b01d10a4614880e88aaf155c07447dd900603a23e8cc6d01d100be01780e88a37090428d47cd84822f923e5c24121051f261208b8e8bc3178407447bf8482282a3ddc24126811ee612089728f6b090442f47af8482376a3d6c24123711b3636680e88f57090458343b3876603a22e1c5c301d11e666dc80e8827304e4074473984821ce23cac24123f91e3643480e88f1749e40744783a25603a23c0c2411e85131612084c48eeb0904661476584825b7a3b1c241242d1d861208f088eb709049d74755848256aa3a2c241260d1d0e12095228e770904b7047358482572a397c2412e0916362c680e88e5709047b34729848240ea392c2411e8911ae120846a8e4709046ac471784823cea0efc24103bd033e12080ce8e2709049884711848249a2386d5af01d11c1e12095808e0b090493946ff848242da37ec8d701d11b7612093fc8daf0904a1d45238a4603a2368c2411ea91b2e12093548d8f09049ad46c584824c22360c24122651aee1208da48d730904979469f8482439a341d19d01d119a612090008cb309047af465384823d92325c2411e250d1e1a380e88baf175c074464784823aa2132c26501d1099e13380e883cb079407441f1848207c2134c26901d1098e13180e886a30d44074425d84ba03a212fc25f01d1096e12d80e884af095c074423d847a03a20f5c24103d507b612081ec83d309040f445d58baa03a22f3c2410bcd17a612085e884e709cc074426f84de03a22efc5df01d1079e0f380e88bb7176c074426b84d603a21aac24106a9030606080e88187030c074423b847603a2204c4f1096201a45a8866322322dbc32281dd0de200fc3608b6508121e32277c4ef01d119160348cf10cce4e7230ec11b0c3918ce5ec8011155518767b88bb28237046c542461b805e03a41bc8a470c1b07846b8448985a646bc85f43ef86b21222173cde7198e29a41738a6909ce19fc1ad814105a61e6c1f7837d09021294324876914f242047a394bb16590d160a08345240a0da460c45ef805e03a423d85ee8337066c71c45ef87aa09b61368e1e86f300bc1a7960682af445c0ab8e1e84db0de412a8ede82af055c76f419b8496374a0a5c02f0336032a091cb8f0031035e1c5802f01d2035c09181bd1bbe0aac0a54123805e03a40de80d70245052e1368d8681af032c06b802f0295048e6cb90010e49002e005812289df002c277429180160a42204c00b0811155e00585568bd7002c5a345e5801633ea2f1c00b1805178600586468bbb002c38345d98016362a2e8c00b25c91736005886c8767002c1d945c78016) (q (ReplayFast.packedGroup 6 0x43a0c8c6ef02e713d43ba4149805e52dc5da411b85f600445988ab3221a2cca08cd441177a05da089c10704dd020e01480090a4609ba03dc07b1c1637e414a8d1480f701ec04182951a2e186468940839c121864706407b9bf618646fb406789860c0403d8066804700bc03481cb03920c0404180230112046408d811304ae0c542958d231136197478e411b82320d44017806903920c0456881cb00460224261800906521b2433f920b06261abc307851f0cba1dec13187f9245e0a1208cc351005e01a40e4830115a2008c0048513047a044c2e6867f0c0e57ac21884591c6d044e017806903960724044830100260dd4712835903424054037810511660af421e8e3680df06446684023805e01a40e581c90112130c180859b295a0b8411a82570a9a01140118495028605740a388b11e7e00242cd823503ca145c017837504020cd408984d7279d011626183010012131cb4882e6804700bc03481c90602072c044859b046a0794901826304ae0b84a56861701da130c0a782030052046479a813708c618c40ca83752562011408d802f06ea00a477c802300de1c6c3bc8149073638b20a4ce391c52074c6e9411b9df2326c013806f0e361de41cd8c9e82330c04044859b046a480c2a682e10986003c095806782260802014c069005e019c0ce802902364b0c0b981491e7e04640e781c901c6072a0b9c029172a046e0178149039e046c014826507a63a9428e87f527c105260a480670bb6002419b81730b2e06da0b9c1cf0292046c03385db033a09942e48009005e165c0f18069043e23040d881452c864e640b99500843f097c19b815b89ca139c10f835902b5097e0348aa32a5e2a9210fd52f134d073e0a4811b0052019c2ed819d04ca1724004802f0b2e073c0f182c5066e06dc034821f036228fc9c18b610f25087e034833706060dec3c984e5041354bc52641e3866e06dc0348a6f14da299c27385ce839f00bc033819d0012176c0a48597023600a430b826504d201a416281e300220b245718a3310120d849c381ce83c700bc03380090bb605242cb8bb9005e29840178067033a00242ed81490b2e0cdc38a8261180e2eda0e7cd8f03c63a2a0b6c6a91ace1a9a0a4c30f0051046e014830f023504d66ab83028237097c0338627003903a60b381cc809f0ec4aab4029805209946b840298052099408d402981d2013c03387690d62052429981cf033a097c13480290ea21d5c3bf8135258218ec0b68dd91c5a391c2d9838f0a1d05b6033819d0a6609a435880290eae1dfc09a866d08c618a40b6802d1c5905b671683cb1c6d04d603386170d1215e42a88067026a07ec90e820881d30994149876904ca05242b680e9045e05b410f802f060d087e3b48265029215b4074822f02da09a4358804f043e14cc104421f8a661ec43a9802884131a240338617001215e42a8858d0cba04ca0f1cdbd0aaa32c2074c02f0ed205a4181402983c600a464d404f80ce1da40a48265041236bc101819d043e080c2b69221009e06740048031268a147491a932901d1087e10f9430826b067400485c30ff9013e0ce800900b2013c11a81350ad244bc31e858c826b003c001846d0cda130c09a421f8d4611b43364149829238f4033819d04ca157c149811b0d42087c72995551b7e19b4a1481fc8293052471e424582d20c1a0a4c0670c4e097c6ec8daf04f2391a07aca6f132a29b46e68a6680b7016c95840f381e230fa077c0f301dd03ae07a8cce80db01a40e540678fee0524075806700da0994017816f02e606c412283d30dd21514adb8f10848b17240348337036e0f4c37485451e220c3c180964317ee034412247f780ce1da613280b48def1ba40624149861e0522237cd951a8a0adc74d414980d200bc0e680eb00da1bdc3748545227a0e4c18b8f11035e56dc35081050202037c237801307ee4bac308814881d701a401781c900da05bc033806d04ca03ac1018ba9058a031437494310d4612dc33640eb80ce099405a806d0dee1ba42a28f110d360c0418791c901d51bde033826507a735c468d82b71c910a86741825285130cdc37b8253002241545594253944a0b2451e406780da05a40334245802601a419b8289149a291427383d2823735c472482a11bfd019e0368009005e04cc1838303096a019c37485df0bae44642d1803f23aa1a9a033c06d026600bc18384b50236472c004806709b2045428b95250062091208dd4011d49019e017806d060604cc8e580670236097c13294170402450c97687f704a648c41508de104f236ca129ce5b05423a7a122c02f00da0c0c18391cb04ca1a8411794170401019e017806900ce073208dc54508e23c5a033c06d005e0c0c114805f060e04cc2e48069066e02343b4810d020256dc0db8067023613541298427092609120a4c1491d2901b61a8806c8ffb18f496047fba8624e0a3fcc67f00d213dc3648329062645ccaab47f79ab6366413c8d548feb01a43b440b5816a346a3f9c39506691fbe0b480c48ed305a40e440c5818a35ec3b48e5c8fc73a3c6c782b71a7d1e6e7268d81054239ba3b4c2b71a4d1bde0348abb05922caa219c3371dc20f520a4c14900221bda218c06902920b242198c0d15da10c4581443380d21e6c3b4843315d51e6e21e843715d11da60348b0105922eea240ca290be6) (ReplayFast.packedGroup 6 0xa40a5829905771d94147426d8d4a4dfc1814075a94600ba013c3cf1aa2009c03a41ed8a9200f40f641bb805e01a40e194a3037609b415d8db084db070c01794a303760e340348db1005e01a429c83d524020fb41bc872b04da17462dd85490bd114e63d5802e871b01a41ce82710a920aec1c684f120da56221c6c39d005e0f5490083ed0e56055a15dc02f0e261eac1f641bb8ba201a41c681bb038600bc2ea85d900a602bc2dd8739015a14e419285dd0bd20aec29e86368bbb13cc27045d9838600bca5180690e391756034838d038600bca518507089620dc38e45d1838600bca518069037609c402980af071a174428391a48ba318d46f585c10a721852218c5bb0861173e261969083d307a40f5800715e516fe01785698ad21a4a2dcc7390b670014aa841519c420544653457f8c5a093a2b4c41f20361c721ccc6f307321bc22afc13f0e5915560ce8a5887ff236426d8605089e400c35b8f2507fd14ae22a8fb88a273f44ae142e7a41a2d6409486070859068617381a0886b10d473941ff807207fa287c58717f11426004850889cb03f4b4644c78baa1b321bfc4f506fd06261a8818888d7365c13740cf819e00a2218c957005d10a635e8f730e1214ec905867f1395102e2ef85e087ff17742e843b3a59a0eca1f8c561195d0f264a4801281df00444cc80ef0736004465d8a70873b1c7413540ef879203bc1f883ff07390f261bb839b01da03bc1e481c487ff1ad40088a8d2b76266a077c3f11fb200441ea8a7f10ea03ba1f8c39d07e206d435a86fb00220b9c1cf8a2c87e300444cc867b05ba4d7a1cecfd907390f2683684d51da606bc26c84d700d206ac198439b8022245c0df8377073612ec0dc90ff079206bc37d806906ea4ad21e4c6fb03720b9c22b93ad037e0f241ce86b500220e7c467899a873f03642fd839e87370e6c13e83c986ee06e4130439b84fa334c9e8801110810e6635f857e84e7127c37a424f849e09ca193c0af064d0e3e26b83f086c713c40349377119250bc787824f02a503be0088a870df60ddc0da8a2d06c603ba1a2c3450c290d2e5848c46847f09c436b915c8443195c480417d80a6024e04981bb035e524c0be41c194c20d245db417d976e2984079c349036d024e225809281c3325466480f11c0d014ea4981af00a61c7c0708ad714c22edc5dc8df112a903860708053035e112c5da87d307a903860708053035e03cc0be8875176905f60e08053035e2b5c530817d173d0706029871f035e2eda079c0530e3e06bc5db8053035e524c5dc895515ae37a40bd8a6081c30714029c053089601a401787050eb612341df91bb19f210a42e094a30c7217a42a48db080a7112ca49806903b6014c0178705294645443ad83d5091a0efc1db91bb19f23d840e080f3085217b42e086bb2646222c07085ef01d6150c3ca8649262a16e41ab8221122e25d4017834b0d6a2e8c68f8930844324cc49089b31215014e38f844b292601a402980e1044202a49eb87d11e960e3a110c1af29262ee40d78ad7035e1c7c17e85ed176e3ab453040f38896524c7a5821c81c3088411f405381e602a40708053073103ce9b98f59035e112c4aa80eb81d603cc63a43998e3e076c05480e1288a015c1cc8d210b3608941e480e100ae4f5ca2285430bb23b14ac48de502ee07121ccd3d72af50e3e1cc84d506f70f24285428d851a0472077c2eb01dd0dbe28b852481e703cc62042fd8896087217dc1e504e506be0d7949305ce4cdc71242e786ee0d7c170c36110110b160088998835f112c0d78093a3761234049842709b61c1437e409389e6068c0499124835f309c0d7427d8022245a0d7c39d089609f48c184d509b2524c21484270bda12540d7835700222a2c35a87010fda1dcc19e925884fb06d413e82c50022524c55786b50816268a162c27d29260b7c9ed80112242269a13ec01106ee40f40da908e81df246494740eb81de03aa11fc0692946093a110c5bb0a7a17a210ec42b0852123476c4179800228f203dc28506aa032c0ef869f04fa08fc0bc82d10dfe00cc002873b0e26166c119864b04420b4410e86bb08d218c403d82d713f90a1611f817905a21cec34f86e9050a192c3828220850b1bac37186e9047e05e439d869f0c960b44110831b09c1077e11f81790e761bfc34f8285280650540ef82d1000a255c110428582f201a419b8649058a0d3c1698fa1179e0af45358ae10f5e05ecb098bc6847f0a1411f42c585b205e211fc5c902f21cec34f864b047d0af65358001179d0a1618a817905a227aa0bcc3ff06aa09f4721873b194e09346ec81790dc61bac38284e084fb0a1437f8033000609f438942858dd2179a13ec6e903be1c5c28d8af482f313640bc86e9053211aa0bcc17906361cec1c592a682f30a140bc827d09b21ed4389873b06364a9c11286310dfe1534337863d04d2000c10c87b90c72113c9df95e684d30614036417984fa13642a681d70c9209a43da87b3019606140bc8069062617ac71282bd12a60f541648337093a1f0c759929514dd0af640483d506c21202134c27d0e7609a4065830684fb1c4c13e830105fa0a160c2836e84fb1cec134c31b254d0996111877c83ef099436c861f03ed099687687de843f041c13e417382e61d520f1c4150b7d03a603480e883a70c6c39841cf8e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec05784d71ee604a4034824f002e0294750831f2b2d02be09d84bb00d2142c057824f002e02948d981e304f502be8d984bb0cfe070c357850b1f3204a4057948102ca07fa057c4bb031a04ec034809b0252054c05782710a9a1484338826b8d92172a057c0af04f502f670d8e19199602f470a41ff865206a40e241c3831a153425d850b027604a4004809b00d215d40e185890b9a0e8c0ff827100723aac06341ff9a9210548d241c3831a153400486a10976142c09d8153013619fc03493930e261e3428e85cd1d0a35243158eda82a701a44a8413b83fe054c25d809b0386142c094845d201e1af4034813b0012063432d867f1bba13bc7c883df081250241fc8eab24c107fe25d867f1bba0634004809b201e196c2c741538976070c04d80690276054c0ff826a84f7469419441ffa01e20dc89b41538d92070c0a984bb0cfe1abc04d920b1f224b1a0e1c09b09ae17e490541538976026c034815306fe403a0a9c4bb0a16063409d81290012026c8078b930d42483432d8347240211742b183f8827712ec33f8ddd013609ec7a0920c825304a40e1813a825312ec04d8129201e01a427891512b3a06fc0ff844d0d9214d41b182712416054c2e08f20827756dc09d41ff8976042c285413b83fe12ec226850b09ae482c304818d09aa517c27181bf013604a480786490cfe01a4100836905a21a841819175071236245c9838f111e043c211849902760d0c1624389849e005c757822e86d307fc25d844d0a16135c9058609031a026c094900f0cfe01a49fd9529071e0da412780a51d4603f43bd8edb1d090da60c681ff0976113428584d7241619fc35781bf09c61924900888f26e651940878423093204ec1a1878f058b0b148e283d4858b0b144ca4343837e0ca41ab801115ae004409492450e8e15f41a18fab1d962f221a1c01107aa277c1a189ec83ff026c094818d0cfe555c29080b90ce104a625d818d0c92002404d867f00d21af427985190f82102489b920d0cb606e40df939527de0d5c7a084ef0252158c168849902760da4530899903fe0f521b4c01106d20f544ef91f913590da687d83d483ff3f34130418f8f0e10420c6c67f2aae01a40048d41276212ec04d89f7201e07fc1b48d410ab201a400493b10976026c4fb900f03fe19fc0c68da70a8614b42d08574831b12ec04d89f7031a403c034824f031e35947b9418f9a82002403484bb013627dc0c6900f049e029405981c3276207fc9a5915705a20dcc0df8ea3031e00445d48a3e831f09841ea89e1031e29820ffc67f044a16242ca86c90652005c2d085cc831b4ec46a0800900d207fc11285890b2a17340c685c10b6a005a0c6c0091a8207fc2ca8575276208944fb809b097601a428f8fcf063e06320ffc3891a82026c03486c924163c8c7988da70a2a093c00b865303fe1f421c4c67f013635042c98587001214b42ba85cd0b42167c25d89f7201e01a41b4c017071209c20c6d00f002d026e7cc8369013609f44aa409bab6e46cc2fe84bb001210a404d94930cfe01a40df845721fe43f4099818d071e0e34449859b1bba17a412d839317d60fbc0088ad487df20ec6884393820253121c6d5b70606321c90a8d1d198a4d84abd418d897606fc96f8457236617f4300800908521ea41c9818d27f5026e19483571f3256dc1c6801106d212ec004842906922b8c4af817b037e3ea487e89ed01362f221c6c36909760e3428d84291242070c1f78a6c8a371fc4b51884e87df0ddc1b484bb2b6e0024214892115c606fc0a082d321fe269487e92df09c62a6c32491c4871b3e6419e8a6086d30da41c6833d06d2004454480090a610e361b480112b6e0fbc5164369ab6e03b4a498f99126e039c1b486cf00d2070466e4389a8a6225c6a04369897600242148f99176d064e1c4833704fa245c000851b0a72064c494895f1dc20da44b590351035064e1c489170a3600042748337005e0d3c49991af02f61cf41c681928a730e2448b851b000214e41a78933170a262229cc38904fa245c0008929170a257228dc389122e0004886892a871301a437d901512350b5e09e84ad0cf60b5c83d8b6c870f1704318437985fe173c3e6802e85d30bdc25383590abd0a660e29263039108fe316889e82af2e4c357414b8886245a067c2e9019e00bca578157070e033c1748379029600bc14c85392582146c004854903e21b5cb328395047e4b64124c7d707a908fe00384d92dcd052e017834f073a08fc2a4814b1c4209241c482a71a0114e6174802f0a720d3c2b4453985d2033c01785e70b7e0e2ca5786b900f647a2295ccd715050e261248dc886f3033c0ab838b195a14ac017853902ae07c4003834f05321c64067828f18fd055e0ab802e82970e241bc814b000e3cfc195415785d2055a29cc5490a570ba40678431a95e00ba1c6c79115110ba62dd80cf005e0ba41c5834f0e4e17a42a4838c85d30ba42d9843087db361c6cd868b1b290e366d883151c690b1e16381171ae90ba606782e886f307c4017414b805e4ad40a586dc82af033c38e414b873a00bc96c8041007a055c1ea40cf805e406c675901b0052528c0de86690716033c18a87271389033e1c58029294606f4334901b2aba032c014814b0532528c0de8669019e50542a285b70b6a14ac5738ced09b20de41c3833486f3) (q (ReplayFast.packedGroup 6 0x10bc03681b722f6298406892db04be078c10282ed0699021e02283550052008c78f8f1b04ae00ae7218ca71c5a3764015809f017e08e2033c02300ce4e3417840678d5205a417840458046019c1a8860d008901fe16482e0808b1b0c02282d100460d3c034833706fe01fc194808704a60a0c0088ee126ce090459440878652008c1a7806906fe002419b8963036e05e49ac8a4280ff0c3c3f740679e3e0d4435c81e90e5604a43e480bc808b008c261956b0d523e0433e8045271a0e42022c17726e6271418a828f06a2087c00a833303b1008e261830100ce008c3548f8102ee089caae4023808a008c044808f0175008e0338301240605140a180231e7e01ec691404586f2019c90e849701c619f4452859b00fe0c04004855b008a021c3ee85a2810f01a4263845a808b166c1808355050a0114116406780fe0c04033815d010e083434c8235007a0a1401181b11dca0452106c15d00ce19f4752807f060200243548595093e083426c86ef0e3238d2106c3010d52167c00480670cfa01fc0ae8595093e147c33f9219069e3a942498069017606c4106810508b2563c2e08ff8841b004c19b8df504c20b24a6c8715054504de3768f14817701a423080ba810f0574033867d1d4a01fc1808089011e021c08a92190d52089c6ae83ee822b19fc00480690d32198c375842d0dd204dc08a85bd0c621184106415d82ce019c33e8ea5023e057413f8dff052e39220cfc0af035651da0aec30100ce19fc33e8493092e01fc261800900d21a6464482350e32067c805869f0a9a11cc238802f04c6008c2d183952dee06140d885bd21864e64057845b01d5019e03f8301098601a490e95eb0d564cb4196806702ce05741c6802f0046473c0d88499015e51dc02b80bb817638da033c16706024cb42ca800900fe0cb426186ab243a0e3c19d865d071a098c033822a871f0c049968595001201fc196839509861aac90e860b08e20e3401181b11d563a82196d5eb09860c043558d2d22324bf41968ea103621964011432d89860c0435586e30dd201fc004842d0dd657ac6969119071e021c0ab813708d60454196438fabd6130c18086ab1a5a44646f28351050a226a1c4c2230f750df632f866706750be612a8c3e857f292c0008b448417082c6a642ad80f60a5418a839e82b7145c3f940f584be0cdc0db806902b603d2150c06921f1093617c82a0841f4d645218a9b09ce34e2102ca4b1486283c526404980220df4a678a8a804f5994102839f061e09941c78735057e09349de8d9d1ba63404629820f0092117401342a380d20cdc53392831549096600983d514ce3f9c53740c1818229aa064c011019210cc1c442058c661874151839283e3255c8cd87af25f904662618145023104b69b784cb04b104ae4ca800113cd013e1a8802c809b01a40d28178805b0ab402681f10a7e3d5c915866d1b7e19ac238846d009e118c0f88029005e00240348337005a2cd410180ad00b6138c7d081b7025a04ac0e5801f08fa051c730405b9b0e01e4736402d805e0f142ce81c3040a00b2027c1f10cda118c6df92351eae48dc7a983c5040600b40178fa1011e51e444d402d9b0e00b4736404d83e200243648f91022e016c71a853f1eae19b4a0a8dbf246e19ac238846d0bd6013c8e7852106264fb41db8527009a10541fa405b83e21b2408b8029005e002403483c30a7e36fc2cb866b239e0c44189826f00b607221e1c1f10d9238d408bc117061e4e3c38541f1aaba14fc0148d231e221bac38641938072150c0f8405780ae0f7420d83c2815f064c00880ae88bb049c1ea40c180d20f5422e8a6e815b3aac056826e80b719b41aa8009096e42bc03680c10a463a8c0a3947900b608ac59a405b80b61262271c2d305b229aa22ed4cd14cd0ed60348011059228dc37283b515c510460348a67029229b21f8c069179e052481e4295852a214a1cfc07b073e4a9a1f7c06908c202ec3cd42898302072a0fac1f505110bee06182fa87bf334c5da43a383c6298a14ac3a3055e0a546fe43a39a320a5c686439f8c660abc1c9d7091a010e3e10c81e8871b032c1aa438980d22b745708a29113a0f52106c20d002502b60568efc8327064c491437f9656004452243698d86074e188831503a501fe261807e86c7170414885a312d101fe180807e8687075c0ed80168667125c24787cb0f5a05da179ced10e160b562da83b0858b0dac1cf427b8c722fb431a40918b562982028c0330132024422884b900a107fe0bc80111496552452641e380222a4ca978a9483870b4c16a82d9165d06b60e5817982f22caa0c6d3011b2904ee5998ab326e22cc2094c2f3049a3a7472c82a31a8d02f66f08d0b054637ba057c19312c1026e05784d724163dcc278813b02a63e64094818d013619fc25d806907e2070c2a6920102ae078c38994530f163ba40d6946504f63c8c6458a6112420cf405e41e3897619fc0c681c302ae02bc278813b02a6135c90583f11ee63e64094809b00d2078c1388ee9035a07fc13d8c8a82af4dcc0ab427b8a0e03aa0ffc13b02a602bc26b920b09e212ec1f8806903c609c404d8f731dd219fc09481ad03863e64adb8507038a0c04357937301d6245a0d6c423015206b205ecc59017a325a0f1c0af09e204ec0a9818d0386362426b84d9025201a47ac83328387) (ReplayFast.packedGroup 6 0xc5401683071a4500b604f807b005e0c44041830700f60c44017808304ae00b4044866d08da11cc04f84631f420c7402d409f815a05a404f40ad80f60c5412b80b4813f01ec18a8257052502060408e3c80f701ec044809f0dd60da204fc35500f7033c1c5809f00f602b40118009069e0c54188831b1a4604cc1c68a3108e212d433296910b8d02b604f81df0e9a027c1a794150421027e04f8315071638d204fc08907160224017834f062a0c441c682950e861cac31886c1013e02b43cb8c88815b01a44618181038d027e01781bd23361aea044c3110106022412b809f0c8e07c41aa409f862a0bc2044c315018a091471a40878b8217aa041c32900fd011601180448103390c30c8e4680ff020403b807f0106004401180f4810700244b1408180ee3da4000800900fe258c53680690046140a03fc077004601a419b81b70102020c04382d10112027c03f8a9c813f0cdc0db80690946027c552835d0e6d027e19b93588113267c4ce8f6d134d021e011813301020cdc03b81b70f1e34ca041c33700ee06dc011806902560f545628a668103008c41d833700ee06dc0348081133e26744d3878f066e3db2040c337036e01a409394c300ff274c54b407780d2008c0e4406d802203bc545406195c61b6c0778bc914da53b44f64057870e09c2022c3030d5100c603484f304e500ae73b82b51a6500a680d819329e5008e015804500463cfc18a800727ee00a437483510eca11aa014c045004600ac79f800727ee0c3c1948143001e0c5401886490986015c0de8355023600a403086a106aa00a408994492705018679f8143172a130c089817680af0114011802b1e7e001c9fb831500ae00bc397843080af0d540148045004600ac79f800727ee005418a80768063011401580230986051401880571e7e06ccadb800f289201840b7806c80ef031c137406d80d20cdc5d481fe80c306c4011804500563cfc03484c3172a06ccafa805706aa00a400a83150062498423540578362008c022802b00621ba479f8351062a1cbc2354031a00e4fda015c04500ae153401181eb04ae2ef478f802b00620bfc1a8806100ee01b4adb819e80ef09a419a406189ae18fc9c94057806205a405a402b81da011401180571e3e3c6c2a681eb04ae00a4015405780620bfc0d8802300d2015c1bf8283049a094a02bc0450062015c17f84c30362008c350943100c2063414f8c4c80af002403f8057008a00c417f8023177a020403b851727760b2c1aa80290a4608ec235407f82d200c2030c1f5031a314410a8dc280af0114374866300460d4438980b525fa19643a64031808a130c00480570cfe4cb429f85750d92555c1898f9100621bac173870922c500c601880570cfe4cb400480450a7e15d418995570d9206f4011806906aa00a403083ff050e17f427b922f09c23314056840480c300c402b81bd06aa00a4022867f265a14fc01180090aea0c4407680611e3e3c6c015406180ae19fc99680450a7e00c43648f91004616940de8355005200242ba83112aae11ac06180610c1641cc307406180ae19fc9968009008a14fc2ba8311062600c485794790105015e01881bd008a1924011833f00c2015c043806700fe046426b84d91ff1021e1a881bd04ae06c4433811a80ff015c0308351004600c40de80450986019c08c854d03e60dd420380d480cf00a4137405780c20d44011803100ae06f4022864909860024a29825d0186148c0a189c900ce14fc18e81b10235019e0de815b03620dd2030c031037a0114011871306aa198c37586e900c20da43ba857a80c3011401881bd06aa1ba401187130e99015e02286490046130c00781b1037a051c03b81771e6a379488c811b00064fdc19f805c8063130c0339691004600c404381fb008a00bc389807f00ae19240308d22810f01140118031005e1c4c26180672d2200243328395019e021c017847103a61d142354087808a008c018802f0e26348a030c11f005e01a41ea8061081a07846af820b188d01fe0118045177a059c691405780d219fc7cc805680cf032c0184057a39e072a018c045004601a426180312bea5104149403193d60d444f5802f008a008c5de8069066e348c01881cb042e07fa018c03102be0114011867f07c24cb2022c045005e008c17f86a90e5255ac33e82c3005e1aa43948e34808b019c022805702d238d2033c04500ae0312022c057008a008c2618315061e0ca4033816d2cc21a045cc800f03fa021c04f81b106aa00a43f1807f26ce044c044409f973201a419b88b9039606dc04481ad04120afa044c08908dd021e011806702da130c354849724b60114187831500ae021c1aa802900d201b48bd8b6107f20fec07f826e8113063492582b7042a3112043c02300ce05b434084c32cc2003c0fe8b9924b60114187832900ae01a40d8808b07f611bc3f1842f189601fc09d8be080cf0c541878023080d015e0228067061e0ca41aa80231e363c7c01484c3010e03b40449373271a55eca3b847b000e0a3c28e867d0d560b4404f859900da051413680571e3218d204fc09f00d9022604380ed008a019c187832900463c6c26180690d5205b41688b9908f602240e5809f866e06dc00980690546083c12c408980463c6c261806702da2e6423d8497010e03b4022830f06520d5401483370c72))) (q (ReplayFast.packedGroup 6 0x4e34a2993f702ae4d8408795f480330ca48d9820b0cfe002402b86a70a76166c313831f002e00640c9405780ae0202106c02f0399015e194809b00ae00bc1808009041610a404d95b7039650c4350816502de083c9c1820c841f46cc3c4820b0cfe2dd478d800306a64efc24c420d841a2c9a0e5c02f0395083619e8b3c841700bcadb84c301360722104c5c3003a168a102c3610bea0e046778771099220920ffc143051d033e0178a6100020b3a064c02f29b210f4845408782620dcc04380ba80af00bc1b981c8805f015c017888f019e0322017c02f03f7027c04082511c85032e363802280af033c065401d803a015a0fac01d05f507c600e834283d700741a541e9803a53020f1c01d0afd078600e8cf683bf00741cc41d9803a13120e9c01d0d0502ae00e80aa838f00743834123803a048a00cc01d0031070e00e82f4837b0074200401b803a006a005c01d001506ee00e8556836f00743e841b3803a178a0d6c01d16e1069600e8e16834300741d9419f803a1c720c9c01d0f19064600e878a831b007440a4183803a2dba0c0c01d0b5d05e600e942482e700749f7416d803a45020b5c01d09bd057e00e855282bb0074ab7415b803a4b320a8c01d1711052600e90f48277007495a4137803a0e72097c01d212d04a600e86f28237007470a4117803a39f208ac01d0de9044e00e8e1c802f007400b4103803a0cc207cc01d065d03d600e832a81df007474040e9803a399a071c01d19b9035e00e856881a30be463140cb803a054401740c9803a107c01740c18cf20ba205fc01100022eea05ec143003d02ee00e8c7280b30f0424c80590ad502be00e812e815b007435086f0813f007467940919c6e38b41e68c64810709f40dd895481030074710407f803a08f4038914080ef00741274075a0524592039c01d04e101c629f87a880df007438381cb2946007427993ef0f7e1c72034c01d06ee0c1c07c4067827e25141ac873e809f00746d84047803a1a7c0238db0809343f40994047803a1a7c6754045803a090a01bc01d060e0b1a016c01d1d7d00a600e841e804f0074378402382a2007600e80270362008c0178029005a020c01b402d8052008c017802d006f3e84708402d8046009c017802c8053008c013802f00520c1c016c37300fd00a6011802f0179009e011802f00ee008c1a88023005e009c014802d14522b8c32883b4805b008c017802705920d442084027804e008c01787ea804f0044011802f0292009c1a88ae2804f221c0118011005e0d441f84023804e008c01b86d700cd00a651b82c914d5008e0118029061e020c18b802706aa1b0c00e802d001200dc37686e9295e389409b917901761524a6d8005000e0bccad0923b008e03240d04037804e01ca014c02700460d5403986e905e1009e01480270e760bc401387110a2a0aea013c027010100a601183550d8605ca013c0230f6e008c1aa86e92036007401686f7061e1f8c07e806e8047007406580cf01ae00a4039401d806e007401780cf00e5007601b802d00d20cdc0e681cb0046009c0db801d06aa011402480c10f5e365c3748b5d02d20244656404980d2072c0e68023066e009c0db84e2808b0114013833700d2072c0db81cd00462a1a022c027291e011419b87a0808b00741aa806903960cdc01381b7039a008c01b802d0612299c55282eb067219dc3b68767210a2a5c3d78d970dd22d740b4852b195900761a88027015e00dc022947700d2072c0d58049005a0072024c027066e01a40e581b7009e06ac0c281cd0046138c0578071009238440168023001202b40f395e70ac201343f940718bda03441d78423074610e4207875f0f3e54fcaba8aac809f01a412f8a66809b1584a19402780d207340e58145006e011401680090d92012401382a100e2473c0988117091e4e3c0bb800f002a02b476181e70761009e364802d06aa01c48e781310f5e192c08b81e90d8a009c11282ac8093019c01bc0372946098a01bc037264e013479f80b4806f4c9c814804d294602fc03a806903960514011804500120cdc01b816b02d21394978804f140a060c238823506fe05e4527835704d60122026d4a3017e01d403481cb028a008c0228009066e40a499383d325e200dc0b484e51d42013c502809f03064f0c11a837f02f2293c1ab8049809a012204fc04500d2013c5028235013e0afcaf18a4e817f01d408140bd81060c1a022c0e3008a02fc07480bd1c2103a60748d710556346a074c0bd1c220114131873b1c920abc022901b04c61cec07180bd1a3627ac1aa8319032101160228ca681c700b4071843101c600bc01980ba81c700bc061c107294502f61c580bc810300b40408dd8817b02f4083806916c102f606180bd02de0c0a033c02d00cd030e016802f04ca52ba05fc10701d102f6016822300cf52bc033409f805e01340d282ef07e1011602280b3005a52bc04f40ad8606008c182409f808a02cc0168066808b02b401993f7016602ec0179373008a00cc05680b3017600bc04f81c31c2102b60168dd90166086c01980bb1b5e09dc6688275015a389205dc6dd00e502b60178069035604040e5409f82de088c186408984463c2a040cd611ae101ce0168e4300e6329a03dcc0d000229a2016c07b06a200b202dc6310102004a016c09f00f600bc188808304ae) (q (ReplayFast.packedGroup 6 0x18dc3018151027616342e8809e807b00b49ea844b0c6e16d428a803d009a04ec44c805303020224087404d89b2135c225949300da3c640d38505093219f402680f880db136426a9186807b112c31b850b091a124401e806d24d6109a036c5290a2a112c21081a30a4900f6017844b0a1612348c185290a2a00b49ea915128ea18dc301837b07aa0e5403684dd030e109c06d80fd015e04dc07a913b007a1f5a057c5150b6a0604044c195006101b69d381031132043a028c02f06ea040a018d383045e064a016c03100a200b4061826680a3030c2ed40318062014402bc17d026d0146017806d0bb6112c8a8877725c20674018949303ae096c31b86030b1a014425e81b50a1605bc0b1816701123c640b8867d009a1a1c06f8375015e015c0d6408989b2135401981d70162109c1df828d003d01460178033010601448e88223034a0384091878e80db112c036813d006618dc2da80890bd104f6036813d0b6a05ac09b413d889618da036c549013d00c60188549013e176a018c1bf089645442e49493027a00cc044806d089618dc2f681b9037e00c2044c1d9033900c6225915100be524c01884bb0111060612d816b80ba17a209ec02f089645440dc81bf00be1724a49810105fa006c09b85ed0b6a06bc02e85e90062170c25d86af05a201840978f9d07a904be01789e080bb067427987be806300bc1ea80df0062202402e8ae2806300bc018805d14da27b41b5837080bb19dc32784eb0d6a4e7c8e04031805e1b6c53789ef027a4552016c107089645443bb8637005a05bc3908c6a805b112c8a887772c5900760178031003a44940e6401d833a009c03b801d177a0434449401d805e06740398077004e00240f58661003201742cd855503ca082400e8181068a158c0168499227a1c3411d812f0a820dd202ec19d00e6002401386610cb6064c02e816b0b020a420b5c01d0c62184c2b2818080bb00bc1818031831e06740048199004e05ac018805d015a074c287801d085905ae0ce8199004e2ef4235912503a901760cc819d004e19840b580310d3602b40d081ef000e3cfc02e818c8343067401880ad004e1a6c235805da24a00bc0ce870d004e198432d829109860064004816b034204bc1ba814509320d8c1de862e806300bc0cc84c3033a009c331866100125a440c980312bea51046f281fd00b9063e0cc84c3033a009c330865b0012063c0f5807700e607bc0018211004e1a6c05695e7277e18c20d0c02f063e07fc14781a109320ef4ac6828883ab130c0ce80270cc2196c0ea8211ad220a420eac02f16c10666004819d0b3600742f2418f833a2f8a0bfc02f14de00045e9415f8116082a022c04502b30fdc1054157811e082a08ac2c509a204520a4c17b09d253d40cc8483090e276c27e411581b20b14b778741099a1d2c242818e810b12cc04291b081bf00bc1ef40b98d860452043c02f00f601a40bf802f00d202e487e81bf010d02e6017949300d2082c06f80b9175a00bc041809b086a2ed206fc02f00f601a41ea8ad7005e06fc04d8bb52202278205cc02f15ad021ea498bad005e026c5da820b086a020a03dc02f14c101be004815e80d300bc03d806900de071c89282ce80df01a4866807b00de05641058c0d0cf20b7c82580b90f9d01a603d806f02b20044034820b154606e44908011036a26940b6828b02ae1ccc840814880f700bc037815900d2082c03d8087198e473c33a82df03a9021e03d806f02b2082c0088069010e037c490408780de0564344808682930bdc402407b80de0564344807b010e01ec0d8816d051601bc0ac820b04220b7ca588149219e36d2108c06f00222c920a4c2df100a27f203dc06f02b213e410584ab002201ec0a4891d0ae210f46da807f80fe1e8a03dc02f00f607320a4c20b00de056406fc5132a6d02e63b995c280df00bc03789550372033a043c0df019901be034820b00de06d4067407b82da0dcc3919161170e1e62037c02f01da01ec0e6802f01da01bca49869709e627b48c58bbe80df00bcadb903d057a01bc892407b805e0dcc043807b01720af489b8148817300bc04d90cd2079021e01789ed219a04aa03dc02f1eba01ec8668bd680ff1d9c3b540698172084403f81b502b20b7c04d806880ff473c017849706e645ec2479399036a026c03f819304420c2c46d8099189d01fe1b9815b010e071c0f38685036a08541b9815b010e071c0f3849722f61a1404d80bb00fe1644a2d8f0100ee4e742728248842f00bc5d94215805e026c18393e084230dcc10891cf1da200bc1b990f902da32440178605083a0e1471b42118416056425583590ca20e0a05cd5b7019a02e406fc37302b6071c04380fd020a176c3c1827b00ed02e61b9815b1da2033404380df0171056600881588417422c105420f8c8a5622105c02f173d07ae227819d036618d20e0c3612c7906f60a084a905ba4d720c9c02f1d0628fa0abc13f1bd90526017836d14d901ee017807a808b01140a483d103d503560c881930d4d02269b9808901a9048e01780110381046601780ed039900ae01582a908e9015e0de82a9056a34aa00cc009041610a433f809b0f1246cc19486010bfa00647e592150d56166c297862700e20a1c02b81331a46048c0c984f7106d015e35580712486015c69192f100ed015e01786ab0232) (ReplayFast.packedGroup 6 0x13c2a486cb033e1eec1c4889f23d22a6406f41d381ae02cc27a9201009d060606b80b3009e035c71b80b31c5a060411f819e8303035c3738e37016613cc27a819f1c92319471e889f079e007410580df08aa55e404c818115020464232827e81af329c06b888f03f500a60fd81d3111e1b9c01441d383f6406c01340fd81fa01ca0d9c93904150646222820a821306fc04c40ada8ce037a00ec01d03b204240ed869b03ca0024106921d03a6064200ec1d9021202b40f294f3003904260f2801d03b2076c0d98a55003a04240c841b383ca00740ec81db03660644a298193014a498450241b383ca0764004859b0aaa18e40d9845b114a08320f2c1d903b607ec39d802283c3406c04f41db804e07660ce81fb03ab406c2dc819e821307c40f58019004e196c330823d111e0a442d68deb0c620424997803083a70674013865b0cc2007411e823b111e0a442d692610062159431841cd8982082a0d7c4b1035d072621d8a7e835f13c42e541a5846a28140c9417d87a20f2c638824b18a905c600880ce829b5bdc10541359c4e0f3c717412f879200440c7412b87f2082a08ec1a5034502c60588011151d043e095805c81f707ec447802881e3135c2db849f0539038622a820a81bb1efc09b40d580ee506c09b40c3876e082a05fc56d0ae246d4105409984fa038204bd5c101bd025625c820a8107054c2e489f70c923bc41c086750eda1dbc8a387670f7a17b434786210ae210bc835820a80eb03ac0708443042d01c60618011145d018e09d823280a3054c4fb854520c60b548b0404993fa01243f08074809b0d9433c82e5095e3bc2025c419032501262678060808b2a14008821680872664008812e807b329cb0e80f119a100b654a801101b900ae0219471007a06bca49844b0056123425d84bd0ec2037c1ea9125009a15b40b880991ffa193c33b8044805700f4025844b0a1613640be802d089618e401e8043005601dc32985ff077e125430181db0372148c0df8049023a04d4038955c809700ac016844b00ee012c28584d52425012e0be803c808b239c097812500f500f6015802d002d00ce0318a88805700cc015802d02fa01ca019c02b008a13c4279802d089606e40df8033112601cc0d7803c806706fc02284d5089625040dc803300a200ac0eb802d0c7218d413d810f0a86108c25d8577093255ec003814c8067011426a844b0096109c1df80328097012c019c03300a200b422585f1012e06fc04a4051808a13c4900844b076e12e4a32937307e500ae02284f12402135401591d901f65192015c02b020e112c015802d0be231aa015c02b111e01140dc84d909ae524c028402b911e00e4a5180c7014200ac02284d909ae524c0da80508057112c02284d5084e124c24a848d0106078427884f3005a4c8c31c802b0b360352015c5432b360894336802a805f00bc05f4049805e0122095c02f0255018e0178062838b00bc14c4135805e04d20ddc02f04c106ae01786e4834f00bc24041a5805e0b020d1c02f059d06860178808833300bc37c4195805e3e820c7c02f0c9906360178fb2830f00bc49b4181805e16aa0bac02f272905c6017928e82d700bc87e4163805e43fa0aec02f0609056e01781c882a300bc0e2413d805e205a09dc02f060d04ce0178bb881eb00bc5d640eb805e2ec2070c02f12a903760178bc081b700bc4f140c3805e2b62058c02f177502be0178bc2813300bc5db4093805e279a044c02f13dd01d60178a6880db00bc56e4061805e2b7a02ec02f1359015e017837480a700bc5e94045808a0136016844b0c710116225918320da0114026840300a6020c02b822717d203aa02bc5430b4e2fb42ae842a80a7011402684dd09b641b42a1844b2306524c0dc88130b4e089c087888f00a101362259181084d011683685430896460c0eb802d00862fb4210804501ba03f403986c103ea0dba022c44b0086142c25e86030a8600bc21081d7038a068c2934043889600b431a403d805e037ca49806107aa2b94097403781fa031a016c02f006e112c0168627043a06ac3ce40378012011401b803d005a189c22584d5084a0efc83e84f309b259248a89475043a14f40ae813b0bd222640c080a9008606ea022c02f008a06e40df8048808b00dc26c84d7008a06d40298102808b112c8a88132807b00b4313844b09aa10941df84f32c9208748a88101008a00f40b391a0807b089c114803d2ab90116225802d0c4e087407d810109aa10941df9649012a026401981b500a604da01ec59b0452089c77d8d22806f112c01686272c92087429e850b091a12f48d480370096040404c817523421614113955d0f52348a01bc02f005a189c225850b091a109426e84db235212f48c1964922a251d410e853d02b6040c07c889900ba060477d803701260dec06d8049008500b6016844b0c6e011426a803d00624c948b2403d808a13cc26c84d7005a00f422586370b6a15240c08f270896524c02881b9010606ac0754045805e00f4a498375008a112c01e802d037206ac04180eb2946099a022c44b005a18dc285848d007a00c4022889906460c949d3810f00ad0116a49844b026e380421384db09ba01440dc8074807b112c31b86030b6a00b49ea915128ea00f4026850b091a056c2c6833b0ec21524022404d89e6136426b803d0896)))) (q (q (ReplayFast.packedGroup 6 0x1f9c2be901d204a122c5328ba7075e064c039820b078e0552039c7e50afa29941cb84ed0976022c2cf8247013100f602d803901360244008807324ba1d3c3f6803c80e7026c00880a08053016c01c80110052082c039807901be026c0dd8085014319540444085813612b4afe80a080f300a410586790d1201cc02d81bb22261d243b38195209501ce014820b007213c4231805b0c2e021406f86790ae212ac039939d26ee192408f868d05b21d9c03c80a11d821e1203cc0df041612ac33c85710c921a343e387db0eba1f1484082d90c2e00cc91b83490b52045c15c81bb2bb201e2042c4f90136588c091871480e700e408480291e1e0e5c105805b007200440c680730066191410790410752401c05a40738ae219448a48749015500a601c84f12b3a02cc042805b014e0d5c01c809b01be19e40398033096213c404c81bb0282444c3a487672c96010c32882d901a605ec008868f0d2202fc23f8029295203d2059c08500b600e404d80df0cf2064c1718d790375029e02d80a706ca06ea053c0730066029c01c40aba22606ea053c34912f1021601c84f100b600440424073807213c402d801100e60212050c7490fce444c7f281a081230d9c1b281a0810b185cace946d01ce061c0c7861119c901ce278801101361af4ace817528da037c0d780e7030e038c63e82d90316336c0b48cc08017054c4fb85450972008c0048051001606a41dc804e80b700e4042803300e614dc02d80df096213ccb2587e71fca433403e40738072021401984f3004601cc0508fe50bea1f9c3f4901d0f7a029c9d6842f0121029e47280de814301f404fc13f13ee026c32480df0fb20f52048c6210b921c32045c125094604fc3f287e70afa407474884672422055482d8649072e36140c94085810a11dc01c408580e6053c36780390136037c8cf83d501364aec0b6407d802204ca039c03900b706d4021403d9fca04ca013c649004d00e60b88011007a06ec1b2804709d2372ca2780391dce3f7c04c820b22263c0c3cf90510a02413c02180f507aa002406f842f0166126c1db80850cfe1264a3c80bc808f0044075403d8376004432a8132807310dc2fb80d90291007e01180410a9e4c3490080730cc6474c01e92e703ae02ac00f8f0f096600e402d83d7008e3ce2039c03d003e04ea02fc023001500f601e854f1e1e48040eb80231e36162c005403d9e1e153c90081d700824c34259803d003e0654708405b804612cc0eb8f3d2572102a01ec0230cc602ac3564037825e004a00fc03900824804787854f261a00f4a6d865f0966075c011801f02ee01f40a181ff0115007e01c81d70082153c9008f0f261a00f4a6d805f003e05cc039865f16a2016c2e0950d006d016e01c80410a9e4804787930d007a536c02f880b02e6016a01bd4d506f9007e00f80a1006d007e011816503e60864a6d880b00be2d440eb93b5003e005400584b31e7a042c063401f8966008c00f85232bf2029c9e196250a120ee424c856100b5022e0c4801e80bf536c32f81d700460d1c1dc81f30bae13ec12d8d1b0102376402f8219054e384202fc2331b5e579c13c85611c8d013e3428498807b01042a7930d0d62024201cc035007200f42a792011e1e4c3404781f2807b00e41f580350046017c358854b0ce60eb4045808f07ce2d440c9809f033a05748a8803d009e364a04fc023011606da02fc039004e4b840b38b5c809f39c41098e92807300d40f484f50072017c8e986490cc6037c8cb804280733bdc1ed80350046177c98692e10072013c3588663013e06540748d87056234ca04fc6630275013e02784b308f2002401185df0bae04ec05b861a809f12cc95c8e34808f02dca6d40399e1e00e40468f1a80734c5c90091510419008e02781d500460374a518023009e034429e8039003603c42e980c90b0a0cec0ef8641008e027c11281788193013c01c80c903f503c601c819f013e227c02740918d8604a201cc04f00722b9c10581070216024204fc09f009d00e602780d10072161c2c585830da100e607d803901e103ee02780d10a7a127c0eb81fa81e3008c3c040d1809e0344085810701f62b9c9b2803b0a8e20041dc87630966008c078878081f70344083810b07ee082c07d80fd026a317a07ec3cb07a2317207dc3f701f6082a068c0d1009d03ee7178c61079a38a2059c0b326f6047201cc03903f5035e00e80de81a3008c3df819e8197364c1038dc080eb0a6c07a404f804602e201ec0750022068c0a58044805310ec0e4801101e9008e01e84f503f6480402780cb0052008c10581c30796035c08d4023809e07ec27a9201007a032c068802309aa13cc080842f2322047431c804481a310bc04083f704160344447817d0335032e01e84f503f6480402786cb0196082c07d80d18102035c1e680d081af326c12a8e2a819707ec011803d09ea4804027842f09e6135406587a7008a047491391910d8203f2065c1fb007a032a011c03d2946008a01ec4f503f6013c27986e701ae0264a51818104160264900842f033e227c01e86370b3a07b4124403d833e1b0401e4181887e068a06bc1fb0dce013c27981e1033e227c00e80df01ae06043658223153106060cf842f039d035e35c81fa819321f40cf40b38192068a027c0d7009e02cc011404f81ae02cc37381d30302) (q (ReplayFast.packedGroup 6 0x1a42a3802500ca018c025801f026e006ca3b80d5082e1074361962500be00c428b856700b100ae0108063004a00ac032804b003e00d401f8137015202f402a8030807f009400f80210096018c032802b01fe00d6a3b8035001a4cd201ac031016e04640a292b08057000c002803b01a1009600f80ab004202cc04080af00c201940318077003604dc0189139011a00dc74c8c771b3233940128cb68043007c01580ab00ee47b401f854700fa0084040800703060a3c05a4021803e00ac055807723da151c03e80210006028430b81e3034a00c401a81f90402080c2a88d711c7a14cc8b387570efe15e4344813a806b028405581e3034a12dc0b280a680570294039803b0006029401a802b003e031c9ab807d0a22176c06b809c814b00d40158119016e051400f84b7014a000c01d80c7014f078c9588030806b00ac08c801f006a059c0b780a72ab9027604e8192814b47b400b409d83fa4e0a00bc01f002d009604e80248057007c0158017015601da015c0a50056011421783970b92151c5d5807d007e2d447a480df0c92036a053c54b1755029605280450057029c015801f002e176c5d58003000a00ec01a80d1817a51da00bc077002e00ec06840db8ae22d5431240a58c2e007c06d854700ee005c01d80a5266a020206dcbab00760352040c0ab00ee151c06a4079813600ba00fc01f00660106040833d00f5000690080db09e20004020816929b501062a780411756036c03c8f1b00020c0400f8ec5240213c4af3805b0a15000606d88d301b63c6c2a780411756480403c80dd0d62000435480de8003007c01986510d123c6c2a7804100f248045d580db01ba1ac40008e7681bb13c40ab94db02ee125c0a18f3f0d5e00041908a9081b73c6c2a780411756055c06d80df00260c0435486b108d1036e00f803301b60cf404040db803e00cca5b80ea80bb1ab402e84988003000409040d9800227a2012c0010049014e0008a9c8073014c034803881af079c03b4079839a12dc03c4087802a3cfc04340d380560112044c1c1011101ee000807a81a3029499a40398072033e06180708193190c14740ad813602b2063c0ed1d0d02fe076845e817b03b407240b781da072a04cc0ed02a1018603080988167038404c40b182be0262057c105013102ae0858098814f115c04c40a1821a026204fc1b90131024e0d88098811f0d6c0de408d804604e2045c3e908110226a478132810f008c0c440858046175a03ec3c5074901e61e283aa80e70f141d3407187f6082a037c3f5041501b61d0820a80d3111c105406587ca082a031c3e704150186224820a80bb0f64105405b87ae082a029c5990415012e1f1820a808f0eec1054039897e082a008c0db0022266a017c7d5026500a61a08080803b4eb422681508027167c105400b8416114c04c40018022002c0148001037e02640098087013659ac06f81b503760f540a084d30cf205ec20c84a10e92064c245808f28c5004e0058001036a06ec00980290002004409985fb003a2e8a016c451041500060168047000206ea016c01101d6004c06c814100520044ac1806301be0064099402980520112009c029008a004c10580390096014c058802f005a01c49ba8c07094e035c01940538016016c0bd81970a1a064c20c805301bd016e005850d032600440b8806d0342024402980df05c6072c5fd8a5680a70edc45881ca809700e4009820b0022012c3ac8053019e0044032806c80a7002c28681930eb215bc06f404b807202c401780710032444ca6480de802700a4025805300b6004c015802c80b7014c1e280290022021c0224053809600a4029805b0956129406f80191819016e0258053078a016c014801100c201b4606801901be444c3a48767002217cca5a805d015d0186274804b00a60f1402d8029002213fc3cf8f032226018400c806581be00440d394b707aa0176037803280a70f1402d801100a60684252905880b70044034817e8097012c0b881bb2676011a025c0290df6004c01cc01100b9007635986b50066008c37e400b805200e4025801d002627f4034805b0066002c04f405b8026026c03280de803b00e4025801d00d2026c7ec966b0066016c1ea401d80fa00e40b88011003a00a437d801300bb00ac07a401d803a010a013c023224900762fd80290df6004c01c867b06ce1c0c3f387e90ece1e1c02e803300460674039801d01be009c75c407383723f640d9809880bb1bec0798038809705c401cc0290072012c04d84bb0026058c279803300ba06ea031c5fb02290176008910d0265012e01c802900220124019804b13fa043c049813d06ca44348898fdf01123c0c1ea879f0b8a32ac105404b80660044088967f00d9012600e8044807301240cc80490072008c06f8029002201840d5805d033a009c56640498072008c01480110092449403040498072008c0148365224a037c00880488073054401980df002200e40cc8065021d00e601480450066037c008803900ba467c0b583d48073037c0bd804b0052011427c8033002200e404388e28073167404681c507fa018a014c02900720b3406f405b81be467c021403d8012014201cc05b0072004404d81bb007a01cc04c403d807a06fc01c4073850204ca01ec039013600a402d8011007a0f5402e81a1094604fc33d8fe50fca) (ReplayFast.packedGroup 5 0x55c9018011005a01c40ac84930d620172016c0190006030c0a6402b8d9e007e01c801f06b200b406f401f806600e400f80b72b9e00bc169802a8073068c00fc01f0072026c00480330376037c02884f3036a0b7c1ab8043095e00da01cc02f003e06ec0da80310085007e1ad80ad091200ba002c01f0009006600c8004806f020c0024035823a0012018cf75000900b6642800480570814002402985020012013c8cb000900968378004804715cc00240218886001200dc5710009005e21e8004802b188c002400dab820012003c00508861104217807b034602540068043002a026c8dd80df00660bdc0034015800a0034021807b005e025c0028443034610bc017800d008601ec9d6800f919e00ca006c0050886068c0da81bb001a0a04017400d800a110c0d180ad00f5001e002833d0ca207da002c07b000e068c002802f001a54bc019400789f2001c06f804900660014a97802e800f0b7c0448005802a001c066816d01760dcc09881c7239208ec00280bd001e4e3a00ac015016e001a00ac09b01be01ec0dd9467000f001c03d4011804600a40194007802a024c00880df000e52240dd4015800e004406f80c1008500460088043002e00bc00384f9002e024c02480330036024c00384f9009200cc27381bb00ea005488f401b805e36440dd4015894a02c400d4011800e13e40248033029e12a40ad95b7221200ba003c07b0346005403c80df00f6068c00680330212027c0dd80d305b2001c010801107aa5a0c33c894e80430f54327804c803f185c063401b8072011200cc617017d005e00c8044802b0e6c022400d804e0112003c16b00890016302804480070084001802d0016012c00f8017000a151c06a803b26ca4cd405184f1231d0016001801f004200b40c8800513ee00dc30881131ada0acc72240058042000c0058017010a13cc0028191003e1b840038099026e06142d8400580420194031804b003e00143fd8192800f00ec99a80a329390016001802100160644016806500c6012c00f8005001a05a4004800b032200b402d804b036a4ce406c8165000e152caf3863d0cde19ac02f804f0ac2006a003c5071e920314af38643051e0054003933526c60c9c235400d81be06d4118933901b2003424b814722ca555c00dc03719c900360bb86b107da06b415282b319b1001604d80370c2206d499c80d90122015c66f4003804a005c010802500c600349b293630006001400d8b9d28ed006e00690b326c60084012805b0096007c00d81450231006e24c8007019202d2006c02100da00ac012806500c6007c00d803101fe4cd400684032899006e010806d0056))) (q (ReplayFast.packedGroup 4 0x37c00294670375001e00281bb005200ba002c001036a010c002800700f20002003c02b001d001601580330002001406f801b012a1b4c04c8679001a0bdc003864f00a605b41458066800f12bc07b4005800e010c00280330022037c17b84af002a19e4012401581be005417b86d50d1e40443e7401591ee0002008c001000a010c04d8033119e00ba002c00109e61b0c00284bb275a002404c80b903ba06142a280850cb6168c043801103521384209923a80230614361810301f208dc20b91c2800b010c06f867901be0bdc9e596b30f9d000e279809b01be0b64257803706ae00f2000c1a30042000c0c980270002037c01180108003009c08c800102de3842000c027002a000c05b8119034600840008019000a00b406180390d3a579a01cc0271c2100060c9814518be01ac01c803f00de0004065803b137e05da01fc14518be064c0358039007648243508e9701de0ad46a1403b82d2381a01cc19302b201c4000804728920742013c00305b6064a00ac1190986037c0e6801b03460084008c02706ae0042001c1a30006008471b4011aaea1e943de87a30ece129c00a86950bda19d433b870f005d000e08c80b7028a068c01080110032001400180c3039a055c01c812b01be15b4253807f2ae900b60028011005900e618084c30026) (q (ReplayFast.packedGroup 2 0x4240218003005e003406f808b003a4eb41ea80750016049c16b4003800204240218041000600ca002c1bb011e13e400380010376010c1af802f170a1b7c09680df1fae10bc00280350986064c0588013019d001e020803303760d6c0a0948901be05841ea849d05a64d72002c0170345000600080070136) (ReplayFast.packedGroup 1 0xf6010400f80010006024c0214003806200bc001912101bd000e02080332b9e00060dd8005008200cc00080090346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36920 : (runProg 6 (evenMask 217) (s36920,get4 s36920 0) p36920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h38 h64 h78 h80 h87 h88 h90 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s36920 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z5034 u38 38) u102 102),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),(R (R Z5822 u38 38) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2818,(R (R Z7643 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z178,Z4306,Z178,Z178⟩,⟨(R u23 Z1165 23),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2213 43),Z6908,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),(R (R Z7786 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 Z384 80),Z4741,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1459,Z5293,Z1459,Z1459⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7215 u24 24) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u109 Z657 109),Z4897,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5493,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2659,Z7447,Z2659,Z2659⟩,Z3654⟩⟩,⟨⟨⟨Z35,Z4098,Z35,Z35⟩,⟨Z1025,Z5055,Z1025,Z1025⟩,⟨Z2038,Z5845,Z2038,Z2038⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1316 26),(R Z5184 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2245 43),(R (R Z6978 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3093⟩,⟨⟨(R u26 Z465 26),(R Z4766 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u93 Z1504 93),Z5312,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2515 113),Z7240,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩,⟨⟨(R Z750 u47 47),(R Z4917 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1772,Z5754,Z1772,Z1772⟩,⟨Z2675,(R (R Z7502 u24 24) u88 88),Z2675,Z2675⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z5081 u78 78),Z1095,Z1095⟩,⟨Z2068,(R (R Z6736 u24 24) u88 88),Z2068,Z2068⟩,⟨(R u113 Z2928 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z276,(R (R Z4592 u38 38) u102 102),Z276,Z276⟩,⟨(R u27 Z1367 27),Z5207,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2277 107),(R (R Z7052 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4804,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1534,Z5403,Z1534,Z1534⟩,⟨(R u113 Z2551 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩,⟨⟨(R u80 Z822 80),(R (R Z4944 u38 38) u102 102),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u107 Z1830 107),Z5773,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2720 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3832⟩⟩,⟨⟨⟨Z146,Z4216,Z146,Z146⟩,⟨Z1131,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1131,Z1131⟩,⟨(R Z2101 u102 102),(R (R Z6824 u24 24) u88 88),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2983,Z7735,Z2983,Z2983⟩⟩,⟨⟨(R Z347 u87 87),Z4684,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1421 27),Z5274,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7150,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3189⟩,⟨⟨Z594,Z4867,Z594,Z594⟩,⟨(R u23 Z1581 23),(R (R Z5473 u38 38) u102 102),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2612 113),(R (R Z7425 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R u26 Z894 26),(R (R Z5013 u38 38) u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1873,(R (R Z5789 u38 38) u102 102),Z1873,Z1873⟩,⟨(R Z2781 u102 102),(R (R Z7587 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨(R Z2017 u47 47),(R (R Z5826 u38 38) u102 102),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2830,(R (R Z7647 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z184,Z4332,Z184,Z184⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R (R Z5170 u38 38) u78 78) u102 102),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u43 Z2224 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,(R (R Z7796 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z392,Z4748,Z392,Z392⟩,⟨(R (R Z1463 u90 90) u91 91),Z5298,(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,⟨(R u80 Z2479 80),Z7225,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4901,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1657 80),Z5498,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2663,Z7456,Z2663,Z2663⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R Z5063 u78 78),Z1035,Z1035⟩,⟨(R Z2046 u111 111),Z5860,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2869,(R (R Z7668 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4558 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1320 26),(R Z5188 u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2249 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u26 Z478 26),Z4774,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1510 93),Z5376,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2519 113),Z7248,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3394⟩,⟨⟨(R u80 Z756 80),Z4921,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1780 u102 102),Z5758,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2679,(R (R Z7508 u24 24) u88 88),Z2679,Z2679⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4172 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1103,(R Z5085 u78 78),Z1103,Z1103⟩,⟨Z2082,(R (R Z6792 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2946,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4624 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 Z1383 27),Z5216,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2300 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u107 Z551 107),Z4808,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1538 26),Z5414,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u113 Z2555 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3463⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4951,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1847,Z5777,Z1847,Z1847⟩,⟨Z2734,(R (R Z7568 u24 24) u88 88),Z2734,Z2734⟩,Z3860⟩⟩,⟨⟨⟨Z159,Z4226,Z159,Z159⟩,⟨Z1141,(R Z5153 u78 78),Z1141,Z1141⟩,⟨(R Z2178 u41 41),(R (R Z6838 u64 64) u128 128),(R Z2178 u41 41),(R Z2178 u41 41)⟩,⟨Z2993,Z7746,Z2993,Z2993⟩⟩,⟨⟨(R Z351 u87 87),Z4700,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1425 26),Z5278,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2333 45),(R (R Z7190 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3202⟩,⟨⟨(R u80 Z603 80),(R (R Z4876 u38 38) u102 102),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1591 27),Z5478,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2617 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3614⟩,⟨⟨(R Z930 u90 90),Z5017,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1877,(R (R Z5793 u38 38) u102 102),Z1877,Z1877⟩,⟨(R Z2785 u102 102),(R (R Z7604 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z5047,Z1003,Z1003⟩,⟨(R Z2022 u47 47),(R (R Z5830 u38 38) u102 102),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2837 u87 87),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z188,(R (R Z4340 u38 38) u102 102),Z188,Z188⟩,⟨(R u26 Z1308 26),(R Z5175 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2230 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3075 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z429 u41 41),(R Z4752 u78 78),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R u93 Z1494 93),Z5304,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z694 u16 16),(R Z4905 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5502,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2667,Z7474,Z2667,Z2667⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4124 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,(R Z5067 u78 78),Z1039,Z1039⟩,⟨Z2054,Z5866,Z2054,Z2054⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7674 u24 24) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z244,Z4570,Z244,Z244⟩,⟨(R u26 Z1324 26),(R Z5192 u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2269 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z507 u78 78),Z4781,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1516 93),Z5380,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2525 49),Z7255,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3401⟩,⟨⟨(R u80 Z808 80),(R (R Z4929 u38 38) u102 102),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u43 Z1789 43),(R (R Z5763 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2693 49),Z7517,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4184 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1113,Z1113⟩,⟨Z2092,(R (R Z6805 u64 64) u128 128),Z2092,Z2092⟩,⟨(R u26 Z2959 26),(R (R Z7696 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z300,(R (R Z4632 u38 38) u102 102),Z300,Z300⟩,⟨Z1413,Z5220,Z1413,Z1413⟩,⟨(R u45 Z2311 45),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3163⟩,⟨⟨Z579,Z4812,Z579,Z579⟩,⟨(R u93 Z1554 93),Z5464,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2575,Z7405,Z2575,Z2575⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4959,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5781,Z1856,Z1856⟩,⟨(R Z2757 u38 38),(R (R Z7572 u24 24) u88 88),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3866⟩⟩,⟨⟨⟨Z163,Z4248,Z163,Z163⟩,⟨(R Z1145 u88 88),(R (R (R Z5157 u38 38) u78 78) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2200,Z6865,Z2200,Z2200⟩,⟨(R Z2997 u90 90),(R (R Z7758 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z357,Z4708,Z357,Z357⟩,⟨(R u26 Z1429 26),Z5284,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2356 109),Z7194,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 Z609 80),(R (R Z4880 u38 38) u102 102),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1608,(R (R Z5482 u38 38) u102 102),Z1608,Z1608⟩,⟨Z2645,(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),Z2645,Z2645⟩,Z3618⟩,⟨⟨(R Z934 u90 90),(R (R Z5021 u38 38) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1883,Z5809,Z1883,Z1883⟩,⟨Z2792,(R (R Z7633 u24 24) u88 88),Z2792,Z2792⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,Z5051,Z1017,Z1017⟩,⟨Z2028,(R (R Z5834 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2841,(R (R Z7655 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z192,Z4352,Z192,Z192⟩,⟨(R u26 Z1312 26),(R Z5180 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z6974 u24 24) u88 88),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3080,(R (R Z7847 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),(R Z4761 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),Z5308,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R (R Z4913 u38 38) u78 78) u102 102),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1754 u38 38),Z5506,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2671,(R (R Z7487 u64 64) u128 128),Z2671,Z2671⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1067 u29 29),(R Z5071 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2058,Z5870,Z2058,Z2058⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7678 u24 24) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z261,Z4582,Z261,Z261⟩,⟨(R u26 Z1333 26),Z5201,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2273 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4796,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1530 26),(R (R Z5392 u38 38) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2530 49),Z7263,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3437⟩,⟨⟨(R u80 Z812 80),Z4934,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u107 Z1818 107),(R (R Z5767 u38 38) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4192,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,(R Z5098 u78 78),Z1127,Z1127⟩,⟨(R Z2096 u102 102),(R (R Z6820 u24 24) u88 88),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u26 Z2965 26),(R (R Z7729 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4646 u38 38) u102 102),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 (R u26 Z1417 26) 27),Z5270,(R u27 (R u26 Z1417 26) 27),(R u27 (R u26 Z1417 26) 27)⟩,⟨(R u109 Z2317 109),Z7135,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z590 u16 16),Z4863,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5468,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2602 113),Z7413,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4963,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,Z5785,Z1866,Z1866⟩,⟨Z2771,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2771,Z2771⟩,Z3875⟩⟩,⟨⟨⟨Z173,Z4294,Z173,Z173⟩,⟨(R u23 Z1161 23),(R Z5161 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2204 u105 105),(R (R Z6883 u64 64) u128 128),(R Z2204 u105 105),(R Z2204 u105 105)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7774,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4732,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1433,(R (R Z5288 u38 38) u102 102),Z1433,Z1433⟩,⟨Z2435,Z7200,Z2435,Z2435⟩,(R Z3210 u128 128)⟩,⟨⟨Z618,Z4887,Z618,Z618⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5486 u38 38) u102 102),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨Z2650,Z7442,Z2650,Z2650⟩,Z3633⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5030 u38 38) u102 102),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1887,(R (R Z5818 u38 38) u102 102),Z1887,Z1887⟩,⟨Z2804,(R (R Z7639 u24 24) u88 88),Z2804,Z2804⟩,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R (R Z5035 u38 38) u102 102),Z989,Z989⟩,⟨(R u109 Z1931 109),(R (R Z5823 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2819,(R (R Z7644 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z179,Z4308,Z179,Z179⟩,⟨(R u23 Z1166 23),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2214 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R (R Z7790 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z386,(R (R Z4743 u38 38) u102 102),Z386,Z386⟩,⟨(R (R Z1460 u90 90) u91 91),Z5294,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7216,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u109 Z659 109),Z4898,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5494,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2660,Z7449,Z2660,Z2660⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨Z2041,Z5850,Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7663 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z4368,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1317 26),(R Z5185 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2246 43),(R (R Z6979 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3094⟩,⟨⟨(R u26 Z471 26),(R Z4767 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1506 93),(R (R Z5319 u38 38) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2516 113),Z7242,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩,⟨⟨(R u80 Z752 80),(R Z4918 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1777,Z5755,Z1777,Z1777⟩,⟨Z2676,(R (R Z7503 u24 24) u88 88),Z2676,Z2676⟩,Z3760⟩⟩,⟨⟨⟨Z87,(R (R (R Z4160 u38 38) u78 78) u102 102),Z87,Z87⟩,⟨Z1100,(R Z5082 u78 78),Z1100,Z1100⟩,⟨Z2069,Z6749,Z2069,Z2069⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z285,Z4600,Z285,Z285⟩,⟨(R u27 Z1371 27),Z5212,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2278 107),(R (R Z7070 u24 24) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z4805 u38 38) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1535,Z5409,Z1535,Z1535⟩,⟨(R u113 Z2552 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨(R u80 Z823 80),Z4947,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨(R u113 Z2725 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩⟩,⟨⟨⟨Z149,Z4218,Z149,Z149⟩,⟨Z1138,(R Z5150 u78 78),Z1138,Z1138⟩,⟨Z2155,(R (R Z6825 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2984,Z7737,Z2984,Z2984⟩⟩,⟨⟨Z348,Z4688,Z348,Z348⟩,⟨(R u27 Z1422 27),Z5275,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨Z2329,(R (R Z7151 u64 64) u128 128),Z2329,Z2329⟩,Z3191⟩,⟨⟨(R u80 Z596 80),(R (R Z4868 u38 38) u102 102),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1582,Z5475,Z1582,Z1582⟩,⟨(R u113 Z2613 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨Z906,Z5014,Z906,Z906⟩,⟨Z1874,(R (R Z5790 u38 38) u102 102),Z1874,Z1874⟩,⟨Z2782,Z7593,Z2782,Z2782⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z5044,Z997,Z997⟩,⟨(R Z2018 u47 47),(R (R Z5827 u38 38) u102 102),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2834,(R (R Z7648 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z185,Z4333,Z185,Z185⟩,⟨Z1254,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1254,Z1254⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z6947 u24 24) u88 88),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨Z3067,(R (R Z7811 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z394 80),Z4749,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1464 u91 91),Z5300,(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z688,Z4902,Z688,Z688⟩,⟨(R u80 Z1663 80),Z5499,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨Z2664,Z7459,Z2664,Z2664⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),(R Z5064 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2047 u111 111),Z5861,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2872,(R (R Z7669 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4559 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1321 26),(R Z5189 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2250 43),Z6997,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3101 u128 128)⟩,⟨⟨Z489,(R (R Z4776 u38 38) u102 102),Z489,Z489⟩,⟨(R u93 Z1513 93),Z5377,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2520 113),Z7249,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3395⟩,⟨⟨(R u80 Z758 80),Z4922,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1781,Z5760,Z1781,Z1781⟩,⟨Z2680,(R (R Z7509 u24 24) u88 88),Z2680,Z2680⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4176 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1104,(R Z5086 u78 78),Z1104,Z1104⟩,⟨Z2083,(R (R Z6794 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2952,Z7688,Z2952,Z2952⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4626 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u27 Z1384 27),Z5217,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2301 45),(R (R Z7109 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z556 107),Z4809,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1539,Z5415,Z1539,Z1539⟩,⟨(R u113 Z2556 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3464⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4956,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1849,Z5778,Z1849,Z1849⟩,⟨Z2745,(R (R Z7569 u24 24) u88 88),Z2745,Z2745⟩,Z3861⟩⟩,⟨⟨⟨Z160,Z4234,Z160,Z160⟩,⟨(R Z1142 u88 88),(R Z5154 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2195,Z6839,Z2195,Z2195⟩,⟨(R Z2994 u90 90),(R (R Z7747 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z352 u87 87),Z4702,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1426 26),Z5280,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2335 45),Z7191,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3203⟩,⟨⟨(R u80 Z604 80),(R (R Z4877 u38 38) u102 102),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u23 Z1592 23),Z5479,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2626,(R (R Z7430 u24 24) u88 88),Z2626,Z2626⟩,Z3615⟩,⟨⟨(R Z931 u90 90),Z5018,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1879,(R (R Z5794 u38 38) u102 102),Z1879,Z1879⟩,⟨(R Z2786 u102 102),(R (R Z7622 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z5048,Z1004,Z1004⟩,⟨Z2023,(R (R Z5831 u38 38) u102 102),Z2023,Z2023⟩,⟨(R Z2838 u87 87),(R (R Z7652 u24 24) u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z189,Z4346,Z189,Z189⟩,⟨(R u26 Z1309 26),(R Z5176 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2238 107),(R (R Z6971 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3076,(R (R Z7836 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z434 65),(R Z4753 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5305,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3321⟩,⟨⟨(R Z695 u16 16),(R Z4906 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5503,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2668,(R (R Z7478 u64 64) u128 128),Z2668,Z2668⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4126 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R Z5068 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2055,Z5867,Z2055,Z2055⟩,⟨(R Z2889 u88 88),(R (R Z7675 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z247,Z4572,Z247,Z247⟩,⟨(R u26 Z1325 26),Z5198,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2270 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4782,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1517 93),Z5381,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2526 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3432⟩,⟨⟨(R u80 Z809 80),Z4931,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u43 Z1793 43),(R (R Z5764 u38 38) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2694 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4186 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R Z5095 u78 78),Z1114,Z1114⟩,⟨Z2093,(R (R Z6806 u24 24) u88 88),Z2093,Z2093⟩,⟨(R u26 Z2962 26),Z7703,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4636 u38 38) u102 102),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5221,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7119,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3165⟩,⟨⟨(R Z586 u16 16),Z4859,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1560,(R (R Z5465 u38 38) u102 102),Z1560,Z1560⟩,⟨(R u49 Z2576 49),Z7409,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4960,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,Z5782,Z1858,Z1858⟩,⟨Z2762,(R (R Z7573 u24 24) u88 88),Z2762,Z2762⟩,Z3868⟩⟩,⟨⟨⟨Z164,Z4252,Z164,Z164⟩,⟨(R Z1147 u88 88),(R Z5158 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2201,Z6869,Z2201,Z2201⟩,⟨(R Z2998 u90 90),(R (R Z7762 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z360,Z4716,Z360,Z360⟩,⟨Z1430,(R (R Z5285 u38 38) u102 102),Z1430,Z1430⟩,⟨(R u109 Z2358 109),Z7195,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 Z610 80),(R (R Z4881 u38 38) u102 102),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u93 Z1614 93),(R (R Z5483 u38 38) u102 102),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2646,Z7434,Z2646,Z2646⟩,Z3619⟩,⟨⟨Z936,Z5027,Z936,Z936⟩,⟨Z1884,Z5812,Z1884,Z1884⟩,⟨Z2795,(R (R Z7634 u24 24) u88 88),Z2795,Z2795⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5052,Z1018,Z1018⟩,⟨Z2029,(R (R Z5835 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2843,(R (R Z7656 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z193,Z4357,Z193,Z193⟩,⟨(R u26 Z1313 26),(R Z5181 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2242,(R (R Z6975 u24 24) u88 88),Z2242,Z2242⟩,⟨Z3082,(R (R Z7848 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),(R Z4763 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1500 93),Z5309,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4914 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1755,Z5507,Z1755,Z1755⟩,⟨Z2672,(R (R Z7488 u64 64) u128 128),Z2672,Z2672⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z5072 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2059,Z5872,Z2059,Z2059⟩,⟨Z2893,(R (R Z7679 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z268,Z4584,Z268,Z268⟩,⟨(R u27 Z1361 27),Z5203,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2274 107),Z7038,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z512,Z4797,Z512,Z512⟩,⟨(R u26 Z1531 26),(R (R Z5394 u38 38) u102 102),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2532 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3439⟩,⟨⟨(R u80 Z813 80),Z4935,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u107 Z1819 107),Z5769,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),Z7543,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R Z5099 u78 78),Z1128,Z1128⟩,⟨(R Z2097 u102 102),(R (R Z6821 u24 24) u88 88),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2973,(R (R Z7731 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z330,(R (R Z4648 u38 38) u102 102),Z330,Z330⟩,⟨(R u27 Z1418 27),Z5271,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2325 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z591 u16 16),Z4864,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1578 27),Z5469,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2603 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4964,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z5786,Z1867,Z1867⟩,⟨Z2773,Z7578,Z2773,Z2773⟩,Z3876⟩⟩,⟨⟨⟨Z175,Z4296,Z175,Z175⟩,⟨(R u23 Z1162 23),(R Z5162 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2205 u105 105),(R (R Z6889 u24 24) u88 88),(R Z2205 u105 105),(R Z2205 u105 105)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7775 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z380,(R Z4733 u78 78),Z380,Z380⟩,⟨Z1456,(R (R Z5289 u38 38) u102 102),Z1456,Z1456⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3211⟩,⟨⟨(R u45 Z622 45),Z4891,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5487 u38 38) u102 102),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2651,(R (R Z7443 u64 64) u128 128),Z2651,Z2651⟩,Z3635⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5031 u38 38) u102 102),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1888,(R (R Z5819 u38 38) u102 102),Z1888,Z1888⟩,⟨(R u23 Z2807 23),(R (R Z7640 u24 24) u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4031,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z991,Z5036,Z991,Z991⟩,⟨(R Z1939 u102 102),(R (R Z5824 u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2821,(R (R Z7645 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z180,Z4310,Z180,Z180⟩,⟨(R u23 Z1167 23),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2222 43),(R (R Z6934 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),(R (R Z7793 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z388 80),Z4746,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1461 u90 90) u91 91),Z5296,(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R u80 Z2474 80),Z7217,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4899,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1652,Z5496,Z1652,Z1652⟩,⟨Z2661,Z7451,Z2661,Z2661⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z5057 u78 78),Z1030,Z1030⟩,⟨(R Z2043 u111 111),Z5855,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4556,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1318 26),(R Z5186 u78 78),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2247 43),(R (R Z6980 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3098⟩,⟨⟨Z472,Z4768,Z472,Z472⟩,⟨(R u93 Z1507 93),Z5373,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2517 113),Z7246,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3392⟩,⟨⟨(R u80 Z753 80),(R Z4919 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1778 u102 102),Z5756,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2677,(R (R Z7504 u24 24) u88 88),Z2677,Z2677⟩,Z3761⟩⟩,⟨⟨⟨Z88,(R Z4166 u78 78),Z88,Z88⟩,⟨Z1101,(R Z5083 u78 78),Z1101,Z1101⟩,⟨Z2080,(R (R Z6763 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u113 Z2937 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4616,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 Z1381 27),Z5213,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2294,Z7073,Z2294,Z2294⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z545 107),Z4806,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1536 26),Z5410,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2553 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3460⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z4949,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1837,Z5775,Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3858⟩⟩,⟨⟨⟨Z152,Z4219,Z152,Z152⟩,⟨Z1139,(R Z5151 u78 78),Z1139,Z1139⟩,⟨Z2175,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z2175,Z2175⟩,⟨Z2986,Z7739,Z2986,Z2986⟩⟩,⟨⟨(R Z349 u87 87),Z4692,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1423 27),Z5276,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u45 Z2330 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3193⟩,⟨⟨(R u80 Z597 80),Z4873,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5476,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2614 113),(R (R Z7427 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3579⟩,⟨⟨Z921,Z5015,Z921,Z921⟩,⟨Z1875,(R (R Z5791 u38 38) u102 102),Z1875,Z1875⟩,⟨(R Z2783 u102 102),Z7595,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z5045,Z998,Z998⟩,⟨(R Z2020 u47 47),(R (R Z5828 u38 38) u102 102),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2835 u87 87),(R (R Z7649 u24 24) u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z186,Z4334,Z186,Z186⟩,⟨(R u93 Z1299 93),(R Z5172 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2228 107),(R (R Z6959 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3073 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 Z397 80),Z4750,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1465 u90 90),Z5301,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u49 Z2490 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4903,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5500,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2665,(R (R Z7460 u64 64) u128 128),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5065 u38 38) u78 78) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2048 u111 111),Z5863,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2878,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4560 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1322 26),(R Z5190 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2251 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3102⟩,⟨⟨Z500,Z4779,Z500,Z500⟩,⟨(R u93 Z1514 93),Z5378,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2521 113),Z7251,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3397⟩,⟨⟨Z767,Z4927,Z767,Z767⟩,⟨(R Z1782 u102 102),(R (R Z5761 u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2682 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4180 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R Z5087 u78 78),Z1105,Z1105⟩,⟨Z2084,Z6795,Z2084,Z2084⟩,⟨(R u26 Z2953 26),Z7691,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4628 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u27 Z1385 27),Z5218,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2309 45),(R (R Z7110 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z559 u91 91),Z4810,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1547 93),Z5416,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2557 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z4957,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1850,Z5779,Z1850,Z1850⟩,⟨Z2749,(R (R Z7570 u24 24) u88 88),Z2749,Z2749⟩,Z3863⟩⟩,⟨⟨⟨Z161,Z4236,Z161,Z161⟩,⟨(R Z1143 u88 88),(R Z5155 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2197,(R (R Z6855 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2995 u90 90),(R (R Z7753 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z353,Z4704,Z353,Z353⟩,⟨(R u26 Z1427 26),Z5281,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2336 45),Z7192,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3204⟩,⟨⟨Z605,(R (R Z4878 u38 38) u102 102),Z605,Z605⟩,⟨(R u93 Z1601 93),Z5480,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2628,(R (R Z7431 u24 24) u88 88),Z2628,Z2628⟩,Z3616⟩,⟨⟨Z932,Z5019,Z932,Z932⟩,⟨Z1880,(R (R Z5795 u38 38) u102 102),Z1880,Z1880⟩,⟨Z2787,(R (R Z7629 u64 64) u128 128),Z2787,Z2787⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z5049,Z1005,Z1005⟩,⟨Z2025,(R (R Z5832 u38 38) u102 102),Z2025,Z2025⟩,⟨(R Z2839 u87 87),(R (R Z7653 u24 24) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z190,Z4348,Z190,Z190⟩,⟨(R u26 Z1310 26),(R Z5177 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2239 107),(R (R Z6972 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3077 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4759 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1497 93),Z5306,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨(R Z697 u16 16),(R Z4911 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5504,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2669,(R (R Z7482 u64 64) u128 128),Z2669,Z2669⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4128 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R Z5069 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2056,Z5868,Z2056,Z2056⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7676 u24 24) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z249,Z4576,Z249,Z249⟩,⟨(R u26 Z1326 26),Z5199,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2271 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z509 u90 90),Z4783,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1518 93),(R (R Z5382 u38 38) u102 102),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2527 49),Z7257,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3433⟩,⟨⟨(R u80 Z810 80),Z4932,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1807,(R (R Z5765 u38 38) u102 102),Z1807,Z1807⟩,⟨(R u113 Z2708 113),Z7523,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4188 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,(R Z5096 u78 78),Z1115,Z1115⟩,⟨Z2094,Z6811,Z2094,Z2094⟩,⟨Z2963,(R (R Z7704 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z309,(R (R Z4640 u38 38) u102 102),Z309,Z309⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5268,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u109 Z2315 109),Z7128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3176⟩,⟨⟨(R Z587 u16 16),(R (R Z4860 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5466,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u49 Z2579 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,Z5783,Z1862,Z1862⟩,⟨Z2764,(R (R Z7574 u24 24) u88 88),Z2764,Z2764⟩,Z3873⟩⟩,⟨⟨⟨Z165,Z4280,Z165,Z165⟩,⟨(R u23 Z1159 23),(R Z5159 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2202 u105 105),(R (R Z6873 u64 64) u128 128),(R Z2202 u105 105),(R Z2202 u105 105)⟩,⟨Z2999,(R (R Z7765 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z366,Z4720,Z366,Z366⟩,⟨Z1431,(R (R Z5286 u38 38) u102 102),Z1431,Z1431⟩,⟨(R u109 Z2361 109),Z7196,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z611,(R (R Z4882 u38 38) u102 102),Z611,Z611⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z5484 u38 38) u102 102),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2647,Z7435,Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5028,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1885,Z5814,Z1885,Z1885⟩,⟨(R u23 Z2796 23),(R (R Z7637 u24 24) u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4090 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z5053,Z1019,Z1019⟩,⟨Z2032,(R (R Z5836 u38 38) u102 102),Z2032,Z2032⟩,⟨Z2846,(R (R Z7657 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z195 1),Z4359,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1314 26),(R Z5182 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2243 43),(R (R Z6976 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3087,(R (R Z7851 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z455 u105 105),(R Z4764 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u93 Z1501 93),Z5310,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2512 113),Z7238,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4915 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1756 u38 38),Z5508,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2673,(R (R Z7489 u24 24) u88 88),Z2673,Z2673⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5078 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2066,Z6716,Z2066,Z2066⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4586,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u27 Z1362 27),Z5205,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2275 107),Z7044,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u43 Z519 43),Z4798,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1532 26),(R (R Z5395 u38 38) u102 102),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u113 Z2549 113),Z7270,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩,⟨⟨(R u80 Z820 80),Z4936,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1827 107),Z5770,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2718 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3829⟩⟩,⟨⟨⟨Z139,Z4196,Z139,Z139⟩,⟨Z1129,(R Z5101 u78 78),Z1129,Z1129⟩,⟨(R Z2098 u102 102),(R (R Z6822 u24 24) u88 88),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2975,(R (R Z7732 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z333,Z4676,Z333,Z333⟩,⟨(R u27 Z1419 27),Z5272,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2326 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z592 80),Z4865,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1579 27),Z5470,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2604 113),(R (R Z7423 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4965,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z5787,Z1869,Z1869⟩,⟨Z2775,Z7583,Z2775,Z2775⟩,Z3878⟩⟩,⟨⟨⟨Z176,Z4300,Z176,Z176⟩,⟨(R u23 Z1163 23),(R Z5164 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2206 u105 105),(R (R Z6900 u64 64) u128 128),(R Z2206 u105 105),(R Z2206 u105 105)⟩,⟨(R u107 Z3028 107),Z7777,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 Z381 80),Z4734,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1457,(R (R Z5290 u38 38) u102 102),Z1457,Z1457⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7203 u24 24) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u45 Z625 45),Z4894,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5488,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2653,Z7444,Z2653,Z2653⟩,Z3641⟩,⟨⟨(R Z985 u87 87),(R (R Z5032 u38 38) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1889,(R (R Z5820 u38 38) u102 102),Z1889,Z1889⟩,⟨Z2815,(R (R Z7641 u24 24) u88 88),Z2815,Z2815⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5040,Z992,Z992⟩,⟨Z2015,(R (R Z5825 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2827,(R (R Z7646 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z181,Z4330,Z181,Z181⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R (R Z5169 u38 38) u78 78) u102 102),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u43 Z2223 43),Z6936,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u91 91),(R (R Z7795 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u80 Z390 80),Z4747,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1462 u90 90) u91 91),Z5297,(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,⟨(R u80 Z2476 80),Z7223,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3255⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4900,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1654 80),Z5497,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2662,(R (R Z7452 u64 64) u128 128),Z2662,Z2662⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z5058 u78 78),Z1031,Z1031⟩,⟨(R Z2044 u111 111),Z5856,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2867,(R (R Z7667 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4557 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1319 26),(R Z5187 u78 78),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2248 43),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u26 Z475 26),Z4769,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1509 93),(R (R Z5374 u38 38) u102 102),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2518 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3393⟩,⟨⟨(R u80 Z755 80),(R Z4920 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1779 u102 102),Z5757,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2678,(R (R Z7507 u24 24) u88 88),Z2678,Z2678⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R Z5084 u78 78),Z1102,Z1102⟩,⟨Z2081,(R (R Z6781 u24 24) u88 88),Z2081,Z2081⟩,⟨(R Z2942 u105 105),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4620,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 Z1382 27),(R (R Z5214 u38 38) u102 102),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2299 45),(R (R Z7083 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z547 107),Z4807,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1537 26),Z5411,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2554 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3462⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z4950,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1841,Z5776,Z1841,Z1841⟩,⟨Z2731,(R (R Z7567 u24 24) u88 88),Z2731,Z2731⟩,Z3859⟩⟩,⟨⟨⟨Z158,(R (R Z4224 u38 38) u102 102),Z158,Z158⟩,⟨Z1140,(R Z5152 u78 78),Z1140,Z1140⟩,⟨(R Z2177 u41 41),Z6834,(R Z2177 u41 41),(R Z2177 u41 41)⟩,⟨Z2989,(R (R Z7740 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z350 u87 87),Z4696,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1424 26),(R (R Z5277 u38 38) u102 102),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2332 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩,⟨⟨(R u80 Z602 80),Z4874,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5477,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2616 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩,⟨⟨Z922,Z5016,Z922,Z922⟩,⟨Z1876,(R (R Z5792 u38 38) u102 102),Z1876,Z1876⟩,⟨(R Z2784 u102 102),(R (R Z7596 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z5046,Z999,Z999⟩,⟨(R Z2021 u47 47),(R (R Z5829 u38 38) u102 102),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2836 u87 87),(R (R Z7650 u24 24) u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z187,Z4336,Z187,Z187⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5173 u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2229 107),Z6961,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3074 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4751 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1493 93),Z5303,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z7228 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z4904 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5501,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2666,(R (R Z7467 u64 64) u128 128),Z2666,Z2666⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R Z5066 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2049,Z5864,Z2049,Z2049⟩,⟨(R Z2887 u128 128),(R (R Z7673 u24 24) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1323 26),(R Z5191 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2252 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4780,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1515 93),Z5379,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2523 49),Z7252,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3399⟩,⟨⟨(R Z776 u111 111),Z4928,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1784,(R (R Z5762 u38 38) u102 102),Z1784,Z1784⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4182 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R Z5093 u78 78),Z1112,Z1112⟩,⟨Z2085,Z6796,Z2085,Z2085⟩,⟨Z2958,Z7695,Z2958,Z2958⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4630 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1386 27),Z5219,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2310 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩,⟨⟨Z565,Z4811,Z565,Z565⟩,⟨(R u93 Z1549 93),Z5417,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2558 113),Z7401,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4958 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z5780,Z1853,Z1853⟩,⟨Z2756,(R (R Z7571 u24 24) u88 88),Z2756,Z2756⟩,Z3864⟩⟩,⟨⟨⟨Z162,Z4246,Z162,Z162⟩,⟨(R Z1144 u88 88),(R Z5156 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2198,(R (R Z6862 u64 64) u128 128),Z2198,Z2198⟩,⟨(R Z2996 u90 90),Z7757,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z354,Z4706,Z354,Z354⟩,⟨(R u26 Z1428 26),Z5283,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u45 Z2339 45),Z7193,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 Z608 80),(R (R Z4879 u38 38) u102 102),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u93 Z1602 93),(R (R Z5481 u38 38) u102 102),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2633,(R (R Z7432 u24 24) u88 88),Z2633,Z2633⟩,Z3617⟩,⟨⟨(R Z933 u90 90),Z5020,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1882,Z5800,Z1882,Z1882⟩,⟨Z2789,(R (R Z7632 u64 64) u128 128),Z2789,Z2789⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,Z5050,Z1009,Z1009⟩,⟨Z2026,(R (R Z5833 u38 38) u102 102),Z2026,Z2026⟩,⟨Z2840,(R (R Z7654 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z191,Z4350,Z191,Z191⟩,⟨(R u26 Z1311 26),(R Z5178 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2240 107),(R (R Z6973 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3078 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5307,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨Z724,(R Z4912 u78 78),Z724,Z724⟩,⟨Z1731,Z5505,Z1731,Z1731⟩,⟨Z2670,(R (R Z7485 u64 64) u128 128),Z2670,Z2670⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4130 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z5070 u78 78),Z1042,Z1042⟩,⟨Z2057,Z5869,Z2057,Z2057⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z258,Z4580,Z258,Z258⟩,⟨(R u26 Z1327 26),(R (R Z5200 u38 38) u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2272 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4789,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1519,Z5388,Z1519,Z1519⟩,⟨(R u49 Z2528 49),Z7260,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩,⟨⟨(R u80 Z811 80),Z4933,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1815 107),(R (R Z5766 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4190,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1126,(R Z5097 u78 78),Z1126,Z1126⟩,⟨Z2095,(R (R Z6819 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u26 Z2964 26),Z7707,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4644 u38 38) u102 102),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 (R u26 Z1416 26) 27),(R (R Z5269 u38 38) u102 102),(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u109 Z2316 109),Z7129,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z588 u16 16),Z4861,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,Z5467,Z1572,Z1572⟩,⟨(R u49 Z2587 49),(R (R Z7411 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4962,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,Z5784,Z1864,Z1864⟩,⟨Z2769,(R (R Z7576 u24 24) u88 88),Z2769,Z2769⟩,Z3874⟩⟩,⟨⟨⟨Z172,Z4292,Z172,Z172⟩,⟨(R u23 Z1160 23),(R Z5160 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2203 u105 105),(R (R Z6882 u64 64) u128 128),(R Z2203 u105 105),(R Z2203 u105 105)⟩,⟨(R u43 Z3005 43),(R (R Z7768 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4724,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1432,(R (R Z5287 u38 38) u102 102),Z1432,Z1432⟩,⟨(R (R Z2381 u78 78) u102 102),Z7197,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3209⟩,⟨⟨Z615,Z4886,Z615,Z615⟩,⟨Z1625,(R (R Z5485 u38 38) u102 102),Z1625,Z1625⟩,⟨Z2648,Z7438,Z2648,Z2648⟩,Z3632⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z5029 u38 38) u102 102),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1886,(R (R Z5817 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u23 Z2797 23),(R (R Z7638 u24 24) u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4092 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,Z5054,Z1024,Z1024⟩,⟨Z2035,(R (R Z5837 u38 38) u102 102),Z2035,Z2035⟩,⟨Z2852,(R (R Z7658 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z200 1),Z4360,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1315 26),(R Z5183 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2244 43),(R (R Z6977 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3092,(R (R Z7852 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z459,(R Z4765 u78 78),Z459,Z459⟩,⟨(R u93 Z1503 93),Z5311,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2513 113),Z7239,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4916 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1771,(R (R Z5753 u38 38) u102 102),Z1771,Z1771⟩,⟨Z2674,(R (R Z7501 u24 24) u88 88),Z2674,Z2674⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5080 u38 38) u78 78) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2067,(R (R Z6719 u24 24) u88 88),Z2067,Z2067⟩,⟨(R u113 Z2924 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4588,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u27 Z1365 27),Z5206,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2276 107),Z7045,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4803,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1533,(R (R Z5396 u38 38) u102 102),Z1533,Z1533⟩,⟨(R u113 Z2550 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩,⟨⟨(R u80 Z821 80),Z4942,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u107 Z1828 107),Z5772,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),Z7552,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨Z1130,(R Z5148 u78 78),Z1130,Z1130⟩,⟨(R Z2099 u102 102),(R (R Z6823 u24 24) u88 88),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2978,Z7734,Z2978,Z2978⟩⟩,⟨⟨Z335,Z4680,Z335,Z335⟩,⟨(R u27 Z1420 27),Z5273,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2327 109),Z7149,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z593,Z4866,Z593,Z593⟩,⟨(R u23 Z1580 23),Z5472,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2605 113),(R (R Z7424 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨Z883,Z5012,Z883,Z883⟩,⟨Z1870,Z5788,Z1870,Z1870⟩,⟨Z2778,Z7586,Z2778,Z2778⟩,Z3879⟩⟩,⟨⟨⟨Z177,Z4302,Z177,Z177⟩,⟨(R u23 Z1164 23),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2212 43),(R (R Z6905 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3031 107),(R (R Z7781 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z383,Z4736,Z383,Z383⟩,⟨Z1458,(R (R Z5291 u38 38) u102 102),Z1458,Z1458⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7214 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u45 Z627 45),Z4896,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5489,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2654,Z7445,Z2654,Z2654⟩,Z3651⟩,⟨⟨(R Z986 u91 91),(R (R Z5033 u38 38) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1890,(R (R Z5821 u38 38) u102 102),Z1890,Z1890⟩,⟨Z2816,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2816,Z2816⟩,Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36920 ok36920)
