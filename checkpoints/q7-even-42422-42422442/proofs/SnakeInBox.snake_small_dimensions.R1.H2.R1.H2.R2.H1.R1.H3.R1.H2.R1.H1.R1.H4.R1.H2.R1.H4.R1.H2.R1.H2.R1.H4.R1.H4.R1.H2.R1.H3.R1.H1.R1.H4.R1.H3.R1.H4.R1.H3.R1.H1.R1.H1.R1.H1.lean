import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s34720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 114361827196988) (lf 57349)) (node (lf 11879669927) (lf 864791188308672542) (lf 11879669927) (lf 11879669927)) (node (lf 1008921229322191048) (lf 1004384090159480844) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057660081) (lf 1098975075229401096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83572078723204) (lf 123158389325864) (lf 1153049060707205182) (lf 83572078723204)) (node (lf 1107989974220161190) (lf 1080969471201902632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 1004406082002976804) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 1044949472155336716) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876933) (lf 109962102554696) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620231053472) (lf 116559776301140) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8929278100447367282850) (lf 130856045117550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 801734202898137130) (lf 3359007) (lf 3359007))) (node (node (lf 123158188531864) (lf 1135001674298916888) (lf 123158188531864) (lf 123158188531864)) (node (lf 7181279307) (lf 8855355999663247949896) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 140753326932051) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391829) (lf 1153024869706203172) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 918823944382414872) (lf 134154378674292) (lf 1597579)) (node (lf 12819161231) (lf 105561572507678) (lf 12819161231) (lf 12819161231)) (node (lf 1098999269653364932) (lf 116012436520972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 7010609499510527197192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 123156845822019) (lf 1153052362329145452) (lf 13624270987)) (node (lf 4093992987) (lf 1135020364117164072) (lf 4093992987) (lf 4093992987)) (node (lf 15101305045) (lf 950367284655325222) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 7010510423617259749390) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 8265042165009354391606) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 127558314950712) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 103364830920760) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 9298023787849274884120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 8265096220299510841420) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 936830095480487944) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440993) (lf 114361021808678) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 11543273502) (lf 140750105313336) (lf 13221568645)) (node (lf 12282388627) (lf 113258154016798) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 1071979316391034894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 140751448113160) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080497675) (lf 1080971125167358006) (lf 2080497675) (lf 2080497675)) (node (lf 1548461) (lf 1008906383632629814) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 1004407181917274154) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1153029266276384782) (lf 3162371) (lf 3162371))) (node (node (lf 84122707067016) (lf 138549404876924) (lf 84122707067016) (lf 84122707067016)) (node (lf 15503794375) (lf 1008906380545622070) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 116012436930622) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 140750643003460) (lf 3244349) (lf 3244349))) (node (node (lf 57728185999399) (lf 927825094578389016) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707800064226900869260) (lf 1135020364251758670) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584177088541573222) (lf 792723703497785352) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3195245) (lf 1071971071664439334) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208351879) (lf 131954482479134) (lf 1062963873886076988) (lf 11208351879)) (node (lf 134152365310100) (lf 123156845821992) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973286937) (lf 116011094507580) (lf 5973286937) (lf 5973286937)) (node (lf 16577896681) (lf 1153011673955860492) (lf 16577896681) (lf 16577896681))) (node (node (lf 12013723795) (lf 1080971125838446656) (lf 12013723795) (lf 12013723795)) (node (lf 12886466742) (lf 1135017068803883080) (lf 12886466742) (lf 12886466742)) (node (lf 876611) (lf 14966718520) (lf 876611) (lf 876611)) (node (lf 3293453) (lf 1153024868632461332) (lf 3293453) (lf 3293453))) (node (node (lf 12684796045) (lf 819738698689347608) (lf 12684796045) (lf 12684796045)) (node (lf 114912455614661) (lf 918839885556187200) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925227) (lf 127557510496360) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 936842191987621924) (lf 3342661) (lf 3342661))) (node (node (lf 95119232770189) (lf 113254932480030) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 74772361183240) (lf 131405666967695) (lf 131405666967695)) (node (lf 202317723697256) (lf 8707610875103090622472) (lf 202317723697256) (lf 202317723697256)) (node (lf 3277173) (lf 936856486041649194) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086515230) (lf 140750106263612) (lf 77978150488493595035746308)) (node (lf 12819243175) (lf 954863182198259742) (lf 12819243175) (lf 12819243175)) (node (lf 1080987069898653896) (lf 950352989259120652) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419117745) (lf 936846588155150344) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 109961364447364) (lf 131954482479144) (lf 1062963874422947908) (lf 109961364447364)) (node (lf 9076653868811560468630) (lf 927851479636181032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 122609506484260) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 1153049057351761932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14295408773) (lf 1135019269370642508) (lf 14295408773) (lf 14295408773)) (node (lf 614467) (lf 1135039059036438640) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 17181597872) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 97868347342898) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 7527091320773662916632) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 9298086864632337252424) (lf 13893214411) (lf 13893214411)) (node (lf 68726792429645) (lf 5239505895649074839560) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539285) (lf 936856485638996004) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 1008895936929988632) (lf 140753327489132) (lf 872488965)) (node (lf 1071961176731369638) (lf 1008916274136809502) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9003002017000365523092) (lf 1099000914021089292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675407238955417700) (lf 1153024867827154952) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5167489035) (lf 11543756835) (lf 5167489035) (lf 5167489035)) (node (lf 11585104751533025017882) (lf 116556688949288) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 14832804045) (lf 1062972118746890278) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 855780695753605134) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759285257) (lf 116561319805012) (lf 31337759285257) (lf 31337759285257)) (node (lf 125907571875973) (lf 7822338321638029361206) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 950367286131720252) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 114361827065916) (lf 3195179) (lf 3195179))) (node (node (lf 10847144904496058220550) (lf 7822320290746845429784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124504285601103884) (lf 9298167931624653324364) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127393965) (lf 96767761776648) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539297) (lf 114360349818918) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074183301) (lf 100060054863902) (lf 127557308317752) (lf 11074183301)) (node (lf 12685041813) (lf 116556688949278) (lf 12685041813) (lf 12685041813)) (node (lf 1827015) (lf 122607358869524) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 1153052355618258952) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 900825489529700416) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 900825490133680192) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 1044957720505810986) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227907) (lf 140751448162318) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 94568200781848) (lf 253979) (lf 253979)) (node (lf 8486430125394151096454) (lf 7527172407557188288576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 1062965523287736382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375425) (lf 134154378543220) (lf 3375425) (lf 3375425))) (node (node (lf 57727112224777) (lf 954846692342661144) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 936838891573641224) (lf 132507192058063) (lf 132507192058063)) (node (lf 3162479) (lf 1153051258119880742) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7305658333200028598407) (lf 13087260702) (lf 1153049060572987452) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 900819985864507432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007699) (lf 116011631378500) (lf 1007699) (lf 1007699)) (node (lf 17181884660) (lf 846773496364630028) (lf 17181884660) (lf 17181884660))) (node (node (lf 46730922074117) (lf 918844288233209928) (lf 46730922074117) (lf 46730922074117)) (node (lf 175926223028284) (lf 1008918478260535372) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 122608164405308) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 747687708834709540) (lf 3440913) (lf 3440913))) (node (node (lf 990895282853200020) (lf 954846689523728408) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 128106595147913) (lf 9298086860234290741312) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 134154580263028) (lf 7449960491) (lf 7449960491)) (node (lf 3244363) (lf 846773497975242788) (lf 3244363) (lf 3244363))) (node (node (lf 97318390243469) (lf 138546786926622) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 950363984107126792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 765686707202113544) (lf 132507192107185) (lf 132507192107185)) (node (lf 3187075) (lf 1071971071932874794) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 107212584501272) (lf 1071961176730878014) (lf 1335429)) (node (lf 16040583345) (lf 100064014286878) (lf 16040583345) (lf 16040583345)) (node (lf 1990867) (lf 950357387305697292) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 855758700152291336) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5033271307) (lf 100067102187574) (lf 1153051260133146692) (lf 5033271307)) (node (lf 35737953443865) (lf 109959619084328) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956932425629850) (lf 950352991003951142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224768237) (lf 96767761825806) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2080579607) (lf 954876383787122766) (lf 2080579607) (lf 2080579607)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1004407182454145074) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 13960085664) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 9297978751853001097240) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 954873080621727816) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 1152998479547695112) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359067) (lf 140751448342564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1135014318682636312) (lf 936853188043587634) (lf 2483134469)) (node (lf 1071961176328683662) (lf 927853678659469342) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729111) (lf 1004392886386851854) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 8707718961494147710984) (lf 16443662549) (lf 16443662549))) (node (node (lf 13758472331) (lf 918841538581725238) (lf 13758472331) (lf 13758472331)) (node (lf 8389140541) (lf 1135039055815114792) (lf 8389140541) (lf 8389140541)) (node (lf 1810637) (lf 116010289283114) (lf 1810637) (lf 1810637)) (node (lf 17249050849) (lf 855761998687174670) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330573028832560988168) (lf 1135030264486920288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7822338331541218279556) (lf 918834387998048310) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 1062965523153518652) (lf 7449944167) (lf 7449944167)) (node (lf 3227955) (lf 140750106132540) (lf 3227955) (lf 3227955))) (node (node (lf 15503646887) (lf 7600977376260437671960) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323589) (lf 8265096221399022469198) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 882793497022201864) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3260771) (lf 8560136018197622521894) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1105927) (lf 109962102112286) (lf 140753326932024) (lf 1105927)) (node (lf 16443138197) (lf 1135039055815114782) (lf 16443138197) (lf 16443138197)) (node (lf 1630359) (lf 140752454844436) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 738678309214519308) (lf 8523800679) (lf 8523800679))) (node (node (lf 149534520999944) (lf 918839882200670272) (lf 149534520999944) (lf 149534520999944)) (node (lf 35738356211743) (lf 1008911881190768704) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714698912) (lf 1071979318270083114) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293443) (lf 6936714443421567451156) (lf 3293443) (lf 3293443))) (node (node (lf 10805797005) (lf 918817891967811608) (lf 10805797005) (lf 10805797005)) (node (lf 57730333745221) (lf 8855337980866691924032) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040680) (lf 1099000917376532542) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506497) (lf 792724804888477732) (lf 3506497) (lf 3506497))) (node (node (lf 1342130965958639626) (lf 9298239960631389061144) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12322848423038629232654) (lf 1080987064327864416) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 6272640657369000624136) (lf 16040911055) (lf 16040911055)) (node (lf 3408241) (lf 8707664936990316838954) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40133852209157) (lf 107215269134376) (lf 1153052359107919932) (lf 40133852209157)) (node (lf 34638307680295) (lf 1008906378532012072) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 134155385176180) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 936846588423585804) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 954873085252239432) (lf 10268876947) (lf 10268876947)) (node (lf 141300197744801) (lf 954876382243618894) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925351) (lf 122608701276228) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1062939682751217700) (lf 3178773) (lf 3178773))) (node (node (lf 10551960965571011592206) (lf 819749700382408728) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035209) (lf 9298113881832055013440) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 17181696208) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 1153019372147982372) (lf 3391821) (lf 3391821))) (node (node (lf 130304007577741) (lf 109962706092062) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 1062972116733624328) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363537) (lf 1153014972222357512) (lf 141303419363537) (lf 141303419363537)) (node (lf 3416479) (lf 104465416306744) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 878301993096364056) (lf 140750643134532) (lf 1335431)) (node (lf 16040419495) (lf 954868679756480542) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726248130400632900) (lf 1004406080392364044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 1062924286098341896) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 109962706837576) (lf 1099008065410072684) (lf 10403029131)) (node (lf 4228358187) (lf 1080976068271767592) (lf 4228358187) (lf 4228358187)) (node (lf 8389402717) (lf 122606687027238) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 114359947870222) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3691241495) (lf 1135020368882270286) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 8855301946572114755638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 140752455090226) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 17181311136) (lf 3162407) (lf 3162407))) (node (node (lf 10773348921001831055364) (lf 7600923333064909127704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 1080973870188331080) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 7231763262812585050120) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539291) (lf 8560054953404329705510) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 107212585287704) (lf 140751448457266) (lf 4630814725)) (node (lf 132504104607917) (lf 112158642372638) (lf 132504104607917) (lf 132504104607917)) (node (lf 778263) (lf 122607358820366) (lf 778263) (lf 778263)) (node (lf 16443662549) (lf 1044949471886901256) (lf 16443662549) (lf 16443662549))) (node (node (lf 112711552835717) (lf 1008906383028650038) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980123837) (lf 900819992575541302) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 122606955462698) (lf 1040479) (lf 1040479)) (node (lf 17248952545) (lf 936853185627668494) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929289) (lf 131952335110256) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 140750105501756) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 1071961175657136190) (lf 3359035) (lf 3359035))) (node (node (lf 31338833174565) (lf 918817895323631640) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 9298167932724164952142) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574823) (lf 1098966279136378888) (lf 69826572574823) (lf 69826572574823)) (node (lf 3228009) (lf 8560145025396877279270) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10134560903) (lf 116561319460894) (lf 936856487249608764) (lf 10134560903)) (node (lf 16443023509) (lf 105564659515432) (lf 16443023509) (lf 16443023509)) (node (lf 5973385289) (lf 122606956314666) (lf 5973385289) (lf 5973385289)) (node (lf 2023607) (lf 855771899526365196) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 954870336271843392) (lf 1204243) (lf 1204243)) (node (lf 8523341879) (lf 918844286689706056) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 140752455024682) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 114361021661204) (lf 3383707) (lf 3383707))) (node (node (lf 12684894357) (lf 1080947480969068568) (lf 12684894357) (lf 12684894357)) (node (lf 12101532526851584983048) (lf 7822338327135587500096) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638257865) (lf 122609506746436) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 936839992964333604) (lf 3195205) (lf 3195205))) (node (node (lf 1053936882281627786) (lf 100059182333982) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967755) (lf 950352988990685192) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657386792662171752) (lf 7010510420318724866056) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3506545) (lf 1153024870108856362) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40134926082057) (lf 113260637044776) (lf 1044949475510779966) (lf 40134926082057)) (node (lf 100617327796375) (lf 900825483422728232) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1004396186398179364) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 8707709956493916209164) (lf 1040507) (lf 1040507))) (node (node (lf 14295408787) (lf 1080973869248479299) (lf 14295408787) (lf 14295408787)) (node (lf 141300197630113) (lf 113261241417806) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925315) (lf 127557510234216) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 855775199403425830) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572064459407374) (lf 927836091439497240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044949476249747592) (lf 1008911878103760960) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846250155) (lf 1099005866588143720) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 7231970443788607258660) (lf 3440975) (lf 3440975))) (node (node (lf 8707709976289488486564) (lf 123156845821982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 140751649439752) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 855780695350951944) (lf 132507057856721) (lf 132507057856721)) (node (lf 3539325) (lf 134152230699064) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 1044938479454978108) (lf 90119)) (node (lf 12819243179) (lf 900819985864507422) (lf 12819243179) (lf 12819243179)) (node (lf 1080978823360118984) (lf 122606285062156) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 140749300629512) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 900803497552822404) (lf 131948911853603) (lf 1153051259730493502) (lf 900803497552822404)) (node (lf 1107989974220161174) (lf 1135012667535654952) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826971) (lf 1004407181514620964) (lf 1826971) (lf 1826971)) (node (lf 138555311407338) (lf 1062963870664851468) (lf 138555311407338) (lf 138555311407338))) (node (node (lf 117108257235077) (lf 109964250038344) (lf 117108257235077) (lf 117108257235077)) (node (lf 1153027620096835744) (lf 1080987067414872160) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1876069) (lf 130856850423918) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 846770199171924010) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 94568201568280) (lf 303139) (lf 303139)) (node (lf 5167996939) (lf 918844283602698312) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 140753327775852) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424597) (lf 936853187104063524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 918841536568459288) (lf 17181573296) (lf 1597587)) (node (lf 16040583335) (lf 918844280247222302) (lf 16040583335) (lf 16040583335)) (node (lf 990909030104334484) (lf 1044957718492545036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 936852085713371144) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 123158389948512) (lf 1153055660864077932) (lf 13624500363)) (node (lf 8254890027) (lf 113258154016808) (lf 8254890027) (lf 8254890027)) (node (lf 15101305037) (lf 116012436733990) (lf 15101305037) (lf 15101305037)) (node (lf 9445872510601273245884) (lf 936839991487938574) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159239) (lf 1080980471888609364) (lf 12282159239) (lf 12282159239)) (node (lf 112713432342661) (lf 8855337975369133785142) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 130856849883192) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 13959954488) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 864774699795087384) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 9298113888429124780108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 738678308946083848) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473761) (lf 1044931881714122790) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000375941) (lf 13087637534) (lf 114361960480824) (lf 10000375941)) (node (lf 16308953267) (lf 1008922871206674462) (lf 16308953267) (lf 16308953267)) (node (lf 1728711) (lf 140752454795278) (lf 1728711) (lf 1728711)) (node (lf 2007269) (lf 8781695088973470040072) (lf 2007269) (lf 2007269))) (node (node (lf 2080497671) (lf 1135014320695902262) (lf 2080497671) (lf 2080497671)) (node (lf 16980091053) (lf 1080963977670688822) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 950367284923760682) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1044949472289554446) (lf 3187075) (lf 3187075))) (node (node (lf 87971199107208) (lf 138546921832515) (lf 87971199107208) (lf 87971199107208)) (node (lf 13490512007) (lf 9298239977124063477814) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 122609506697278) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 127557308776552) (lf 3277117) (lf 3277117))) (node (node (lf 57727112241161) (lf 8265096191712208519192) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 8855446078252865290324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995278) (lf 738665109437841416) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3244397) (lf 140751448358950) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 138549404860446) (lf 1071971073140834364) (lf 13355835527)) (node (lf 1098981675118133396) (lf 138550008840232) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 761931) (lf 122608164274236) (lf 761931) (lf 761931)) (node (lf 17249001705) (lf 936839991353720844) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 1135014321366990912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 109962706534472) (lf 1581121) (lf 1581121)) (node (lf 876579) (lf 103365904851004) (lf 876579) (lf 876579)) (node (lf 3326221) (lf 936853186030321684) (lf 3326221) (lf 3326221))) (node (node (lf 14832279693) (lf 864774695634141208) (lf 14832279693) (lf 14832279693)) (node (lf 128106595147973) (lf 7822347334334842257472) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 129756331606099) (lf 7449976939) (lf 7449976939)) (node (lf 3375433) (lf 8560054952304818077732) (lf 3375433) (lf 3375433))) (node (node (lf 130303739125925) (lf 116553870016542) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 74773166489608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 8781397851398063046664) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342709) (lf 1153029268155433002) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1106053) (lf 83565232767000) (lf 114361961414718) (lf 1106053)) (node (lf 11879637135) (lf 1008906378532012062) (lf 11879637135) (lf 11879637135)) (node (lf 696403) (lf 1004396184787566604) (lf 696403) (lf 696403)) (node (lf 9445818464107210014896) (lf 8560090965708674318344) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1138699) (lf 138549404860456) (lf 1071971073677705284) (lf 1138699)) (node (lf 35737953558569) (lf 954873077803057192) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 1044957720103157796) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 1153051256375050252) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1745045) (lf 112158642372643) (lf 1745045) (lf 1745045)) (node (lf 1614019) (lf 131952939090032) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 17181696176) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 11812470840) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 7822239225953552613400) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 927851482857455688) (lf 15772262603) (lf 15772262603)) (node (lf 13429788193594314408036) (lf 630578718380752904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 1044949473765949476) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 140753461706862) (lf 2483101701)) (node (lf 1071953479747289230) (lf 1080973869248479262) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 729171) (lf 140751649472524) (lf 729171) (lf 729171)) (node (lf 1675403390463279188) (lf 7231979435594699227144) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5167489029) (lf 11543756867) (lf 5167489029) (lf 5167489029)) (node (lf 11585104751533024952346) (lf 1080987063388209192) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 16980353237) (lf 1071979318001647654) (lf 16980353237) (lf 16980353237)) (node (lf 14093884494345342271550) (lf 114361021612046) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330428896601853558792) (lf 1080987066810892384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377247941) (lf 8265060179407863906358) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 116012436914236) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 1044938478381236284) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120682653817520134) (lf 8265042148516679974936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 1008918475173527628) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 87970057486344) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162467) (lf 1044926379994841126) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 107214597963806) (lf 129756331606072) (lf 13221666949)) (node (lf 16443220147) (lf 1080987063388209182) (lf 16443220147) (lf 16443220147)) (node (lf 2023647) (lf 1004407180440879124) (lf 2023647) (lf 2023647)) (node (lf 16980549845) (lf 1153055654153191432) (lf 16980549845) (lf 16980549845))) (node (node (lf 113259295359110) (lf 900827140743299136) (lf 113259295359110) (lf 113259295359110)) (node (lf 4362592311) (lf 918839888643194944) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818520) (lf 1062965521945559082) (lf 193520556818520) (lf 193520556818520)) (node (lf 3252619) (lf 1153049057485979662) (lf 3252619) (lf 3252619))) (node (node (lf 1269907) (lf 819738698689265688) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 7600959383852160712768) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1062972120357503038) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408193) (lf 17181573280) (lf 3408193) (lf 3408193))) (node (node (lf 57728185999369) (lf 8855446045267516456984) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 1080980467258097748) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 8560027915313891016712) (lf 16175194343) (lf 16175194343)) (node (lf 3211631) (lf 114361021841450) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1122313) (lf 100066497314856) (lf 8781713131959281877052) (lf 1122313)) (node (lf 34638441930791) (lf 918834384642424872) (lf 34638441930791) (lf 34638441930791)) (node (lf 679963) (lf 14161674400) (lf 679963) (lf 679963)) (node (lf 16510779624) (lf 855780695619387404) (lf 16510779624) (lf 16510779624))) (node (node (lf 1243006692703223812) (lf 954873077803057187) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 175926223028280) (lf 1080976072298594380) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 116011228856382) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 96768030408740) (lf 3457297) (lf 3457297))) (node (node (lf 990895282853200012) (lf 1008889885857480728) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 128107132035269) (lf 927847084810944576) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 17181573203) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 114361021792292) (lf 3293515) (lf 3293515))) (node (node (lf 130304007577765) (lf 8456044574) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 114358336774152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363561) (lf 7010528434717234380808) (lf 141303419363561) (lf 141303419363561)) (node (lf 3219847) (lf 140751448391722) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 89620398538776) (lf 140750240481342) (lf 1597573)) (node (lf 16040468623) (lf 900825483422728222) (lf 16040468623) (lf 16040468623)) (node (lf 1728659) (lf 1004400582834143244) (lf 1728659) (lf 1728659)) (node (lf 8255348851) (lf 882780298319167496) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885804043) (lf 107214598930486) (lf 1153052359644790852) (lf 2885804043)) (node (lf 1405158271937331240) (lf 927853678659469352) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810525) (lf 1004396186532397094) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 87970460139534) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 1008919572671741987) (lf 3691192343) (lf 3691192343)) (node (lf 46734412161093) (lf 7600923349557583544374) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 950367285460631602) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 127555161292904) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 819738703521300504) (lf 1351717) (lf 1351717)) (node (lf 15772246155) (lf 9298167929425630068808) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 6051171642093026263048) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391835) (lf 8781695104366632828964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 83571339714584) (lf 8707718984583891894322) (lf 4630618117)) (node (lf 12953460909) (lf 954875276826345502) (lf 12953460909) (lf 12953460909)) (node (lf 680007) (lf 1004393985898496014) (lf 680007) (lf 680007)) (node (lf 2007283) (lf 1153025967338799112) (lf 2007283) (lf 2007283))) (node (node (lf 112711552835723) (lf 927848737836482614) (lf 112711552835723) (lf 112711552835723)) (node (lf 173731159212093) (lf 131949851967528) (lf 173731159212093) (lf 173731159212093)) (node (lf 2072797) (lf 122607359049770) (lf 2072797) (lf 2072797)) (node (lf 17249050817) (lf 936852086116024334) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330573028832560971784) (lf 123156242088032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412634141899923931268) (lf 8265069186607118663734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1062972120223285308) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 114361961283646) (lf 3178809) (lf 3178809))) (node (node (lf 15503515783) (lf 7822338305145354944536) (lf 15503515783) (lf 15503515783)) (node (lf 114912724033677) (lf 9298113889528636407886) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 114359947821064) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342691) (lf 8707709970787567370278) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617319431) (lf 109964249595934) (lf 936853188714676284) (lf 2617319431)) (node (lf 12684927125) (lf 131949851967518) (lf 12684927125) (lf 12684927125)) (node (lf 2023575) (lf 122606553661476) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 96767761809420) (lf 8523800631) (lf 8523800631))) (node (node (lf 18253725708) (lf 918841539252813888) (lf 18253725708) (lf 18253725708)) (node (lf 69823350956087) (lf 1080969475228827712) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564941984) (lf 1098994318964588586) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 936838892378947604) (lf 3326211) (lf 3326211))) (node (node (lf 12684894363) (lf 927825091356770328) (lf 12684894363) (lf 12684894363)) (node (lf 57729259970569) (lf 9298059838636526469184) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 140751649882174) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522881) (lf 747687701855387684) (lf 3522881) (lf 3522881))) (node (node (lf 11611234443) (lf 1080947481909264408) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339945998) (lf 1135030259856408672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1080995317913796814) (lf 792724803009429512) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3441009) (lf 1153019372550635562) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2751668233) (lf 109964249595944) (lf 1153055657642852412) (lf 2751668233)) (node (lf 105015642841255) (lf 1080963973643681832) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608356753915930) (lf 17181696160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 1153019370537369612) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268876947) (lf 1008916278633300040) (lf 10268876947) (lf 10268876947)) (node (lf 106115557105825) (lf 1008919577772163150) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990887) (lf 13960085587) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 140748495519780) (lf 3195157) (lf 3195157))) (node (node (lf 10551960982613777399830) (lf 864785696656195608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1044949476249747652) (lf 954868682575216704) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846282987) (lf 1062977069569114216) (lf 16846282987) (lf 16846282987)) (node (lf 3457357) (lf 114360215601188) (lf 3457357) (lf 3457357))) (node (node (lf 103915460010125) (lf 112161729380382) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 1071979315988381704) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363505) (lf 801737499822407688) (lf 141303419363505) (lf 141303419363505)) (node (lf 3441021) (lf 107763951239224) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 878307490654584856) (lf 127557308907624) (lf 1597575)) (node (lf 12819193999) (lf 1008911876090232862) (lf 12819193999) (lf 12819193999)) (node (lf 102762089264516544363790356) (lf 950363984375562252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1071931485487300616) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 109964250415176) (lf 140753327751276) (lf 11476770955)) (node (lf 4228358171) (lf 1135019264605519912) (lf 4228358171) (lf 4228358171)) (node (lf 6241820749) (lf 950362886608748582) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 140748226936846) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893331) (lf 113258154016803) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115941660810297348) (lf 9298023804341949300790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 116011093688376) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 846774597218435122) (lf 3211559) (lf 3211559))) (node (node (lf 1315106069256880132) (lf 7822284261949826400280) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 1135017065716875336) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 936826796945555464) (lf 132507057823917) (lf 132507057823917)) (node (lf 3318163) (lf 1153014974235623462) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 10939072542) (lf 1153052358436831282) (lf 9463472261)) (node (lf 131954281685164) (lf 954876376337989662) (lf 131954281685164) (lf 131954281685164)) (node (lf 974919) (lf 1004406080526581774) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 1062963870396416008) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758734477) (lf 1008906378532118582) (lf 13758734477) (lf 13758734477)) (node (lf 12953559213) (lf 918834391085056054) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 950362886877184042) (lf 778271) (lf 778271)) (node (lf 17248952513) (lf 8560145012202737745934) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954912905) (lf 131949851967555) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302198343) (lf 954863185017077814) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 140751649865788) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 140750240350270) (lf 3391803) (lf 3391803))) (node (node (lf 22542605918217) (lf 7822347312344609701912) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629901) (lf 1008919574685155406) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574799) (lf 140748226887688) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309929) (lf 1153025969352065062) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208302727) (lf 123156241842206) (lf 8707746011679214305340) (lf 11208302727)) (node (lf 103366039732372) (lf 109962706092072) (lf 103366039732372) (lf 103366039732372)) (node (lf 5973385241) (lf 14161412256) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 114359947853836) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 8523341855) (lf 927851485944463432) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 116010423550002) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 140749300727828) (lf 3293449) (lf 3293449))) (node (node (lf 14832378005) (lf 1134990677302820888) (lf 14832378005) (lf 14832378005)) (node (lf 99135754527523827993837576) (lf 8265060184905422045248) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241481) (lf 1062972120760156228) (lf 15638241481) (lf 15638241481)) (node (lf 3227973) (lf 8560036937906308562980) (lf 3227973) (lf 3227973))) (node (node (lf 97318390292645) (lf 105557411561502) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 1004396184519131144) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657386792662171752) (lf 7231871349203642138632) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539313) (lf 936853187506716714) (lf 3539313) (lf 3539313)))) (node (node (node (lf 79791760605869319544422404) (lf 113262784528424) (lf 1062963874020294718) (lf 79791760605869319544422404)) (node (lf 135801968418983) (lf 927847081589604392) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 116010289233956) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 1153024868095590412) (lf 1007731) (lf 1007731))) (node (node (lf 10268876933) (lf 1080973874818842696) (lf 10268876933) (lf 10268876933)) (node (lf 869299194305052832) (lf 1008922876307046484) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 127558315540584) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 114360350670886) (lf 3408153) (lf 3408153))) (node (node (lf 12953329817) (lf 954857689203769368) (lf 12953329817) (lf 12953329817)) (node (lf 1044949476249731208) (lf 9298239982621621616704) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 140753059438696) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 936852087592419364) (lf 3457359) (lf 3457359))) (node (node (lf 8707709976289488486540) (lf 131952938975262) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 140746615939080) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 882802293115224072) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359103) (lf 17181311032) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 1062952877964492860) (lf 155655)) (node (lf 11879669903) (lf 918834384642424862) (lf 11879669903) (lf 11879669903)) (node (lf 1080987069898670284) (lf 1004392886252634124) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419314353) (lf 801715504221143048) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 109960357789828) (lf 131952334995496) (lf 1153052359242137662) (lf 109960357789828)) (node (lf 1107986125593821334) (lf 105561572507688) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 114360215822372) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1071971069919608844) (lf 2072701) (lf 2072701))) (node (node (lf 14295441557) (lf 1008918479804039244) (lf 14295441557) (lf 14295441557)) (node (lf 1597507) (lf 1135030262943416416) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 134154580000884) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 855777398426681386) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 7084369463003828371480) (lf 319523) (lf 319523)) (node (lf 5302214667) (lf 7822347338732888768584) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930661) (lf 140753327874156) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473749) (lf 8560145024297365651492) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 927848735823216664) (lf 1062977067220303976) (lf 7158066364012550996100)) (node (lf 16040386703) (lf 927851479636181022) (lf 16040386703) (lf 16040386703)) (node (lf 1098999269653364884) (lf 1071979316256817164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415253) (lf 8560136001704948105224) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 131952938975267) (lf 1153055660998295662) (lf 7453250302387237781643)) (node (lf 4228276267) (lf 1008922871206674472) (lf 4228276267) (lf 4228276267)) (node (lf 16980386013) (lf 1044957720237375526) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 936842190511226894) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819738705199775878) (lf 1135023667417153620) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 125908377215173) (lf 9298059833138968330294) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 17181696056) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 129753110380600) (lf 3457321) (lf 3457321))) (node (node (lf 10846928731713944436742) (lf 7527172385566955733016) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12249052438445024641036) (lf 954875279644983372) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 747685508200841224) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490145) (lf 140749300875302) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 100059182293022) (lf 114362363183160) (lf 11074117765)) (node (lf 1089971177395601554) (lf 1080980466318344222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023635) (lf 950352989795991572) (lf 2023635) (lf 2023635)) (node (lf 2007253) (lf 1153049057083326472) (lf 2007253) (lf 2007253))) (node (node (lf 5301854223) (lf 100066497904694) (lf 5301854223) (lf 5301854223)) (node (lf 2072765) (lf 1135007173199233078) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 122609506533418) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 1062963870799069198) (lf 3195139) (lf 3195139))) (node (node (lf 87971199090824) (lf 138551552360572) (lf 87971199090824) (lf 87971199090824)) (node (lf 15503843527) (lf 1080963974583681078) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 1044951124778221630) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309885) (lf 129756332032108) (lf 3309885) (lf 3309885))) (node (node (lf 31338833158153) (lf 8855392002071987912728) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 9298167936022699835476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182222) (lf 6936714436824497684488) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3309933) (lf 8781695105466144456742) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208417415) (lf 138551552344094) (lf 140751448539196) (lf 11208417415)) (node (lf 134153036398740) (lf 11543756840) (lf 134153036398740) (lf 134153036398740)) (node (lf 1007709) (lf 116011228725310) (lf 1007709) (lf 1007709)) (node (lf 17248985321) (lf 936842190377009164) (lf 17248985321) (lf 17248985321))) (node (node (lf 1220629) (lf 105564056043584) (lf 1220629) (lf 1220629)) (node (lf 35738356260921) (lf 927853684967718988) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 116011094638652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 936856484565254164) (lf 3375377) (lf 3375377))) (node (node (lf 846764701211852940) (lf 918817891967893528) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 110514274869385) (lf 8265069192104676802624) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 129756533751916) (lf 7315742795) (lf 7315742795)) (node (lf 3408201) (lf 1153014974101405732) (lf 3408201) (lf 3408201))) (node (node (lf 130303739125901) (lf 123151745089566) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 122604673761288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363565) (lf 1153012773199069192) (lf 141303419363565) (lf 141303419363565)) (node (lf 3252619) (lf 1044949474168602666) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 89620398456856) (lf 1044939578966605886) (lf 1138821)) (node (lf 16040468647) (lf 1080963973643681822) (lf 16040468647) (lf 16040468647)) (node (lf 1745107) (lf 116010289037324) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 1153019370268934152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1006739467) (lf 138551552344104) (lf 140751448604740) (lf 1006739467)) (node (lf 35737953558553) (lf 1008916274136809512) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 1153052355886694412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14295408773) (lf 112158642372675) (lf 14295408773) (lf 14295408773)) (node (lf 1630403) (lf 138550008856700) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 950362887414054962) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 103365905481788) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 8855392028460266979400) (lf 13758980235) (lf 13758980235)) (node (lf 13429734148749317144652) (lf 936825697433911304) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424599) (lf 1062963872275464228) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 1080971123154092056) (lf 8707709977384637136946) (lf 4630585349)) (node (lf 1071961176731369614) (lf 1135017065582231582) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 729159) (lf 140752454778892) (lf 729159) (lf 729159)) (node (lf 1675407238955302996) (lf 936853185225015304) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 1207006482449645572) (lf 878307492667850806) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11585104751532353863706) (lf 1135030259721961512) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1810645) (lf 1098994318696153126) (lf 1810645) (lf 1810645)) (node (lf 115457101795695841518534718) (lf 140749300678670) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573011789929414664) (lf 1080987068958376032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289221) (lf 8855355989767643299894) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 122609506680892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309867) (lf 1062952876890751036) (lf 3309867) (lf 3309867))) (node (node (lf 10847144912192639614982) (lf 9298059816646293913624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 1080976069211586636) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 846764700003172360) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195235) (lf 140748628885542) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221798021) (lf 105564055535646) (lf 17181573176) (lf 13221798021)) (node (lf 12013838485) (lf 1135030259721961502) (lf 12013838485) (lf 12013838485)) (node (lf 1826967) (lf 116012436586516) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 936826797213990924) (lf 2023543) (lf 2023543))) (node (node (lf 1006739465) (lf 918839882200645667) (lf 1006739465) (lf 1006739465)) (node (lf 4362592287) (lf 927847087897952320) (lf 4362592287) (lf 4362592287)) (node (lf 141302345375905) (lf 1062972119015325738) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260675) (lf 1153051256509267982) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 864774695634059288) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 7822320312737077985344) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 1071972722542493758) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 140753327358060) (lf 3440961) (lf 3440961))) (node (node (lf 10920940888539839889416) (lf 9298167903037351002136) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 61028197556239) (lf 1135023662786642004) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194319) (lf 8781388844198808289288) (lf 16175194319) (lf 16175194319)) (node (lf 3285391) (lf 140749300908074) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677795335) (lf 107214597963816) (lf 9003074060844199149628) (lf 1677795335)) (node (lf 31339772698647) (lf 927841584031383592) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007691) (lf 14966980768) (lf 1007691) (lf 1007691)) (node (lf 17181884648) (lf 114361021595660) (lf 17181884648) (lf 17181884648))) (node (node (lf 10182981044251920580612) (lf 954873083104755784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691323553) (lf 1135019267827138636) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 122608298623038) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 114360216453156) (lf 3490065) (lf 3490065))) (node (node (lf 990895282450497676) (lf 1134990677302902808) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 17181597904) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 1044931881579905060) (lf 3342667) (lf 3342667))) (node (node (lf 103915728511117) (lf 100067101294622) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 116012436488200) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 936842190108573704) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375485) (lf 114361156108338) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 107212584583192) (lf 114362364067908) (lf 1138823)) (node (lf 12819194023) (lf 918839882200645662) (lf 12819194023) (lf 12819194023)) (node (lf 1744981) (lf 122604942196748) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 114358336552968) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033287691) (lf 105564660326464) (lf 1062977069367787624) (lf 5033287691)) (node (lf 1405154423445192728) (lf 954875276826345512) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510321749) (lf 116010289250342) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 846764700405825550) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2080563219) (lf 1008919572671742019) (lf 2080563219) (lf 2080563219)) (node (lf 46734143692805) (lf 7822284278442500816950) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 1062965522482430002) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 129754184548460) (lf 3309861) (lf 3309861))) (node (node (lf 1315073083908046852) (lf 7379562404179991855128) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634004080183119200394) (lf 1008916276150272072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 6272532570977943535624) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473755) (lf 1153049058962374692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 89620399243288) (lf 1153025970157371442) (lf 2483200005)) (node (lf 16174686381) (lf 1008918473160097822) (lf 16174686381) (lf 16174686381)) (node (lf 974931) (lf 950352989393338382) (lf 974931) (lf 974931)) (node (lf 139104664576213) (lf 936856483759947784) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11610988677) (lf 954870335600754742) (lf 11610988677) (lf 11610988677)) (node (lf 12953559213) (lf 138546921832488) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 950357389318963242) (lf 794719) (lf 794719)) (node (lf 141304224686305) (lf 8707709957593427836942) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88520954929301) (lf 123158389571680) (lf 88520954929301) (lf 88520954929301)) (node (lf 8412670170696942895236) (lf 927841587252805686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1071972722408276028) (lf 7449927719) (lf 7449927719)) (node (lf 3227961) (lf 1044939577892864062) (lf 3227961) (lf 3227961))) (node (node (lf 127005875298439) (lf 8265060162915189489688) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323533) (lf 954876379156611150) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1044923083607834632) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 1153024869840420902) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617368583) (lf 112163272884254) (lf 8707718990081450033212) (lf 2617368583)) (node (lf 16443220133) (lf 138546921832478) (lf 16443220133) (lf 16443220133)) (node (lf 1108007568218308758) (lf 122606687879206) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023667) (lf 87970325921804) (lf 2023667) (lf 2023667))) (node (node (lf 18253725704) (lf 927848738507571264) (lf 18253725704) (lf 18253725704)) (node (lf 69823350956063) (lf 1135012670757371968) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564843680) (lf 1099000916034355242) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 936842190913880084) (lf 3350935) (lf 3350935))) (node (node (lf 10403094669) (lf 954846689523646488) (lf 10403094669) (lf 10403094669)) (node (lf 12101532535098123534404) (lf 900825487046672448) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282128667113555558440) (lf 140752455188542) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 6936723459416915230756) (lf 3547567) (lf 3547567))) (node (node (lf 15772000427) (lf 1134990677437808664) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339913230) (lf 1135039055949430896) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 747672308692598792) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 936852087995072554) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4899151881) (lf 112161125400616) (lf 936856487383826494) (lf 4899151881)) (node (lf 105015642841239) (lf 1135007169977434152) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827037) (lf 1004393987374891044) (lf 1827037) (lf 1827037)) (node (lf 8389615723) (lf 140746884055052) (lf 8389615723) (lf 8389615723))) (node (node (lf 117108257235091) (lf 1008916280780783688) (lf 117108257235091) (lf 117108257235091)) (node (lf 141300197728433) (lf 1080977171810222158) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892547) (lf 14161674416) (lf 1892547) (lf 1892547)) (node (lf 3227925) (lf 96768164626470) (lf 3227925) (lf 3227925))) (node (node (lf 10551960982613777399822) (lf 900814493675225112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 936859236700815496) (lf 8855446067257749012544) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1062977070374420584) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 1044925280483213348) (lf 3359055) (lf 3359055))) (node (node (lf 130303739076749) (lf 113261241024542) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595529) (lf 1098994316682887176) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 96766150508552) (lf 132507191877809) (lf 132507191877809)) (node (lf 3473789) (lf 13960085560) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 900809545872900120) (lf 129756332163180) (lf 1204363)) (node (lf 16040583339) (lf 1080969471201902622) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632852) (lf 1004407179904008204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1098953083654176776) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 123156845821987) (lf 140753461969006) (lf 13624254603)) (node (lf 4094058539) (lf 112158642372648) (lf 4094058539) (lf 4094058539)) (node (lf 8389369941) (lf 1004406082137194534) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 936838891976294414) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893319) (lf 113258154016835) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 864791192469504054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 122608297689144) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 855781796473192498) (lf 3227943) (lf 3227943))) (node (node (lf 11611185285) (lf 8265006119719660945432) (lf 11611185285) (lf 11611185285)) (node (lf 59929625468997) (lf 8265069198701746569292) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091597) (lf 1152999579059339272) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375457) (lf 96768163774502) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 13086556190) (lf 114361826246712) (lf 10000343173)) (node (lf 1466419) (lf 1008919572671741982) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 1004407180038225934) (lf 581655) (lf 581655)) (node (lf 16980549845) (lf 1071971069651173384) (lf 16980549845) (lf 16980549845))) (node (node (lf 918828891447050372) (lf 1008913531129298998) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 139101174472877) (lf 927841590339813430) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1004406082405629994) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 1153025967741452302) (lf 17248821441) (lf 17248821441))) (node (node (lf 720660063086346376) (lf 131954482593904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4899528711) (lf 8855446061760190873654) (lf 4899528711) (lf 4899528711)) (node (lf 15638257831) (lf 140752455172156) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 114362363936836) (lf 3506491) (lf 3506491))) (node (node (lf 57727112241189) (lf 8265069170114444247064) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 9298239990318203011150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 6125057697579801018376) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342697) (lf 1044949473900167206) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355786375) (lf 123158389325854) (lf 1153029269363392572) (lf 13355786375)) (node (lf 134153036513444) (lf 112161729380392) (lf 134153036513444) (lf 134153036513444)) (node (lf 6510288969) (lf 14966718624) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 140748226920460) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 69823216672799) (lf 1008916279237279816) (lf 69823216672799) (lf 69823216672799)) (node (lf 942183) (lf 122607493316658) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 7231970434992514236436) (lf 3178765) (lf 3178765))) (node (node (lf 12684894349) (lf 83571339673624) (lf 12684894349) (lf 12684894349)) (node (lf 12101532535098123534344) (lf 8855355995265201438784) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175145161) (lf 1098994320709419076) (lf 16175145161) (lf 16175145161)) (node (lf 3260741) (lf 8781397866791225835556) (lf 3260741) (lf 3260741))) (node (node (lf 97318390292621) (lf 109955994943518) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 116010289004552) (lf 131405666967751) (lf 131405666967751)) (node (lf 202317723713644) (lf 936839991085285384) (lf 202317723713644) (lf 202317723713644)) (node (lf 3178869) (lf 8707718980185845383210) (lf 3178869) (lf 3178869)))) (node (node (node (lf 110511187370119) (lf 116561319460904) (lf 1071971073275052094) (lf 110511187370119)) (node (lf 105015642742935) (lf 954868679756480552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 122607359000612) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 936853185493450764) (lf 1007723) (lf 1007723))) (node (node (lf 1253525) (lf 1135017068199903304) (lf 1253525) (lf 1253525)) (node (lf 1153027620231151792) (lf 1080980470345105492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 129756533489772) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 1044926383753330726) (lf 3424537) (lf 3424537))) (node (node (lf 15100813465) (lf 1008900884732313624) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1080969472141819968) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1071986468652433516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539279) (lf 8560136017098110894116) (lf 3539279) (lf 3539279))) (node (node (lf 8707709974640019669132) (lf 138550008840222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 140752454746120) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 114361021562888) (lf 141303419347153) (lf 141303419347153)) (node (lf 3383707) (lf 855787295105073212) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 1098981674983522364) (lf 155659)) (node (lf 16040468651) (lf 927841584031383582) (lf 16040468651) (lf 16040468651)) (node (lf 1080987069898670280) (lf 1004393985764278284) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 7010564463514253410312) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 109961364447366) (lf 131948912074792) (lf 1044949475913433156) (lf 109961364447366)) (node (lf 1107989974220062870) (lf 918844280247222312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 116012436717604) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 140751448145932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220741) (lf 1080976073842098252) (lf 1220741) (lf 1220741)) (node (lf 565315) (lf 123156846067808) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 134155385307252) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 114360619106346) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 7379517368183718068248) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 8265069196502723313736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930637) (lf 140753462091886) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490133) (lf 1153025969217847332) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 954870333587488792) (lf 140753059053672) (lf 1089541)) (node (lf 16040583311) (lf 954873077803057182) (lf 16040583311) (lf 16040583311)) (node (lf 1098995421161226388) (lf 1098994316951322636) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329300565) (lf 8707709954294892953608) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1155085) (lf 131952938975299) (lf 1155085) (lf 1155085)) (node (lf 4228210715) (lf 1135023662652096552) (lf 4228210715) (lf 4228210715)) (node (lf 1843421) (lf 1062965521677123622) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902398014) (lf 846773496498847758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253401) (lf 116559172321364) (lf 1253401) (lf 1253401)) (node (lf 117111478853765) (lf 900819989488533558) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 1004407183125233724) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 855787294031331388) (lf 3162411) (lf 3162411))) (node (node (lf 10847144912192706764834) (lf 7600959361861928157208) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12249124496039062568972) (lf 8855446073854818779212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307497500845) (lf 765699906710355976) (lf 130307497500845) (lf 130307497500845)) (node (lf 3514795) (lf 1153019372282200102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 100066497314846) (lf 140750642249784) (lf 13221601413)) (node (lf 12685041829) (lf 1135023662652096542) (lf 12685041829) (lf 12685041829)) (node (lf 1728663) (lf 116010289102868) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 1153051256106614792) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706443) (lf 107214598553654) (lf 13892706443) (lf 13892706443)) (node (lf 16980091053) (lf 100067101884470) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1044951123436044330) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 1071971070053826574) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 83565568311320) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 1135007170112225334) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1044957721847988286) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 130855843659886) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 9298113859841822457880) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898083468) (lf 1008922873220038740) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194347) (lf 7010501413119470108680) (lf 16175194347) (lf 16175194347)) (node (lf 3342701) (lf 1153049059096592422) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13356032135) (lf 10939777054) (lf 8707908141265799938108) (lf 13356032135)) (node (lf 1499191) (lf 864791188308672552) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 122608298491966) (lf 761883) (lf 761883)) (node (lf 140753999134952) (lf 1153014972490792972) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 46730922074131) (lf 107215269642304) (lf 46730922074131) (lf 46730922074131)) (node (lf 1441187619047702584) (lf 954875282731991116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 103365904949308) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 1062963871201722388) (lf 3408145) (lf 3408145))) (node (node (lf 990879889287708812) (lf 927825091356852248) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 114912455614601) (lf 8855365002464456196160) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 130856045379694) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 96768029556772) (lf 3424585) (lf 3424585))) (node (node (lf 103915728511141) (lf 131948911853598) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 950362884595482632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 792727002032717832) (lf 132507192107217) (lf 132507192107217)) (node (lf 3449251) (lf 1062963872678117418) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 83567380250648) (lf 1062953977476120638) (lf 1204357)) (node (lf 12819243151) (lf 1135007169977434142) (lf 12819243151) (lf 12819243151)) (node (lf 1728707) (lf 122607358803980) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 846751500763332616) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2885787659) (lf 13087260712) (lf 1153049061109858372) (lf 2885787659)) (node (lf 31339772715033) (lf 1135017065582231592) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056347) (lf 140752454975524) (lf 2056347) (lf 2056347)) (node (lf 141304224768245) (lf 738678309348737038) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1237015) (lf 112163273293900) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1004406082942500914) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 104465417109566) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 8855256894083166552088) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 9298113886230101524552) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590604) (lf 8781280757807751200776) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3539287) (lf 1071971071530221604) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 1134996726496591896) (lf 1153024870645727282) (lf 1409392645)) (node (lf 1071961176731336846) (lf 109959619084318) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974937) (lf 122606285078542) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 8560145008904202862600) (lf 16980549875) (lf 16980549875))) (node (node (lf 11610988683) (lf 900827140072210486) (lf 11610988683) (lf 11610988683)) (node (lf 1548349) (lf 123153758814248) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 140752454991910) (lf 16980353229) (lf 16980353229)) (node (lf 17249050865) (lf 936846588557803534) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330573028832560988180) (lf 1135030262339436640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670172896167502018) (lf 9298077847537477845046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1044951124644003900) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 1071960076145508412) (lf 3162419) (lf 3162419))) (node (node (lf 12282290311) (lf 900803496814116888) (lf 12282290311) (lf 12282290311)) (node (lf 121510062301381) (lf 1135019264740130892) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 855771899257929736) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3228003) (lf 936852087726637094) (lf 3228003) (lf 3228003)))) (node (node (node (lf 7231862348606289805445) (lf 107215269134366) (lf 140753058463800) (lf 7231862348606289805445)) (node (lf 16443138213) (lf 123153758814238) (lf 16443138213) (lf 16443138213)) (node (lf 2023623) (lf 1062972117538930708) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 1152999579327774732) (lf 8523800691) (lf 8523800691))) (node (node (lf 149534520999944) (lf 918839888039215168) (lf 149534520999944) (lf 149534520999944)) (node (lf 8523358271) (lf 954868685662224448) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 1071972721200316458) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3285391) (lf 114359947919380) (lf 3285391) (lf 3285391))) (node (node (lf 10805797013) (lf 900803493189894168) (lf 10805797013) (lf 10805797013)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1071979319612260414) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 6272640672762163413028) (lf 3473729) (lf 3473729))) (node (node (lf 1400875) (lf 1008889887871205400) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 9298240000213807661152) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943823) (lf 1153011673687425032) (lf 16040943823) (lf 16040943823)) (node (lf 3375473) (lf 936846590436851754) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1677795333) (lf 105564055535656) (lf 1153051259596275772) (lf 1677795333)) (node (lf 65424767508519) (lf 954863182198259752) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 130856850292846) (lf 614427) (lf 614427)) (node (lf 17181868264) (lf 140749300662284) (lf 17181868264) (lf 17181868264))) (node (node (lf 1243039678253408260) (lf 954873077803057219) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 141300197744817) (lf 112161729790028) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876131) (lf 116011631509572) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1044925284241702948) (lf 3522833) (lf 3522833))) (node (node (lf 990895282853150860) (lf 83571339755544) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 128106595131529) (lf 8855392024062220468288) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 17181573215) (lf 15906726091) (lf 15906726091)) (node (lf 3375437) (lf 140749300858916) (lf 3375437) (lf 3375437))) (node (node (lf 130304812916909) (lf 105564659515422) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085573325) (lf 114358336872456) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074417) (lf 8560054936911655288840) (lf 132507192074417) (lf 132507192074417)) (node (lf 3391869) (lf 103365904662584) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 107213927677976) (lf 1062957276011003972) (lf 1204359)) (node (lf 11476983951) (lf 927847081589604382) (lf 11476983951) (lf 11476983951)) (node (lf 64327135043605) (lf 950362884863918092) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1044909887320424456) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 107215270019136) (lf 140753059315816) (lf 9597722763)) (node (lf 4228358195) (lf 1008918473160097832) (lf 4228358195) (lf 4228358195)) (node (lf 6510321741) (lf 122607359016998) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719037) (lf 855771899660582926) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2080563207) (lf 1008919579315667022) (lf 2080563207) (lf 2080563207)) (node (lf 55531042086981) (lf 8265006136212335362102) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1098994319501459506) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 130853696176238) (lf 3326245) (lf 3326245))) (node (node (lf 1315106069458231330) (lf 7527136356769936703512) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 639585917635510280) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490139) (lf 1153051257985663012) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 83571339976728) (lf 1153029268692303922) (lf 4630683653)) (node (lf 16174817457) (lf 1135019264605519902) (lf 16174817457) (lf 16174817457)) (node (lf 679959) (lf 1004396184921784334) (lf 679959) (lf 679959)) (node (lf 16980549875) (lf 1153029265873731592) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472325) (lf 1008906378532012067) (lf 13758472325) (lf 13758472325)) (node (lf 1581245) (lf 864791195556511798) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 116009885696042) (lf 778319) (lf 778319)) (node (lf 141304224686273) (lf 1153024868229808142) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 84122774184073) (lf 131949851967523) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1071979319478042684) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 1062953976402378814) (lf 3277113) (lf 3277113))) (node (node (lf 1035927981061849222) (lf 9298077831044803428376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629957) (lf 8855446074954330406990) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 1062937482117349384) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211625) (lf 936853187238281254) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9597689991) (lf 113262784528414) (lf 1153025970828460092) (lf 9597689991)) (node (lf 16443220117) (lf 100067101294632) (lf 16443220117) (lf 16443220117)) (node (lf 6510288981) (lf 116009886548010) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 846764700271607820) (lf 2023655) (lf 2023655))) (node (node (lf 18253709320) (lf 954868685058244672) (lf 18253709320) (lf 18253709320)) (node (lf 4228309023) (lf 105564660023360) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 140751649718314) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 846773496901500948) (lf 3449251) (lf 3449251))) (node (node (lf 10805747853) (lf 1008889885857398808) (lf 10805747853) (lf 10805747853)) (node (lf 12101460469257547055112) (lf 7600977398250670227520) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175145191) (lf 116012436979780) (lf 16175145191) (lf 16175145191)) (node (lf 3178821) (lf 7010510435711887654948) (lf 3178821) (lf 3178821))) (node (node (lf 129204227498123) (lf 11543052318) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644899552838074382) (lf 1004379691844468744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 6936723444023752441864) (lf 62129856946281) (lf 62129856946281)) (node (lf 3482023) (lf 8707709972986590625834) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282953) (lf 112163272884264) (lf 1153029269497610302) (lf 4899282953)) (node (lf 135802505322675) (lf 100064014286888) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810643) (lf 950352990869733412) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 936852085981806604) (lf 1024123) (lf 1024123))) (node (node (lf 1220755) (lf 1080973869248479267) (lf 1220755) (lf 1220755)) (node (lf 141300197728417) (lf 1135020367338766414) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990891) (lf 14966980784) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 91270202982438) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613777367054) (lf 918828892184739864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1044945627757707400) (lf 9298167925027583557696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1071984269629177960) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 140748494667812) (lf 3408207) (lf 3408207))) (node (node (lf 6936768500368374268044) (lf 116559775957022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 140746615840776) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347177) (lf 846773496096194568) (lf 141303419347177) (lf 141303419347177)) (node (lf 3506557) (lf 127555160834104) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 900827138058944536) (lf 130855843790958) (lf 1335435)) (node (lf 16040419471) (lf 1135012667535654942) (lf 16040419471) (lf 16040419471)) (node (lf 134704470204565) (lf 1004410478438940684) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 140746615619592) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 123156846370912) (lf 1153055660595642472) (lf 11476787339)) (node (lf 8254890035) (lf 1008919572671741992) (lf 8254890035) (lf 8254890035)) (node (lf 8389369933) (lf 1004407181648838694) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 1153011674090078222) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282175639) (lf 113262784921678) (lf 12282175639) (lf 12282175639)) (node (lf 117111747322053) (lf 7600959378354602573878) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 116011630624824) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 114361155977266) (lf 3260711) (lf 3260711))) (node (node (lf 15369347237) (lf 8855301930079440338968) (lf 15369347237) (lf 15369347237)) (node (lf 51132458639373) (lf 927853681880711244) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091565) (lf 666607515399782408) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408225) (lf 846773498109460518) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 11543011358) (lf 1062952873400696888) (lf 11074084997)) (node (lf 11289920813158002606098) (lf 1135020364117164062) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974871) (lf 1062972117136277518) (lf 974871) (lf 974871)) (node (lf 2072821) (lf 1098992667415445512) (lf 2072821) (lf 2072821))) (node (node (lf 1171471) (lf 1080963977066709046) (lf 1171471) (lf 1171471)) (node (lf 16980123837) (lf 954863188104085558) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 950363986388828202) (lf 1827023) (lf 1827023)) (node (lf 1157563658807279808) (lf 936856484162600974) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 87971199107220) (lf 138546921832483) (lf 87971199107220) (lf 87971199107220)) (node (lf 13893181639) (lf 9298167919530025418806) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 114361960652862) (lf 16577847527) (lf 16577847527)) (node (lf 3195197) (lf 1062957274937262148) (lf 3195197) (lf 3195197))) (node (node (lf 31338833174537) (lf 9298086838244058185752) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117504253868195217548) (lf 1080977168723214414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291535) (lf 6272631650169745866760) (lf 69826438291535) (lf 69826438291535)) (node (lf 3178861) (lf 1062963872409681958) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134610055) (lf 131952334995486) (lf 1044949475376562236) (lf 10134610055)) (node (lf 134153036513428) (lf 116559775957032) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510288921) (lf 14966587448) (lf 6510288921) (lf 6510288921)) (node (lf 17249001717) (lf 936838891842076684) (lf 17249001717) (lf 17249001717))) (node (node (lf 12013707411) (lf 1080969474624847936) (lf 12013707411) (lf 12013707411)) (node (lf 12953575607) (lf 1080973873275338824) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 14161412152) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 8707709960891962720276) (lf 3244301) (lf 3244301))) (node (node (lf 14832377997) (lf 94568200863768) (lf 14832377997) (lf 14832377997)) (node (lf 12101532535098123517960) (lf 9298077853035035983936) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1080992019110461640) (lf 140751649931332) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293509) (lf 1153012775078117412) (lf 3293509) (lf 3293509))) (node (node (lf 130304007577771) (lf 112155286634526) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 122607358771208) (lf 114912858267791) (lf 114912858267791)) (node (lf 202317723713640) (lf 8560036922513145774088) (lf 202317723713640) (lf 202317723713640)) (node (lf 3195253) (lf 1153025969620500522) (lf 3195253) (lf 3195253)))) (node (node (node (lf 110511187370117) (lf 123156241842216) (lf 140751448555582) (lf 110511187370117)) (node (lf 855784546461073558) (lf 1008911876090232872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827019) (lf 122606552809508) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 1153025967607234572) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295441557) (lf 1135017070347386952) (lf 14295441557) (lf 14295441557)) (node (lf 1153027620231151776) (lf 1135023665873649748) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1597603) (lf 129757338796140) (lf 1597603) (lf 1597603)) (node (lf 3473689) (lf 96768433061930) (lf 3473689) (lf 3473689))) (node (node (lf 15101075617) (lf 1080958478770372632) (lf 15101075617) (lf 15101075617)) (node (lf 5302231115) (lf 1135012667670364224) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1099008066416705644) (lf 1941613) (lf 1941613)) (node (lf 3375445) (lf 8707709969688055742500) (lf 3375445) (lf 3375445))) (node (node (lf 8707709976289488437388) (lf 11543756830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353737) (lf 1004380791624548364) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 1044931879700856840) (lf 141303419347121) (lf 141303419347121)) (node (lf 3408255) (lf 882808892869345340) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p34720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc3e68712a24338541368dc90306447e0ef81dd1c763634288803103361c343f487190f8f09b46e482010406377471681b90f8d4476889870c8ebf1e6c3af51038d961c321ddc18303350eb61d683bb09211b0e2b3808f0d86440a88dc5670b1d44661a18024a22f0c1c20b831aa22b005c1224da1806236840b08d8c866f14841368dc9004e00e401a80311c6a36846c6830b083e0cda888c1830a2a065a393ce3d0a6a15a439351058baa16aa881c70d04da37240188e2d0306066c2888e3b1bfa07bc880c2991c45437e28d855e97df178c2af4bed8306142c0cd4beb80ce06da3f1c04b21bd1b5636a87e28f731f943dc4727830e1c6439381a90006074252ec2991c591f8617182e08fbf1cac2e290ee8d831b0400446c58d8a00220d3c185034e06a413880551c5a086c6cd47c7830a09ac0d381a50a6a015471e821f1b351f06185833787720cda18ec3070a26105c18e472f8fd21cba3d9c48b07851cc639887e50e551a6e34d847b0d451e2e03184548e3b0c2c19b46f38a6e157a36cc75d0daf1f343f0426d84da37f2361c6c30e4e0742367c6d50f8d1b2e3f487188d8f1efc2c64615872e02b2309c5e51c811716365871c8b67139436a87b2898716ac214c56d0ade12420dac501004a06d428080250cba048c14343c78e361fac394426d84da2974136834d05320a9470482471c450d361008dec84db09b471f83c7085238b41368e3f052e0d32214c26d1c7e095471182031bda093c88143c784aa388a1a6c24f1c1109b66ee83c71b42441470a818b0c4616cc1358e2d04da38e428f90fb034238d40228417222e17ec72082ef047509be88986dc84db441430a8e091c2a09ac71682471c46061429981c104da1a143438e3b1c8214942ff85ad0ac215c46f6820f1b36024c877871b0d8e1ca40e8426d9c2a07042998507078e3684379855506961f0431687dd0d861c6470a8507078e36840e085330de615541a587c10c5a1f84367875d0aa209bc136826b0c461f7c1a8834d1c690d46185804d0a560cca1a6c3c71b420d2c3e091051c2a0704283862317de2fac5f68307062200dc1a8834d063a11043c5878d0db21b5c3ce8779100210a42e28e3b073a130c57f8e410d622bea2e2c7c90f5617542998507030a2fbc29285af0ac215ac2b884e51c7a37b430990ef0d4e17141bf83d08fbf0f1c6d083970fbe38d4183803706391f7e1e38bed06160134295875706691f0620a84171c6a1cfe185804d0a560cd2379c5070c2a38241e38da10f6a1edc36186c70e321bcc39f87c10fbe18b43148415082e137c71a830b009a14ac19b8397048e44042c78e3aa203388c1dc8d8d056600bc70a81c10a66061414680eb000a06a22d9c5b31bb91d5e25484248b670f1c6d091051c2a43ec71a83070a2600dc20b85b31c7214cc0e091010c5a1a1488887190d861d5c3da831d0aa20e5c2ea85870b6238ea888ce15038214cc887c185034d44060e08533030a1f743618719034d16ce1e38da1220a43ec71a84170a26185470486230316147c0d0800d008a091c6c6910f222e444488a8ded0d0a023c2d983972201445e6c68e3517da38ec1e083a115ce10a62568428a22b441487d8e35078e368420b851f0c2a38240c58247034201146c6910f001a144c0c291111bda023c88083970b5e158431681d10fba444e3f48726a22315c40ec510f9c46363471a86230bf6181471d83c10d0e0e845768ae7095a1a8a30ac185078e36848828e1501b61854134823f0e5e1b0c3ee90fb1c6a144c20b862a878f44140c58049078e38ec29281a094bb082471643c7878e36340ab8db2878f0f1c6f68049220a43ec053857f220a062c71a83c1074229740d051078cb219aa52ed1051c2a147c71c8a5d038208046ee43c7a20e094c71143c1878e11e41e0510ba1ba05b2882d1051c6a14ac0f58e3b03ce388c0f48d8d03b637b40ce9107053a38241278e3f0a1a38fc3438da1005e023c2b38bed221644362c780ad0f8a1b863cd86e0a2170c2c1cb8337221312b42125107849a440a882c1e91b1a076c6f6808f03d638ec0f38e230a1e0e848809103853a3822880c033060e09341278da11c7e105c056831d21ff1b7c3adc7e50eb543f604780aca1f7062c026852b034143e63e190f78fca1c4287ac511006a066a879c6dd01591ebe36587af09c943c625084d08b6316c427485b2a1df061c02a81a8a1db1b94875c7fd0e0143a622087050fce1e32851d04d20ca0b9483f509fa146427a852c0530a6606a2851d0a30bae4292873c2c1033a041c13250e5897a438e2068454a19f12f435c84d299e312fc8674c1d99e233bc22a4c1b9836307422a50e18ae6174a86fc30b083e149c19b45738aea15cc24850dd8296053401250db8f3e43663f88780a1af2cf42c38b3ea1ab0e441f550d3820a050221cc43f08721a9a868c4bf067e0e241f683e4a19f0cfc1f450cd867e12f41f983e4a19712f41fc84a3099d43261c483bca18f374c6fa81c11bfd431609890c38e021ff437c50c18976052433c8175217f1a9c85ec7090f4e201285dc5670b15168e29885690b85164e2c985a30a0142e62ca85a50a0142de25a8457092a131a85ac497099142ce08c8172a163125c1d250af896a117c26550ad892e42ae25a90a988be130a04cc099013a1242853c1830331) (ReplayFast.packedGroup 6 0x45ca8e7c74905d545f620684ab22f9431e7d181cb218d3776166811105ce377489c51cda2761d2a8a6c2db217f12e485f410d8972453207cc10d01f1472e35b823705f947261c4849093af12d424c867313ad0a0616d8f3a84ff09fc2298280a17f42fc0b951c781fe447a52dc67914b547163258424a387161c79b51c182e646fe6ee82eaa33b464c174519b8bae1a228cbd0dd02cd1cee3f8873aa2ff102c1898418a2a312b48a85109881a4422890c471229d372625e83ff099d1d4e3aa875294cb03f4531c4b3058a05a2530c8030ef71f5c3bd4a5f80ea04c252cc4bb05ba466a4ebc6a722b6131a384c70914c244dc52c8a6513ae0b548ce86b114c61fbe33982b114b637241744709a33a29943f787090d66298c339849922fe1e743fe89d714b70b6c8cb495f89820602384c70912bd295e29e855e8e13296453287ef0e12295c32c866b13ae0b54260919d14be298c35f86730932157452d845d029244b252fc7ef0966448422b8a5f237b10348be51bb80ea069a384ca5914ca0b4c38489d692bf257c22f912193ae296453282d5224146de04c8024a243299425c8679029244843fe879d0995469607e911ea33b1fbc8db89d7233a44dc53091a514c946e633f869ca33b1fbc52c86690cb2295c8ce89d6a36f46cc52b51b581fa04fa8d9c6590cd146c6339914ea35f128c1fe84cea35b1cdc27287cd0f6146ae21e812ca35301d409651a78972194c16c86a6a33719cc8cd90b2898b11742625173895610923d2c5b504591c063a487510ffa1e9c38087a522e605ca385c7550e15469616e8708a347123c34e51a18f421bf63f386fca32b195c32a85008e13299425c87ef232a453c3fd88050ffa1e9c3ce870922fe119c859519f894e463a8ceca650cf2462c8cdd0bd229d46662bf85bb0bb903e607c8024a32f0524890519594ca12e43f7847108ca42cc8a0917ea2970b4c8a59154a32737243fd5191822205cc8549141a2821c028b1c70922c60ba23abc40d0ead463e2068424a31b0c7c210517f896a42dc2638a5f08be1034256917ea317046489c5189896a1e742645187881a10828c2c4b323070b1434e51818f4e1e928bfc95f22fb03fc212517b822244e2044c34308a9021e043800b011145e6252869ca2ef42bc3ce87fd0e0244e28b8d1390e021ff43a4917097df14dc28c8beea2eb16d42ef51738862131a3f7c7ef14c945c615882e8a2df151c336516d80ea0d5a8b5c6330c861402899c67705621a2a3f7c7ef226544b625c912ca2831ff43ce5121897244823f7c64514be127431187ef14b244dc530845713ae19e425c82db029244b6263879d0ffa448638087fb22411fbe24e82cf0562368489691410fdd452625c9148a2d300fc0d0516782fa129c0b451658f4a458e3d387509bdb12f40be8deca2c31574336515f823604740125137897a44da8aec673216e453c8adc79d22b31ff43fd5157895e167434f51558972194c16986a6a2a703f40b4515181fe05a28a7c4b90ca60b74353513782fe44da8a6c6a722971fec3fe874905cd452624c8da1225a1fbc21787f10f3e131a8a3c65305a644b28a2c0fb01e200928a1c4bd1bd945063f8843f0e0644e44eb513f897a129c269513d867e0de289dc7f10fdd44e625d82cd029205ca89bc4a70d7a134a89ac35f0f031e043f88764a26718fc53147838fce1e0a898c40b08ae1074897d0db216d44b625c86731b421a9c895c7ef0fe21ffa894c7810fe21bea890c173087e1a9a88fc11f027d445633b868aa1e3031406a4e3f8c5e18ec2804e098f4e1c226f6c4a50d62134a6eec7011b931ff43a44da18ce61a2a6c6c4bd21e12fae3228668833300e40cc47c7895a108a393c4a9063e108a38cc5430a821152388c18d0a862faa1a6c1d50a010cde28c85ae834f37f40d38e2d033638241a687eb0e1e0a946f682011bba38541368dc903720cda1a6c71b1c2a069c716819b1c121f1c1528dec834f37f41a6826d1b92060c0d38ddd042a088c1108ded1c7a366c880872b0fca1c4419b41a7834e37b41368dc9066e1ca43868d9b0fd2089c39341a78336382410e8e3d0a6a069c6d087188337066c6fe4a5d80860092361c571013607940ec419b8336080c6f686c304da3724104820f1c7e3772361c19b069b38541368dc9037208246ee42f58ada0eb20cdce2d14ba066c7118d8d0699066e70a826d1b9206e46ee81c71c7214f413d86c3033638ec2fd824b0cd20bd411d427b8322187413d9115036d29767168a5d1bda0a6471186c31b660bcc52c82cf14c936863f4870d066d36366d982f91c81297619b870d0fd21c6452e434d9c2a1b0c172826d1b9229640dc8299069a37720cdc26d1b92144470a8183037237741058d9b040237b42b3809303a21cac3f28711033643d46d04a5d8f8e3852361c6c31c2a09b46e4818314ba447c6f64a5d9c2a09b46e48a5d1b1a377252ece2304122972880c56922490cde1368dc903060cda361d1011bba44846f682090d8544068908ded1c2a09b46e48d8d837236341078e3f9b361ca602a81830e5206a426b84db032e4474892472983061c6438d87e90fd61c34394819709b244926c6ce2d0d86440219bc197222206542888e3f066e38ea361c26d1b92060c0f781ed1c761b0c6c6512780be11523a1c7cd0e85449604981d0a247)) (q (ReplayFast.packedGroup 6 0xf4041478186be1e0420c52478242491a936c0b124d94a160a48170a5071c143bc87b0a4c71614344514f85ba498c8a752818f3a49fe875927d85b649ee0a4920ea4f345cc31e80e5230e04b4188843d06ad49de31f866aa4eb15fc2ee5273858a1a828e8d1d1240a1a72938c45108a60dcc335926f8a4e1c72936c38d077d49ae19d83d08f6f15443c687b6a4d34874344526780820cc2932c6770d111f2609187c8a4c720147048176a4c31ae4267525f8d62133a92ec71d0a46149c350525b8cf21a9286dd0db083149663ce90eb02e1495e8ad84c6a4ab0c4c20d83a30ee61e12929c41b21b21e7c26352518f1e20128cbc4a7232d493e33986a6a49b161c2ee524b85ae05ca924c5470cd5491e12080e2a48b149c19952438b6a49061c483e2a47f129c268523d8cf20b5c85f523b86fe0f4291cc46f07a148de28590a6a46b066c136825ca46314741995227a25204b21e6c3cd0e8d489636086f0a42304c437e87a1047d44c6875879d047d44961bf83cea1eb029c1d250c186fa15fc1e150a58b760f3a19ec08d067a429285ac51d065d429636486de8ffb0cfc1b947f1851e48923f5c6230d111fa601e804108451f9e09187e580ba11523ebc4a1099d1f36311857f0d111f2609080248f7b0e8c1e791df0edd1ec625b92268843103421047ad896a42d2380c4b50e011eae24a91308f4f0b6c86041998a2e06623cdc18522491e4e0e190a48997060c87a4175897605d20d2c185034908fe25a84ca8313062411f41a9830a06a20d6c185035907460c381d086330c1c18c431b860e0c6a0cbc183032d0f4625b83d0883b102c20e441988161062264c4b509911a9e25c86a682f312ec0bc4171897605c20bbc4bb02ed1aa625c86a88d4b12e435246ad89721ab21ebc4b707ad0f5625b83d4879f12dc1e743d3896e0f4a0cac18303291e3e3d3878e8ddb1e9c37646c98fca1b2237ac7e50de91cd63f287348f1b1fac3c946c58fd61b123acc7eb0eb11c3e3f5870e8ee71f5c3b946eb8fae1baa392c7d70e491dae3f3876a8edb1fc43b647718fe21dc23a3c7fd0f191ce63fe87388da71d1c36947998e8e1ef23b0c7470ec10e1e3cd83868db71e6c36d47378f9a1cda37bc7cd0ded1e563f487948d831fa436047978fd21f22272c7b109c91e563d584e48f271eb427244738f3211ca3c8c79508e51e3e3cb84728f1b1e44239476d8f2611ca220c78f08811dae3c68440870f1dac1c347698ed20e1a369c76d070d002636980088d9b1b3400446c98d9200228a6c679029245328f0c533035706140d544c5896a13128c6c11902e712ec0b9516989524632355c4b90d5544060be91a48f8f10343e3427b8a8209ea18ec037063943560c3910097f712fc86a432f86160cba19ac30b06691886208862081c7104c07141a1831606820dbc18d036d134e25e84d289a312f426844cf897a133a211c40d0845109e2068426872b0c3c1ca433186160cc2199c30b06650f9625f83e486930c341a441d9831e07621f3c4bf07cd0f8e25f83e287d312fc1f443eb897e0faa122c19104892b4608f81428d87063c3614973804a451408d813c8eeb296c25384bd12e61c2456886b9235e37242678acb1592021c1fb89ef00e62fec566833b06fe03141e887750ffa2b4e37280d495a3129c11d8ad112e61c2403984bd23c2133c7018ffb06e20a3c918866c95a31c244b9807304762b440438da9099a37f2568c6b115aa2b4c11d8ad1242a4842568c70912e601cc11d84bd112a13345688ab71fea109456786591bfa33d48b4866506d20dbc8108455202a105c09191db1db145a6335901b0c86071c8b48f6a95a30a3c7fa4a5b95a2109456790b70f3a1ff456b8a5b13dd48ce05380d6a463196455b435b8a8e0d6a917c4b30c7e0b14334866f0d3a195c2ad9204884b12b4206810b084948b61218500a4570c4c1ab522980e61c22913c17108de0f42212c6450849489608990a988be12d409891a12151488e1c483c28d471abc259863f058a474434e86a32409488601d8080a38b12b4206810b23891a8e2cc86490d45487e25f833f08a94876311866aa43704fc0a2845300d619ac2a3835ea4330da422a5217882e341290ac4bd09460fe426844d5897a1ae41ff84d48eab1d543fb51af897a46ba909c51f0abd484656585b10b0e3c52263c4b5098d483e25d811102e5483637e8130a417464c1755209a3fa2b0a903c74905d14816340867f0a01480e23e9201891e1a823b3c7e70ecd47fe23081308d6b129435a47fb8ffa12e43fd86a6a3fb19648fdc63f0cd1469e33c91a6a3f30b6c896d12d23ef10c421790bea3eb196433651f38c7e19ba20dc40b08351086210918d064a16ba8f8c0771c05470625d91c0a3df0cec1ae51ed85160baa8f5c66d0a7611528f4c31306a91e1e12e878704bd1b46004879b0da1464625d9190a2fb192c8be51e7822204ba859c4bb05ba42ca8f2c1cb1b9d478e20580e508391e1e02481a08eab1e9c3c346ef8eaa1bba8f0c709010e04cc7014de38dfa1ba26e6ce431b9a06f46f151df8ffa1dd28eec63f0d39476e01e8080a3b314dc2e9413380e601dc4ba412b826610c409546b58d6a37228ebd1590f9d475637e874ca2e710348b9518d881a4632393c40d0e4d1f563eb87d4a3a7114c33451d18cae155c33351738c7a) (q (ReplayFast.packedGroup 6 0x49f408891df21d6102c5718b0d115622a403a87b1029219dc09691f902e21d1c34480e901ce499406080c30b024b2a44ed0af0f3a45647f990af0f3a43ac08882f5202d1d163a087450e6a1b8444e51f98c4649248d5489da50a0a4a095c12b065a2274451889f0d6648ba8cbc1112167194c91e50a9900242ca44ec12b113a3fe64bd8af193062524573c495159f052416d867922592276196863f215e1e8c3ea82bf0d6619bc95c869a8f0b14842b5850082570cb4095897b13ee044457d90af0f3e44ec3ce90eb15fe12643c2867702921a240b88587017e031457390d115e11e1615b8afb215e1e8c3ea8aff1ff20adc4fb8afb215e1e8c3ea8aff05f21e148cb8abe8f0b1e748ac91b1160104ae0958981160a42dc3ce90eb13fa49f4586412b893a04ac4be878512911e1e4a4849d0f0b05244c1867323f116163ce90eb25790bde08c90b70f3a0bd68758149249504ae1968acb02560bdc4fc82f50f0e48a424e8111244e03a43c28419160e22742c2927f0f9d1e1e19682f513f20be41788786914300344504787960e22743c38708914312c4058910a8f0f044424e8073244e03a40738786913b49fc372478780e6228444e85d501aa02fc06080c501861b2457986df21a24a142d8858705b6403a3c2c7850f061bac3f990a901a90bd64fc82b7113e228c2ea86230cb219ac33487090ab2156c17c82f100e61e1c583824305b614046768df91ffa33ac1b8836f0d0e0bd42d8900e85ef04ac24e8acb216e1e7c3d487a321b21bbc3ea82f7159e106420e80370b0b0d2c32c866d0b0a4ac2567c62323650bde0958acb159e0cb417c82f7216e1e8c3ea87a90dde1e7c89d90d9093a0d2c8cb89ff0832107433980370d1216162c3858506321d843718709250b01cc06a80d7011a02b2567c32d05f20bdc0958acb159d43ce36090f2959f42dc3d187d50f521bbc3cf913b21b21e74875849d232e107493e926515de2b3c09480d5017e03148688af8a32f1964311866b0e124ac403986871bee0dc4800412b959604ac56089f90e120a3c08991970e0a1bf49148130a32f49f4583412b893a04ac4f687f1a5a21fc2095c12b065a0adc08890b70f461f543cf913b0f3a43ac24e8ff90fe24b449328abb232e4a12968c28f0e111fc63f887089ff3188c33792b10e121a1c039906506e238a2095c32d05f20bc40958ac1022627e47fc8b06a153499405f80c515d243445794ff98baa19cc16e914f017e031457990d10b622ba42c3900e825742dc3ce90eb02563fe48548708a4a3033c0b880a7028e05b28cbc0bf018a434455e50a9851e27b480bd27d158d1fc603990a90fe204444f64ff9865a0be4567c49d159e1c227f9c9ff15af469c4f64acf80e633847fa8cdf1ff237d485483670cbe043c22a412ba16e1ea437787a10dfa0cb45658acf02552b560628170959f188c17c82f70baa1c24147807301aa02fc4f68111018a04b455e80e5082e434413285b1157643ec2c39016825742dc3d086fd05f21c240398ff51bea04ac1b684171fe50bd61c584b1077e0ef40a882f4959b0b7c17e4acb959625ec22f8afa9597116c22b897c94b701cc3f849ef8776225e3b087168eeb148c199432d8eea27bc07f832d13de296c3ba92f90942108c8c78527112b225419987e90289225625084231b1a0db40a2432d912e22543ba8a5b25f227bc2508d8d08460ecc1969197023a04fa4f7c9ef25f2450c52d4ab7823248f24f7cab713dd2b26062926a956f2b5456792fd1596126c20592f90eea296c25391010292134455b92d108b22b241f98acd15ae0dfc92852d1a5f21dd452d84a709a2440455b849b26022b341f98ac906264be456b91b10ffe200486c876725a14c061bf849b08161dd452d910102922adc9288ad6a5ff19dc3a35251897619cc92891b0a5fb4be452d9143159e2b5497c8a5b242a2b243ba84a309a20fbc566833b096e11642059101156e27bc56b81192362194c3b58800a5f70c441e252f994b605f43ba52f7a1d6477c960d2c102e14bd6293832ea5e7460426352f1823a02123fcc6ef0ff14bbe19f83e2a5db460426452eb823a0502974c6550c414b9e0238330a5cb114c09f52e3891a0f0a970c0c502e94b7e19d9124a5bb125422b831324a54b6e19a852307854b6625890dd02d11ec619d87b0a5434a8435050c987e24322363c7950d8d4b5e2b28746a5ab16d494d52d3a282131a968c7750836486e20c80e50c46486a967c45102814b36329924ea5971b4c0045175817e45d41f552c987120faa963c52b0e394b1608d813ea5871dec3d152c1887a0f4295fc0fd02894af616b8149231925ce08e8972a577046c12252658b0e499295cc57f25614ade2dd92b587aa0f4c21e846f02e14ace19f8404a563151c2f051358626126c89a841aa55f16d435252ad808e0cca955c4190eab1d5434452838dfa4a0a954c4a702d54a9e25390cea54b0cec06292a52505489e913841ca54b1d9c1ae51ab86be0d7420b91aaa54710f409852a189160f1294fc041010548f60a4923c8f6303143d8529d8ef61c1a044c05f0111478e31191e2a53719cc3525299817e033a94bc44f0cd94a561de804706694a4e23783a4a5230e2c280528f8cb6090c310528d88da1a92945c6f9224343ac8ac90b3a24242ca92fc4a524bd4a2685e86a6a50f) (ReplayFast.packedGroup 6 0x1e9e5ef8cff19d212042268475049a093c62486a11a0e33840a0868726c5109e0f9935922621e9c2135131897e278406986e50dd6477c3d184c9047e118c8985363825225b2898c42d07a1343e33686690aae45aa3d3c14905b605d4875879d26c61e9a213c149089a44c453b84270f3a1ea487586ef02ea05c40678299054a04440358d0f12de09340a04427897a2abc85b8aa9047e117c4b78645084d44c625e8aaf0292113416b92bd0e0e43ac375879d019e01ac85b8aa92262117c869896ea26312f455784bf22622a8a9b1c42f047d4b4e93e849725a54d860628a6ca6bf194c22b89d69afb35f46a5535d81fa0502391c7990e454d6e02b80caa6b34d5c65981e918154d5e0ed81e1181d4d562418475058205a2612c449089611346078c250422306a35bc9e70d6e27a26becd7d044632a29a9c03103294d4688e81d0a69f338467d81c718f94d360e48df4a697097420f825aa69300ac85350f98a224d1c87c858ca61714c4285930b268f00c4853534586da0d429a1c17b02c94d0635991faa26303148988174a67f15ac2d5413780b204dc943533d895618f48c345c98b920d141f1533b8b6a0faa7d5c36f0a3a010419a4427820a1d5c7d58426a67305f426a53378a321484333533588ba4c4a999c45d047d4cc6216843d098e45040b952c3896202ec0b643cf8b764cbc352842f0876131c96183cea65f200c402877b23020f3c21684c69f57196408f866b02823d6e020851d06de0cca6efc0ff0845372e6ef8f751eb606fc6e54ddf9f5606e40e28dde9f57385c0dd8faaa63f1f543d14efd8a46149c34d4dd39dfa07240de8dd29dfb4c7c6e04eef9b6a3bf40dd8eeea65b099406f8244a6570ed420253298a4a0682993d0f707754c9614e8fde916b22d495e8858a6471bbc3d453218316063c7b2531f83863d4298ec4a109a54c6e23184c6a633125c2635317809201342115315895a461a2c2c585098d4c4e24c84c6a62311b41e7530f87220092986c56f072905be0218047084505960b2847d02dd4c2e2a987990e2d4c2633c90b2a60f3c24786829d1dfd4c162288376a6070cf48c65301816a009297ec89706314be61f08404a14b0dfc19d90a4a5a3161c33b868ca597052c1ca84908f1f1e3c3fb52b9a1ee1b7a958c59f03fd4a1606e8124a503012c38e52658a7614e422a523da47a0f9292ac4950839492e22b845b08b226aa91ec22707c548a61f683bea16742cc26352098626106a8fcc32702121f1a578caf106e5472e324869aa337444c0e8515d8b3a4322895d12b0d4d430e32c8ff8a1671fec3ce5017895e16741de4acba4fa27ca55fc55d06e525ee86192bc913f44ec38145b388b2495217ac39b0e8d04ce04f8024801316cc036800882570cb40bf812b065a0bd409982bf113e0b7c8e5489f8d66099c9044133959604cc44f8b0311461a8a099c13312f625244b88ff3130504ce09989f7157e465c5804ff3a16e1616890879c8267161409989fa8b0b04cc2c24af380b64882099c6b3057e18fc337869b0aba17e43848087026648d22c2cb0b0b0a49f2578c0410e392b16187849085eb0bd4455c97b15e225f23a2c07701a91616875879d0e890bd61968acb025622ac17a8585158a27ea2c2c58515fe2bec5808add89322b3a2c2c32d02562b2c45582f50b0a2c0c15b832d0d7608dc56645858b0a2b1635d87f1846e0b7c45447878f521bbc06a4585892a2bca17ac2f513f227dc4f684950fe10bd6562811105ea2b0456e8b0700ea49f438286fd0b090bd608884950f0e13143ce82f5159e2b1a455c32d025622ac32c8ff915fa2c0c7f989fa9ff31aec8b04ff38cb212547f9916115e53fce35d8af3959e2c2a455cacb115627e44fe89ed13fe194c16c89d691572b2c4558ac595fe2bec55f8b010ca60b744eb48ab822212ec1968acb0256102c4558b03160a2b0458386bb0aba1274339865305ba4584337927d0292113c31187030e0a382486c876d0ed6201420c86ad06220f2c1b983f515e522ae09588ab0aba0cb435d849502221d148b0866f0f3a1e7c3d4844f0c46436489d86ef08320c441bb837300d60fd41fd82f5158a2b1c55e8abb0ce6031434483a1019d22ae5858b0922ba2b0a454c2b705f91d1624a84c68b0b4b44098433da28242da095c32d02fe2b2c095833d0b0a25f457d8add13f222741968b07022201d415f86850d6649f40a482db0cf21c0c38287070e761d9c37e86eb025a04c407280e90c7e097c337823d0a8e0aa41af8745056522764fc811121662c1a2c2cff9159616144fb8b01250208fa2c2c32d02560cf42c286b3057e099c3428acb216e1e843d487670dde227403a8709010e153470f8e2906be0acc18a874586261d1244ec79d21d622a44f84585959622744bd8971092a131c2c28948867b0cf4565897d15f62c140958add00ea27e458386730222127493e814905b61c0c3828e09217e44ec3b386fd100a10ec09686a906ae0d7420b919a915349f4571478793e22ae4570915d15c50cf60958acb067a25ec3c38980908306bc012433d913a0cf44fb8b01107f4a04857433d892a42dc3cf87a10f5243643b386fd0dde22a441f884113e2196403a91f9083a106407480e706261c2403a854d250a0d7406a833d01ad22a685b879f0f421bf43b3913b0f3a43ac24a84b50cb2)))) (q (q (ReplayFast.packedGroup 6 0x33a46768ce119f60b840e08c97196708541399131196506ce27a81b300494d5e02d8080a6ab016c02b822aa6030b0461b8d7d05920b04241844b089a11d48cd8287050606340d7824126aa4d5c0b680b526014d5e126810702ae00940e981f6a6ab0b04241847526aa05ac0839301815e0092420c1d31081466e47382db109d35fe0628c2e9afb30c46be82d905ae28826becc3114020b6c58e4d5b8e5614d46a8c0550b8a06b26a5d0d50e5643dc2654d3784e60982699d0d5223a0eea68ccce118fa06e464b47318e620622681c53d19a3016c0db4ca98ace074264fc1e102d9327601883ba990334f417c8c6285df0bb41778c7298f315a48cd4c4f889611341434c41992e2f7c0dd8c7c9847355417c8c669803158c2c64bf1897a060235bc03d0109065661182330d6e06546008bf119d930fe9b3808098030b04611823319d106561608c23032a30041788c62980306541608d3c832b065405382c1184608cc35b81f71802120c23a816b02da0bc41268d189803308c35b829d19b20bc462c46b79882308c11981950d6e31f46768c0126a51ade62081d303aa0b046118233032a06740cf81e30d6e162e2c58d0a8d6f029c241847505fa1adc61f824d02d930fe053844b097a11341418c3f189e31e455782f714ed31e66a58d270906120425e847502da09643508d510d0e2b9c5564c4f94de2adc5544c3f814e120c23a810b02d92ade3298ab68d6f34740c784bf097a27944f089eb107a30fc4ec91a7100a460485b89e3189234441348c9f0432353c2dd84c909321ada624c475049a093c8c74c3f8896113461f4c4183a607541608c23046606540538c49188207fa624c2c903aa063c225844d189e27ac41e82d918922762627c2c903aa063c225844d05ae0b6c4478a7718930a0c14382430362140429085190cd531060c7819d033e0b24225844d188227ac41e82d9187e2762620c2c90896113416b82db111e29dc61fc2830482090c0da4c3ba2062ffa61bcce905ca3382619cc2918cd308e1608195014e30a46114c31859e0b2c1668a109853120c23a816d184b12f407e81809847065416084750906029c0b54c1f8036140260ecc1d13b60b6c5424c1d859a0b3c4f54c1988961134170822105093056029936a98270b841048284832b0b040ca4c0f81260742605c0530355301e24084bd08ea1afc31f86a0980b12fc9b14bd786e2101a213c56903a107b62988552832b1124225844d084e06540f681dd0406306a0f6c1ed032a2f5c3869113084e30146058c070e52303c61e82131a9d303e108820f1881301e60381f2981733041088cd0980f024c0e88567184a07c46be4c0597ae1c3488986cb180a15a486a81d100064dac0f9c1f3041e082461941f3987a082c64f4195884e07b40f98c0f19da301c0fc8cb3032a1c3436591131816340c1118227192e1ca461c4c0b8ad243540e88c39000608849b58c96980f109c6768c0f03da079467f8511032e300638686cb0436085410e8c39192e340c5ffc05526d5162e1788c5c884f07b4213858b03ba2f5c38686cb180208041028c0717fe01540d24c0183ba0804603826b1829162e21381ed181e079467f8511032e1c34365858b192e30041358ce09803443c0d2853500aa340c10f8c388b8312fc600458b83ca33fc28881970e1a1c5c36787970136063c10c82171a0630e42c585c09803300452082d9140d300625f82db05ae2cd22e0c5c119d212fc14b8cdd0482300416d80c51545300641e93008b83158c0db852f0a7a33ec2eb85c105b20b6c4ec458b99fe158c67484bf090211d400b81af052e3374122861b1a0e1a84343858b156a16ec5504427884e33a45f8c299196506560c18449089611340cc81952222307401a8d0707721f8c624442783da302c2134bd7830606640ca8197005600d428585150a22308c5f881f1183e2f5c6008c131851302e6028c0b0e1a065c288829918312fc65f88c4f1afe356c609c41f1f55302e2b486cb2226435414c81d11876000c105936b1939301611a8233097e12f460581f1199a14442b181970e2e1b3c602858f072e10146624c05897a1a1435f8cd8884f07b46098c31180a332428581970e1a1b2c1098c37041a109c6494c05987e02fc394820d180a07c46034c05980a159c6544c3f98f232041098c3e990307c41098bfe984735d40f88c22983334cc0f88c1898f315fc2b3820d04263012609c1ed182630c666882991a6d304e25f85370bc617bc2e9820d042615846028ccd192630dc2888055032e1c3436581a504d632e2602cc05053230ea602c0930e520744654872b0a2243dc0cb41ed83e630146098c791862323463e81ed04224d5c64045e38a6e12fc2b585e30ba530c663c8c31190631f40f68299190130c663c8c7d041230c429a8c74a6d714d40d453698baa4cfa9b3c0fd02f64d529b2c5970a014d6604b80caa6af0a646414c31841208441078c75191a30c487783c721a9304e0f98c0503ba31f23d3c34b0801109e02a8533035107ce9ab82c103e61e9c12684268f4f120c23a816c884f3064605829d182507ce0fa81f303d24d64674842726ca1e9c8985365897a279425f8a9f018a30e49b1c09726b5109e0fa81e919fe07cc6749359097e120423a842726c6093c3508d070d0e27a40628aa0a6c733a4898c29d19b9) (ReplayFast.packedGroup 6 0x1e4c0f9934f1a060b7c17d82fd0b8e0dc467b45c78cca099409d92868b83011c29187c085df172c2e3850083e707cc177879283e706540b0832d184605840ca832d115607cc16d82c917ae313c11b8195097e17041038c1f13b2281c50685bb19562fcc69141f3915607cc5ebc2010b83316417c8cd883e70b246278c190b8230945eb82f903e52f5e11b8205198a32e4649826b14ee06fc0e08bdb17ae3322612cd7f040a316260cc2c9189e307c50841f3832a30640f94bf3837e06e40e08bf3191a320c6bb41f3897e310c6578d2526c206fc0dc81c103e5307e60c82f918be09ac62a4c199a4a09ac65748ab853222aa609c4bf097a4caa5f8c4bf097a35c46c2932b185922ae640879382c2065419645e38afa1402225c039214d095e0c28792848f440c85341f3991e2ff46418d7a82c306540b0870882cf125c567416185c607cc225816118ba304c10481670bc6093c335416783e60b8c0b08c5d18260b240b38195180e091a0b0c2e303e60b840b08167032a095c455827317e2301c612825a97e34d3c02281a10a5231ba455c2e303e60b840ca844b089a0a1468c8c9f1906093c637425785c607cc0b08167032a12f42268c1304120604612823b028200ec12b85fb2652178a12bc2e3032a095c4558c8318e522ae6928caf038235ea12bc60504ae093c2f1c5e31156322c0dc8ca4915707040e38c748bc7326469081bd18fd07ce0b08195183222ac57981f30bc6059c1718195089a34746338bf1184a08ec0a08605007631bc6a381c7183e14a40d04c1b808a4ca2455c161032a2bcc69341f3986e33b20b0c167115605840f946db8db6429a455c8ab1833065438448ab82ce057462f8291084a065425e88aa980f147c601c0450341091e6338c5318be0b840dc827318a907ce226815d027d059e0b38c2903e630bc633820f18b907ce614816705c6112422584bd089a091c6018181184a083c102821303e6049c68e8c1b189633046a78535005e023c2b481d10e56171437a80eb000a4dac14581ac9807091c6198c2902ce0b8c61e8c43058a30fc6034247986630a40b38c3905c6112422584bd089a05640c082c5024e091c60d8c4b1aaa1afc601866b0c06350a123c2e3032a0b8460c8273048e325a614c19515e70b3c16689fe8dab1b5438b416782ce0654628870905c630a457982e31a1631c41048c739a4a323c0dc8cae98e3091c6094c5182ce31446388c73032a112c3358255269e1c22639c16715e60b8c6388c5118e605640ca8c8305c2199469b8c979a321c22641c51f18c531ce2268bf102b20502638cc3302cd31be225866a98c700fc0d04c5185c631441628c2898a30b8c5798c07186630fe1258c13889611346094c3385c630a2579caf31a162bcc6198c37058a2bcc6198c3f05c6112c25e86bf0cd6180c67b4c3f986e0b8c225844d04960a0c6be4c3395e633b2601c02f049609543328d11269e320c06d80eb22464d4a579c2e3089611346148c25058a2bcc6018c0704960a0c6be8d4295e702fc6aa82e3032a112c2268d7d189e0a0c100820d048e30746478d25038e35ec1208af28bc7178c6aa46db8db61c5260fcc8305ca31fa12bc48108ea1a84603416785c6120c23a816b02ce0b1412b8c7318ba301e22584bd0d7e18143354c03897a182435f42418bf608ea0cac195046a0b041198c1f180e07c46148241041e30bc0ca8235058208cc60f8c0703e230a412082110406316463790d5032a0b041198235183e301c0f88c2903d612f435f863f0e5643dc6018c7118a6145464e4c1f832a09041088203041e08cc1608c73185230940f481f115e7361466c8c431b0e323c6a58c50848309046aa8241032a08cc11a82c1180e07c46194241858206541198235089612f42268d7d050e0a0c12181b1031a090460386bf03e242e4614919b18be0b946314241889a112c0ca8233058235f4143818d035e0a0c1208c73185202d405780252336178e69282e51a79162e0ea81d30366307c0db419589060b046598195089611349b1818b033a162c335866d049e09640718ce919c233ec66e81c10396325c5ef85e3052e33b22f1c05b090611fc22682df05e2085411081b7027e06cc57980a48b1732cc2c585e297af12fc25e8bd68bc74d8c659844b26820b0422682fd0cca30fc1438ce90bc633b4683936719fd178e0f185e30451327e6708bdf037e325a61fc2c119660bf43329363033e062c2259341090214f461f8ce9036e005c00d8061193e0934310850103aa08b42f18ced199a335264fc2c119660bf435d9363090612fc23a825f048a13dc2e98c9f04594d9e3438cd498930dfc33983ce987f30fc65982c105fa1aec9b1819f0a7a157c0ce818b0906112c2268475035e0a0c1208c49049a05b4224936706ea0c2c38e80b300494d9e25f8483097a4b0c2024c3f99664d8c0ce805b187d4d8e65982c1032a4d3c68c8c7d0a7a016c0db82df05fa0bec332826523b704ec8ed4c7d99c231f40e28bdea6030dc4042513186de021a66accd5168e0b5c52a4cd585b60b645074c05980a08b2666c29919aa1a1c6664cb398ba2fc40ca9301058244c49b3936d0276342c9b7936326e633a46598ceca6e70b040ca848308ea346464f822aa6e30784115536f8bc617ac603536d889a4d729b3c2e119d94d8e6028c28a263)) (q (ReplayFast.packedGroup 6 0x477c89252f3a5e61d422c9c5930d41507e08c82d102ed4c7e98f85dea83b192c8cf541b833a07daa0cc2e51e19505e07c9108a82b320479354139dfa1c72a08c2c71b0d503e19d8356a81b01840db51878a4614848c3540b8a4616b2a04c2d72321501e07e82b726855016246816aa80704448628170a24f018c893519189324642a00c5ff0b61414624c9050a7ff015c01252dba5b60efa9fec2d1023247029fdc7950fb94c4601d9310a7f343b406a53b1a76205d29fbc2c112fd4fd62c38b0aa7e72adc5945133913e44ca9f8c75305d14fbe2c38ac2a7db052461953eb8a2e0eea9f4c0c502920b341588c9ca7cf02641ca5163a2c605ca9f2c31f18a94f8e2218490a7c31274899468b856219dc819868aa7bf031464e53dda2ca4c4a9edc3ef09a14f6625880bb02d54f5e2d080bb07851e263a9878887bb0f7422a53d5822205c29e9c49f0d1a11b41d153d18bc21bbc3ed53cf8676401a756ce6f1c0603347565007818a0dfc80353cd83c24c429e5c7e902814f2608f8140a78f0dfc9b953c582323f729e1c3f3099d401e80381768af715ec1ca53c181861b029dfc9a7277b03141bf849f09760524166867702ea4ebc38184370ed94eee1888c8c95930dfc56453b9867e0fcc1ba5119861a44629dbc6e501a54e9690293a495e30fcc19f8af120494ed63a682eaa76702bc3e453b1a1da034a9d7c4bb06fe031480b817108664eb63b68702a7570dfc67f45e58bca08aa9d4c2d505a22d029cec47b27394e9e246816ca74b1a7c34e863521714e8e0a68490a7431dec3c8539f859a0b6c5bc539d891e05b29cdc48507d54dd638c81b689cf139c9ba4c4f89fa13e41878c4ea7330534244811f1a4a35ec3f39144a72f0fac2f883e4a72b077c2d8539380ee25a2963c04d258d4e4603b8e36a71f01d46dd538d810e36ea9c5cefd065d378e6f180d4a713052c122532da65a09729c3d19f248a2fca9c2c36d0fd20cca9c1c15509214e063e48454a6ff15c40ec43a98316063c0fb43a7874e118c1d4537d85b60b5c5a042ad829219dc1564c9399261fd2918c36b24614dee291856f0b554de601c851706361d7c38a90a6a6ef15c42d5537589e216aa545c07500e62a2a936c23324d94dce06283d0a6df015c040536d93920c4c4d753678a5207a4601536383d616c29b0c1dd26214d3e293934d808e1c729a0c11115a909d613b827508a94cae0f885b0a65308cc17d4cfb897633ea988c09b017942a638290a8a61f0d1c1f552ff895a1242973c0c9004946c68ac91b0a5c306740ff52d18b221402965c1cb01a9491e0a59246a56703241f5526d85be0bea420c22f108208b2929c8bf11820092928c37725660dea904c0bf07d5479e160832ca39b148c94051bf80b6021286dc31321b6131a8a7c3e707d60cfc204513f84660bf289ec18b04b544d608880e502524942891c79d21d649ea828d1e7234242aa823c111229937369738dcd066137761588ddca073127c1588c8b20674734174502587e644f23e5d1bf02ed1e363c687caa02f0dfc0628171200f4a741e84ffb9eba40a27c9cf931e15377e6ef8f209fbb052416691c09ebb3c54266901c9e4b3d747924fc59f8a3cb27e8d009099a40027e2d06f099a41827c9cff5099a3fea7aed051099a412a646c4a71919390e1d090149bbf40f426690409ba702d41608dcd820e05926c3c14d015e05aa6c2cd851fba40cc14e90549b0b36147eb82971fa136161528299205935ee186840f08a9007600e8413259535de6bb90270bf240a26bbc6030bfa40926a7cc55248a298a6a5d04720a20e8473a4d47840608041434d37823a01a2693c14d07220292692c191031a0a12691cfff200e105c76b4d2186f20dd468ec51d0e39344602b803b0109342e7f59039053a4192683c14b0322091427e90dc99ff102c24d876c99f7052497f4cf784ca096c30d824497f7031c5fd4ced908e212c0124ce190c62194012413d823a01f409e4a6381fe442252ec2c514c603dc52e816a99bb042c0b44cd987e61342666c4a70216463a664c49b2411331624f92d0998304648a74cb988b244d2611c571184506ce0c681b29967071c9a6438786120e1a3b4c3090ed11b4e18486d298ff0ae463f4bdb8a4e2f6a657c67322a932ae258926c8333060c0cc4ca588ae12549294c9f82fa44fa61ec5bb26221aa239ec2a90e7a1cec70487ff187932768b1817499330fa41f38347261d325e26287a319271f542f04c8fa1d612ec33b9139029210dc3a347bd86fe1ef2646c10b08450f3e33c83ce99170ac49684c819e1e0b947854c7f8d6631d631f869a98e724d455b88bc98e3117c22d892098df1aec1814c5f896605aa62cc0a702c931562568dde98a712848c34c51856a0c0a621cc431b9a070c0e48f5c989f1a0c2484c4b81fa0592621ce431f8a06ec7c94c3f86160c341bb4acd84662b3261ec14918730b6c3538c37887e05ca619c2db25c130be1f8830b061e405a616c7730f4530a66e98dff1eda06ec7d14abf86160c3455f4c25881e0c3432c811f08a90cf619e81729847077c2d74c1f91a60c4c46c4c19921e240c18989288eab12743aa841c8ffb0fd43fe4bf38942108a5edc41f066907ce0ca81f30e112f5e2328471232122ae33c86a68f831c2c40386a88b8f05ec09541f383e634640f98c7d00b6) (q (ReplayFast.packedGroup 6 0x4f945e09335171544fe0a4867923ee08fa879c07102f6118c664879d0f3e44ec87990eb187205240ba80c1072e2be489f8bc1058e03f431f9200a27f052439c84990cee0ac4647868d05561594a2a50f398722daa700d15921d65212664c2db059a2daa231c07102f6118c06280710f3a1ea487586ef029205c408780d5192f01ac9ae4463a16e118c16d82cd084a2dca645c17702ea10c4a1c4c33a3be43ac95a4aa9893213224c5d4650f3a118a49dc12700e124de22b9254923b115ca2443ab87564dea48dc459199123b625592788b1706342c5483788c246aa3c0c4590f0120ce22d92268fe3127c64547b1884a04aa393d40b077d1b7604381a687a30b6c0a480c507a117262ac866687a330cc99883d0822f117408b438588761ab208bc0c5291501c6260818100e2172436e8425139242dc3ce90eb257a264c08b86d313a9045e03885c90dba10944e490b70f3a43ac95e8993098206043d486ef092a102c41a8833106e20e40a482e309620e5c67d837d0256491c05d8117138243441f680c9018e513c1df4117818a0e140b88117022a43ca36ec0710b9205240888425215e1e748758171018a02fc8688bb5123624742608181056e23b40398aa28b9313040c08ab7159e0b6c61c8499092a1e7423190af0b92271c4c586d38d6647f22e4c727063e4cf44df44e38c7a45a2038c4c103020b8c3f88071135e4ccc3ce90eb257a264c16f842509c6275435982bf227d138e03884c1030217243f889d3135e4ccc3ce90eb084a272424a840b0f461f543d0876723be11740a48cfb06fa0c24a22854d0bbe0d742da8339087a1ec40b8920913810c2603b896e80e313040c087f10962044422f823f0f421ea437e86ef00e21acc15f883f025a039406b80a7273a4772038c4c103021fc421281490222117c11f879d21d605c406180c10f521bbc3d086fd072e20fc09683091736250c49f8bcd00e25252184c4c1030217243f884250dba0b8c09582bb08be08fc24c81110f421bf409681490f3a43ac0b880c1018a49ec16487a90dde0e5c49b840b01d233ec18488ed09c61b4c3719490926f0aec24c8b9104660bf40438aa91bee15346ff8c970cca1a1c700483f80ea01cc54846dd8292044422f87f1047e1e748758171018603043d486ef0f421bf41cb8bcb173224dc49d807500e204b407386c10dba04440388075029243ac0b880c129211fc655b8acf1872126424a879d266620fc4d489870fe226b289ac54d01aa0d7405f833908764abc1f548ed88be04443d486ef0f421bf42588397025a44d407380e90182030ca4948a981824f023f8c6b30c7a46ca2e4c4c103021fc43ce90b70b92525c11f8431085e117c8a689c88b931fc43ce9333216e13040c086bb084a26a45c888ed11e2117c16d931308c62e3c2e48b848fe313040c090eb187222a495e86bb0fe2264a454c6bb24f60b2411b88a8a92f1aec1fd855d063e4a5c1b9549581ce524e36086dd292302b406b4c39829245648758679187144fe89f812aa91f41f4a41d07b0bae41e22c9c5d10b9e38fc2c9546d823251b2231c0c5290608fc2338463085a05d494e9372a7e34fc43d4548da2424622a45c33b07a152262d083c4a90f3eac02083350a4e19aaa42c17502ee11c421c5483899251943ce54818ba20faa3fdc7fb0e911aae87591590d521aac2388c36a8ff153464b547d80ee46862a68e44958b468409641b5958a12441c6838b036951ee187830b078951e6339868ca8ef0d149204c3d8d5610ec61e5475a3024c4aa39c6730d5151c61c4930ea8cf01cca33546fa30238248558467241d161622f811105ba194c2c28bd708ce42faa36c653217d51ae2ae837aa0a3117c8285469a5da2012038c07101d204b2a33c28f026144d608887a90dde1e8437e879d21d644d40985465a3be43ac062923982ee05d421e9238a8c704440bb54618d760bf2891d123215945968b2823ea8bf105c80a545d8826091292ec04724b9516e95e8b1ca79b01149e65459819a38ca879c0d301aa00a487954578b5207f240bc5a9102d2b162078ac4a8ab0e1c39681d08d3f0b1c34f545398aa0c7c5a95451878a0f041c48406a27b064489e544f86460092a26c38907cd512ea2192c28ebb1bdc3ae5449892a1062a23c413082209129f1c38927c60faa8e4c4bf23911c9e1c483ed0e4d484603a9210a56f031495b52e7818e4b9aa22cacf12dd510e2589442a40312c42d492012585510e246815107894bee25880e502ae4bec6525441889e01a2a1fc0e519494ad606292b4a87b1f24143524781ee491a93ac38907da455c1e185b524e944d689a812ca84b12c405d85a703fe14ac1e2531b80ee0d728abc38907da4bba34fc389096616a405d869f0d360f0c1f69424a19301d406a45c9896616741c483f1219217241e1815d22ae3bf490243d18e0e43ac3bd879d26360f42a12c48f091650940b6543b892e131c3ce90eb23be4b02a1cc467098d4b061bf80c525811c9e258831f0e4e055c1df54378962106420e831101ca4e9e9d383bea86b042c8844e399c723e2c0dd8fbca36f111c08e91b6a8670d1422a54318a8e1762a17c2d7162950b6291871ca8570b6c16b8b1ca85300aca13c511214d50961e28bdb80962f6a380c70105d1491608f82e08847108c922918ea8470cec99994218f3a) (ReplayFast.packedGroup 6 0x1bc00452c5a9761ada929c65923ea437c33447ef85aa1fba913c6790d51472e91390b6a357029c068518f85624f741744b4599ca1a1c6824b438cfe4a3a59ec6450ead0ad615a93289673128c1f783be965b03e48c74a73a17246aa506c14525ca0dc4336498fa4ca157a140cb45141a29cc59e897305022d0c3268ded208e263a591c2cf0d4d2c6603a80d695870c4c80a4973941a2d144b98b3d14e710945738b3892e70a045a1863f05022d0c35886688aeb15d41ca44238dfa4ed2140c2811632108c1668a0c8847108c50648ed8222138e14890c488470524211828116320ac4271898f02fa2cf424c870089c70a0458c8ddd052229ca211c28116322d1416782b105c23c9c1608ac2850353445a2828105922834211898f022225cc5a1814924fa1c1487587670dfa1e748568b2d11da2c8c271833d167123b622f8075216e23b459c4dcda2ae089c86849738846263c14082c9141a23060a4919085032d145068423131e0a040bf8b3d12762302140d4d1141a0a0456e8b429183059c5964281941a1acc14048bf8a3a199a211d4d108462ce44b98b2d11822c8c18984c1081205ec79e88bf1b99230607e817b027a22fc0b28ac3015e02d49629252917f0aec561442392e605ec45f88c101fe12b453994d10982108c09e82b72395108e5918409084601dc6d9497382f622fc4609407056e46d407e80b7023a4b620a1c9730285534689b8b3ca54312bc2d492a0a99f12c4a0283c4a99b06440c6827e9c03142470040038a6a15a400144db8d96444c87784db0f3511262248451088649941b4855e9c7353347ac81c31c7153360c981c91c711c8e0d487230aa1532e16a8111200d532628c85aa81e7046c079813ea7c70b349f154c79e6e175c79c4c9d82923272a62c5330ace1f7aa61d2b90159530601894bf8ace023c05694bd84de07421aac3a30bae0d52808c05b0d6d403e72980cd1b51403680690110bae403a87fd0ff015952ee08e87e4a9734d4426554b7831a063c11551b7823646daa5ac65908a952ce831905f0bae4182a58d0411f0206e47da50c580e6116c862927aa95f03f4a03936704b5472e8fc90dd22a127be01c89ef0631302e22991b48f030c4c3c045998b32472a123c02b048e302aa56c511268d52ae2dd8673249a1f3c892d1df22b2449421d86a4a953117c4eb54a7823e0a0a9edc4a327b51af6a3a87f685731af425282b918fe18fc79094988e7b19e40a482db0e790c0e3598233060552962cf86af23554bce97982e8a7f74fec31554a381fa047c12d8141050a06748df42618c460982a50c3f724c1527e1f7944ca2bf05eca0391b51ba602bc8af5227a44e1e72a4ec6b123f9526e2f087d9230208faa4cc69d0cde19a429c9204a2970a348a55497a326469a89fd13f18721e72a4ac2d50d56481aa0cc4470281505681987f088471fa4211538789421fa49c34f218c86146433740b3816602e40124c81a82a3204a0c8f208fbf1f7c3cd539380b60dc404386b7027e047c68145e3881e104424284870bc51b6628986d895172a2c9c989a8a927147419a54918ace303aa45c36b065d1b6620b91170db218b2781d4871e4e0a5c1528f02a69b14749a65487852e0a7478254858a7a1c4638881b700ca115261dcc3b214d516e01a8edc848307bc1205455802a0034042545383c6320a7bcc015001a020276ec51107761c3488985670f353b46768803500723b72768ced1006e3de2a27c515006a429a94cc269253151260dc90a6800706a400181d09e7341f479c84cd2109297e2308a5ea71b01d49c6544588a246d2a1cc397082a0c4c6e68db0a76f031461993b6a817041c05a816ca5e304fc9788144a7c705248b1489594c6315429380ff095a05f444a53d781b603aa9e0c1bb1f494dee9288408a6db38a41a9905ca6470e3c1f550f9874243e297dc5bb244d4ad64f489e70b0e277a957c7ad2646034a8fbd1f71dd54a66365872f181613740c4528d8292046416b8178a4f312c41c483f127ad31b6284825706321d6438d4c6b98d631b42485255887e1fea913d1df22b20f4a85ec2d50ce61aa485e920ea44b05ec8e35209894e133a8fbcf13038e3c2a8eec23505de182a076d22501d946ae1618c74a1d34db44dc43cb88660f2c3b643d387aa0f4c21d928c94c329843538801100a1dac704846b02f12986238846921d205e21ebc17702ea10f421f846f08e20f5c53086ac99171e7464550f3805214141d08e0186a60c622c9c2d3233a32ba231c149059a05d2112c2d51c0101c6231859300e205ec99990b723562adc879917d162a2d3408f8659044946ae5aa93e516e545a606494709a4b047c34fc6591a49164e3ce90eb00e205ec3d486ef0f421d9c3cf913b21b2118c1c484bf1872516c47388e5023e19641128b55235647748be8b7322d2164c34f516982f61174335854722d2121c22a833926362a128eec4c109622dfc24c86770d7e19a4196862301761a242bf80fd084a0f14a438140a35708945aa838907e217341f380bf0e8a2a1234fc69f065908968689157044a089c143516982f60cb434bc4b10b520b1c3504593871212fc26084b10c4618bc34786970d2a24742c992fb06220504a28944300d6029c94c93e2a1e742dc26493330932514c5b8446380e205ec2318cc921e642dc89f8bb522fa))))) (q (q (q (ReplayFast.packedGroup 6 0x223a182c4e310ca2444167867909c60cf41858305267a202442c845b13e2217485b879d0f4245643b386fd0d521a9c48c84390b7e16f43278861123e214c3db8079107927c600980230042006ca4e8ced051a473c43094a513e11ede19d91d102620d5c28482910f6d247e357823f0f3a4564353864d22c1244643484e3867a0b348bd90eb0e161e74403842509c6244448c8935216e24a248cc6790b761aa2488d17b21d61e7421284e318e208fc498892d294a228a459c93512524c0c46344e3859a0cf417180210036138c4a286b1019647f406282e11d79138e25e842522f61c2c40382cd024e19e455b86a9122216eca7288b3293a0b3408884e3111922ce49289230d5e22ca46ac30b11a9244632686591646231a46ac931267a2482459d1fd124921ee0888857859a45c2412c30b061e12c41de433d923e244419e89190d62215c55b91fd11650cf67f98825067a235443d8ddd10ad25c603a8917862638da43dcff3104a0cf446a829110f5244642b891f12224a2448c4911922e247c4b88911092a2b3c42b4ff39fe622cc42b8ab7123d3fce7f99101122d4b461688b0482c305846124ff390ae0c2c62a8911216e1e7461c891e867b10944889137122e247c19e88b31fe6215a19ed2d112321acc31f91850902247c89b8917084a24446128857104a052416d811106794b469688856a1670b6485952d1a26e247c944cadd122d481e34a85aaa3ab121c2408454a3a311748f751cb8946133a892c11129d93dc62cd92d08a0f141c1a991169573076c631497b896205aa4bbd1d112e30c2c99e489ba62610bc9274899831606447b8818b1f020a7499048938b764492448c5bb23951ad6089933887fb4a240bf89f12512481c44a832d02fa25c444882d10232224c4bf86b512ea0ff44bb925f07ee4f3c4bc4893865a224c44c8ab71615226635a889b11321a8a1fec3fd24bd224e08c828d12f6297a448c89311221a8c1404971865a537c4b8925f02222b1c90d8adf157a0fcc55c91d529c30a4438451d585d6475452f54dfa78a0a2c384533980ea11841468423884604c24f8d289240e27b44f8817f065a05f44a480750226118414681310dfa1d3417582d313fd27c690389ed25122254a7589f124be0fcc0be817f129227d4196828d13fe473e1698ae1239d4a9e0be8948a513450c44a4b09822244841468b08a4370b4416a8ac6a40f527444a516da26e0cb25a1c1b91fed18de31b8b429ff713348054b0d891a0ef2582c149260527f60359250912b27f4a6f8895160a12545678b0c987b0b448f64b098df2297a57fc10516792bde189916c912b225489b832d02fa5382576c2d322420a348e74aeb9872481a4c0d4ef1829225689b832d112a4a9c584489595b248fc4fe8b0d059e2b7c57b8c3907de1d243b186e50df21dfc17482af112a260403a811101ae539c8d44ae581ca059244acaed15b2225457f849b08b20c4c90d891a95c345648ef85bb18792b6656c9215094e336489b832d15c22bbc57c89ff277a450c5864ae19ff62b6489b832d094e336499c921515c227cc4fd84a719b2450c4fa94ab13f92b865708aeb15be2b92570cae115ea4ef48a18b0895c32b7c3f7914315ed2b7e16a83d695b7161c33994790b7644943f64179887a05e23c7c78f19890f5e2dd83d695b33fec64f9137217e2b8c35c832d15be2b641f78adb0b7627c416a83d787a603141eb4ad9a26e3fec64f86b915be450c5708ad90b62161c11d8f5c9ff74a247fd92a715bd3fee89b832d25123fec56c84a315c6450c2688ae107de2b6ca4ac5bb0ce60ac4167919c9ff74a248a18ae10b0e17541cb85b1226e3fea944d289292a48544bb84a719b225e48a189812956260aa4ad289226e450ca4a417787a605daa4ac5d5242a16c42538cd9292a53cca788af713fa0444062817707a62c32a79c32d29e62c3416a89fca9e748542538cd9292a17542d894f18b0e3fee11d8ffaa92b2b94576832d15de16ec158949513e546768ce86a8a207440c12b54efa2064d22944d13709aa485457584a719b22bd44fd832d12fe0444062914316122c2c33982d5299605dc21d9288a35311848d45283818a0cec088928314bd53b62308075254953ae4fd86b513e111062058440a9d31f5c8cf8c530a3a012c918836b07fa157a8aec3710811322e257915c8afb11ec2be4301846e0b7c1804117818a045ca328c8a8f0b195c32a87849f433fd47b581b91f411e1630887850c1d539e0728c589c0300b470054e58036008c0928d7aa9c703f415b913ca3ff01e48ff54e18e1226044fe82cd11da537e2128afea9bb039441954678226519a8e8d33d0c7a12ac77e91d0a9b705ec196478189361e02619c0c518662b4aa01c1492805378e03a8de314bd53662b585e90b5d53461d992308f6b14c42a994d10f69535e3cb85c2a9ab00ec04b8d1104264d6c8ab80bca22f00dc88b529981b64a62a69c04722121c7219bc5fb066d1c8e2998722a803113c33346998d325002a68c6cb04ad1d763ae80eea1170d2c04140998b6216bc259868101311aae16a86aa9c7b38f41a9908a9a9f353c19850bf82fa48fa21bc437086a42fa1e9c70b100e1c1c3bd80c50b760f4a91cc7ff0e0619e421c91388eef1ddc3819238a7bb3bd477581bb1b514ed616a86ab239d01be21781308013) (ReplayFast.packedGroup 6 0x205e24b8c48902b0a0449e915511c11e3e2a691ee8eef0b5c981459d85b605d227fc6792165138e08890c488830a6c3a343d18cf20b3c1e6c5bb23390d5685b87a10ece1e7c3b8849508ba0cec1bf831306aa508a19ec677096e0dfc3c74305851a297a173c1451029092603b81a6836b12c4185830f017652220b0c1490222405a0a2c07500e621ca08bc1b502c2110408b81451062208c40b8c7e828b06d40b08441067a05141738117079a117c11f879d1872219442a88430b5231fa0dac2e7022e0cf41e6814509322b3c220885502c20adc1738117067a0f340a28499159e13f427c86850d0619e4009840f004613fc01084f509da006c25880cb102242ac124879d19da196418290c30ba6218457088430592065405d81b504660ad46bd947b045e08b40a7827903c6096a182c33d0962204485587a10ece1e7400d802101960c2c009830f081e020c429807523a20f4435d8dbb1c820c145fe8490860b051c18285e728850f46429833d061613e427a85d310c2101c2dd8e3c82c30cf40a2816105ce045c1e683d111c61264567884e87a3051408b81611036117c19e82e7079a0c2c99e88d9092a0f42220c145067a125c08b81610882206c17383cd08be0f461e8884e8883051419e82e7022e0f3424b837f079e1104416845f07a22182220c397067a05141738117079a004c00d86bb088219bc040855d0802138c40a881f00ee3902271c49708be0f44720807510a5110608b833d028a125c17383cd0cf2188c32284e30b3a1102356c45721b516760a484331031138e08b830b00260c3400d855d01020dda220c49710222164429845f21b50f56418807511fd051619e816105ce045c1e688dd1056051446a893118fe217433c93ed11660f4c482859d125905161738441022e0cf40a283cc83e73c9ca438f1c828b045c173882b02c2237419e80130042006c065885d018a4fb40f9870b117a201c0a283d3125a430c04183d511e9110624e842b884a24821e6c839126a109449490b70f3a43ac43483cb82924d021c2c147232107ce329811105b6052433c84b724fa1c0c38588070d5a0f2c2128c71088224820a2c2db0d762b3c48c892c822f07cc15b81f3022e0e1407e817b004613f413382452686051412d825f19064d9c3328c50870b07cc01184fd022e099c122801309f2008427a84ed00360e142e983cd08a619ac06580fd056e501c12d94af036e4dc40d043cd83e605ec8da438582f61aec605866c83e7045c1738161067a07cc4274249a8d2469a0f9c8dd05ae262a08bc2e702c20cf4010801b022e23744568c2511ce466c42780cb0cf235fc1c2807111a5045e009801b03e61aec08b8249023e196486191b3050602141288140849313d400d886d036e0cf400980230042006c0658ced049203147588ea128ca06fc569411783e60b7c17388bd05920cf400980230042006c4638679022e021455f83fb116233b41c2c49706fe12dc0a480c50eee50ec215876c822f004c0118021003633b408b88af0aba30fa0f9c2e7067a0e1449688bd03e624d442e82c907ad0e1619e80130046008400d838503e633b44c5824985b6231a0f9c01309f2008427a84ed0036047c61286590506174c065819503b2068411681f305e6092488f438585920cf400980230042006c16f898b19d90c0635d8300860b12dc5fb8d9d079a3922173c161067a0b9c89b884f060a37b44714305897a309445680c5251a1c1c3bd8703029219dc1c288d306fe127c18243858cee12f461288ad018a4a34404838511c10b9e0b082e7226e213a173c161067a0b9c271913710360c2c99e88d909360524219867911cd22ce0a4849b086520661bf8149096e209c41c8cff0e064fb2271d13711c6052440d8677093e10ce08893ae85cf05240b0833d05ce03142198809226e206c47088e3022219dc56a8385870a239a173c161067a008400d80cb05ce10ce89b88d285cf1ac4009801b2196020c17380c50d6244dc46583d580ea36721c2c70b100e1c1c3bd85bb05b60e141ea42e7a26e206a0b0c2e702c210cc27188b31062527440c48b389c610cc0b084bd184a37b446144e38866058427182e7116637b455b894491672adc41c443389c64fa419e426f84de32a20b0c43305ce20ac271816118e5138e19e843310ba0b9c408843710c2006c0108013004612f46128ced05960b8c27c84f510d2174c17085bb1e7110de35c8c9e88670cf421984370616138c432933d10b242dc3ce9159116621844348923859e2462459c0130046008400d86af10d2469c8fe8cec89c710cc21b84e30f6f0b3489f44e382920b34260830b128a4cf40b088b2886f19dc24c84e3059a052489684370232058446344e38026008c010801b155221a43ce9159234e05846764437893244e4875918888670b9c40882cd227e20e2182c4b70eda10cc9b942e7860a138c167843705ce0a443db8149232222023dbc2e7052220f2173c2cf056219dc6ee82e7021a21743a8842f28e910de20783050d0a12f419e84a7189e051c27182b10cee049c25b801300361edc1bf849f15b610dc43086b9219e20f4040815300e638a221bc2cf247210dc3b647b7860a0cf43db84e2923f109449149118c9a411a3dbc7b710aa377414888768f6f1edc404c6b9235d1ede3f7949510c1138e4348ddd0522)) (q (ReplayFast.packedGroup 6 0x3c0278dc5fd240d375e7fb81c51ed91b1e28686c68ceb19d496b868c9af342b4088925899af4a6c8eb85d88ea30ba43a48751113745648c0889a99a711843b386fd25460d5a600c5d71801333e28780330631332e0f590fa998f142c0e490a68c5f023c0dd83c68c4318bc3104cc3895e0f0a65fc673198132ee7818f1a854b415c81782a51fb11ade35b8dd69577461c2d549738292502242bc00f01091f861038fd88d6f1adc7d847278e4e16c235bc1c91ea910de35b862307fa10dc3f089ff10ae0ff424e8b0102fa471a42bc2cd0d151f8621b8ac707fa215c4ff443782fa469435b8c9f0cbe42fc21b817d0fc232ec1fe868512e627b456f921b157a0fbc2d891c3157532ee31183fd0c8a1fbc15889f7093a451a65bc3ef07124a5491146b785c61c2435b8267051610dc11d82e318620b847f846b78d6e32dc1fe87ef158d32de25e82e30cb219a435c823b02fa2b6488f8ad118b60d2c96246b78e120b8c4f686590cd619a435c823b196e05f42518659097a447c568921509a2320c35b93932976325466f81b918f532de35c89fb05c608ec1fe86850b6227cc2c38f5c9927161c64987f0986f30dc92748578232215a65acf391ac932c628e948a99230db493341d98ae2078c29281a1001a076263bc371010d315e3438d78988b12142068477258e1cfc1b583c29813179c99f4be7888a19aa5ecc4dd19c9135e26b8d30937706fc1e345e38d0e2f9a26ec29d19b5135e14e8d1484a7444c65441e7888a096433540059962001463b84dd03ce32ec0f48c0904a62f642f1824d196a0a5c26b8cbe8bc7001463b8fa309bb001463b848908ee137412c825526ce05b226eccd309ba001463b8049088a068428f866a89bb32dc1298c45088e05041298bd90252001463b818b090a103422190fb1986105c4b481bf03963244663851f041614f410685e3199e0fac4e489c50b7626ea129c00518ee11147f98253000a31dc26e818b1ea6122423b8f7489bb094c02b91db18ad094e0028c77090e11dc7ce825919a6335c63182530a4a32ec35084dd1995335e0028c771f3a0964669803f031612242438485081e1034209847703d2079c0f580a519761a8466580250d0e016c66b8c911996302465b800518ee1214222844708ee330c1e283a1049a0a1465a8269165d3e760028c77091211dc7ce800518ee11147f9cc63190614a6294866a9f47122423b8f9d83d23dd60f3816c99af4b1c39f836d078500160028cb6986b17f42d5472f808250b22a9c50b037a14cc2a946998696021a2f1c5fb0bde178a2aac21107d5154629885548a3714642fc855e85e71c6c3879236805b0d4c016424ba20648da120c48908ee05b2002c005196107be01d805b2601069693b86be831318241f14005800a3dd462b4005831232ec0028c91041232fc172820b186a110c242820d07d6333c0d289db142e28840e385bb198e335c3028a1c834b0314664418998ae05740c48bd9181232c40028c910416033461a418999620014648818d09121214207840d08261114223847700b606240e38cc704163eac68180a5198608240128cbf050600f41258c4519a6105c0d285fb0a3219a452b869906e20efa0d2ccc318121214206847719960f141d08ba505b628ca0c4ccb1000a32441068c09031a1214206847718ae0bcc0ac8c45034a331c29e8fab0482178c66183c51996146c1d08189152906960028c911962083466780310a1648dc29887170f3207bc0d28cca83df07bc11d85ff19ad06962eb85508313105c6694005800a09a465a841104ce5172002c1890e1a1b2c00281b9221e069429a8055199e089c61a4251891211dc128816c83571214206847703551376343889489af033461a820f196106ae96d8330831306240dc840d09ad00160dc840d000a1c6c38781ab09af145c2888cc3199617049a98c088357001438d870f0313512401a8031188a30240ab8c56800b32fc13581b9081a0014397870d031247840d58cc709ae512401c802b19863eac5ec4189837210340008053289248dc5ec8517198e3eac6614005997e09ac0dc910f197e09ac0dc84dd1f3a32d40c4800503493e76222844703460a1ca234f7585f2335a7a9c03b081e104c04b93fe9ea318242044f398742355a793c40d25fd3c7622c917e9d6308943ce4ea1a11a426c1d08e869c930bac8c986a89c7b133420442478a6a091a1e3c569078d37062b4808f078f30541e381d0917f0cbc97a88be9aff01d471b4d7b86a638ea636c5f525f11b6601b86d8805b00b46364ced88c24842591c039164525de357897698e7125c52d4c718a22446a356c4970d59228601088a08d3307bc34c45138a26445a60dc17b2889301e0f48c068af707d460d40a3814615ea617cc2f022d2106a5b884098a3120c9cc4a5d896629722d9c49b0b65228600f88a0989f0b1c9004c4982f60bea605d16305d210c48b2470182921264158870097fb4ff4175846725da1d425fbc1b1050d2d0e25884ad0e392c8e28b92fd03312b4e7ba81c31ea52afe55f90c71f3a2afe55f8df503863fda55fc1c1037e37fa4f8cabf13e23d9c0e08f6c957f3d447ce81c71f4527c60de8b4291ab387c0dd8f7691873c5c78a85d71e2522ce1a583489163425c84d85d7213922be24b842f087650842634843838e370240cc23928c1) (q (ReplayFast.packedGroup 6 0x28c269cc03b26dd20fe9b69068854f417491c8e7a846f0a9c11b8d39094e327c6e49295235a48241fb80871c524a7403a8073107e2a1c94d8a88a53b021c714929d061201dc4b390ad12c94a7657589aea537411c21d94caa35b129c6e48c9f010e46b47149299932a01dc4b15295894e372464f9289810e38a4929cf39129e01dc4a34f3980e63ce28d6c08714f238a269ccd3923ea402430390649a7346b494a8a1a846f0a9c11b90089607127c88a4a3180ea2a32153c2a7146234e4581928924a6527494ac2e12856415a929d253251352748d65253a93a28841708a0105b2415a917c11127c534e694a82a70da634e2862ca4b156e0a0269ccf311a724df41764d3990ba216c832922f08110bfe16f82fe999308347da4a31993e43141538a31273e415c8fe82e09463286c52782cf20ae0b8408f86591a764194204921f08090a9e51890c5054d28c651882a71a76327c5278a1b149a292c51a92990ce62b6c94482cf0fda28f4837905722b2139c17086a7023e193490f925294630a9c64f939f20ae28c48044cbb88124192607c95112aa0c4c4a7489f8fe2227c8bd4ae98e9644ec3f842a7a5362ba415390088b73127ca3c433d942a161c50f42a78b7228c41538d5b20ad0a9e83793951fb2129c69c8a3120ae0a9c0438e29067a303c16789eb00e64742607ca7912990cf61668a7905b6268a153d3c3181e32ec6648d51093e0b3c52082a7067935461678a389993285451094ab142d303e5d68cc906fe0b34607849f0cee1a3467d87ec8b7316e46a88d5b9ab60b6c1668b7c981f0b6c5bf45b98b7228c482b80871c52303c94e8587145a01d44ad529d944601d44a84c0f975a161c2128c0e975b0b6c1668b608b73129c9e185b91aa2356c6648bad05b62df49de8bd49ab728741678a52975b0b6c5d64d519462415a2dcc4a7278610942dc8a3120ae303c65dca1f059e2952607c2db16fe27545e688ed197528c617082030422083c10482671fb241c475b8fb51ab643522dcc5870b0226cc2dc92b51462285451c89510cee16ec14882cf1c9116e694e82db20ae0b84108820f0412303c13390711d6e3ed439585b91aa14a765b089b911da2a72607c203041e3f646078eb6a5372ba494ac17f1e612ba65818ae9252a16c294cca4d198a28d2574cb0320de2ba494ac23320114a460a493aca51b0834a5852899496161c51a4ae995d22252581c1811e612ba6581858715d149668d38a0e8af315e434149198cf23d743ff891897ef19745fb524985ba51b256ac3d30b762b5495b843f0ef6200c94d4a7980ea01cc53c524387de490a637c23918dd2a5611a8a949d4f37dc0668ea6a4730e848374987930e0c4c4c4521b80e62aca90ac4cd06e9484626681a6861301d41844adb893e2b6a64ccfa31931351e32c8d46a41b0b04a054c018a0a3002663c02b198d333e1d08cce8c43195431048a1802a2282905c04729a102660578098a4030d2ca1c51ef86964e32530c4b914c11ed60e187b4a36f11348db51e3837e4a628f0c2db247123b616688eca01f403c74851d7818a4ec28e8c2cd12b9473e03981a69c7338e40d351c7897e1974a1943df87be11522c6c7c50b192e86186830f1741470e1b28084a35f043c0964bfd85a22ff28d6c2e11862415a7fbc2d31fed2cb63228b2ca33701cc1488130a32710348c384c2a3230f9408b5165a2ca0972575c2d515d50406080819d04b5343e8ca8d0e8ffb15743fe51898cb2529a8bfc10105870b0c0ce8264a2e344fc1e083c306424a4265bc4a3196d3c062dd8ae11e0145968f1825aa2c70fbc9205155a49217828a4c2051fb1451e28e855ea1bf19a486f866ca28315341af425384a61efa89fc5a726c944b6251911787de488a887c0e500d60502881c2d10232458a86dc67923393b6e76d84cd1db1433e95e91410f59432e31192488507196c14150c79e9a07c472e50c3a3021eb2856cac9253a4fb217cd14f08090bc637e946685db0bc480482ed20ad0bc617882f8a02f30e43ce823f086210bc8a64ffd859e0ac480b4ba586fa0f3a5d1d3f1099124a623d848b077d249e494892700490afe11986b305be0afc17e42f985f23ff205cc0b925c114a628f852897430fac08b4b598172506a3c2c7850cdd2ca62cb81d503f52a562d0860a94670ecc0ff49b393662d648618a32936728cc4d9817b13662a548d28b28952b2adc5d249b3974a0b6c0a490ad174226cc22f927d022246443828ba30dfa1acc15f84b3152a04b4072863f18fe099434e857b27392a560398a94a18b05ec79850ad946642b489b8b589a8f047c6a350c3974a42b43db8ba08e030b3438050ad974a4fcca4e90ad174542ce14693c4a15b1fbc51950178ce6126422f91492626275c3ce879f0c9e19448ac913b0d5251e4286856327f53fde8aa828d24150436148807305d204343a6843f085e4832363c6c728f13fce0de8dd492330b6c48c4ff19c523e040e49068824b03840924fa3861a0c3c1f181169f3b4df450582d9149d3c7624d8f1c9eeb145c61d4f6d895619fc31a869c85df173408b82ee9ebb12dc9d546d586260e9a316c6d50c593d5632c82869ea750341144da59b4606f46d2413f827e046c67b4f3980ea27723c3c787215d3c0e8d682929e031f3c2ee4cbb953a2acc2c38ab483e707cc7818cbb0532) (ReplayFast.packedGroup 6 0x22c838900900860e5c0f881df1cf63f6495b809b8ad252f4200408ba0e241bc2b1900900860e5c25490690a62175c60087bf22261e5c04d82571c52141c7da809d1fb2435421385c31d6e022c1e4935a813b076c04e87088a0f08047ec90d521f1095e04d907100860e5c60087c50dc21f0c3ad87bf0d96380482e850704ae3ed2283d00900860e5c10090fb1fb207a473d808f005202b204dd07100860e5c60087bf22261b2c8048f8101363f6486a8eb704163ed40de8002880300c487e409b80860e5c60087c321ee3e046638e290f721efc36585d7031e10047da81bd0aa652b4a138bff03320d2c73d80351d6e417404d8ee100ae0c2c8a2929e895341bc838900900860e5c2838c070a3e39ec2d78e2915723f6404784270e5a1b84056802f00663b8482e82591f560dbc25491bd010d16be8048c071cf6010c1cb80290bda08040ed8fb50e12144e0df90408a0f41bc838900900860e5c7c085071c52144c73d80310b5e17b6a5f8fd884df09bc05645af9f02010c804907120de141c71485131cf600c41cb8201040a3adc04680ad0dbe43dca5894ac8a27158c2898fd90b5e3ed429a85ed1d6e52c43ef45ed80ae1bc483245af83de4192289c1dd0e120804a5845079f02144483890090a263f64283802b0a22082c69945138a221004283cfb503762602200c201201102661b8809886a30ed483242f38d0a484c0d090fb069618fc024905d20e61b647704237810a016c0f6cfb5013b070482040998bda1eea021c23706a207b4021857b1f01010e832900903e2010c01d80bd012e3adc04e93611fb2130469d8d3d0c021ed42fa8099265610148348efd229e417410680391f6a14cc17990ee866f17e48ae40439a7634f48048043008a1494832809983e2180404c80bc808741947c0900903e21304300876108121014995833f09660cdc02194d91dfa0dda021ce29265612cc19b906903e210042908efd20e61a7482e848b229e025c05e80431dc2513c44b850688034cac25981f11a7634f420085ae866f07c469d8d3d066e100621481511e6107b61a88237080200ec80481ed03d24d9c05e90fb20e651547bc905d0696049c07e8ee1082e144c01b875c83db3e040f684c11f0241942fac7b525ae41a20f6d06f0982419401d93611fb214442b387b520d217d41a5836d20ba478c0cc90710e2e1e640f645f58f6a41a401d93611fb210242fa90710a6234440428eb700b61f7c7da47b58c0e4572378c03b260110061a88e290802402460390690de2072c82046f183d21c222d1d247004910061a88237201241bc7c085111c521304832876128521bc438687172416011c3cb879920d24d847ec8401069607b48388c6d1d6e136c6644401a0ca130420484010baa17d41e485a320e11d867c08e29038a4102378c6f1016a1c220f6c5d703d91bc682e9065098238a428881990e2e1e6437884090696029c9b08fd926f242dc3d486ef03321c3488987611f6a082ca488eb68ec3136c06946f18baa181c2fa906920e20d4c0f6435186a21bc482e87b520121bc482e8c23009a1d8429181eb0341308e3b090091f0239ec6118e288ec31bc482e83510ec21ed61b690648ec341bc80486f120ba39ec1a887610a5601345a192c7031638a4185834b046e1304832836b20d214146678eb718da41c42eb87b51f6a0184085910a999f033473d4761a0123e04714834b046e1304832836b20d23fc40668eb718da41c42eb930a8de340243b086f1199e41bc631c52503d6318a667c6f106a20d2c73d92b520ca0dc48348ccf0ebe1f1428782370982353c600808d20e231b475b4761a01239ec1a886f10ec241bc95b8f81046e1304832860106ce0dc42029069205e3f648f1907125364b140de929ca58b15a49a88198a53741c428b8e7b006634ce6998eb6a3c731b41068eb71f6a06f48a4c4db0e1a0662817c1df040e2fec9bf4d4f8066353a3b0c03306964ad4667875f0ec21f1437180ad011e02347ec8eb720ca0dc410f9069180241c2378d0091c5239ec0198237098234ec69e929b229207ac29294d920ca18049b185af258a12cc2b6856f08521a74202814f049e453c770820b208240bc7da812923c61bc49eb51499c5239ec0198351069641bc1d08ccf0ec21b8c06680ad1d6e023c8a4529b9c5239ec1a8834b1f024b848378c23a0ca4adc11b84c1184641a4663870d2226033475b8c6d040a41c42138fd89847180411b84c10a32308c7ec80cd080a3adc1f0929aa5c33e0471483a1164606ec7da90ff819a43e61058eb686a30d448044cbb849e40ba3ddc53724250d4665d87bb06a1353e87f831886a332ec2ea8351046e130483790650c0e17d4200906920e2158c9708f8121f241740208d4f010d4b8601f8087010a017402b83eb08f212340b5813b02d943e673d90f925af071c82050f384263ada1a8ce7b19760d4483787bb8c0241921a8c5d5046e130483286070bea41c41a883c908010d462b190690a6238a43dd905d06a23e047f8942929ae1c323ddc5310a0a0d4c879875f0f76153a962c16526c6096425991a318bd4ade047808d256d32ee11b84c119754ab629192aca56f452475b52b587424194951c36d20b94a761058fb4a537082c838862f1f694a561268ee0a4730fdc06542dda7522de416e8b16a35b127c3b64a3180e6)))) (q (q (ReplayFast.packedGroup 6 0x13344c086b9058a0b0448c84a7055e2be43938d3313fe4fd433b868d0fda43ac8bd89829a672b2c4dc4af9855e27fc0a482cd27be2be248cc2c515d22462667c1d31a4d2ba6160843684ab0954641866a9233246415782c115d6252248cc6b90582260425382af059e2bac48c84d113f61b1c17483ef15d1246615786b913020b0457584a7099a05740a982cf12321c9c4fd82e915d32ba456549198d8e27ea3f9c05900ba43923c1c4bd17e64e1c1b290e2869349941b483488b67052448c446d893e246c2d9878308da1fcc3464c0193462684600894c981f05242194c019872265c3f68c22914f151c4534befa34e2612585c2b723cd2bf6a638f3495eb3c2c1078dab1caa0334749497f85b625fa2dfc2b70b7e479a56dc2db12992ae61e9927c92ff0b6450048a78c46441a2dfc2c1094e260434286b9055e2b6c2df897f099a05f40ae8153114e1c9e25e8389222e1c9c2b58bef085125fe9ed92bf05820abc453c8a713060f3616786730fde0f32453c2c1055e1b1c452d22f13fd1b1e33982cf0fde46742dd89f48b7f2b6c16089810d7216fc266817d12fe16fc1608b0b084a0b0425389fb15fa102c24e8ab88b7f0e5c21282c1055e4afc9ed897f0b7b2c2c45388a513f62bf457a9047029242f461c849d0b7a16fc32787ed0d8d2b6e16089810d720abc6998adb099a05f40ac8c0113061fbc4a44c018d0a16c456585871c763b9c0948f2495972b2c9178a3895973004174874921d62b2a600c2d51aa12b6e34282c10b62109425382af257e13446008d3d181e336456d8c3193824ef44ae4adb8fde2b6a607cd3d0b0e303c79f8ccf19624bd43a5910718620ba2607d0e90fde303a69ec9b90fde2542600cd3d0b0e0b0456c86850b62300269ec2c113e61fbc5774d338d720b0417182af1ab60ba43a48b0b187227ea667c77122764f4a664d1d1282932ee2c38c009847161c2dc4c1b89e213cc3414adb92a62b6c4a843cd879a254a600c0751b6d2fbe2219240961b0b0444a4ab982920b6c25c8673055e05749078c390e061fb43b690c128f11b1e3638da094af127c4d9498185820ff244bce9d019a397a3f2cec7019a3a123f0ce65019a3a923e1c3b5081107960f293108f7f12cc0a584908f67417c711835320b11e6e25893a683570c341879190826f0dbc020855f035604dc9324799830205923cbc0b1228a4b623adc75b1b591e2e22994408ec301d46d6475d869610223adce57019a3a523acc0590fc91b1623e8b0c8d6f11ec3d945f588fa4b8a2b9c5730bdf14fc2e945ed880e51c420445e984b219ba2d7cc9b1a3609a468645ad8102021460d83728b47023c6a745398d6e14e40de81c31b8914e67be8e2503763ec2292c1510ae612a228dcea71cd1144e09c84548a0f109496344a982be4f9c02143518c3e0912199c36b06690c763e4828486330474a5d814085e7027c11bc0cb046e1e2a137c0852976021a11bc05f019507b68898002834306bc2d1409d8696100a045c34b0665010e0af8151092100b604e80430952010c1cb9009011602740d081eb18c638a42f485250ad616b40f69069041a00b47da41ed8a6e0bca0d0c08b20124a347c0809d0116010c1cb81a11c52144c7ec83511cf600c420086df21ee429c0cc850b20ba41a41b78bee834341947c0809d00860e5c1d883b520ba39ec28b85131fb2100495c9348813b41940459009063238a4137803f0342010c837809d20d207b473d83970426081c75b8fd9011a32a439686e121fa00cc951823683434024045906f013a06848344319813a41a40219009011641bc0f68e7b0632033475b4319a012084c045426f813a41a404590091f0209bc0de8cc884df010c804808b20de027483481ed063239ea0f6c26f041a07b2137c26f1f020e5c2838e29041a3ed429981e921f641749b39073041a3ed41038fd929aa084475b90ef0e361d6418e92950549141e1068fb520ca0e5c1d9802d805a4172137c20d1f6a06f40d0c20d1f6a14cc1038fd90ace1f7c879409da0de022c80480430bde14dc04e8fb5034239ec28d92130a0e402404582071fb2023c0218397005209ba28dc0432012022c04e8fb5034239ec83783971f02144ca608fd88a274024103808a8a0f38a404c836f07810c661cb94ad0e2a1b8420087e0834314dc2f7906f180e3e041038fd90ace0c640dd8e2904263adc3cd872b0342095e01c82568633301c7c082071fb214dc2f782131d6e136c3869429033238a40d0d05d06de451a04ec08b041a4022045d00900860e5c045809d18c638a40d0906906323ed4016850686334024045809d18c638a42bd90ff1cf50686804808b013a318c714852503d641c40218397180e39ec0d090fb256e00a4024905d1dc2146c7ec83191f6a014c29c871b0a26305229cc187060e1d64362831d01b632ec8394319813a022c8048c071cf6082c18c451b813a022c8048c071cf6081418cceb71a7634f40668e2920ca3cc41b8851b010e04e429c91ea813b3e0418c809d20d1154e20092b9268d027604e92d70e110c667c0809d0aa63f6438494b10116146480485fb20e2010c1cb820b14ae3adc1a590d50e561cb43ad86e1080239ec1dc905d0072145c18c4553a012022c7c08043072e1b0c73d92b7006202b436f82570a0f4174254c3b120c9095e87b93ea813b) (ReplayFast.packedGroup 6 0x19dc0a4927b079605c41648b35017e0bec0388b31084a2cec67f837d229e138e2da924c85e32314463915e85b303a407386c8856b116c1784239851e138a0dac2bb0d7608e405d85a1036a2ca41d481ff033e343a09ec2d9084a0ad409e91971486116c17889e485b3109415a813d178e116c7fc87050dfa519c55742ad847a0ab215ac13d056a216c42e915f12ad0ad609e8ab7139e24d4499915e827b04f422f82b50eee29542128a47092a098209ec2b50eee0aec52a895b10c621940bd8f6f24b220148c090b7027a291a15ac77710ce194c15a82d929510ad632984250932249c0bd94e3056a457c164902f10b1249e329895508ae13fa433c77710ce21a48af849914b627aa09ed15101fe04f497847778eee249c212858505ee2f32493c9730eef1ddc2128fc5280e249c05d8f248eef109424c8927291a1dda493c42502f63dbca0391b501e60ad4057811d05925234582892699ef3c7467b92dc9f5b3eb46f281c51ebd40d67c8904d03723f0a7e2cfc5132140be22b9308a03f12ec948927aa013037422a4ff9949e4af45a04ff184ca037c12e4fd1a25246a25f5c64517d619bc32b94e89f8b275455b895a9f6b06e46e74fb19f2a413c0e28e449b5736ac4c74f9383823bd2792c497092a26ca2e4c595217246542e44777829227243bb8f249efb02fc8d54f6f857602d407d9342827b03fc8fc813c9ea74a2ca334f3f939a256c80b89d49e4b26344a5901713253b860858164827b04f486e4801a64a40d2178d1a705e220021dec48d08fa0efc0fa83bc9b73380c9e08f6e94670ec45194a5b92ba296c5084dad9b5a36e43438db6958b117c0888ac521553b6e2b585d2869b07fc0fd819f0699215e00b885694e747f431f91fb0caa30c432b91d31b8a097c0a082451906008c5394ea7a63e131a74ac6230d0e50c43354e9380ee44d23c2c3f50f09397e32692d51cbd1f3612a82650f9a07e272fc44f0cae1954618819f232a07547a993229caf00fc01e82648f0b1aec7fc855d0f09395697388408c4f189c931478f80ee1e3a700c0772281335e2c38cd6820b041445240b984aa02e26efd07f05323faa6e2c191031609726d5c66324313686262854d263d360e2eb901e9aef01cc3c34d5f80d61e1a6a8c47d23450a0e12182829a7b188c11e825e99ef188c0728264999311648f44c3184aa4cb2615c25519ed30069c28c9096b3054c7e24b0d82a6377a585c25524691efe20987be820309540804ae984aa2d62565c25528c12af612a934a93031acc8f9459984aa16624bcc15322cd098e12a826284bf095412f426584aa099212ec25504b9096e12a825a92eb0ee495646218cfe1882452c255227904fe88f813e85830b04a5148419742210239cc25522c91cc632b91ea8c4b049c8f742c584aa4972123c1bb048d0ade0a98fd084ab0b1412a42ab8502098692b91a684ab2c3412a8153055625e212ac25505560b040a988a50292296456042558cb20b0431280fd2792095421282ab056e09843f788a484c3054c1578a1b16da1cf461c849d047a1fb41308da08c4b2c2c15582c112ea0b040a9897c8557260458582af058210944ff8b0105530b340a486770932115c85b93030d7a1e743cf862521d61ce489d913908c60aac154868d022a1cc4a48498196160b3c157875091371fb444d87f692f30b04583497582a60abc91789f88d7b126435e483780f2153441b48bf8c664a3a35ec6bd222922960a982c113f116c6205849d0ed9164e7378d3d20510fde33b8c0e82a744dc0a943cda5ea42d43374153858a054a0accd5f1b060e84615415382b22b2c1fb8153193e0abc1e6859313aa33244e9459387ee0f342c98980879b054c64f83cd055e30044cf459382a6327c15787ef12b2308c2c385930fea252c3ea865922de17821fbc15324120fdc64f85b1134630c44ea45b182a648241fb84a71b92327c2d888a5132a25344cc8adb15f122960a9920907ee129c6e48c9f114a0b54160897515f225e2452c153193e2ba22d8c95b134226b44df82d5018a5194372874512d908ee32c866d0cd2151c311878082b30564565415d9c6e36441d08e4682b3054c25384d302ba056490482af084a0b0411d88a5065908ee0a984d3117e0cb41e68153055e16c4167823b05c2420c44a867322964fba11dc1270cb219b411d8c771c063e4c0948eda917f054c6e4832d079a054c15783f7117e2254339914b13da4ef455e48bf8cb222fc33685470c0e35dc7378d3d87424062699c1bd1bc9327632c8b3095970f340a982af13020b045658c9f1a7a265a565cacb06592be619d8ac9200e1dec21f8803249d1b1e2308af68b7b196408f8284879b054c64f82b723ce16f4363815324120fbc1578981079a2be457589c095f32b7c06291d119390f361e6895c95d30b044a446c78b7a20249fb45bda3ce16f416286c7055e48ba363c15324120fbc15782c115d21b1c4ff4ae994aa0f4451f4a57a2de44922dec15324120fbc4048397055e0b04212832d0b7a0ff2524c2cf21b524665bf8b5f16f62dc45b485b3143d1c9e24e8a5682a7054c58545bf879643b4878415395d20abc2df89190d720b14160898102a6129c26884250e4e2be41f783f30b62499c69993f51e7e0c4c57141539302109448c82af02a61274393c9c9245e29220a9c15302ba)) (q (ReplayFast.packedGroup 6 0xaec16f8819299a08cc32c80e900e20fdc1a88161079b4b9c17982d882c31094393816107990d460ce90e703ee07fc32181d50b55058621287270ce60d4420282df299a19640b0910724e2190c143871d035e16b49284351976e303c5d3416186a210cc03580731a422a7c19c81608867049c0d382db1ef20da46a0938087ef533405a80af070a068414343cd97560fdc5dd4385816a4eca179c0af199d0bb615d800905be2064566823301d2049c03880bb16520bb417983850712509405c801b002623d404182db00ea37e205cd4cd0cb2021c05c86f30ba245ac33540b9a48e02eca668e55020e067405c90e7009e45ac1d89476870b049c203838394621b72179d247017612c4a6682f30712455c86883ed043e0efc574830b25cd0bce1788673084a065405d8b29072e1964088812706a22f0c5db8aab08b649f416d8c39018a01cca01870b0dca1be4403812d0d52039496188a1259616d4244823705e63aea1a8c673022212ec0a4927d05b630e48a68ab90e061c2c3f686511762244c48a85b1100e193c24e86a90c4e39ac2db87af01221da2179c117248e0654a6686590cca156487385011082104412182f326de381c6f5829d1c410bc6321819f0642169c2ad852c85db491ca66812717a20bb45ca807505e20e24a128aaf010e0d442a686f31bfd0d465ca893517a22abc043854d1bfe19942af853d21ce4b9c11742f1972a01d409384070db90bb649a94cd155e01cc2df8bbb055b455c868821f15d24b9a074c07100120aec074867304660b7c9368c49299a206441589cb02920b6c61c8ad50f9e1fb44de82ed084a491c4e1849d055a26d42c386890c46439c97383cc855b491c0a4882b299a0bc405f92e702ea041c0ce8ae90e06096c0e7873b05590bc605d842513861274923882b299a196417d857f0d12188c873835110810bb616d82ec82e3196415d817b223e2b4462893d881d301c400482bb04660b7c62489ce80e3405c178845f02e2002415d82e3029208cc9368071175e50ec6bc8bc1017e030c0608425179a42bc3d486ef175e125c4a08943127e251432c8127156a01cc2198ac501ae1d0c07480e7014e0acc360851b2002339438680871ef20dc490f87c9200606745f68f6885e305c400482f107062b3c24b8f25244a26da1c1c00905760b8c1c18f3e85e305c400482bb03c627520b8c499159e05c216cc1a1287905c600482df299a08cc5658499070a42ac3ce90eb0f3e0bc4088842509760b8c33b8149079605c405f82d9127a2f2c5df85b106fa453c2e785d122d6138c072921b1589138e132825f033e48b216cc49921561e74875811102e202fc3d187d50f3e44ec92384250cb2099c16c85870d12188c87383cd89c6210216cc49921561e74875811102e2030405f87a30faa1e7c89d84bb121a242c4d98b9f081616c41be82d90ed219d42c083cc85b3030406184990e6a0b648288ac500e60a4a1e6c3570d110e1600492470cb2126415d82e304660b7c9368acb189253340388aa90f3a1e7c3d187d5159e44ec21288391372274c4e48587081619dc0a48cc50d1233ec7ae862306fa270487392e706ad0bc615d82e3079a0e14178443380e635dc56280c3018203a407386cc879b01c49ec43838cb202ec03893d902ca31445684357a29e0d462da8e9485f702e40fd884103a60864a1e42f1857624ec99441e382f649b20dac49f07ed04f636a94e71235002689b813d00122cfc5079017168d002609e81e3168222e450588bd0ce608cc178898d00121aec0a481b51656127c2198b330f0a2c8403a8425166e0f340438916801304f40f182f1131a2d0433988b7117622f450588b905020bec595849f21ae3e741eb904724f630e459984350ca2193c38586e50fda407c403868906fa0e0c1c092270c4616d4873914f084a02fc9738b3701b2189c00480d485f7282c08888b711762d041718f9d07ae411c93d8c39166610bc21d86510c9e1c2c3b186e50df20e2440392270b6a16dc8ab8b2100ea0d7452f8e930a963c0a178c13d03c622f445c915e83c704f415d849905e219cc3bb845f26261e743cf87a122b243643b386fd03c61aec40c82c913ae1aa4326843f087616d48b08acf140601d41ae91a906ae151c07283110cde2a543e38623140a3c7450441e38eee117c98987a30faa1e7c89d867304661264140901703c628142c386890c460bec16494a90c9a455217dc45f26261e7c89d84990ce60a0450285870d12188c40b8a071096211c3d187d50f3a456472f91550501078e22f93130f3e44ec33984990f4210945048627108a21243d486ef0ece1e748ac82e303c60b24a548ae10d5210fc328864f140e16dc3ca83891b9a1ccc5018e93052633b20f1c0bb04660aec59484b108be4c4c3cf913b0ce612643d084251412189c0ca87a30faa1ea437786fd0ece436417d87ab0afe1a2431181e30e7209947f8944706a2053c8e48491174a281a0f1c57f03c627646bb80bf0f4a17723d5c0bb072e1094504884b108e0aec0ff89d9033e35dc039919501ae023443392c301ca1eac65288371a9d219e2fa944306221cfc1b5921d12390e1616483848eef405c4a588471096457a178c13d05760b8c50882f113261ddc40c8c6f059201c48918b308eef044411984b505760b8c14090af0f3a1e7c3d190eb0faa) (q (ReplayFast.packedGroup 6 0x4fc22b8495060227ec263879f0f521e8c86c913b0dde1f548d2894904aa19e438480731aee035c053808d0cb21b4c0b2889501ca189c20e841b05da308c6a743fd827e0ff4329813f08ae125427f43fda02e27b21aec3fd079a1c2409f8495098a1e8c3ea87a90dde1e843b385d50696115c260854d1c021e3c6d080770bc20c4418989f50b6a0d742bf89f3067212c41c494511efa0faa1fec3fd079a0c0609f8457092a131c3ce915906022b5a1fec13f092a27ec567813e879b2b9c09fc13f22da04fc1e684190fde0ff2219c2911c3d106609f83cd08324a9c1fe867305620b3c0868708883304fc1fe82b1083204fc56c834b07fa0f3433984a702a612f421b816902ca12244a4914b0ec227b401d8433010510de20c813f15b20d2c1fe83cd0ce6054c25e8949229631843b089ed250e10ce32c87e6883310dc09f43cd827e0f3421b8982879b04fc1fe89ff29c237721cac25502c904fe583813f15822adc4fc413f93f22c1c09f832d23c244ec1ca82df823e03f4212814105b20b7c311863f27c2225216fc2651906441a09fc13f02f60b8c3d8413f85be2b0409f889d12f90b7e09f89f905be2c1a09fd40701fa4b9412a813f0a52300a1cacb0705aa25f461c874906050e0e21282d886af039462c80d685ff4f2461542df884a1964171812b04aa0b6c17f897d11460b7c38480731b5e395c7bc819485ff25f421282e302560b6c16c86590222188c16f82ff0e121acc039889518ce31946d7849d0fce4884572883286a334f488a43038e120bf614882ea85f73c9456742ed8c461a1c8aa42d985b22bec4fb82ed07fa1fbc58042f1a35230e437c42ed85b245b457d42d993ee405c58042bf8176515a15ece4503763f1a15dc5d7212d0ae680d8d8320390ab627891c7072908ce1c583c283eb1fac883410382064f2a0f1c4990ce6226c34441cd88f250120d1c8930b761f3c2ec417f87a649ea074c69b1aa207c462f407189564e92004c009057a01c43598233057e0bf4164863f294a31fc4c091d30b4a068c259817b084a439c8c280e9090e19c40fa81cd003613d408b80810abe487c3268ead017e078c353817f100a382445a41e3907224d46bb888e839b002431f86b3057a31fc25985a51b8a52620d1cc7f0b4a18fc6e28981294a1acc25282b909ea045c9e1855e82ff1a9c4029181216e217466088bc82e3121c24092652409058698b816f03fd03a68dc8c3081731194924407180120af41814015a7f2518a004c01500120aec0bf926c802b002415d80e900e200544f4800900e2005432c8865149a218c8af895b084a291c52a82df07ee08cc33c90b70f3a117c15d80731aee02fc0b08b290171058632c886507ee294451b8351112606546678a3e802b005400482bb01d30b7c40c401580e2002415d865901d2049c00a885d02c208cc16f83f706a206540e989e51ef201cc6fb8df90532379a0b0c00900e2005442e885b01d20aec05d84251486116c11982df1652279403980b9817208cc16f81270cb20bc40b0850122d6090c0b8866b04ba09fc37f85470326068c39281cc82c32fdc0d8855902462afc4f8819d0101005607480090cb201c415d849908be08cc16f84c70f3a1e7c3d1913b0faa058400a830f022e21a442a88610cf2161c611868906ae02fc6bb883c802b491ca6681270cb20fdc1a88195002a074c0fd81f70102067c99f88411caa02fc20281e313ce01cc13641e39aee27ac97d89e0832b533416c416181d2117c24c8009057649b426387a10dfa0b7c119807101762ca40b08a5310c219cc2128a4513ce01cc0ca862301720bc40b841958932131c3cf913b21b2106449b8689062203942bf944a82e3533432c866b0ab21404271828301ca46ba0b0c07101d202ec258845f0932002415d84c70f521bbc3d087670f3a456416f823302c20c3c185811710d219e41df83ed10a63a4c41e4161a48e109405d84b108be126426387a30faa1e7c89d94cd0cb205c405c816113c635dc05f927505f6466451d40b981762ca409380871e72069c05c840682c319cc24c845f098e1e7c89d86270f461f543d486ef21b253340b08195055a27820cac34b072e533432c80731aee02fc06b82fb011a353c2bf891d219617820b8d2470176533424c89eb0cee35dc05f82fb0afe1a242ee86230b6a439c42040b98712509405c41618ce6533424c8659112216ec05f82fb0afe51e474a868881d301c400482bb01d2078c4ab40e98012196403882bb093203a411982df299a31244ac895d102225445548673102e161c3cf895322761a24311924721ce0f32074c0090cb20aec25880bb02e225644ae8811101a19cc11982df15521e743d087a90f4645643b386ef0faa10949238955128e115c0748953071249d4749894e81d322442dd80bf0bba15fc17d407180120aec03880e904660b7c624881917a627345e78161172601d42308c39208e1d8c21d835d0a9a2ab20b0c0e900e20aec00482df10322f3c1198c49139a2f4c32c892f12620fdc556867905b649f403983d70e1637e46758bb9100e3de490f86a90f9216d48ab835081d301c400482bb01d20b7c40c82ed02c21024093838282c3002417682bb05be2064074812700e20584440801b09da13e4009892d126a241403980810b56161c16d8e3082c30024923819505da) (ReplayFast.packedGroup 6 0x2418582e700ea0c4c0c08db085cf008411288ff047f52940954225822e0c2c3fe41fb828a117c01080090356238c61792d311a506ae22f82d528de2f5c40286a90b6a2e8405f8eb1047d051605e88110012206c08b8021017620ac41c812b24f2208c3d6879d044a173405f8ba08177129ca504021804202f4004881b105a04ac27c84ed1022051441880bb104616ac2c381ab05622d620d5c831103606ac40840bb817612ac0d5c7011055051601080bd0256051441185a903f5051605e802106164cf441384b31022045c24d81ab0d624f0c0a241ab90562b3c41c4145817a0084185933d104e004c00d8083103e0c4c71b807705cd008627f830b022e06ac21593b9001213e42768021119601d40d383ef11a605142d588e30b0e36dc2668e46828b213c18581172772232c473933d183e0b6c715949d05c1008627f81ab08560082011c6730f81008608b84a7097e0c3c27c84fd081e008492f84d109c61a0c02140218616045c9dc84f909da0fbc27a86b1099a16ac01081451b6e008c16a890f0b0e2512011c117061e0c346d480151b5e02fc2aa40218026008c010801b10a6215465d8ce089eb13d4276851b10a601d42af91a11079146e088851b174202fc2948de312060b543e545298522223c16a81450029146e2da851b12064ed414888728a3701d428d8291111e0b5470182111c65146e0888a5f0df243ac8bd44ff8616045c0d5842b2772002447088fb00ea22240d3829107de241c49e891f0626334c382927d10c110ae05e8013003602020d5c1ab123e06ac496800911c242dc3ce90eb22f621820d5c12b0856116c27f823f0f461f54294857f0356177428d85b5174202fc0a287868a5304ac0fd81ab89fe10ac22d823f0f521bbc24a80bd0616004c00d85810b6a3a9c2a3852901aa02fc0d5808126f514a627f842b08b612542c085b51d4e151c294823f0f521bbc0958009017a0c2c035807524a24dec47481ab0b0e02fc47f80d3058e029c1d0943f0f31160629484ff0856116c11f87a90dde04ac00480bd174202fc6bb80d3014e21dc2c383a1111a329416380e50f3114a627f842b08b608fc3d187d5061617842ee85470b6a3e8c5d0937b017e357a27fc00911ba10ac42e88ed110107ee05d81fa885710ac09585290a36109427f45298012117c11f879d0b0214a421289b28b0343ac185933d11b245ec42c45298a521094492452988be08fc3d187d50f521bbc1858587084a17842ee85470b6a2e8405f80d513fa13fa28dc11706160c3c25880bb245113fe08b830f061a23c44908075215e1e1c3d487a3017e1bbc3ea83eb03562c642da8409014e17742bf81fa886f4d4c95c8400883319cc7fb41fb896251ea0bdc25503f50026004812a817b05ec05e835784aa312a0d2c153255105ee0bd81a485bb0b1c09541a5822e12fc61284fd00460d5c0be812b09fe0c2c62a8117097e309416e832d0f3a456420c81a5109d106619687a90ea61e747928117061e0c3428d88ad118e10dc35580bf26750b7642e88bd11ba24d416e91210831146ea4688e7187a223a27fc0fd04aa0c2c62a80bd022e12fc6128013061e008c27a84ed003612c4961927928f60efc0a38c2b07da07ac0db80850abe2afc4408871107a21b443e82cd2605138e2558153022e13e427681ab1f46497c2e6821f042616ac0fdc1fb025512ae08b830b061e2ce223ec2e10d7e35f479d40bd817a119605d812a886f0cb43ce90eb22b20694112941f118d069600980230042006c4258ce1195e21a205ec1a50042004c05e8009022e12fc612802309ea006c07e8c2b03d207840db82e1045110663a4879d065a22f48f6888086af0914180c0fd0c7e097a0d2c021002602f408b84bf184a13f401180fd034a0f8411383010c7e0d5a180c1170b9a42fc00484bf184a1afc6be907e834b06ac07e811700260c3c0d290cd02fa4bc20d2c30101fa045c2e68021002602f4004801b0812106495f8a0d0de2069220cc021002602f400481170b9a0c3425f840f08aa16d41858c55184a0c3c09c8043187e19c42a3841908ca11f421b832c88fb22f4329893488cb10dc1968935120a24b466b8930886f1e743d191590faa177c40a441981fa045c25f8c2509fa008c8fd868f06af091412f430181fa045c2da8021002602f4004830b18aa029c25f8c25061e103c22992e5028205f4021806b0ce20c04196885d117a24d446e888105ba0a2c724432d9e4a1322180c7a90dde035a17bc11707e217347d142df891a11f41fc83be83fb07f4095c25502550b661588ba2827f190c2948264825704ac180898305be0c0409f90b70f5a4ccc16c8aef27ca2b8a16fc30113fe04ac4c1879d0f3e43ac89d92bd158e047c8da82df29b504ae1808419065a27fc09f845f024e0bdc44a849926261ea4377842502561c24039835715890bde36982f688330c045798419112a27fc088913921d61e7409f90b7238a0b6220cc13f060223044ff4383a58e4d3c13242f7883210dc1c182f7027d10de1808ac688330c044ff43fd985a42c21e6c4ad04aa3372180c30107050c0e12a8ee086030f34180832d027e115c24a84c70f3a1e7c8ac913b234e0c0c16f89ec86070f34181894886bb095462f4303827e0c04196849508ae131c16787a90ea60c0a180c41505c6171c1e683fd06ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ae53c9298904f329c656868719351ff624384850ffa315c69748259c52392c3438e468943128493040cf80ae033a411ccf110ae326240fc7c904d9206e3e481a69033041c07b8024902f03dc08380ce902b16a41e04811812e018401247fd9aea35cc24847e797be2f7424845758c7e09921ecc3d90ae904de28e81368f9b3f9c73283a11fc11f2e6eb81c91ecd0f7625f83dc81c7038c01247c99d56033473647c184aa05aa3d8c50f22351eae2a2842a814b074c05247a5a25e24723ccc25502d91e5e12a90528f1f0954695478784aa3cb23bbc2551e610abe4e9877712b22adc61c82810f3a0abc85b949d061d1dde4e8895900121fbc4cf472584aa1c92359c4650b5244b2157c6b3061e440415746b38d6610945228add17911ace15582af884a2712155c2ab0d661082155cded061e0aac5be8a1d159e125424b8c3916de2d743ce93e526662d42155cded0556064418042ab85560abc21084b30f260c0407e863f04ca0b0c0cf8777288e1e1433587870d4215ec18c84ec8f0f187c95d81708f0b195432b850109561a823bbc63f01fa0994259811f2792441c0b88dab0d4212242bd816c855745f41878d5b05562f2c22b849525e50aae21082ab0f6e0c3a016c2550059108607e8a7323e50bde35882f68257108409546d58daa04aa179c2f3025503a6074812a8027004c095416182c204aa038c07102551abe357812a87ef0fdc09543bd877a04aa059c0b302551dd6519812a8ec31f340954101820204aa338c67102550b0e161812a8e8745fc095473ba18e04aa39cd20d02551c969ec812a8b5b16b40954709a54204aa160c2c1025515562aa812a8d2f1a5c09546ff989e04aa36ec84102551b366e9812a8b17162c0954681a58604aa31ed2b102551726873812a895712ac09545978b2e04aa2cac595025507ae0f5812a833b067409541e183c204aa0f4c1e9025507c60f8812a816b02d409541db83b604aa0efc1df025507760ee812a83ab075409541d383a604aa0ebc1d7025502be057812a8b2316440954235846a04aa2d0c5a1025507fe0ff812a8b4f169c09545a58b4a04aa2cdc59b0255067e0cf812a83ef07dc09545a98b5204aa210c67f0d261b3217bc7d70942054c8b9863d267a3db436e82f70d36012c34083b10eea172421046dd82a63bf43238c528db719e480f46d38322062c07e825a869b0d34095430f80120c3a1a7c34f01ad0c3e5e88b75061e272c369829115551b4e5ba8a4b061e272c0888fdc8d9b16942e4430fa18a292c12a812b12561b4c8be8bc3096603f408f86590c7e47ec0a0910704ca0c3c09f86cc8da72dd43f78bce857f0afc095467584aa05a205bc0b70ce90b1e0048a1c8557294c17182c70da61afc52580fd05551b562599410855745f4522849508ae447c15546d3858e0b8c42f86b106ae03f435f84a712f246d4360d2bf091e00ec2c042c7858e04aa169c5c70cd50b1e171817d0d7e0b1c8be8a450d821ea43a982d305021964187c11f0f2603f49e4863f027e313c88382650a0e0c3c6d542c782fa0b8c35f86c10f521d4c259885f02560b1c16982810cb2047c07e93c90c7e04fc88382650d9b05c463186a085a70b4c8f689e68d8305f452590b722fa291235dc4b30d4107b636581ec8253058c9c1407b8252071436d807a870b196428d82868027004c1c24171802605c2038c01300e11abe0099170832b004c0ca43f780260fda2e4c0130b910d36009834c8d47004c97340b3802602ca33ac0130f2d068600981a0863b004c18e4671802644fa309c0131659171e00991948b5b004c7b841438026050a2cfc013282d160600991b68aab004c8ee45298026297228dc0130f911406009920489ff004c35144fd802645aa27cc013228913d60098e3e81f3004c07c44ed8026442a271c01321b912ae00990b88857004c28040258026009209ec77121b204f2207d0951f7e070482543f19f620f561ea81c70392387a1ead1e51eed0ea61a5855e861f33bc90b8c46861b3eb446a81bf1f690c2e6438c8909210bde0a9917885cf167c095422585b623920fcc60103f906ae27d84ef09a2134c1da8c34828b0ea4095413383f204aa08bcd870255033e009818f026502f60098153034a059407d90dc8107004c34d8f21094a5262010c25520dd006e25293c2802705140678009022e2374010822511ea02f4009801b010606ac0c082b103f709543b041ab8042033c08b823f1261045e01080bb022d033e01082250012033c465814500ea07ec24c84c1017a004c00d8083022e0c2c0c0884f1b6236cc56283f101ca1f1c60f40cf87aa002426080bd0026006c0108225010605140d580cf03020b9a067c14508be07ec1ea931303561ea43778021044a002405e8117061e0c349cb80bf0982004c00d808306160604429807505ee46ec0678db110aa17f41d08db687ab07ec0108225028a045c187830d12064cd43d486ef07aa4e5c05f90c887ab002401082251206051426080bd0026006c04183d485cf4e3c42941fb83f6008417380bd0026006c1128083028a0c2c4a2933d0d5e30646bf890287ab06049c742e7822e0c2c645894483f702f4009801b004208940418117061607ec64583f107aa3e8c309882483f7109401081fb047e24220fdc1fb10b2051426080bd0026006c01082250106) (ReplayFast.packedGroup 6 0x1a760048d5a834719cc2c381a282571a6c095869c904f35146a685d71a911b060c5818f026505f641b882682a705f4253815301fa454c1ab91b5114a1b02432c017068e446420140b1816225ea084c4ad001604240b4416b8d464c3c01240b7816e05ac07d816490bb18dc255416982ca05a40b784e28d1f1a8c64c43ad82be10a41d684a88d071a3c341485983863d3a42ac8551f3206ec6f74855839206f46e84837906e3ee40dd8e2e906f072441b484f839206f46f04827904e3e12425c1c31dd1212610281fc904f3d5c0e18dc68ffb0504229866a8afb11e42be47bb8c0e182433747b181fa0992371c0d70dd61e8c3d646d99f2a3d7c0e18dce8d4307040e58dbc8c0b081c0fe45e3805630ea2bbc5770ad604ca2d7c4650789168e14e8dee862b015c012428589121d642714029801207a401441e7840a2072014c48908ee0c540a9816d03ce103426b873f005207ac1428477090a0f144d982690806103426b873f005207ac142851f0de6484c242818b0826110c22383eb041e1a8c5fb803f009235f4a0c8a8b17d10c5620684d70e7e00a40f58285090a11dc1e289b3081209a2142c40d090a11dc1e289b304d218240ac4269996a3082014c1eb0052093442c402984aa1b6420684d70e7e07a40148201000a09541208285062a0964100800500660e8437184d71a762f9c29e8605242500a612a826910b207a40ed800504b200a4142c85d182d00a624381db000a121423b840d09ae1cfc1e286a100520a1418ac8551a510a162228447050a00cc1d086e30b5e2cba014c1db081a135c39f80050b46023c42588270bc600a442786e3062a26ec68d4315805211dc24481db000a135c1a986e30ffa34ac69a86070f7509a642c848508ee103426b873f03d20f14243825504b21a8412a884904b2103426b873f0012076c00285a3062a0c4c13486e310b909a62228447050a135c68d8d0d193609a45358b11052203f44c346e3a1fa1b8c36787b1053a1a1c68b484984b201ac0728445088e0a1420684d70e7e34a46898d5d1942347c5f3868704d200242a3886719722c9226ec1bf1b81135e12a84dd09ae103412c884889bb135c26e840d049a212696384890d01137626b84dd1092339466d8cfd03b221a2424cccb0db3076c69888691a2913762bf840d09ae4b1c2228465188a19aa26bc84904aa137412c824d0012135c43286d919be33bc6728cdb168a219c1d08c0d03c221a614e800490cf2d7c54d829101fa26da2f1c5e317e9219624384dd04aa096423b86a103161044255855917cd1b6643286d90009219626b81d919f91b6626b84dd049a09545ec44d789ba093412a834b03d2076c0f5800509ae168e36c8d290b46305a36cc6d910ab0a7468946d98b46217226ec255091211dc26e8ce503d205b226ec6d9049e090442a936709ba0012430c00912c5217614e8c108db3216436c8d0490b307a412046d984820d2c6778c4704aa33942bd8cfd0d0e1b6242ac8492799214e057802484830954120484b90960e84427cd5d0d0e34a2425cc170d0e309a2d1c50f0742168a424c18b09121214208844508ee11941e282550ce21a0412c85590cd5210e0e58842908f055c1324845868e03241f24841837230ea41cc759010120c681f81c11f650116024804502c920762238443082620c20b5c4b1016e138c0b541f983f207da408c6070bf207fa3c6c64114c5170e16a91210e9247b22c4c6231065028e051930d026511c62c385630b121e342e1438585220bac3a491590e9a1bf41c2843f11550e160358291026210bc455406f82220b5417591c10e921d3423891590dfa01bc35342fd82320bf216ed4cd07090b4e6e282d281d30b740744225859a0892041c6b101050ab624282ac8c4f127431340bd82fa02f215fc2dd057d1dae00482e08b3300e49f542f3831a2042063c0c705e514960c8861b085511ae271849088d3057c292417785b605da160c659058106860c681a085fb0bf4235846924910bf625c86530ed642a2171c2fd0d72327c171859912da204c27f459985fa1ae464f84a71b92021c171881d0b3226b240ec2fd0d72129c6e48c9f107201dc40e84fe90731ae464f84a71b92021c11a8e028b3308d48f842fd8d72327c2538dc9010e0b8c40482fd24a620e44f489df13ba16648e2832f122e278a41cc6b9193e129c6e4808710810bf616a80bb108a0314a3190eb0e920bf416a80bb108a0b8c35c84a71b9220e411f8a8e908b08d435c8c9f094e372404382e3108a20f44f08a6d16122a22422c087107a47f455042e38d72129c6e48c9f02a60b8c4228075010e0ac471448458d72129c6e482e3108a211c16a8af9046a02ec64f808723e2259a423c1530d72327c2538dc905624a22422c4a70d72372417180bb193e20240a9884905aa211442389b1017e5194372874512c9212625386b91b92327c404823512a2021c41e89de908f21144d880c505623ada422c2d51072021c5498841846a20f241cc4610222295c19d80c50c9a29822ffc5ad046a0d32219c5ff03ed0b8e253880902a61ae464f80bb24c20b8c4a7808713ba494c21942e385c64efc4d242e385aa0b8c41c82e10562415a41cc659010e19b4303883d10722a1a41ec0731c0520e69de8a88906f06f46ec45ff8bfe07f2418c069004920b623285a10781)) (q (ReplayFast.packedGroup 6 0x232e10c813290d70c4c45d401b803629c453b901713b10b668b4881880372764004891514d6054c4b082d914ea299c43586b114ee0b8c14082f715be29bc536801b14d2021c4658970922b002416c8a7514ce202414089d924be29dc1f78adf14d90b664ec800905b229c40a9896110f6299a16cc00914ce276416682d892271194a6942d98012126416c8a66921f0b3c486d49723d9242e09a8798921312343cc447b88f6123c3e0490781ca0e523d9c0fb01e2031c351930f09f10cce232872511ca17d428e833289b3000426c85d71159095612a87b28f3709543cd42a784aa0a9a0fcc25503f105a612a816881630954058410984aa0422482c25518e91b0612a86c08a73095429c490384aa504a095c255025515de12a857690230954408482584aa2092051c2550145011612a80448bff09542ff443384aa10ca340c2550d0120fe12a883e8c7b095431e478584aa1e1208bc255022d1c2612a870881070954041413d84aa04f247fc255260d051612a8144839b09540e6416184aa0582038c25500e10d3612a834c8eeb09543ba48fb84aa36b23adc2550eb523d612a8d2291e3095490142a584aa0a92128c25504a1226612a889891d309544bb41f384aa07ca473c25512f5239612a94ce91c7095476848e184aa52ca46ec255240107fe12a81fe91b309549ce48d584aa50da469c2551901232e12a938a918f095468541f784aa07da462c255214513b612a84ec917b095482e48bb84aa3ffa45cc25520b11a6e12a869a916f095475948b584aa418a456c25520e122ae12a8f2e914709547c041fd84aa07f2099c2550265228612a8cbc913b095476b487184aa339242bc25519d1212612a8d2c9063095463047dd84aa338a3dac25520bd1e1e12a8e248e670954801472984aa3e7a390c2551ed11c7e12a90008e3709547d7470f84aa39da368c2551ef518ae12a8e228c2b0954786460784aa40f2302c2551cd1157e12a8df68aa309547ea453384aa3f62284c2551fdd138612a8e0e89bf095467344db84aa419226cc25520d1112e12a8e2884e3095475b426b93d201cc4ad424b871a4e8a0e1c11b004906a612a8f28830b09540fb83b5026502de12a80b682cb064413140e7a31208242de40bd84aa0594a21868081333eac59e8f5a804300c491b400184aa401412a800120d6070c12a80bd1cf200847d9800120d603348308e270496076c04c9067042220c412a9055000241ac04c90670a663f5c0468055030a136c3ef81a90e661f7426c84e109be1c846c2824d049e3b7c836802f0da240fc135862b01ce0a52125c2550002181483541c384263ad20cbc1c3049505b60a982ae817b09540108fb304aa07a4000906b040e3f5c1098eb504aa3dfc81f81b90e51008612a8001041a41aa000c25520c20954802819703b609547eb82550ad2065c0f48e79011e0744395872d0b8a1b840b68e270002185412a8787004205b47138569032e07a473c808f03a21cac3dc84cd017a4d147a887b520b60d2c83385090aa1000612a80bd000200bc019936b1dbe416c7d9836d202105b612a819703d239e40b68fb30416033475a416d84aa02f40cb81e9078e023c73c40bd84aa3cb412a855f20c208d412a855f0c0e112c0cb81e9007e062c2da80bd00b605b463b827082db054c03e85ec817b095404084e3017a476c438816c8c0f09540cb855f08963ad40f48e27019a39e2225c255200a09542258e2704163ecc0df903e8897228412a9005041609540cb8057007e02141b882719062419a0cbc2551efe09c445081970896389c02b8607109207fa303c2550de2419c0e3903e889709540dd8606832f095480282551efe065c71388a104e2082c1028fb303fa3054225871a832f095413880571142065c83386f11091065e12a8f7f0a1609c40cb870d04aa082c1028fb303da3f5a303d00504163eca225c70f0895157e12a900488970954663819920ce482c82d427184aa401412a82711d6a3dfc2af8e27007607747eb90d50e5643dc2e290610c0e3ecc0f791bf20ce0db481f850b20b6071c225460784aa2ffc0dc903e8abf01ac12a8eb504e23dfc713906103ba3f5c86a872b21ee331c833920b0b32416a138c2551d6a39e44508271019a389a138c25503fe227430381fd1efe0dc4100808710ae157c7d9812700aa14d41018d4720aa09148168271035a1c7c39b903f03720a5244ec25503fa07fc7bf9067114606f444e48a384aa07f40ff820104aa3dfc833850b1cf200c445148a586962f6a451cc3b1f65228612a9060913b08047d947ab888a1eaa44dc2551e551aee12a86ba90db0954450416f82de1602350c6a111351f2e3e5886c9137372c44d8ff31b85226e0e48ad2912b386470983a11b15224688492c6862b00ec04b8314911f409c81485d720552236121825c911322fc2154881884649541754169822e03e40b4455f89d613cc2af44b7896e48ec1bf93a090fb087c75645859342287c58d8b770b0a2dfa323c96313b62a1453f858514cd18d631a8647085502c627180b1103121de318910887bf12fc1ef484f9dde310c2eb884f1de11eae22184110f551a866e581c70d4121ce7418e810bae3a12438c47909620be2436ce171966370a233cf8d0bae3e3a05cd48d08ce02e2434c0330a1e0e848864867896216ba41bc2551cf5) (q (ReplayFast.packedGroup 6 0x2460e49a380122fba19ec009067926860048bac933f0024a17499d80124e7a4cdc0091af9237e00488de9333002453f484d80122132437c00910dd236e00488da830300240c0499780122c724cac0091635262e0048b60930f00245ab4985801228524c1c009162126060048b5c91a3002446848cd801223324bec00916b5233e00488ce92f700245b1497980122d9a4bbc00916d525ce004899892e3002453d49658012285a4b1c009162525860048b6492bf00245b949598012266a4a7c009162925360048b6c91af002446b494980122da24a2c00916f5250e0048b76928300245b8493f80122d7a49ec009150124ee00489da926f002453e493580122a0a499c009150924c60048996925b00244d0492b80122672493c0091309249600489a28d7f002435f492180122dfa480c009143523f60048a0091f7002450c48f98012287a47bc009144123ce004894c91df00245b748eb80122df2464c00916f121960048b1690a318e4215484b9dde0724425483f8d820ee40a2480784b21e6239fc40d09ae1cfa3c9c0090f2505a625681688eef23ec2fe8db28ea3002423a81810f811d3627e91068de70dec014459d82921672359c0e101ba096a329c4cd1c89152e7fd8f0e89ff0e24225d2ef0051102625184d083f707ec154c44b034d05de41f85fd04a905b62a58552805305b4359840917320aa40148809170624040bb80bb09fe24849de8b9a855305b435981770de6194c5cd842505522e42379c16d02ee10245cc8901056213fc5cd465382da102411f8b98881305dc0b686530052054c4d786b3081242cc59346b382da28ba329c16d02ee10245938a2f17fa0a2c54845ed851a42bc3d4875305960baa204c16d145e05dc329802902da17b45cd89010baa0b344c58495124226bc92380fd0cb218fc09f910705861bfc37984090d1d194e0b685ed293a2e6a2f6c16d145e05240bb82cd056205b4605887b0052054c4d745b98b0e000224ac11122ed0f26875846285c315fc0fe42618426087c7e582990e3d05b60b6826105c2450c01442e1884a0b8485b9017144d0b860bb82e1079205b42ea849512420b3c26082610f3a456461c9227234e21442da8a030d9a1b5492386a30d1e17b401244959246456c85743c9879210945c68ae714550f2611f816c85c3405c0b6826109660b8442892bf236a29941ab848f0c7e395c2c042e1a02e253a0b6c2e104c2125425384d102ee194c0b686b308060f243a688f711f228ac5c08c390562008c82384718fda194432784710b711d360b686b302ee1d3451182cf20711d3643d81768d67054c0bb87ef129d05b6130817727b624843a886b315be05b2359c17710f61d42329c49505c21acc3298b248d6719e40a989ad1fee05da329d2470cb205dc1678153135a23f45cb8261094e12f436681170a360094516917b15721c2c4908807068e489c22a85b5090a4aca24ac029092a10943298a2c892b05dc158800905c21afc130877685c308d4004826102ee12548d282e111a512560bb82e30052109424a817705c600a45738a2d02ee0b8c01482cf2496463a24ac17711de23ac5c78ffd13510b06158802c80df0a44039806e84c30b0424a82608ca72b9c5c7449582a6405c014426182ee0b040a980290da619e41678425144e115c24a90b70ca6463c130879d145628b4501915915c218fc35489210b92491c07e85b50d1e1bfc204465382ee0b3c0a980290da6115c8c784ff14590b06160894f0cf205dc1678425144e116c4ee829105d61d243a691590dfa1a9c21f919a858305dc3f782c1005210940418b8f135a23b454740838c7e371404142c18012257a0b6c2e302d905de0048a1302ee00a480b8b5482ef00245aa82c11692194c4908153132a284c4648177084a13fc5a68b53093619cc60741778012194c4908a13018a05dc5aa465380120b045a4865316a602ec5a8858716aa19cc24f8a130976054c4ca88c9029249f40118c39208e2adc38185b50fda10d4587876d0d120df40638623248e1724351868f004a21941f5465380122d543598653293a2c3a359c0091426054c4ca904716a90b060048b551426054c4ca8c39208e1dfc217842500121acc5a982c107120fbc2538b4d093a119496d88d50c461722411c5b5004749f416d80228d671acc160c00916aa00245098921018a20240bbc153132a2d44088817684df18fc041423d8b52330a014cb95001209bc5a788f301fa28a455b8b210cb20b04014813f047a1cf41588b9309fe18fc379910684df26ac5148009124a2d3a014c009169e00a44028e0927da248423180bf023e03f447982c1028208f439e82b1172613fc31f87430dfe102441140298012047c5a780fd0cf20b3c3c988f30d4e19341608141047a1cf41588b9309fe18fc3a186ff04ca09bc204802919e924965ca8111208e30e421786f923362a32429c0b510a51d464908751145228bc171949514551d4651782b1059e1d42490ca2512422e1c0a98925134d24865128b8b15ce2482492c009169624945c38b8b156e2c7ca4e887b171124960048b4b22f643ac3ce90b7124310945c244a58a9a4c6a225c4cd089504ae252925f0c7e08fc0958402860b044c182491f8bee17e426d491d8c3e1864131491b815e245248bc2350b4211940ff491583a607da071c4e301c5) (ReplayFast.packedGroup 6 0x7dc27d8577002e04cc2b6935510a6104c2b780890b2a13c427b85ad02be010c05a80f30101057e25e8c1313361dac4fa401783ee13ec27884f7026619c42d6859509d2057c0aa8163048e005c11481f702be055c0b184fb09e213dc099867102aa02d448d85ad0ada15bc2bb816b080a31aa114c247026615bc2b681f702be022405a8577097a04a4209822882bf07dc116815f094e13c427d84f7026616b42ca808908f908b60fb80b5026602242b6856f0aee0bcc1da84bd0086104c114822c876b04cc2b681f705e602d427d830b830216040a04017802e104c9ac84bf09850bce33a814b03ee02d40448577048e08a6179876b0451091e0448577045b1dac116408983ee11940fb8577123602d423584fb03ee022492383148113123c0fb813301121654133856d0ade15dc1da8247002e104c02184bf26b1091e05a82f302a2057c053857f034e0c2c12384bd0d7e2fc2123c15102be010c8c98ca31ace170412385171aad0ed678880898266164409981f7076a15dc60984af09aa08ac26b80c90806196404444d789f626b226ac1f7016a246c0d044af89f607dc09982670ada15bc2bb8413081a214c2e081af26aa122423b8c9518f6340467787e70a2e091a0bfc86112e224ec0bf8932891f1644099446b834208aa1fdc7cb1086375c6ff43779af6422219bc2b113d10be640c84ec85cf40541a9901a85bf449c07c42dd91c622e4368871b116a3dd445b427f8c5622dc066870e844f0ddc01441e58a0212bc9394177896611aa083c3fb005103de9e1802880a703dc2fe80010c121754394855f0e661414029872281ef08d438f4063843e04ca030cdf91cd603347544045808a018c78c8f1101620e5403180fd00c2021c01e814503fe05ec26b819f03ca20e42418750816317f435f40619e1601848078da91ca6086c11082271dfe3bd426e8f16813f086c0fb4061872a041c07b806100c6051416f80b102ed01864698395021603f4030817b03ee168496381f704b20b9ca35882b161501861ca810701fa234c8078063013e205c030827f049a4f7416e864685cf05ec0fb85fd0bf217a216fc35704fe234c807805f00c23d54031900f00c201141ca824d0d7e36e4323427fa01e018413f829593363c3a022c063072a0d74247814b05be011412c86970d760b9c0bb839505be01141ae848f04b21aec2ca82e70d2e05142718063039a0a5216fc06306ba052c0a68145039a0e540ff81f70c7a276c2b886cd103205dc14ac05700b2169424481451e220be420285c707b905de0a2900f0d4610147884063a286069403181ff02ee129c0a28395007a138c02b84d105be0a5402d81f70ae2139ca64833707e6174c3a6876b045d0cde0bb8153010d0b7e0a983b105be021a14ac15309aa021a0bbc1a5029a05141ca881900c607dc0ff900f042e086c78781770a32095661489a482ef06940318489029a07dc25e900f019207fc2b881450b8e08da031c1a5091212f40a2804509c6067c12a8177201e018c02f8455028a079212ac4a709a2069424484bd028a01142718759033e054c04384d507e607949aa817b0ad617ba0f2c1d50b8d05de0bd8045034a067c0a284e3091212f4807806300be018422a85c7091215ac11494b50ed50596332826480bb27ec0a8815f00ba17dc0b2817703ca14642fb84650d62130a0f2c1f110e105de4fd805d0bee059428c815f02ae05440f8857b0a120ed43e1920b066e0d2c4fb88710e4222ec26193790d2a23d20b2cc131091017602e81650d8622820b2c05d13f6057c0ab8255052a05dc0b2846503ca15420b2c3b50f860d9c0f2800502c90a564fd81f10e6d09562fe850880bb05dc0f88295039e09540438d1102a617943e1884902ee00ec12a808500ba021c0a989fb02be055c3e1878f02c909560bb81f113f6057c0ab85090bfa13341b38c1310e2059601d857b04aa1afc34a81650b4a1e12284c1f10e3d0956289883882ef27ec0f8885702ee1c7c0af815702a20ed42fe84cd04aa494214ac9fb02be055c0a881f110ae21c43998429052a05dc2848451260a0de41dc85c10a4617f490391088a1327ec0bb815f02a210a40c6850906860ddc22a85230b8d14264fd81f126ea14240c08737899a1c7a284c15727910a562bd81f10e4227ec0ab889d006a21c442b805b0a1248840e38127027248dc9ba871304ce1cdc14a42558b82464c34a910882ef00a44ba817704aa0ed471e49fb83e218524fcc51b290927de2bd85090abe0714390491f9262161c4964177923e05da4fac6bf20fd09561bd8255005127ce74b80cd1cb1028e09980a30d2212424f6c55906ed242e08e84b309c61604485835c93bb00146a082990f1d276e23285a903fd276608e885293af07fc9bb81f693a703f4340886d185612240ce831900491abe812802884bf37142e4910708ca274c18894930836156407286af0486097a4e9c46512520f0465583bf117e19c428d848524c91d56339849d0eaa1a2407287ed0d0243ac8ac8147186d2746899917a939707ac1e041958d9a06524e2c6bf005926f619f80289363487c01449af843e084c0fb49ada48e214a4d5d04903723ef24d4c73f04d1002600492448b0b00242c246478012191a415c00910550896004822488fb002423e4919801224624bfc00912fd269e0048ada934b)))) (q (q (ReplayFast.packedGroup 6 0x13a4268458d87120dc22c4c0411f5609443eb908b0cc61fca2bbc49d2555157e03b8653034d157603e93330f521bbc035879301fa1d6491982408ab711dc120813b0f8102de2af80b687db03fc1f642ab88ba1ab418982aa8ab31d648e184548a53046c4ec441980ae0c9420c44f78966060433a44dd83020e521bac54706e913062e680568907149c19a447182621152237c0fd0d02052c23284b10f26109436989d31856114c32a8657033a067c0a0867109da022419a807c889311940454439846a015a217c88105d610bc3fd442381fa047c0a08659027e1e4c22a83190846441c31982ef025e0d0c27e85910c19108e1928557116510661b08407937a0d9a1fcc5470f020c92156c0c7023e196425980fd248e18dc31f813f0e861bfc24782ad02d50fd62a3836687db12b43cc43ad937a0fa21bcc9bd00510dd618886f282270a34089807308450dce0148d1d06c9097e46a862304bd0dc64de83e486df05441d6428589060a1219bc33712750db6035884a86d71b5429441e58b520792125c4b104950d2e30c868285e7011c17941098022042217bc8e905ed02161a5808486d30d2c203432f86960cba19ac34b06690cc61a5833080530de4014436786e600a21b2c37500510c9e193802886c70fb4014436187ea00a21adc36b00510d361b68028863f0c7c0144323864600a21a1c36700510d061b28028867f0d8c014432986c200a2192c55d00510c861928028861f0c8401442c7865200a2160c55900510abe1b480288503156c014425186de00a20a1c371005101f603e802880ff01fc0144131868600a2097c3410051039e16d86da80f700d403d40878d820d3203cc6d30285015e03c8087025e2944128867300ae054c15780e708b6279c1488073026104be128812f00ae021c0a982af01ce129c25e82c1093a106414082c707f20c3c31189d0861f116c20a825f18721dfa163c0e7010e015c12882c1025e054c1578419050200a403a849d05aa044420a84a7097a1194163830f067e188c88391b31b8a1724a4984cd0b5e069408b85a70912146c4c7433f82a60abc24e89d0861f119424681cd0d021334072858923650b1e24e811108b61054163848d0d02039409688330df6188c86c825e858f119420a83c325b615fc2e486230ea90b0603c808702a60abc160807315610b06097808700f2039c02b825105aa054c157811108b60b045de830f017e527c2da86ab0df20b1a187c153055e044422d94630e0a1bf4163d19b15610b0616a80c50029094602b808702a60abc03c8bd514a637741488ab2825f04bc559812f00f2094455842ab914e0d7a128c08702a60abc1288057025e2a6444188871872008c82382b1277a11c2128c9e7025f015c0438153055e01cc14880e708b601e40978a5114a619cc098c69d110104be02b808702a60abc47680e680af021c0a982af01ce116c20a84a711be0b1c4758111127a01cc0988981025e3d4c1408659208e30e421d86f9025a039409f825112f24f0c66c833f15e219942ac826509ee4b1c86680572429094634e9006825f04c44c080870052054c07382af025e0b1a098c93d010e0b1c4758079128a039c0988153055e116c7a98281005204440398673093a105432c9047187210ec3b186e50df21fb48ff91a901ca04fc1288979196e15fc3448623082e0d6c88342518052031496592a4826301e44a2808702a60abc163893d00e623ac61c86e5026243c44bc41319046455a097c8eb08b6411c21d8af718721d8a095ca592242051c237876f21ea1e62073c0e7084a23ba073c07901ce10945e587ef1791039e2128a44810f01e435f808701ce01e41608a5081cf0c3c212807901ce2f2456e8bca81cf0c3c04390b70f3a43ac26e830f010e42dc3d486ef0f3a43ac03c86bf01ce45ec15740e78cb21e4c07e91a5236647d49e4813f00d604ac07384490a2648cc128412b81fa4f248fa811f0cb21e4c68484550e620da486f408791d60c3c03c894509322b3c1634079855601e4043812f0f3a020c095412f91d649fc157412b810e0c3c85b91c511dd03a61a29480810f021c358807905560abc24a830e810f01e431f869b0b5212cc15582af01d20c3c34e949d02561dac9e18029010e01d4719412ba93a04ac14089390b862212074c63f055613040c080e91e3101e615582af084a2914163812f00f242da097c85f04de0c3a03cc79d22b201e414091a714a501e6a4e869d0aee0c3c22f86370f421bf43ce91590966217c31f8a530cf210e4098812f00d6039413286ff13ce067c2838079091e00a41a089ec8aef0a444f3425784ae1caa2afc13b09d90d4e1a98e40857b1b6415e81c91a651426221939a89ef122c1c7888885530aa43ad4387870e16321ffc3ff005113a61fc802889bb462c14044d79cfe516475e44d59d7239f40668e2c891f140424744af8246004c276448f895649ca235c4830f31100e1f98f5b00824714201871c88cf119c0de8fbf0bae3f02201c64909d6441c618437b93563e2a173c37b00520b9c6fe43f3a38a4b1a1dac9f31b5d0ece1d8942c86a7425c1a9908c85e70ecc38e4247848e3d640df8f72848f07140dd8fa8845b44844a7422987e600a20b1c1d5002d057e2308fd1083502f66ce84cd1b35015e02b803f0101022623280bc808721bc158888a802f) (ReplayFast.packedGroup 6 0x14540f88d8b00620eec3869113011e37d410981d10ad2386a02ac055013637a46fa81dd0db60e5470a8e1f0c12133435f441f8c12015a02ac09b1bd237d40ee8d8b03b6370c018841f0e2a1b8402a87e3072e10ca02ac41f0e2a1b8404d8de91bea076c6e181dd1b1600c402a8895086702b404682051b2d107e04d8de91bea076c6e181dd1b1600c402a8e190a220eea04dc0551c32073c04d8dc303fa10cc293850b0e5643dc2658d9f083e0bcc70a450b80aa3864a488d9709c21cdc6fa443380aa38647098e15013637d43a684330c12387a219ce171b8637d402b85d71c3608341098dd50d4245246cb409b8e62138202acdf503d637d402a81df1bd1015627086fb1bea370c0f88d8b011e10cc70b809b0b2e15ac2b6856f1c36142c1048dd5084e447402a450b8de2138202ac61b011e2f9429a84270e56171470a805527123c9c658872280ab37d42708267035a015414c87331b2d026e6fa85fb1b8607c46c5808f039e148436d87210b56386c1cb809a8867370c6fa81f11b1600c429086db0a160eec6fa8dc303e2362c04781cf0e1a1c5488986e108020e5c70f84330b5615840e846db8db638643a68e170ea237a470f87550bae386c6fa871b09c11e061088e108eab37d43aa80568ea3386470f8df50ea21d563048e148ea31d3470b8df500ae175c1038e1a8e9b199470f473785321cce1078e108e63093c37d472d83021ca629481408e471664709472189c237a46fa871b84221bc237fc4e10e2a1c5c37086cf0802362c0f88e190d0e31c237dc29d1c091bc614c8e108db71a5470f46d9853237a234ec3ff00ad1a6e6cb8de921aa386a341c0fd279117ce01e8284854b04d40c041898be6062214bc2970549199e0d3827f09aa0a643f0465392d232944b546498c92371433286a08c93006c43f886f0bda204a1a9c3530de50a5e14b88008c5b3f8c7b28df11f3606ec59146118322063c1528611052f0a6414b8fd28c2306440c788010549183e73f8f87210a4c2c840460d9d5e0334738460b8a9a425a2fccec71d86175c76243b9827613e43c583b88b2301fc2c845f7937a08a42c6821322c517ae0ee81e9057d0ce61bf83a30f7a1dc419c87d1286200a2079c6b901e5172e4de8372817702ec02b459180fa00922a9c211010d14ee10281fc816702cc48a45378826121424480a5004914c62fc853d075114162d4863f11e113f623c848b24e511c610e8132877304742384315933e46344a740f3846a0ffc19286110c1e15ac2e584fd0cce500407985c6848704bc01441ed911e182c02b41a98b9a1a3a0ccc3a90a7614dc92040f38a460d9a015cf2300561c348898199010e090c0798eed1e0e06e477d820d1e8e082c86a8e98805703cc776802b0b323cf20ccc2431e0e06a414c8f111e6606641088f46833303cc776802b1e7a090c0cc870d1e0e07b41048efa805703cc121802b062a0ede09983b903ed0c560158465062a1cb4370802b072e03cc77682431e0e100472d43158056090c78381a9076e0ee472d808f03a215a414c83151e8d0ede2988f4480570edc12180f31dda3d6c6d9802b0a0a04cc7a2851107761c34889853184863c1c0d48ca901260a6474c820f1e6514161db8f5b1b66090c0798eed1e0e3c440f88e5b019a3a641058efb0c5e084c7a343b79e2203cc1218f07035214c40fe8e5b076e0a6479983030e5e36cc066820f1d310ede29880f3048607f47a1823500ae141415f83b70b221afc7a5454f82621d640144531846a07c47a280571e86175c7a382431e0e06a410882991e6514160798eed0a1606a42a68505008e07c47a2846501160cc429384151e921a1c31691108a0b090c0798eed1e0e07f472d8523268e1c4c37b8505072e154a282c0f31dda00c4045832f0096010420a8ecf1b6601d40774137826e0262079cf1103d203ca18ac2111e6503ce12181a9072a09340794243862a090c72d8eed00623c4410281df040e080474c8f451e8e3bec28888411e450c560ed8f108487077478841cb884a1702079cf07053a3c7a043c0f3010e3bd40df8f0a81e714140e580f31b523174121813302f6147c78886f100b2316c6d58f1884870c542bd8242862b072c28c8da901e614140fb803f0f26316c18a83a9010a016493243158396050c78840f39b52141404381cb1e3217dc2f5817b01e634e411540f3839614142fb817b0d8217ac043822b01e60c52282c54f04873c2c0438ef503723baa110c7592115021e0e581ef0a7a317462d80870442403c0f0850511fe09ec3884221839614f410b85052819021e30a81ef039614f4681850503c2514c10a80871e1e090c11045058c2a3bfc47f829904e63c3a111c03b023e02020f7c1cb1dd63c2c0e28da91e2214f40f786490285088614b8f088397088c7898f0b039608846d442239e263e4c7854221a3ee183430a8eff04420a647874221807e016c0428eff0442088c7488f1721aa1cac3dc85050af60112282cf171e2614c478a88c30a0918368fb854f83c20112282c5050a9d0ae615c860d00ad19260ff88110a320ea223ac94b059624344ae446b88ea11aa323c32500ad097e25884250f26097a31ec6990c5626f401e803b04821152315c699137a4dbc04083e5090a1d622f7c479121117961b384030051174e256810b0f3116be27484ce8b23)) (q (ReplayFast.packedGroup 6 0x1c419483eb079a13bc43a886f10fe142c021d1c5092e010c5d143cd80e20ca402683b1039608d420283eb091a122c23c834d079a142ca1a87e30f3219d40c0816f82de05021e6c3cd00e20ca402683b1039608d420283eb06fa015c0f7835b069a0c4428185230a4e0c840fe84fd014e0ff435f84d9213e1a1c4128f971d9a3f242f190a087fb2ab454d83fd06590f360388329009a0ec40e58235080a0fac02b83d106b608241e685230a4e13f435f8507a10242142eb9082879b01c4194804d0762072c11a840507d6122c24684790a124c8c25f850b0a0e0f32285c48d08f24a0417987988a0f0fb4531816f0e32115430b842a839701340fb81cb02651386277801108f7109438e43d183de26921d7c52318110db614c88551b7e21647b141ef809a01c41ad834d03de1a82185c3eb080907be1e88071069a0ca4100820d041608d40c681ef08f610141f58479091612343cc8675008e0c2a0f7c1ef06da0ebc038835b06520d3402683d104160834100847b0fc610141f5848b039a07c435d86bf07e111ee02683b188ca0ec40fe43d180e20d6c1a683bb809a0fea0f7c36d075e013411a81ee839333e463d81c917b90db61d7807106b601341a6836c875f01c41ad834d009a1a840ab814f009601341d781ff0ba60eca1d7c157009608040fe83b301fe06021b6ceef06da3692199c40d250209020fcc1ff0a460eec8b9832e80e30ccc1d783d100e205860268475065e166c0ff407180e20ebc3d3833302c2298c0fc80af089213bc02385cd04aa298c1e6c18107990956246814b02d507e61e88071075e01340ff85230116012c26e4161895a0f441d78333009a149c224808b02c2300440881f90bfa3ab410d821704aa404a1e8c23506650ebe199804d046a1dd2199c071009a0da43ae838908ca0ec41d7877503fa063c102820728e24b2408484e3009601041ca830da59e0602084c7c10f321ecc0c04071894e0ccc29184490762022c0258799091a0cbc08484cd00820044006800b02a60134038923908f6082c18683d088f747144eb43d1865e054c8e2808b00820eec1078483134a38ca038c4cd1d5a18040ef8057013a03a41d48071157615841e889a509ae082423d8549090637c46ce87df1bc9120e03a830912da251c3f7886088f73a2476580cd1c890f462a6855e8667054c02683d10666149c452844903fa0e5426682010406081434c84d7061a2692224c047089111d6023846506610cce0a983d10d323334026847508ca07f4101820508f613341da86cd13360ccc883447b82a61a648d9899b09ad11d60a983d10d32333402683311962011c36681fd099a0804101820508df135c15e89a487a301343ba81ff008e022c198852719990f0e32584828777022c02389d686bf175c455425f8ed6266c03040ada5d613b202cc36100ad0136283835f0776013423284e90b52128c11e85f5100e13f2026c35f07760c7c295804d015a1cfc0c5831104be0f4402c89351276202402b89a5126605fc01189bd24850166188818b009a02b41af83bb063e119439f852b04be0f4425184e900e601642fa86b707861a041c58259049a171c33592e908370b04215405988ca14ac026835f094602b43c9873f031607640f585970b8e01646f3881f0e3e0a748938df3049a13b202cc04d0e7e020402c855887a313a44048057125a23cc33b8149124a2b54924897307a2249a12fc465094613a440480570316097c20d846f12b627544878adf132226fc1e8d24707a111be3c9818b00e60a4402a80810eb23fd40f583c30716171a20dc80900ae13a44f4896d02223f74146801b248e2ad456f8aa107a31a8c2c6425f894613a4158825f08360f444d282e8883725a443d89e287a31d2c89d90d90e920ac433b8465093a1a342bf85f507861a041be80e5191e106c22d894684bf0ac4404805709d2062c23783d115d6272424e825e87a30ac433b847512ba491c167919d07a216d4347895284bf119457593e30292440c166843113260ba43c4825e88df0a4458643bb8a56013419a8645077510ce4b682b110c110b62a680771c16168c3c343bb8a56013419a8ccd06bf11941af8045015a06021afc0ad0302013423281eb084a11ec3928333072a17d412c87bb0d2e1afc33742538cd60cfc22a40ad809a062c25880ad04a601f41acc46501fa13b2129c52b009a2bfc19a41cf86b210b41af40ad81fa026e9e4846e80ab13846fa809b03b637a414e8e051bea026c0f48d8b03d638640ed8de90ace015470e84e10d0e023c4348e130a1a02b42c78397258e093488440ad9bea026c0f58e1903b637a40f48d8b011e094a017cdf5013607a46c581eb1c32076c6f4856700aa38742708687011e21a4709850d0baa0a7485d8e050f8a09343708d9f005e02b41cb8890813737d411a84e100aa38746e185151bea015c04d8e190d0e10cc70d85630bae385c70a81cf1bd207746c5803107761c5c367858f072e2254658923106b6012c8cf875c839f015c04d8e190866386c70a85d71c2e015470e84e11b8637d45f08be3039e07f4053920b1c26166438686ff22260e741cc90d501a20a8c15086eb0f2110ce6fa878109c237d410386d88137138402a8e1d1b8614546fa81df03e237a46c5803107761c34889809b0e361a6a04dcdf503be37a46e180551c3a) (q (ReplayFast.packedGroup 6 0x4ca69871d081a11240c6804d02c621442a185410a7a090c15c93570d863014289401783a60eda009c5230a3a0ae2002c07106b600741ff8057002e004c2668133118604cc00e8013099a001400b81ed00e20ffc02b822909d20d6c194804d134a12f41228afd040607f405381d5058a1dac13a825d0fc6096a099c01d00261334002801700e20d6c0268133024a05f41098207134a3c1479b8f351df2531474b417d809a005c092801d0026133400289a51e1d04961088470800b005c038835b069a01340028133185208440924133841a232a092cc290a7205f4103836c800b01c400e83ff00ae004c266801706b60d34026884f00e20d6c1a6804d07f6007400984cd002e01c41ff805706b608241008125104e001414c8830824b007400984cd0412080403881ed097a0ca40f9812504f61152009c07106b60d3402683f10266005c038801d07fe015c11484e9097a0d6c02684a709a6004c0b181ff111e12a4023815702a2072460d90e080270074038801707fe015c1ad804d0026079c0fe8203134a141a0f3c071003a129c26984e902ae2fac1c141d5866e05244d2817f23ae0ac455041c9a83a240a009c071003a005c114804d0b6a084410381fd014e004c41d93b710f1004e0388329003a12f425384d309d208a4099804d002e07f423483ff02a215cc8ea80130ae6475487084f303de038414b4133839201c400e8413088e005c1ff805706b60ca41a6804d03aa07fc360888f0266214c10f821900d10756206801700e200741ff805706b60d3416381d5008e02bc17984ef103a083c10981e6858f082410681e7934a209a0e4c01700e200741ff805706b60d3402681c903ce0824100820d104e001414c84d883cf01c4026834d06b60af20eac01700e20d34026824103fa012c0c781d303cd005e0ea83b3001a007400b80710452002c06584e9239a0e54266827906b60ca41a6804d097a0b1c26b876b04ea096a163c3f11349075600e807109d2148c1ff82c703aa47142d542c7809a01c41a6832906b6007427483ff002e0c9c16384a70a4647142e9810b0b560ebc27d814d05f20c0c4cd89a503421a82181c1f70606082410584d6860707dc1818e7f210a38cc7dd8f870c5e3f7a181c20f0ed612bc03442c7899a0c0a051c1df0089005e038801d09d209e4253852304520ffc25e804d0b821b0c0f880af058e4c7400b80a31e36055488442798a4610342e08332824b019413c812485ff534c3cc42c78b82055c0a8836f22121a4c8c9427184e2033441b42c5894e10342438489058a0692091c1232969028e20680a323250a9615885b8848b226c1af800083df091414b41ed82a600720d9c0ff095a434c29480ac82df0604181416981fa0602030ce9f1b9e033473040538ad64c8a021c73b1b76033474d401d83de01c41ad804d008607540b4877500c20074291821b134a404c78d82d2803b05a40268071069a0d6c0218061042e1dd410f80bf003a07bc0ff81ed014e4d3c0b786bb0d7e014c19b8149134a4ec20b7c01d009a05a40ff82f309d61dd49a780710086063c1948481090e07fc618801329690186021804d02d21dd400e807103de018438e852709d6074c0c78329069a05bc10a881d18621e4c13a825c82df0134038804302d207bc00e877500c20ecc0ff871d0a4e26944238f0e80c30ca41a68047058e07fc756850b0bfa10141f5821d134a01820b4c01d008601c41948235040a081c0b482c70646142c18541698086081c102820103ba08d40e9818f00e20ca41a6881d025210140b484e31a6e01a40c081230a0a11f20b4c8e70d020a940c0806909f104a625f83eb04aa11e40e687990772060200ec04303a607540c781ef00e20ca41a6804d06420c9c18f8129003a10140b481dd040a0fac12a81cd07da06020b4c071063e0074202804d069a07bc02181d503a60c841938129031e12b412a81690f321f8ca1a416980e20d341ad804d063e007402b81ef008607540e9832102521b0c0b4821b134a40320b4c071009a0d340f7804303aa074c1908327063e04a40c7801d080a095425694350fc619d40c0804d00e20d3425681ef008607540e98321063e04a40c7801d080a0ca41f5848b286a1f8c0b7401d80e20c7c1938321008607bc1ad8329069a013411a83610baa07540e98129003a07fc2fe8ead04362694307401d82d207540c782ff085600742e38544803b12b40e981d503661e4c00e42ff8c7250d20b4c2350d8607b40ea834b286904a60c78207043a087c1ec81290bce17c417781ff1e3226940a881571aaa24747934129880a174421589a500c204a430c9434825312fc206812910ed010e212804d0762010c0b483d100e20d340e58235041a084420285cf018e138417f81fd008e0bcc9a7881d09d630c4009865907b90bfe02683b1039605a4038835b069a148c0f891cd076a135c0c08f1b0ff9072e09985c103ed05a697c8c6d0bce04ca021c3d1009a0ec40f78311079a02fc02181690a4607f405380d30dce1bac3b887a3065a2a5c4f28aa52762126c9494169808601341d88071069a4a04179871d072a003c084c2ff0301010e02683b1039608d420283cd01920f6c038832917f607bc1e8834d064e12b402184e302d203e43968108808721d4437804310fd0f3602683b1039608d420281ef07a2) (ReplayFast.packedGroup 6 0x54102820f000a007200ac00f002608d4002804d002a019406780dd030204ec04c809a81bb001401540cf80ca004c00a80050056060409d8139001a08d44d2810504061dac04c80dd03e2033c120846b0d7e156413b88c6820b01940098015030204e4007800d046a015c00282311a82350c83e907f03be1564331948281eb060401540dd80ae001402688b103fa1afc23284028137015c1bd8467019e1afc81a4065802a00340268065013603740fe800508ca34740158181020a119468e852921a5037600281a7001e004c026820303ba135412389a48137003c00981df03e2001402681a70fca1f840388247012501960078013000a013403281f103be069c71c87e50fc201c4049c3c70126023c72640658026001411a805700ca00540d385f9019a21cc0158157061a00a2032c013009a001411a8057034e17e406688730056055c22480278a4e099200ac00d000a00541f483e7075a51341a383910662022c27785270b3d005625e800f002608d402b8005009a005411881df03ba009c0328137034e01c40dd889680e33a8c0668e6280cb119c1bd4027801e0054118801303ba077c11a8057000a054c4d2948f2262135200ac00f0026001402682c90406009c03289711276054c00a8860804f009c032c04d000a004c006800f046a015c12381a700ca01c404d89ab038e06f47d4409b9f163d640e08f7280e309447d586630fe60212032c7d71f223f0c84e91cb1f5606f415d872f2129009e009815304060b240078005009a009c032894728ca031437280d31d463a747638ea50c5e0352032c01304060b24007823500ae0014026801500ca1d2457089ea80cb0b24174925f066d0056a3280c50dca034c7518e9d1d8e3a943178014804f278492f8aa30fde2a82007c013001e07c41008209046a015c002805b0a3a009a02dc8e1291e0a647f38fe50bae3fa2013c00f08ca003423d401d9bbe00b2007c01304020824105800d000a003c3339357002f04ec015400f8026082c00282010412199c006804d002608040fe8523031a016c0d7400d802600140238041001a082c10482010ccd00360258047072a0034020800f009a0422006c04d000a003402584a702ca133a006c04b0082011c002804d002e17bc0068323047a069c00e815309050076020800d0096011c1ca809b03010036008800d001600742568612803b011c009804d000a08d400b8041001a002c00e925f02a6015c4d2802706f2032c0bf827f05620cdc55a8a9b154216cc55340278906069a00ec04b008e004c002823511b20104013832f0a46149c0d386bb0d7e0072013c04700960e54020830d00c900760138005009a0072032c005008200a200ecf911f86065c84b4017808238e2009c005009a00740798013008201c461440138f260134079801d13e2001407982b90242004c026818d00b6005c27981b101ea4dd403281f70d66214a032c0f500b64dd40c680dc802f00140098121009a058c0c685c7026a016c21581b70822115403280170a3504d622884430ab1048607983bb00390376361858b01ba06ba07ac04d082610342c581ca819f16a42014065800a004c045804d02c60634215841101e61134228845300ca1c44014827d044604840fb80cf0db903ce09a8005002601340b181e7107e03cc2068411066a106a079c04d003a0014009813503ce03d40e18db90cca31040b1883f0b8e0edc0e980f3066a442416f81ee81e70014009813503ce20fc02681c3003a03cc07a8db90cca0b0419281e50d7d070e0028013003a04d40f380f5009a058c41f85c7076e074c1288fab081a07cc2158d1904421d640e1926483e713cc48b83a881eb01340b1883f076e074c002853d042e10ac0f7805b04a23eac012908b01ea18c43ab41ef88ca206a0f3c135000a004c00e804d02c63d6c38e808b081a0b040f3818d0b8e10ac318818d009a31f4129891b13f1079e002801d009a3e8209ac01d000a0134020804b00e205946dc40f3800a004c026816303ce497c09a8047009607fc0f7832301e616aa0f7c1ef03f2128419741ef82ca472a09ac005009a058c00981e70b8e12f40f9808b066a0edc4048409239610340e983a90cca49944fc851b233e07bc09a9127250907ce002925f009a058c00981e7058203cc21581f30e3a275c6c6863103d907ce19f804d02c60014009801d03ce171c25e82c10856104422a83b703a627e47d041ef845e08ac0e9851b0ed507b60ab919e83cf06440c78abd0395072620189d6803b001400e89a5201506be5a184ec82671e4c22a401d803a1094071c04d0396074c002801302c604cc071804708ca1c72099c04d0396063c002801300823eac5a1871d05721eac23289db0b4204cc0bec4bd0b8e1d6417c41338d7e408a07cc5c70fe5038e002804d03fe07dc361821b103500760028013009a01c400e821501c64d540268163042a0edc0028071039610340fb818d12362d0c27180f910a60bfc12d852501c21e4c38c40e3809a0014038801d042a072c00983b7011607dc48d80e30a7a090a071c0e3035e1daa071c18d01f2214c0db812104e6038a038c047008207dc10b881a803b26940c68005002601345a1801d03ee085c03884ed00b6206a038c04d03ee085c002804509aa04ec9ab401d800a00740ab802a803b00140158465000a))))) (q (q (q (ReplayFast.packedGroup 6 0x17548ec41c38baa275a0e0c77700ad06f62aa8056836f0b8c02b41b18bfe015a0d7c5d51b55065e2ea8918832717548c9418d85de015a0c2c5d5098505fe2d6805682eb1754a64416f847e015a0b4c5d509cd05962ea83aa82c717549b1414d8baa4caa09bd26100ad04d635c8056820f180c02b41018bfa015a05ec5f100ad02962ab80568113175435f40618a7607fa00cc0190b8e1d62021c019010900ce02184e902a61a64019405f871a053405240338086202402b815307de13a402f8101006601840448075128e21844b38adf12dd02261cb8dcf1b2210dc6f8821b040a26948094061817e015c03b854d0e8a1bbc3ed8e030bc2081417040338066040409a805f0086202402b815307de13a4002839700c2022408380771b2238dc05e80310b32023604694c2820f3ab41cb89a503aa03ec26b8437040637c2080c04307de12f42588005099a1c9447281170912169c2cb80a3006704d40218045000a23940ef805f02a613a41cb875b01f600cc6d38db1026e166438a86e10e1a444c3ad83970532100486a83b50422363a019cd951b32364c0198d8881f701d403b84328147032c11b80190b8d022613882a880bf001407d808903d6165c2d38043048221b405184cd031613a440484bd0962171c0808531016e041c0c5819d05f246cc02f41078316093c0ce82f9063a017e02f825e8203001407d80890b2e169c0c585c70086028c266866c81f7010c05184cd000a03ec0f588670716041c2f440fb8086028c266800501f6219c1c58101020f147c0c585c704b219a2080c0fb02f6028c02184cd1012015c43e888e81f7096402180a3099a040407d84450cd1040602180a3099a474a07dc2590b4e165c02184bd101213a416980b7a4ca0ea2051c0050145010e002804301f6028e47281eb0089010e05b81810086041c0518135020104de6d18e8f019a3942080c6bf1de503ee05b8180814702dc0c080a30326061407d800500860e5c08081350086041c35f40fb800a02dc0c088e50b2e169c2bf80fb026b001431f87088147001405188e482030404090d077117a0a647f140fb896202dc0c081170e4a137407d8043020e015c0028121041e0824164818101ca171c2f9875b02de206409882270a8e178457a87cf21d604d4329927b066d04d60e281b91bb5048602183970203145c4f740fb816e006400880810316063c0c68191016e010c002839701f60404016862d057a226414e8b23206d04060c5818d044e114434f864881f703ec3328dc481f7010c0c5818f031a0d8c0838005072e18b401684fb23b206340c88899053a3e9c7068e730c5e40ea05bc6d3016e010c034800501f6013e0ce804e81bb0a042e340b7808601a405b811d26b902de258835880d312c403e807f0da602da021c04306ae010c3698068816312fc2898285068a040429285c880d30484258800506d20e241e285a9026a271403483e1017e02c4021857f00ae04dc2a380dd27a21d1206ec38901b904de2d489c5017e0e2402b947d01bb1ecc2d48681028e269419b817521d61e7499980dc826b01a4258800502420da41c483c50086165c2d3813b02721b4c12085c707bd01a6258800502420da41c483c50b5202c42d38057026a01a40ef901301d226941d4854d204d01a6021812106d212c40028389078a16a405881350c2201a409d8241097e0a5c09b94710eb214fc30e8670826f04d4258800502420da41c483c50b5202c4021861100d204ec14b85970b4e13b407485251cad01a6258800507120f1475681eb03be349c03484f9009e13b2034c347023a51c41068068826b12c4002812106d20e241e285a90162010c2d3876b01d23494338865b075219b2021c69909620014090836907120f142bf8181026a04dc021900e826f048409a84b10302045c1ca836907c204dc30882d8826f083c0224135824212c4002836907120f142d480b0806700cc2008517264e1b7a090c0050b4223940b48088821324ec4cc88c110c1041602689ca81f311dc24283be81bb2ab41588998814302841e040cf905a1684050c04d03fd026e208866505823714215401f8032010407c8334801f12c4232859704650036002804d002608d4006800f002a083c102805b097a025c04d85f702a611949b781fd0142090c0148451089e110c09880cb003e092c338861f0512266c8188797053a3f6a050c013046a003400a820500b6025c04d804d08ca07f40a984a30b5e12f419f8465061e01343328663058237143388411014211540d7888d2509026e026809b066a148c23281fc8137015c02684bd017e0014188840d065611240fe85970132054c34c81a700ea204c2e39127021606ba04cc7450dd201dc2a68767039d025e02d8013002a08140068005009a025c04583310a46149c6c681ed03f9025e02d84bd00260054102800d046a00140268099094e054c267936f019e00a41b9840d0142032c04b809b03f902863319126813710340a680a10135033e22181310196025c0a680a103fa12442148691157650b204dc4910d22464a04cc015000a26f41f1848d00b611e426884cf019200340a980810052172c2e9805b02ae19948cf405b800a00ac009823500ca1afc00a820f040a013400282bf0806003402b809900b61a54a168a63030102663328d1d1b8a06cc0c040658026) (ReplayFast.packedGroup 6 0x28c21c88530482236422a88bf007e063400985bd01c613c405291c7025e0b4c3d3824f1f42027c19b82dc8147491c7aa8283007f1e4c42982410e3206c2004c0330012240401f937d10ca00cc464816f12864b344028e092579028607e91b50a520e5201fc425001e00cc00488c902de250c339897d093e24044a6840b0292267401f801f12c203147ae84b70e0605e201fc00f087200cc4a688c911b625f40b0803f0f4e2b0a01fcc390efe3c7431191b3220e172492381070351007e02c801e801302840518c5511f642dc3ce91590012213447b91a711fa047c32c828317ee0fdc0d84009801e02844c280a318aa23ec85b87a10ece1e7c89d879d22b2125c4268439059205bc47c88f700121dac33994730cb216d407e9247028201ac155809b03aa00fc0e98590807f03f421c876126aa00fc42982850ab5028e0078985092e00cc02b805b12ca16d41bf88af265e496c47b40a18142003c0b7808d159e262a050c149092e1eb4567879d0f4243ac8ef8767257a4b044bb899700ae106408f8c5512be0aac88792dc811b003c24c8497127d01a6007803300d224ac479892502ce24c2034c033030201a4046409b80ae1062046c4390066021c4b54069806606040348439010e1edc4b740698066060421c8087128d015e01984c100b500ce253813702a602ec01981b700ae270402b8033036e02ec5208033036e015c03481350d3a01d405d917b0e0a1bf42128305176a08ec59a4069801e015c01981b701762e7a02bc0570d3a054c01981b712ba04d44f58699087220f202bc69d067600cc0628057278e1df4385846280af003c01981b70d3a054c09a89b92506295c1468c9c8067003c34e8153017600cc4c2898712620cec23091250a8e04d44c591f505fa260a019c69d02a6129c05d803312ca25cc03a8111026a25dc212897b09360c4c0af80e502de08ec4a4812b12c500ce007869d00662b2421c815311e601d409a842511f60c4c7018c91203100ce0a9877d0e16015c01983cb124900ce3bc87670d3a0cec0a9803280af1de43b3869d0676054c856803391e6118403a86c7281e4eec47d4031800a323200fc00f023e26f425f864708320de432c91070082438c937401d801e011c198808b0a4e467a009c1450361003e00e815308ca004c019800f009a04141738699001e1194019804d0782169c00980690de5003e019801d001e12f42328057031e023404d800d008226bc10380a10b4e171c1428681003e0d0405180310a6e4022051c09b003e0074019846500ae003410380a10b4e063c00785c7097a004c67a854e803f0074019809b011a01042328057001a081c05085a7001e007c845409b803a119401984a3011a1e6c01e80570782169c07c81d3031e003c0be408d80ae11940098033011a00341e081df05cd02362328033135e081c40d40698066007400784bd08ca023202bc46503fa169c019801d001e12f402b8069011b03e4051879a80d30074019800f097a03ec020808113ba006202bc46503ee004c01980570de603ec02f866680af00cc0d38465003a128c02b808d00ee251c430830915be0b544b3809b071203ec1df401d88ca00cc06784b100d2060405981cd077e03ec78c8207003901a6067803301e600340348207204501a606780f301f61194006804d135e004c0fb820d08de033c07980fb08ca015c009803300d2182c4d2907e81f700340268465042208740fb40f3819e12c4232801300660d4c3cd83bf02760732067c057042e0222059c00d08ca00cc0c084b1039a0efa04dc465002600cc1cb90791cfa3f6c0b68f8280bf084c0064055852201cc02a403181660092009c057042e00cc009803101e61194007805f0136094403480f907821e6c28c80a3807a0064040409b88ca12c401986990cca298c7d5821b0f3604ec392405f88ca00c400980570066017c13f8033001e119410b80f3044612c41098061001a146465580f9043624a48e480a280bf00cc007821700ae00c4079801301f60a0404d805f042613fc0068cab0145017e01880130cca088c13280310cca3714019800f01f6015c2588465019e017c40c813106ca071400640fb802600c411182170066069c33287b101f5033e019858d24461464067408d806646ea018c013044600cc26d904d1f22082c764803103723f0c10082091bbd00c6019839708ca3a1c018808d26a5082e01982231f220e5c1058fc30372119474393530e2a1b8420082051fd503ce25e80888027085428c84b10066119400781450b8e004c0fb804d077a32ac07c8929077e1e6c8e4847f045e08dc40f4013802600cc258846504560efc079821f1035004e01984b108ca08ac1df8311042a15fc02b854700d609440e787670fa617642da80128457085428c8465028a00cc00785c7090a11fc1c683890bde08ac117c019103108ae2328033046e206a02bc4390066119402b42238066301c082421b8066123436281f1077d085e2d48033042e17ac40a810503fa0866103800c842f16a410ac03308ca0282019c465006507e60988226816f175405b41998baa3b6a067c5d50331015e0678056839317540e4416182c2015a0f9c5d525f100be01780568313062402b41ef87f2015a0f6c5d50751079e2ea875c813b175404e41a98352015a0f2c5d5080907562118056838b)) (q (ReplayFast.packedGroup 6 0x2204cc099001107264588008801f002400781c884f3003c13c42a5854a00220f9c00f03e6002215dc42d00110ae6007934c856b0ce400441ed83da0022045c00f0115079e00781e700110276004800f01390796004800f03c90aae00783308553003c197429b801e179214bc00f06e50a2600783f2850b003c20141c38012003c0e14283801e247c004427d801e0bea13dc4a50011068e0d1800884ef526c004427585da0022139c00f1e4906be0d7800884e3189c004425f9c02002212ecea700110966a3f800884a72ae40044251912600220cbc009001e065a127c00f0f05092e6118008848f003c6484245801e0cf40044243801e268211fc5b3001108f644f8008846f3c0400441938012003c0c94235992600220c2c009001e0612119cadf001108be491800884570d540044223801e473210ec00f258d086e1eb800882eb003c0ba8008842f0f4c0044215a95600220b4c009001e05a20b2c1650011058e004800f02c50536007814d0011082e1e780088403493400441ef8fe200220ebc009001e4da20eaccc50011074e8528008838b003c94041c1a2ea00220dec5b7001106de2dd80088363003c59841a98b0600220c6c5d7001106262c3800882ff003c882800882fb003c51c417b801e262a0bcc00f136905be0078b9e82db003c5d44167801e2eaa0b0c00f1409051600789b2826f003c4c24135801e28d2098c00f104104ae00789888213003c4684107801e2332082c00f16550406007897c81f7003c46740f9801e2e72079c5db0011038e2ee8008819f153400440bd801e24fa05dc00f175d02ce0078a96814b003c4ef40a3801e2a7204dc00f1261025e00789b8811b003c4db4089801e254202cc5df001100fe044800880671784004402f801e28da00fc00f175e007c51b4025824e00ac012925f030100960078a37001e00ac093818124be2ebc00fc06f1535004e2f7844b135e0dc2004c02f001e0024009845f011a188c01286bd003e00fc47d89850d5a049c0198181005601644b2837f26261e7c25a867719fe0a6c21c8087021100fe009800908be0094989879d21d6049c0198181003e23040a483cb0cee0b249ea86cd017e030401f831512f6491c26084390db900fe04686230026009424c800908be4c4c3cf913b0d1212d43d285b10a1e15941cc8386804b002409380330302004c0468623003e00943d6802f0f3a00ac875816f12821ab402c8096804b003c00f816f127d004e046801f0066026c0078025011a10549a7803f00260024093869908310096046801f0066009404dc645129900fe007801f006625f40048961120205bc0da8942805f19140464025801e007c019897d0936004c035808d0c460024093818112020e5408894dc80270234322800f003e00cc4a6897d011a188c0048643133201cc0f78013004a1c7404d4025801201cc722819d07a9004e0048033024e00fc0078033003e26640048073011a00bc1478865248e02cc051897d0c4625340f786330c86236c38e80a5044e004c0978131017a0404215802503ae15f2059c00f0012007c019899900e605bc4a188db12fa049c246818112021b340da84e3010e36ec4b083470311028e007801f006602344a686430e721c7404d800f0e72007c019897d011a188c004899900e607bc31986430f26236c017828f10ca491c05282270146110c0978131092210ac1c98024814b002403983131c6a107c6fd40a382de089c0098131083e0404429857902f5026e007801f006625f404686230012266403981ef0c66190c46d8e370626089c097817f0379023600780a30012023400f8033133201cca1a894d12fa049c0c0809b0d322372051c08d003e00cc4648033011a007c4328999001250d415a894c811b002404680750066049c34c8181014607043124097803e002447c83cb1291023604d801f02de023404b8997159e23f204bc16f0012117c00f808d098e1e748ac91a7012d028e0b7801f1242002422f808d098e1e74875927d11f1026e3239106812f003c00f8009131631cc4994069833e14b202bc699034d007e0b78425001e002409380330302015c22f8f25098e1e74875801f0872021c8bd89e880af007c0198bd300660024556806f149900fe0c086cc803f0ac40048439024e00cc0c086148027191c379400980d2004c00f800f084a1c9c07e8009006600fc5218033149e003c00482cf056210e43458a490c4616d404b88f4807f003c15884250e4e00cc01f8bab178e4ef421c8bbb00ae21ac04d403f856230e439e87ed06a1007e019801f02de293200fc00f01fa0024019814902de2ea45e98425156e30e48f08679178a2cfc3b1877f1eba19649e48bb900d6007c1898f1d2196073a009c0690012004c380803f0026002407e80a3084a05bc3d687a10ece1e748ef90eb092e05241668acf22724b049988b4717822f3421893c9003e01ac91540a3884a003c00980a315ce26ca051c00f02de2eba01fc0090026433c212800f25a226ca009c00f084a004c01f80a3014a26cc51c935f14090296051803f0026109400487ad014a282422b918e814b1ea43a9879d22b2028c01f8009195e47b44f540a38026266a01fc00f002605bc0048a37141e33543d687a90ea647b44f44013801e1094369803302de03f43c9811f0cb24f24923813f0aba) (q (ReplayFast.packedGroup 6 0x265466a8cd1001a013414789f10422410a04bc4a7097a20e43f48041080e065a044c06b024e111c2228d610c7a0634619894880db007c011801d00ba133401d8083024e198c332858918a625040178d691aae09a40ab8417189900be01d84bd024e00ba011c01f003a0174266803b097a049c0c48d650046198c332802f9cae20e2011c01f003a017426681891ac6022401780230b6a003403690888047008c044402f8112007402e84cd0076049c4de84070622010404b85b50136007c339849f03120e8c01787730d4a1fd43269268812f007c4de81891ac6127c1f1837d01cd022600e805d099a022420380970b6a003204bc01f0076007402e84cd0112101c0208311137a06246b18001024e025c04dc37d26de0f9204bc01f0ce6127c0c484b9074600bc3b784410d51022603d801e80bb007c04192090452017447c807b842a259202ed2090452020c02e801f007648241a6822903123604848806d803e127c1298c3901ce0e6c04b403b803a01b403a9211003e007403680750106129c25e84cf013a2fe40028e3700f60c4c0c48e470112235c063803b1e4206140eb8151009e095201dc01f003a12f42538083099e01b403a800500f6062472380891c6e0c4c5fc846100760444072815b025a4cdc37c8659045902263e3814f032501ee00f8bf91c6e0c4c4a087c7262a19040ab815b02b901b600f806d003a133403d8005031200ec04485470066024661c87ce81134a5c113407b80da08a403d406d810601b48e7893480f7020c02e803a80db007c04184a7099e062404d806d0122069a036c9bd0d5e0d94140866501f2013471d90991f1a412c036851500f63b9c21281c48077020c00e88f9048a19cc044803b013625944de836501f224ec0398e3a8137007c24f81b7056a0dd40d1403b899a08a401d89648113091447c846100ea007c21288fb062615dc311808904da066c71d8e350446098a044c4cd000a38da017c01f0ffe200c3b887d5074603cc18883f4803b007401780870112259204bc01f022219cc24f81890df21dbc3f683a70d120c443118c5312f6116c20b812d012301cc4b84089803e19cc24f8189208e30e432687cf0fda1a2413a824a810f085400f402f805e23e402ec253129100ee00f8673093e06241bf81a304a2151c3b787ed07461a2418886232802089a00ec01d003e00bc47c86730076014403a8245084a23ec1898165027a188c3b287ff0d8e073c21d8547249e441c4bf403b803e23e424f82451202117c98c879f22761a2400f8623007e00ac0028f41262a23ec189803b028619ba00ec01f005e007402889bd007e00ac01d814300ba06243398f4d010e00fc0b8866d017e196465f8864810f007c24f818908be4c643cf913b0fd606c202ec03f024e47d42c2403b803e00fc6dd80730056028c2a389351332062422f8276803b00740f3802a803b044425f84a709a200ec00e80e505e100762308395003a2fcc8238c3908761d8c13d89368077007c03a8111024e105424d831311ba057c12380e518d20e5401d891104410146114923e805f450c017801f11b621341129122805f18fc259802f06ba23c42d2878509121b5436682f9039a1e4c8a1802b03ca0d1c3ac8455224e011428d83eb0422266c1da402f8c7e00bc0aa88f10af60992017c36b005600148a181e703ca18fc259802f0192122c33f80e9091e12ac0cf82810a5900be1b580510d9a18fc36a84b30d0a460c35d81f1005e099c0d0885d00ba14bc15987410b8a1cd40d6808705263bda017c1f10ed60a5200fc01f026e0224017801f017a03ec137408982f6007c80b8100803f007c017c02f01360222017c02f01220ac40a981350932090c5d1402f81220ac404b8153005e04ac0b34097812221ec04b80908137024412182b10cee21ec0be810d014902260488089012f04ac04b40958da60282048c13702f630e40488425028902463f686e502f2054c04d811102f619cc083810908161274138914d0046094c07386510c9e06f43d78769012202540694179820212640bc810083ab17bc1f341b1807e19ba0bcc137159e05ea0b8c0531e4205fa0b7c04b0555059622c8189062619dc2bb415b829e056c0c24161a8be3b6209fc52303ae0032098c2290895028e0f380a282571fbc00f41058312080401985b50a8e00341b340f98a4605940eb844a81770a44039842e81670ac40ea82cf2065028e0f28005137a089a012c9bd03c9007e012801f0146243c1458bfd02f9028e05280b9014502362128272804b009400f813502ce170c0594025804a05f400f86791fee054c046813104dd00960a9801f004a2adc04b4025803e0b4414686b515da0bac05d874924be5194114816e803f007c012813f020a03e4a4e817881f3054c2598d25026a059c11980f901fa05b42e882ac820b04140a9812a827f04fc0d887b702c104fe00f813f012e1edc044413f804a45f40a28457023e349432c80fd0c7e441c09f8171016d090e167824302f905b631b86590c7e04fc24740b78d7615fc883854704ed009600f8025011900be0a482cd181500960a9816d084a00bc13e80ba803f009400f80b702da125401740b783ce02dc15ec63f1b8a441c16082810a02217435d40b782c21254082401f803e06c40b0806f0035007ea4e801e801302dc00441998332) (ReplayFast.packedGroup 6 0x22e40ef80a9004a00ea039c685029a1c7a01dc02100761542020c685027d00ee00e801f03a207bc2b487f50faa0802012c72b21ee1c7c0f585990da100860108005008201cc04484cd00760adc45e81df03e207ac29988a304ae0092044c01f003a00841148041000a0ac40f782350fee151c376808900d60d0c04792330349023e00e801f03de1fb433b82b10042129c08b8153097a127c0a384890296023c1ca803d0136077c9ab808126b608c4091876a8137007c45d87dd09be0bd4302408f8042129c342814d0d8606ac9aa885281130084253811703f2032c30a81f10eb501ce00e801f000a00840c4807301120c4c158846d117622f407281f1099a0e52044c01d003e00840a9808901662722044c089003e08f400e4089803a00840a98955056201d401081530d3207ea039cc8d0041010600f801d0b6a08043e8913b03dd009600e801f056220dc45680a9084d008600e801f004a062401d80010082181c38f87b503be07c40f585510e1e1b440f7808f038e00843fa870d0faa444c213820080830074020801e804b007400f80250083151c11a4025803e1a140c4803b000201040bf856f03ae00940f283eb017e028c0d8806b0c4603543fc8b028083007c0c4803b000214642908685036100ee158801d803a23dc0208153003a232401d801d12ee007c062837f02921eb497b879c807701040a986d3003a232447b8051132e196408f80731362104c07e803a80e7007c0208153003a23243d687a90dde1e843b3849708ba24cc13d825f04b20e841a74041803e007402088c9124a24cc24b80730dc6029c47b8181120e2b12020c01d01120074492893300e6027447b85bf12ee12f404d89970cb202849048057034e18ac2e480410cca101a050c01f099a08ec114409d803a23dc00f801d228624840c484a709a224944998073036a25dc1148699019e23746db8db512be05a48c381ec81370b5c11c40978826214c2ad4095803e0c4c0f380851aae0c62048c01f0e1e0e8445c4089884a257a03cc07902ae050203dc7ad003d01a62a3806880db007c721901c80d30ddc379403b80764f22012c1e700490146867801e8047085c9f6401d803e014400e8153004601b43b5897f012a12fc034803f00f641fc6a981890122420c31180891e42056c8e9809a80d3007421084b3003a1b4c04b8005013a198c32f86570caa1e142558068813b025c00e802324ee0a0404cc6d30966054c33282c1091e1404208805d0e86242a04bc01f00a200748be809709361b4c2598023012a26f425f806d12fe1dac6a0829b0cca198c1608281091e188482185130e2202740cd81bf1f6d025600f801d00da25fc3b5815303ca41fc01f917d012e126c04c809480db00740118153023e1964036803f23ea028402e8d7108aa0abc34140a19ada03f404dc143028101b600f801d004645f404b849b013202544de806c8133007c00e8153047e021c4804095803a054c4b08acf12c901b6259801d0046019c32c811f1a4a47540368133082218fc247406782a60b0488391f50c7e00fa011c01d012a047c01184ad18aa040c3c6808a8047007c00e80950cb2047c369815303ce025c01183131ab222e46ab845501320a1c83a854300ce0b6c14c88b312023f8406386ad1a8e13e40b04099803e014400e80970626054c0f38023012a026c32c811f1aae356422a849b013a033c04c8249202a421c05f813b0eb208440ea8348813b00740a98999159e24ea04dc15303ce355c6ac865902ae02d49e483190109025600f801d02a6079c3b5897f20fe00fc8be8097062641d4011c4750045007600e809511e605244d386790436492461c8973124e1d8c32c809b100a38242ce8173017e043c218843d013a09ec430409d845226c424283708137007c00e8095134e23cc10d8973029219e425c86a70d5210fc21a85b502e61c0c04d82290262497c1be91ad1259026e21d801d11e630e43bf8763029219e49248927013610944ac409b803e3c744538cc8812b007c00e892b092e2b3c4794051803a0254028892b202e23ca028c01f012a007404d89590cf2269c8a1892d050601440b2813d0c461d943ff89a30d4e441c21d85471991026e0858095003a23cc80b892b1b1a00145f9409782a6253480b88fa810f007c24b837f0415014600e892d00a2021c4b94091803e19cc24f81890d12078c3f6886523622402044c01f0ce6127c0c4866f0cda188c326912b0d1101ee4a188f901722652036c5a50c761aea02ec1e71362079201dc241015e1642011c04d055205bc28e85230a4e23640fe81ff0d76081c01f81c8803b008c0938181003900be0148005044d008e01d81270d32008c2bf803b005e08a40a1805d010e02244b2405d807601ac04188f9129206dc619402f8046020c25384cf00da017414086630cca05d40eb856f089601ec0178949036e359a03dc01f0106008c036805d0502075c0ba856f089600ec157854703462594048810480db05a407c81990019017600f802300da01742bf840700f6022600f8673093e094c61c8ab70fda07d44b1406d888609e41b3405d810623e401d81271222025a011c03b01060074093805d099a008c03680891aca24d404b86570cb23344207408980da008c041801d0076017447c84cd097a049c49a8089012e113c32b865906ce)))) (q (q (ReplayFast.packedGroup 6 0x8a42da80590f9e1f6435591810f5a2f4a004c0dd08aa043c89c4007803a007c01080a7000208a405f80d3255e1b941e48a4c8003000400880010026001c4de8367009a03e4006821300c5000600f80210002004c431800b000e002407a923f02ae029c4de84bf075a0dc42da848506fa0e3c00b86af06ce01ac188804d01ae1b9c3b883a50936291c19085c70032093c42980e104b5005e01080090002004c00580a70a8e01643ec86ed04d6035a009c00924be03d2008c0070012151c00580a7017e034c37787db00b216d44de8d39001a0d92005c009000e26f407a84a701ee002c2f7813106e248f410982610a95002e00389bd0022002c0098021003a002c00480f5094e001c07b89bd000212fc31584450cc60a6c4ad812313d2295466a83848023001c4de8011007a012c1b24011800e26f4008801382160a5a008c0810013001c4de800906ca005c01084bf0002001c4de800906ca0d9c03f807d00221b4c271855b0a8e31540a985ef11b21e642258177092616d45268a4708ae0972008c01f014e01ac0a9802b0dc600440a8813910b607a428f8097035e408a008c01f02a601ac053802b0dc605440ab813910b6025c22a866104c9003e0108011003d0026010801f000e054c4de80010012003c053804705720a5c14d806b00231b8c526400f8012087400389bd001e0a6c01480f903fa07fc030802b040e00ea007c21d000e14740e280128013001c07f804d0026008400f80a7000e0c9c0a98001238a218c52686e300d606ca003c00f004a002405a800708ea0f0c5314007803e003c07e8c5500020094004801102a6049c015802714860c4c77290151f1207c401a908909961c4c37b80eb000e0102013c01f001e3154000802500120044053849709921b8c3cf807721b233dc00089e28023007c0538153051207a462a90150626290c371807713c50026012800f01fa45f401b8009004e0aa2004c0250966003c07e85ef108a00241f380e90b9e1b4c27684f50b9100260078025096600dc07e85ef097e23643df8799048200044d783e3089e01842d28595001201240c88011031e010c15d883a809303f412083570d4602c40274037801e03f42f780250966062c0ce884509d900960078001004200942128a46804b007c0108153149a125c26487a10ece1174189825f13d1003e0008699034e092403a89468013114428c8008800300ac000800f004a055c026803700da39b201bc01f003a0004007802b004a055c02689a903b61f3402482cd006d01260ab820f0092062c25f8211075a0fa464c844f01e2037c110826d04fe0a743064025803a003c0008025009a07a42f782cd006e083c10883e6806f007c83a907b074239f2012c01f0e3e33cc80e8ed9009a01b480a8e6d060e0e641ce803703c23f2c00e81870976052415180250eda030c0608703195244e439581150d91003e00e801f000212ec0f5857b03b2013438f8cf3202a39b47e58307015202ac1cf839b030e003c76c85ef059a052415180250eda407c05f80c30e060dc489c8313022a03b2012c01d0976052423182a32759003e00081eb03b23f2c38f829d049a3fb2000c001004a003c0858222801f00040128523001e07c42f7805f07ce0dc41f2856b03ae022c1548345002218d4884405f801e017c0004025803a00ac01281fd02ae003c000800d00be083409282cd1f6e41ec7ed8eb91f06516c7714025801e0864000400f803a0004015800f059a402c092800c801f148c01286c3001e37f43e4821f0019009629184bf039607dc256815702a2244c0c986952045000600e801f005612ec000871f202a3dac1838517030600e401280691f9607dc05381571db2166438687130e2a444c37b875f059a052415193b1018222a40e88115070244e4381870719fe1bac18d8b1901dd01a600e8069059a402a034c01d003e00843618e6d07360e7c2b88f6b0072060c28b830719e61c7c25d8149013e1664755870d0e2622a436b811522721c0c3b6829f0cf619f47f687950a5e18a481085210a49009600e8001202a3dac01c8183060e00ac03681ff203a1b0405a81571db2132c38682cd0292402c9d88125115203643474001804a00040ef81f100d2069c3f08667042208241d687e500e201dc0494069803a00ac00081df03e200ec108820d059a3ae47c18fdb20ea3edc8a481b9208500ee1d683e70d3204ec2f74001803e00ec45c86d1116e000406081a9012207742a8825703a100ee00e802b00763e2475f908901820b3483a80690083007c0d4815703ba3b94a5c8fe08077007400f82cd029200ec76283a1276100ee00e82cd007601cc02080a700d3080c0fe4041803a3e3401c8183060e166438688a9022a44e438387d50dd6444c74180d703ba01ac020806921aa03ca039c01d059a00ec101801f003a0e741cc80c102920b3401584bb03fa055c0208ca905461cac87b86f50b3232147698473203e00dc38580eb022a44e2020c01d005607f40ab80b5059a00ec1838f611daa060c01c85990e1a22a406c80db1f9e06440928c988077007c75c8f8320f603042cc83a10e1a39f488981dd19523f6a012c01d003e083c05f84bb059a052423190751a7e1e5c9d88703073e0e6c1d0876d20f60a8c0ef8fda8043007c00e82a5003a0ac4010871f003e0084039870f0082) (ReplayFast.packedGroup 6 0x35c37580410e9e026a006c00302a6003c42d80fd09660034527816d000219e451e80b1014606dc3e7880300b21dec2a3808b025e0a6a007c00309661b4c007811f01fa05b432e8013033a0504033855d0109004e2ba8002801b491c07e815303ca079c063800c801f1b4c007800309661e4c07e863f06021e6412085c91a0e4e2430e8318801730ac0ce80ac800f002c003800300f61e843b3879d21d6023425986d30086052402880892662043c218800f01fa18fc2e4879911b2050405b84e3003609ec03e400f814e02d40578529003e01ac03c4007800e0604001800b0056001c0f3863f0d9a1b5403d879d21d6405c02880970112264c41a80bf021e068432c910700ba050c40e400b8006001c00580f5000a4cf44e1804b081607940c086d5139e20a425d8149156e19e404f876d131a0df432c86cd248e06540b5855312d5002e0058119001e2abc023808e801f2adc005400d8b224f22005c00b0002000c0f386d3096603f431f842104ca067c3c280990cd5002e001800b22fa1b4c2598bb1166619643c980fd0c7e4f240b682c3050a0254033400b80462d0408f804328ca1b9464b90f0801308a400040078106000e00381530012004c0198023002e00040028003191a0062001c00d0012001c0a98003001601dc012400d8012001c0a980130066008c00b8001000a000c266800d003201a434c939100490036004800702a6004c0198023002e00c40004009800e054c00180750012001402b4009801a000c03a800702a6003c34c81a7099a38dc0348008801f00340018075000e129c25e8bf3029e064c0ab815300061a640d384cd015500360018075000e129c268800500163234004400b800e054c001869901390026007802d00de00a2003c003000e00340f38001006e0244062877d0e16025a003c08d000613143d0876708ba079c0008007084a00d4034825f0075001e001808d098a1e748ef805f012202849358093017e16d4003800f002a3152003c00303ce03d2001c0070012001c00180390016004405940078006001c01e802f00de009a01ec003007201ac2df403980060154013c0070076002c01180268007000c0a980070026005c0118032800700fc01c80030176001c0f2804d00b6049404040398006148c0eb80648007001c0f280bb009a3e4426d8d6f1ad64234001857f03e2077c7438feb00da014c03082a305421d1c2cc87cf0e1a31e40714003800e079405d804d1f22423401c84db1ade35ac84d80a500e2018c01e81dd1fd6166438686cb2226377c15182a10e8e1b943e7800300d608240688edd1f85000e72086f30a8e082402c8fc30376000a026c1e902c6013405240bb800e079401f9022803b02ec00e405580aa007205ec1130039007e371801e817317b400e406f80de0072059c385003902c6128801e8157057400f40a99fee0072052cea1003d028e117801c814308ac00f409fa3c2007204ec8dd003d026e8f6801c812f118c00e4093a5be007a048cac9003d023e7ee801c8117074c00f4089a2720072040c8c5003901ce18b801e80e30e8400f406d8152007a034c313003d018e1cc801e80c30e6c00f405f86fe007a029c39f003d012e24d801e80930a4400e404785160072022c28d0039010e166801c80830b2c00e4021804218a201ec39d003d00ee0108aa0806f00845dc403580422eca019c02113a900be0108bc0805b00845e6402980422a9a013c02115690096010896c803300844e34017804226fa009c02112b50046167801c801f0084523400d80422932005c02113d100260108a54800f00240008229007e001c4de802f00d605c400e801f004202fc06a86e50dd643ac3d1800c8013007c00e80010452002401f8005000e26f42c982a702b2002c7a68181005e1b4c063807f1a960b9484182110412083c094400b803e00740058005054e164c1d0908f031a424c108907705ca352a005c01f003a001415385931d123a2c0c68e8d042239fc1728e748013007c010801d0002029c0038229137a12fc05a80090da614a4017806b00fa003c37184e3012e2ab422a865917a6170c59f4009803e007401080010452029c004800f0dc62734556806f17a500260008229000e01ac0514007800208a401f80010452050c1ad80070012151c00880451b7603340054011803e0004114814306b6001c0048547137a0044701815d001605d405f80528023007c010801d000208a40c082810582050c1ad8007001202a42a384bf019a002c7568593038634240f9857f03b2056c81580331f9a4f243ed940d19aa1d4c7d289bb05d5002e00f801d0042002c1d080330f9e1f648759181001b1eb42318a4c80173b04102820f024100260008229000e151c004802d1cde39740c080fd0bde002c102820f1cce0a6473f400b8042007c0008229137a393c1f581c100161f648618a4c80130004114803e800f008400e80b5000e00040a18547045226f425f8009149a24bc556800b0a120fac99184790916037422a858100aa2732004c01f014e151c4de84bf092e132495787a30faa0704242838f00220024369800c8013007c010801d0a8e029c95789bd092e13243d187d503820e3c242879d21d6002424a882e801300744de84bf0011004600f8021014e1b8c431826b001b14a406e84548017007c00e80210002)) (q (ReplayFast.packedGroup 3 0x203400082f712aa497c00286b100d241dca4e876a8003000c003800b12ae257404389530002001499e8955216e1e748ac8457011a203406380112612489c32786510b6a06f400680e509ee095405a84dc801b42dc3cf90d908ae0234003800b101e202c652841d00e6139436b80208017001c001800f02a645f4521800d141600540058285002601a44f280472089002e0a9800f001a216c07e8141000603f4259811b0a52002a00ac153001e216c07e800503ce004c00b811d0a52013c00a401782a6079c009935c802b000c07e84b30e5213b2009c00302a6003c42d800d141603f4259806b00fa01fc27689e5014e) (q (ReplayFast.packedGroup 2 0x260008425000a002c00480110cf2007400d400b800a2844000804101722f1c557845b0179002600086790151001e0008111000d0016002800301ea079c15e40078092023a002c1270003002c0038001001a254c0028008801b000c003800b12ba004400086b1046e15fc48240058006001c005895d0022) (ReplayFast.packedGroup 0 0x30106000400280090222001c04780450035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34720 : (runProg 6 (evenMask 217) (s34720,get4 s34720 0) p34720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h29 h40 h64 h78 h79 h84 h87 h90 h92 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R (R Z7654 u24 24) u40 40),(R u1 Z3 1)⟩,⟨(R u87 Z1175 87),(R Z5248 u79 79),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2097 u72 72),Z6036,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2882,(R Z6827 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4296 u84 84),(R Z7811 u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1408 u92 92),(R Z5378 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2320 109),Z6316,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),(R Z7022 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4618 u127 127),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1676 u92 92),(R (R Z5498 u22 22) u127 127),(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u113 Z2521 113),(R Z6482 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R Z7321 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z4964 u22 22),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u45 Z1898 45),Z5792,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2736,(R Z6697 u64 64),Z2736,Z2736⟩,⟨Z3708,(R Z7460 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4090,(R (R Z7676 u24 24) u40 40),(R u65 Z30 65)⟩,⟨(R u87 Z1191 87),(R (R Z5276 u79 79) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2202 u108 108),(R Z6078 u40 40),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2942,Z6848,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z233 65),(R Z4351 u22 22),(R Z7850 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1474 29),(R Z5401 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z6374,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,Z7087,Z3209,Z3209⟩⟩,⟨⟨(R u107 Z554 107),Z4676,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1769,Z5675,Z1769,Z1769⟩,⟨(R u113 Z2553 113),(R Z6552 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R (R Z7353 u16 16) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z932 u84 84),Z5019,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1962,Z5823,Z1962,Z1962⟩,⟨Z2776,(R Z6758 u40 40),Z2776,Z2776⟩,⟨Z3760,(R (R Z7506 u24 24) u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4195 u22 22) u79 79),(R (R Z7740 u64 64) u92 92),(R u65 Z65 65)⟩,⟨(R u90 Z1283 90),(R (R Z5297 u79 79) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2225 43),Z6160,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2986 124),(R (R Z6873 u40 40) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u8 Z302 8),Z4500,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5449 u22 22),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩,⟨Z3317,(R Z7157 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4730 u127 127),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u107 Z1818 107),(R Z5701 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z6606 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3601,(R (R Z7382 u16 16) u64 64),Z3601,Z3601⟩⟩,⟨⟨Z998,(R Z5041 u127 127),Z998,Z998⟩,⟨Z1992,(R Z5852 u127 127),Z1992,Z1992⟩,⟨(R Z2809 u23 23),(R Z6781 u24 24),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3811,(R Z7554 u40 40),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4240 u79 79),(R Z7783 u40 40),(R u65 Z126 65)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5322 u22 22) u84 84),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2251 43),(R Z6258 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3080 124),(R Z6945 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),(R Z5479 u22 22),(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,⟨(R u49 Z2500 49),(R (R Z6456 u24 24) u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3378,(R Z7264 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z714 78),(R Z4940 u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1864,(R Z5767 u127 127),Z1864,Z1864⟩,⟨Z2681,(R Z6654 u40 40),Z2681,Z2681⟩,⟨Z3641,(R Z7417 u40 40),Z3641,Z3641⟩⟩,⟨⟨Z1127,(R (R Z5201 u79 79) u84 84),Z1127,Z1127⟩,⟨Z2032,(R Z5989 u92 92),Z2032,Z2032⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6802,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨Z3847,(R Z7612 u40 40),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3906 u79 79),(R (R Z7659 u24 24) u64 64),(R u1 Z18 1)⟩,⟨(R u87 Z1179 87),(R Z5252 u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2101 u72 72),Z6050,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2886,(R Z6833 u40 40),Z2886,Z2886⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4300 u84 84),(R Z7819 u40 40),(R (R Z193 u72 72) u84 84)⟩,⟨Z1412,(R Z5383 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R Z6328 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),(R Z7030 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4644,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5504 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,(R (R Z7332 u16 16) u24 24),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4994,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),Z5800,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2751,Z6713,Z2751,Z2751⟩,⟨Z3715,(R Z7468 u40 40),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4102,(R (R Z7684 u24 24) u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z1196 87),(R Z5280 u79 79),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2206,Z6096,Z2206,Z2206⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6855 u64 64),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4365 u22 22) u127 127),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1489 29),(R (R Z5407 u84 84) u127 127),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2360 109),Z6388,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R Z7110 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z579,(R Z4692 u127 127),Z579,Z579⟩,⟨Z1773,Z5681,Z1773,Z1773⟩,⟨(R u113 Z2557 113),Z6574,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3519,(R (R Z7364 u16 16) u40 40),Z3519,Z3519⟩⟩,⟨⟨(R Z959 u23 23),Z5023,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1969 u40 40),Z5830,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2780,(R (R Z6767 u16 16) u24 24),Z2780,Z2780⟩,⟨Z3764,(R (R Z7525 u40 40) u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4207 u79 79),(R (R Z7754 u40 40) u92 92),(R u65 Z69 65)⟩,⟨(R u90 Z1339 90),(R (R Z5302 u79 79) u127 127),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2235 107),(R Z6188 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2990 90),(R Z6882 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u87 Z345 87),Z4554,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1572,(R Z5464 u22 22),Z1572,Z1572⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6432,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3321,(R (R Z7162 u40 40) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4922 u22 22) u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1833,Z5753,Z1833,Z1833⟩,⟨Z2634,Z6614,Z2634,Z2634⟩,⟨Z3614,(R (R Z7386 u16 16) u40 40),Z3614,Z3614⟩⟩,⟨⟨Z1005,(R Z5046 u127 127),Z1005,Z1005⟩,⟨Z1996,Z5858,Z1996,Z1996⟩,⟨Z2819,(R Z6787 u40 40),Z2819,Z2819⟩,⟨Z3818,(R Z7563 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4252 u79 79) u127 127),(R Z7790 u64 64),Z139⟩,⟨Z1362,(R Z5354 u84 84),Z1362,Z1362⟩,⟨(R u45 Z2307 45),(R Z6266 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6973 u24 24),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z474,Z4592,Z474,Z474⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5483 u22 22),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6460 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,(R Z7293 u16 16),Z3394,Z3394⟩⟩,⟨⟨(R u78 Z720 78),(R Z4946 u84 84),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨(R u49 Z2694 49),(R Z6666 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3665,(R Z7425 u24 24),Z3665,Z3665⟩⟩,⟨⟨Z1133,(R (R Z5206 u79 79) u84 84),Z1133,Z1133⟩,⟨Z2047,Z5998,Z2047,Z2047⟩,⟨Z2870,(R Z6808 u92 92),Z2870,Z2870⟩,⟨Z3866,(R Z7620 u40 40),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4056 u79 79),(R Z7664 u24 24),(R u65 Z22 65)⟩,⟨(R u87 Z1183 87),(R (R Z5257 u79 79) u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6058,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R Z6840 u92 92),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z201 1),(R Z4322 u22 22),(R Z7829 u64 64),(R u1 Z201 1)⟩,⟨Z1430,(R (R Z5389 u84 84) u127 127),Z1430,Z1430⟩,⟨(R u109 Z2328 109),Z6350,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3186,(R (R Z7056 u16 16) u24 24),Z3186,Z3186⟩⟩,⟨⟨(R u43 Z519 43),Z4652,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1731,Z5664,Z1731,Z1731⟩,⟨(R u49 Z2529 49),Z6504,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R (R (R Z7337 u16 16) u24 24) u40 40),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5000,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),(R Z5806 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,(R Z6730 u64 64),Z2764,Z2764⟩,⟨Z3733,(R (R Z7478 u40 40) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R Z7706 u40 40),(R u1 Z41 1)⟩,⟨(R u87 Z1200 87),(R Z5285 u79 79),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2214 43),Z6112,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2975 124),Z6859,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z282 78),Z4484,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1523 29),(R Z5413 u84 84),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6402 u24 24),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3302 124),(R Z7129 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4704,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,(R Z5686 u127 127),Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3557,(R (R Z7369 u16 16) u64 64),Z3557,Z3557⟩⟩,⟨⟨(R u87 Z980 87),Z5029,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1981,Z5838,Z1981,Z1981⟩,⟨Z2784,(R Z6772 u16 16),Z2784,Z2784⟩,⟨Z3771,Z7534,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z88,(R Z4218 u79 79),(R (R Z7765 u64 64) u92 92),Z88⟩,⟨(R u90 Z1343 90),(R Z5308 u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2239 107),(R Z6232 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),(R Z6917 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4559,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1578,(R Z5468 u22 22),Z1578,Z1578⟩,⟨(R Z2483 u108 108),Z6440,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3325,Z7193,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z699 78),(R Z4929 u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1851,Z5757,Z1851,Z1851⟩,⟨(R Z2650 u60 60),Z6624,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3618,(R Z7399 u24 24),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5052,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2018 u40 40),(R Z5865 u127 127),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2832 87),Z6793,(R u87 Z2832 87),(R u87 Z2832 87)⟩,⟨Z3827,Z7584,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z156,(R Z4276 u84 84),(R Z7795 u64 64),Z156⟩,⟨Z1371,(R Z5358 u84 84),Z1371,Z1371⟩,⟨(R u45 Z2311 45),(R Z6288 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,(R Z6986 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z486 78),Z4600,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1661,(R Z5488 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2511 113),(R Z6468 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3412,(R Z7303 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R Z746 u16 16),(R Z4954 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1882,Z5777,Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z6672 u40 40) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,(R Z7443 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1137,(R (R Z5213 u22 22) u79 79),Z1137,Z1137⟩,⟨Z2078,Z6016,Z2078,Z2078⟩,⟨Z2874,(R Z6817 u64 64),Z2874,Z2874⟩,⟨Z3875,(R (R Z7644 u24 24) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R (R Z7672 u24 24) u64 64),(R u65 Z26 65)⟩,⟨(R u87 Z1187 87),(R Z5271 u79 79),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2176,Z6068,Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R Z6844 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4334 u22 22),(R Z7838 u40 40),(R u65 Z225 65)⟩,⟨(R u29 Z1468 29),(R Z5393 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R Z6364 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3199,(R (R Z7062 u16 16) u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u43 Z531 43),Z4668,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,Z5668,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6532 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,(R (R (R Z7342 u16 16) u24 24) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z906 u22 22),Z5014,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1949,(R Z5813 u127 127),Z1949,Z1949⟩,⟨Z2771,Z6741,Z2771,Z2771⟩,⟨Z3741,Z7496,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u127 127),(R (R Z7722 u40 40) u64 64),(R u1 Z45 1)⟩,⟨Z1242,(R (R Z5291 u79 79) u127 127),Z1242,Z1242⟩,⟨(R u43 Z2221 43),(R Z6124 u24 24),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u90 Z2982 90),(R Z6869 u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z292,Z4494,Z292,Z292⟩,⟨(R u90 Z1558 90),(R Z5445 u22 22),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6412 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3307 124),(R Z7146 u40 40),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z596,(R Z4718 u127 127),Z596,Z596⟩,⟨Z1784,Z5694,Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R Z6597 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,(R Z7374 u16 16),Z3589,Z3589⟩⟩,⟨⟨Z991,(R Z5035 u127 127),Z991,Z991⟩,⟨Z1988,Z5845,Z1988,Z1988⟩,⟨Z2792,(R Z6777 u16 16),Z2792,Z2792⟩,⟨Z3795,Z7541,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4232 u79 79),(R Z7776 u40 40),(R u65 Z116 65)⟩,⟨(R u90 Z1353 90),(R (R Z5317 u22 22) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2244 43),(R Z6244 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6924 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z406,Z4568,Z406,Z406⟩,⟨(R u29 Z1585 29),(R Z5473 u22 22),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2491 49),(R Z6448 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3341,(R (R Z7232 u24 24) u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z709 78),(R Z4933 u79 79),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1860 u40 40),Z5762,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u124 Z2662 124),(R Z6632 u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3633,(R Z7405 u40 40),Z3633,Z3633⟩⟩,⟨⟨(R Z1093 u93 93),(R (R Z5196 u79 79) u84 84),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2025,Z5978,Z2025,Z2025⟩,⟨(R (R Z2861 u40 40) u64 64),Z6798,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3831,(R Z7604 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z161,(R Z4286 u84 84),(R Z7803 u40 40),Z161⟩,⟨Z1400,(R Z5373 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6300,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7005,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z492 78),Z4607,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1671,(R (R Z5493 u22 22) u127 127),Z1671,Z1671⟩,⟨(R u113 Z2516 113),(R Z6474 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R Z7312 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z750,(R Z4959 u22 22),Z750,Z750⟩,⟨(R Z1888 u108 108),(R Z5782 u127 127),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2725 113),Z6682,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3683,Z7454,Z3683,Z3683⟩⟩,⟨⟨Z1143,(R (R Z5217 u22 22) u79 79),Z1143,Z1143⟩,⟨Z2086,(R Z6026 u64 64),Z2086,Z2086⟩,⟨Z2878,(R Z6821 u24 24),Z2878,Z2878⟩,⟨Z3879,(R (R Z7650 u24 24) u92 92),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R Z7655 u24 24),(R u1 Z8 1)⟩,⟨(R u87 Z1176 87),(R Z5249 u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2098 u72 72),(R Z6040 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2883,(R (R Z6828 u24 24) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z189 u72 72),(R Z4297 u84 84),(R Z7814 u64 64),(R Z189 u72 72)⟩,⟨(R Z1409 u92 92),(R Z5380 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2321 109),Z6320,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3153 u93 93) u127 127),(R Z7023 u40 40),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩,⟨⟨Z500,(R Z4620 u127 127),Z500,Z500⟩,⟨(R Z1677 u92 92),(R Z5499 u22 22),(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨Z2522,(R Z6484 u24 24),Z2522,Z2522⟩,⟨Z3462,(R Z7323 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4965 u22 22) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1899 45),(R Z5795 u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2737,(R Z6698 u64 64),Z2737,Z2737⟩,⟨Z3710,(R Z7462 u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,(R (R (R Z7677 u24 24) u40 40) u64 64),(R u65 Z32 65)⟩,⟨(R u87 Z1192 87),(R Z5277 u79 79),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2203 u108 108),Z6084,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2946,(R Z6850 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),(R Z4352 u22 22),(R Z7851 u64 64),(R u65 Z239 65)⟩,⟨(R u29 Z1475 29),(R (R Z5402 u84 84) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),(R Z6378 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3210,(R Z7089 u40 40),Z3210,Z3210⟩⟩,⟨⟨(R u107 Z558 107),Z4680,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1770,Z5676,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R Z6560 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,(R (R (R Z7356 u16 16) u40 40) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z936,(R Z5020 u127 127),Z936,Z936⟩,⟨(R Z1964 u40 40),Z5826,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2777,(R Z6764 u16 16),Z2777,Z2777⟩,⟨Z3761,(R Z7507 u24 24),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4196 u22 22) u79 79),(R (R Z7742 u40 40) u92 92),(R u65 Z66 65)⟩,⟨(R u90 Z1284 90),(R Z5298 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2232 107),(R Z6168 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6875,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u8 Z305 8),Z4508,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1563 90),(R Z5450 u22 22),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6422,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3318,(R Z7158 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4731 u127 127),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u107 Z1819 107),Z5703,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z6608 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3602,(R (R Z7383 u16 16) u40 40),Z3602,Z3602⟩⟩,⟨⟨Z999,Z5042,Z999,Z999⟩,⟨Z1993,Z5853,Z1993,Z1993⟩,⟨(R Z2810 u23 23),(R Z6783 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3813,(R (R Z7556 u40 40) u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4246 u79 79),(R Z7784 u40 40),(R u65 Z127 65)⟩,⟨(R u90 Z1358 90),(R (R Z5325 u22 22) u84 84),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2299 45),(R Z6260 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3083 124),(R Z6953 u40 40),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨Z1625,(R (R Z5480 u22 22) u127 127),Z1625,Z1625⟩,⟨(R u49 Z2501 49),(R Z6457 u24 24),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3380,(R Z7266 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z715 78),(R Z4942 u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1866,Z5768,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z6657 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3652,Z7418,Z3652,Z3652⟩⟩,⟨⟨Z1128,(R (R Z5202 u79 79) u84 84),Z1128,Z1128⟩,⟨Z2043,(R Z5991 u92 92),Z2043,Z2043⟩,⟨Z2867,Z6803,Z2867,Z2867⟩,⟨Z3849,(R Z7617 u64 64),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4053 u79 79),(R (R Z7661 u24 24) u40 40),(R u65 Z19 65)⟩,⟨(R u87 Z1180 87),(R Z5253 u79 79),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6052,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2888,Z6834,Z2888,Z2888⟩⟩,⟨⟨Z194,(R Z4306 u84 84),(R Z7820 u40 40),Z194⟩,⟨Z1418,(R Z5384 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6332,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R Z7033 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4645 u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5505 u22 22) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R (R (R Z7333 u16 16) u24 24) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),(R Z5801 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u22 22),(R Z6721 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3716,(R Z7474 u40 40),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R (R Z7686 u24 24) u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z1197 87),(R Z5281 u79 79),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2210 43),(R Z6098 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2970 u26 26) u60 60),Z6856,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u8 Z260 8),(R (R Z4367 u22 22) u127 127),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1490 29),(R Z5408 u84 84),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 Z2361 109),Z6392,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3236 u64 64),(R (R Z7112 u24 24) u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4694,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1774,Z5682,Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z6578 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3521,(R Z7365 u16 16),Z3521,Z3521⟩⟩,⟨⟨Z960,Z5024,Z960,Z960⟩,⟨Z1975,(R Z5831 u127 127),Z1975,Z1975⟩,⟨Z2781,(R (R Z6769 u16 16) u92 92),Z2781,Z2781⟩,⟨Z3765,(R Z7526 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4208 u79 79),(R (R Z7755 u40 40) u92 92),(R u65 Z70 65)⟩,⟨(R u90 Z1340 90),(R Z5303 u79 79),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2236 107),Z6204,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2991 90),(R Z6883 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4556,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u29 Z1573 29),(R Z5465 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6434,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3322,(R Z7166 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4925 u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1837,Z5754,Z1837,Z1837⟩,⟨Z2640,Z6616,Z2640,Z2640⟩,⟨Z3615,(R (R (R Z7387 u16 16) u40 40) u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1009,Z5047,Z1009,Z1009⟩,⟨Z2008,(R Z5859 u127 127),Z2008,Z2008⟩,⟨(R u87 Z2820 87),Z6788,(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3820,(R (R Z7572 u24 24) u40 40),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z141,(R Z4266 u84 84),Z7791,Z141⟩,⟨Z1365,(R Z5355 u84 84),Z1365,Z1365⟩,⟨(R u45 Z2308 45),(R (R Z6270 u16 16) u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6974 u24 24),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4597,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5484 u22 22),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6462 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R (R Z7295 u16 16) u24 24),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z721 78),(R Z4947 u84 84),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1875,(R Z5773 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R (R Z6669 u40 40) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3668,(R (R Z7428 u24 24) u40 40),Z3668,Z3668⟩⟩,⟨⟨Z1134,(R (R (R Z5207 u79 79) u84 84) u127 127),Z1134,Z1134⟩,⟨Z2048,(R Z6005 u40 40),Z2048,Z2048⟩,⟨Z2871,Z6810,Z2871,Z2871⟩,⟨Z3868,(R (R Z7622 u40 40) u64 64),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u84 84),(R (R Z7666 u24 24) u64 64),(R u65 Z23 65)⟩,⟨(R u87 Z1184 87),(R Z5268 u79 79),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6060,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2898 49),(R Z6841 u92 92),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4324 u22 22),(R Z7831 u64 64),(R u1 Z206 1)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5390 u84 84),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩,⟨Z3189,(R (R Z7058 u16 16) u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u43 Z522 43),Z4653,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1742,Z5665,Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z6506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3493,(R (R Z7338 u16 16) u24 24),Z3493,Z3493⟩⟩,⟨⟨Z883,(R Z5001 u127 127),Z883,Z883⟩,⟨(R u109 Z1936 109),Z5809,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2768,Z6733,Z2768,Z2768⟩,⟨Z3735,Z7480,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4117 u127 127),Z7708,(R u1 Z42 1)⟩,⟨(R u87 Z1229 87),(R Z5286 u79 79),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2216 43),Z6116,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z6862 u64 64),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨Z283,Z4488,Z283,Z283⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5414 u84 84) u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6404 u24 24),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3303 124),(R Z7139 u40 40),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4706 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,Z5688,Z1780,Z1780⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3581,(R (R Z7371 u16 16) u40 40),Z3581,Z3581⟩⟩,⟨⟨(R u87 Z981 87),Z5030,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1982,Z5841,Z1982,Z1982⟩,⟨Z2786,(R (R Z6773 u16 16) u40 40),Z2786,Z2786⟩,⟨Z3774,Z7535,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4220 u79 79),(R Z7770 u40 40),(R u1 Z91 1)⟩,⟨(R u90 Z1350 90),(R (R Z5309 u79 79) u127 127),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2240 107),(R Z6236 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),(R (R Z6920 u16 16) u24 24),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4560,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1579,(R Z5469 u22 22),Z1579,Z1579⟩,⟨(R Z2484 u108 108),Z6442,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3327,(R Z7196 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z700 78),(R Z4930 u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1853,Z5759,Z1853,Z1853⟩,⟨Z2651,(R Z6626 u64 64),Z2651,Z2651⟩,⟨Z3619,(R Z7401 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u87 Z1071 87),(R Z5053 u127 127),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2020 u40 40),(R Z5868 u127 127),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2834 u127 127),(R Z6794 u24 24),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3828,(R Z7587 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4280 u84 84),(R Z7796 u64 64),(R u8 Z158 8)⟩,⟨Z1397,(R Z5359 u84 84),Z1397,Z1397⟩,⟨(R u45 Z2312 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),(R Z6991 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u90 Z488 90),Z4602,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1665,(R Z5489 u22 22),Z1665,Z1665⟩,⟨(R u113 Z2512 113),(R (R Z6469 u24 24) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3413,(R (R Z7306 u16 16) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z747 u16 16),(R Z4956 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1884 u108 108),(R Z5778 u127 127),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2718 113),Z6674,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3675,(R (R Z7447 u40 40) u92 92),Z3675,Z3675⟩⟩,⟨⟨Z1138,(R (R Z5214 u22 22) u79 79),Z1138,Z1138⟩,⟨Z2080,Z6020,Z2080,Z2080⟩,⟨Z2875,(R Z6818 u24 24),Z2875,Z2875⟩,⟨Z3876,(R (R Z7645 u24 24) u92 92),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R (R Z7673 u24 24) u40 40),(R u65 Z27 65)⟩,⟨(R u87 Z1188 87),(R Z5272 u79 79),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,Z6070,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z6845 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4336 u22 22),(R (R Z7839 u40 40) u64 64),(R u65 Z226 65)⟩,⟨(R u29 Z1469 29),(R Z5395 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),Z6366,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,(R (R Z7067 u16 16) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u107 Z542 107),(R Z4669 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1755,Z5670,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6534 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,(R Z7344 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5015,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1950,(R Z5816 u127 127),Z1950,Z1950⟩,⟨Z2773,(R Z6742 u40 40),Z2773,Z2773⟩,⟨Z3756,(R Z7500 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4190 u79 79) u84 84),(R Z7731 u64 64),(R u65 Z62 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5292 u79 79),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u43 Z2222 43),Z6136,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2983 124),(R Z6870 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u78 Z293 78),Z4495,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u78 Z1559 78),(R Z5446 u22 22),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6414,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3308 124),Z7147,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z602,(R Z4719 u127 127),Z602,Z602⟩,⟨(R u43 Z1789 43),(R Z5697 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z6598 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,(R (R Z7376 u16 16) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z992,Z5036,Z992,Z992⟩,⟨Z1989,(R Z5846 u127 127),Z1989,Z1989⟩,⟨Z2795,(R (R Z6778 u16 16) u64 64),Z2795,Z2795⟩,⟨Z3799,(R Z7545 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4234 u79 79),Z7778,(R u65 Z117 65)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z5318 u22 22) u84 84),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u43 Z2246 43),(R (R Z6246 u16 16) u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R (R Z6926 u16 16) u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4570,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1588 29),(R Z5474 u22 22),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2495 49),(R Z6450 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,(R (R Z7237 u24 24) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z710 78),(R Z4935 u79 79),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1861,Z5763,Z1861,Z1861⟩,⟨(R u124 Z2668 124),Z6640,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3635,Z7406,Z3635,Z3635⟩⟩,⟨⟨Z1122,(R (R Z5198 u79 79) u84 84),Z1122,Z1122⟩,⟨Z2026,Z5980,Z2026,Z2026⟩,⟨(R (R Z2863 u24 24) u40 40),Z6799,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩,⟨Z3832,(R Z7606 u40 40),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z165,(R Z4288 u84 84),(R Z7804 u40 40),Z165⟩,⟨Z1401,(R Z5375 u84 84),Z1401,Z1401⟩,⟨(R u109 Z2316 109),(R Z6302 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7008 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u78 Z496 78),Z4608,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1672 u92 92),(R Z5494 u22 22),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2517 113),(R Z6476 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,(R (R Z7314 u16 16) u40 40),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z815 78),(R Z4960 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1889 u108 108),Z5784,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2726 113),(R Z6688 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3684,(R Z7455 u40 40),Z3684,Z3684⟩⟩,⟨⟨Z1145,(R (R Z5218 u22 22) u79 79),Z1145,Z1145⟩,⟨Z2087,(R Z6027 u64 64),Z2087,Z2087⟩,⟨Z2879,(R Z6822 u24 24),Z2879,Z2879⟩,⟨Z3880,(R (R (R Z7651 u24 24) u64 64) u92 92),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R Z7656 u24 24),(R u1 Z9 1)⟩,⟨(R u87 Z1177 87),(R Z5250 u79 79),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2099 u72 72),Z6044,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2884,(R Z6829 u92 92),Z2884,Z2884⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4298 u84 84),(R Z7816 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1410 u92 92),(R (R Z5381 u84 84) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6325 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7024 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u90 Z501 90),Z4632,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1678,(R Z5501 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2523 49),(R Z6486 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7324 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1905 45),Z5796,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2745,(R Z6700 u64 64),Z2745,Z2745⟩,⟨Z3712,Z7463,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R Z7678 u24 24),(R u65 Z34 65)⟩,⟨(R u87 Z1193 87),(R Z5278 u79 79),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2204 u108 108),Z6092,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z2952,Z6851,Z2952,Z2952⟩⟩,⟨⟨Z244,(R Z4353 u22 22),(R Z7852 u64 64),Z244⟩,⟨(R u29 Z1477 29),(R Z5403 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6384,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R Z7101 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4688,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1771,Z5678,Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,(R (R Z7358 u16 16) u92 92),Z3512,Z3512⟩⟩,⟨⟨(R Z957 u23 23),Z5021,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1965 u40 40),(R Z5827 u127 127),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2778,(R Z6765 u16 16),Z2778,Z2778⟩,⟨Z3762,(R (R Z7511 u24 24) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4205 u79 79),(R (R Z7748 u40 40) u92 92),(R u65 Z67 65)⟩,⟨(R Z1306 u93 93),(R Z5299 u79 79),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2233 107),Z6182,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z6877 u64 64),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4510 u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5452 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6428 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3319,(R Z7159 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4732 u127 127),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u107 Z1827 107),(R Z5704 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6610,Z2626,Z2626⟩,⟨Z3603,(R (R Z7384 u16 16) u40 40),Z3603,Z3603⟩⟩,⟨⟨Z1003,Z5043,Z1003,Z1003⟩,⟨Z1994,Z5855,Z1994,Z1994⟩,⟨(R Z2813 u23 23),Z6784,(R Z2813 u23 23),(R Z2813 u23 23)⟩,⟨Z3816,Z7558,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4248 u79 79),(R (R Z7786 u40 40) u64 64),(R u65 Z128 65)⟩,⟨(R (R u90 Z1359 90) u92 92),(R (R (R Z5326 u22 22) u84 84) u127 127),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u45 Z2300 45),(R Z6262 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3089 124),(R Z6965 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z459,(R Z4586 u127 127),Z459,Z459⟩,⟨Z1626,(R Z5481 u22 22),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(R Z6458 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,(R Z7272 u40 40),Z3392,Z3392⟩⟩,⟨⟨(R u78 Z718 78),(R Z4944 u84 84),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1867,Z5769,Z1867,Z1867⟩,⟨(R u49 Z2687 49),(R Z6658 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3653,(R Z7422 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z1131,(R (R Z5203 u79 79) u84 84),Z1131,Z1131⟩,⟨Z2044,(R Z5992 u92 92),Z2044,Z2044⟩,⟨Z2868,(R Z6805 u64 64),Z2868,Z2868⟩,⟨Z3854,(R Z7618 u40 40),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4054 u79 79),(R Z7662 u24 24),(R u65 Z20 65)⟩,⟨(R u87 Z1181 87),(R Z5254 u79 79),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6054 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R Z6838 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u1 Z195 1),(R Z4308 u84 84),(R (R Z7822 u40 40) u64 64),(R u1 Z195 1)⟩,⟨Z1419,(R Z5385 u84 84),Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z7035 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4647 u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5508 u22 22) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z6498,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3488,(R (R Z7334 u16 16) u24 24),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4997,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),Z5803,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2757 u22 22),(R Z6725 u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3719,(R Z7475 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,Z7701,(R u1 Z39 1)⟩,⟨(R u87 Z1198 87),(R Z5283 u79 79),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2212 43),(R Z6100 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z6857 u40 40),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4476,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u29 Z1492 29),(R Z5410 u84 84),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6394,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3237,(R (R Z7117 u24 24) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z587 u16 16),Z4696,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1775,Z5683,Z1775,Z1775⟩,⟨Z2574,(R Z6580 u40 40),Z2574,Z2574⟩,⟨Z3524,(R Z7366 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R Z962 u23 23),Z5027,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1979,(R Z5834 u127 127),Z1979,Z1979⟩,⟨Z2782,(R Z6770 u16 16),Z2782,Z2782⟩,⟨Z3767,(R (R Z7530 u64 64) u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4214 u79 79),(R (R (R Z7758 u40 40) u64 64) u92 92),(R u65 Z71 65)⟩,⟨(R u90 Z1341 90),(R Z5305 u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2237 107),(R Z6210 u40 40),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,(R Z6895 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z354 8),Z4557,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1575 29),(R Z5466 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2481,Z6436,Z2481,Z2481⟩,⟨Z3323,(R Z7169 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4927 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1840,Z5755,Z1840,Z1840⟩,⟨Z2647,Z6618,Z2647,Z2647⟩,⟨Z3616,(R (R Z7394 u16 16) u64 64),Z3616,Z3616⟩⟩,⟨⟨(R Z1012 u24 24),Z5049,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2012,(R Z5862 u127 127),Z2012,Z2012⟩,⟨(R u87 Z2823 87),Z6790,(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3823,(R (R Z7577 u24 24) u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4268 u84 84),Z7792,(R u8 Z146 8)⟩,⟨Z1368,(R Z5356 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2309 45),(R (R Z6272 u16 16) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z6976 u24 24) u40 40),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z481 u14 14),Z4598,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1659,(R Z5486 u22 22),Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R Z6464 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,(R (R Z7301 u16 16) u40 40),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z722 78),(R Z4950 u84 84),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1876,Z5774,Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R (R Z6670 u40 40) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3670,(R Z7429 u24 24),Z3670,Z3670⟩⟩,⟨⟨Z1135,(R (R Z5210 u22 22) u79 79),Z1135,Z1135⟩,⟨Z2076,(R Z6006 u40 40),Z2076,Z2076⟩,⟨Z2872,(R Z6812 u40 40),Z2872,Z2872⟩,⟨Z3873,(R (R Z7637 u24 24) u40 40),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4060 u84 84),(R (R Z7667 u24 24) u40 40),(R u65 Z24 65)⟩,⟨(R u87 Z1185 87),(R Z5269 u79 79),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2155,(R Z6064 u92 92),Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R (R Z6842 u40 40) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4330 u22 22),(R Z7833 u40 40),(R u1 Z207 1)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5391 u84 84),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u45 Z2330 45),(R Z6354 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z7059 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u43 Z525 43),Z4655,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1746,Z5666,Z1746,Z1746⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,(R (R Z7339 u16 16) u24 24),Z3495,Z3495⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5012,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1939,(R Z5810 u127 127),Z1939,Z1939⟩,⟨Z2769,Z6735,Z2769,Z2769⟩,⟨Z3738,(R Z7482 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4118 u127 127),(R Z7711 u64 64),(R u1 Z43 1)⟩,⟨(R u87 Z1231 87),(R Z5287 u79 79),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2217 43),Z6118,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2978,(R Z6863 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z290 78),Z4492,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1556 90),(R (R Z5417 u84 84) u127 127),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6406,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3304,Z7141,Z3304,Z3304⟩⟩,⟨⟨Z592,(R Z4708 u127 127),Z592,Z592⟩,⟨Z1781,(R Z5692 u127 127),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z6590,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3583,(R Z7372 u16 16),Z3583,Z3583⟩⟩,⟨⟨Z982,Z5031,Z982,Z982⟩,⟨Z1985,(R Z5842 u127 127),Z1985,Z1985⟩,⟨Z2787,(R Z6774 u16 16),Z2787,Z2787⟩,⟨Z3793,(R Z7538 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4224 u79 79),Z7772,(R u1 Z100 1)⟩,⟨(R u90 Z1351 90),(R (R Z5312 u79 79) u127 127),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6240 u16 16),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z6922 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4564,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1582,(R Z5471 u22 22),Z1582,Z1582⟩,⟨(R Z2486 u108 108),Z6444,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3328,(R Z7221 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z702 78),(R Z4931 u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1858 u40 40),(R Z5760 u127 127),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z2652 u60 60),(R Z6628 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3620,Z7402,Z3620,Z3620⟩⟩,⟨⟨(R u87 Z1072 87),(R Z5056 u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2021 u40 40),(R Z5871 u127 127),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2840,(R Z6796 u92 92),Z2840,Z2840⟩,⟨Z3829,(R Z7599 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4282 u84 84),(R Z7797 u40 40),(R u8 Z159 8)⟩,⟨Z1398,(R Z5361 u84 84),Z1398,Z1398⟩,⟨(R u109 Z2313 109),Z6296,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3113 45),(R (R Z7000 u64 64) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z489,Z4604,Z489,Z489⟩,⟨Z1666,(R Z5490 u22 22),Z1666,Z1666⟩,⟨(R u113 Z2513 113),(R (R Z6470 u24 24) u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3415,(R (R Z7308 u16 16) u24 24),Z3415,Z3415⟩⟩,⟨⟨(R Z748 u16 16),(R Z4957 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1885 u108 108),Z5779,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2719 113),Z6676,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3680,(R Z7448 u92 92),Z3680,Z3680⟩⟩,⟨⟨Z1140,(R (R Z5215 u22 22) u79 79),Z1140,Z1140⟩,⟨Z2081,Z6022,Z2081,Z2081⟩,⟨Z2876,(R (R Z6819 u24 24) u92 92),Z2876,Z2876⟩,⟨Z3877,(R (R (R Z7646 u24 24) u40 40) u92 92),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4086,(R (R Z7674 u24 24) u40 40),(R u65 Z28 65)⟩,⟨(R u87 Z1189 87),(R Z5273 u79 79),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2178,Z6072,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z6846 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4349 u22 22),(R (R Z7841 u40 40) u64 64),(R u65 Z227 65)⟩,⟨(R u29 Z1471 29),(R (R Z5396 u84 84) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,(R Z7076 u40 40),Z3207,Z3207⟩⟩,⟨⟨(R u107 Z547 107),(R Z4671 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,(R Z5671 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6540 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,(R Z7345 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z926 90),Z5016,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1960,Z5818,Z1960,Z1960⟩,⟨Z2774,(R Z6747 u64 64),Z2774,Z2774⟩,⟨Z3758,(R (R Z7502 u24 24) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4192 u79 79) u84 84),(R (R Z7735 u40 40) u92 92),(R u65 Z63 65)⟩,⟨Z1254,(R Z5293 u79 79),Z1254,Z1254⟩,⟨(R u43 Z2223 43),Z6140,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2984 124),(R Z6871 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4496,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1560,(R Z5447 u22 22),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6416,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3309 124),(R Z7151 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4720 u127 127),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u43 Z1793 43),Z5698,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2605 113),(R Z6600 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,(R (R Z7377 u16 16) u40 40),Z3595,Z3595⟩⟩,⟨⟨Z993,Z5037,Z993,Z993⟩,⟨Z1990,Z5848,Z1990,Z1990⟩,⟨Z2801,Z6779,Z2801,Z2801⟩,⟨Z3800,(R Z7552 u40 40),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4236 u79 79),(R Z7781 u64 64),(R u65 Z118 65)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z5319 u22 22) u84 84),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u43 Z2247 43),(R (R Z6248 u16 16) u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),(R (R Z6931 u16 16) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1591,(R Z5476 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2496 49),(R Z6452 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3372,Z7258,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z4936 u79 79) u127 127),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R Z1862 u40 40),Z5764,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u124 Z2671 124),Z6646,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3637,Z7408,Z3637,Z3637⟩⟩,⟨⟨Z1124,(R (R Z5199 u79 79) u84 84),Z1124,Z1124⟩,⟨Z2028,(R Z5982 u24 24),Z2028,Z2028⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6800 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨Z3842,Z7608,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z176,(R Z4292 u84 84),(R Z7805 u40 40),Z176⟩,⟨Z1403,(R Z5376 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R Z6304 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7010 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4614,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1673 u92 92),(R Z5495 u22 22),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2518 113),(R Z6478 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z7315 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z816 78),(R Z4961 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1890,(R Z5785 u127 127),Z1890,Z1890⟩,⟨Z2731,Z6692,Z2731,Z2731⟩,⟨Z3688,Z7456,Z3688,Z3688⟩⟩,⟨⟨Z1146,(R (R Z5220 u22 22) u79 79),Z1146,Z1146⟩,⟨Z2089,(R Z6028 u64 64),Z2089,Z2089⟩,⟨Z2880,(R (R Z6823 u24 24) u40 40),Z2880,Z2880⟩,⟨Z3881,(R Z7652 u24 24),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R Z7658 u24 24),(R u1 Z12 1)⟩,⟨(R u87 Z1178 87),(R Z5251 u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2100 u72 72),Z6048,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,Z6831,Z2885,Z2885⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4299 u84 84),(R Z7818 u40 40),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1411 u92 92),(R Z5382 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6326 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R (R Z7026 u40 40) u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4636,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5502 u22 22) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6488 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7326 u16 16) u40 40),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4993,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1913,Z5797,Z1913,Z1913⟩,⟨Z2748,(R Z6708 u64 64),Z2748,Z2748⟩,⟨Z3713,(R Z7467 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,Z4100,(R (R Z7681 u24 24) u64 64),Z35⟩,⟨(R u87 Z1194 87),(R Z5279 u79 79),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2205 u108 108),Z6094,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z2963,Z6852,Z2963,Z2963⟩⟩,⟨⟨Z247,(R Z4355 u22 22),Z247,Z247⟩,⟨(R u29 Z1480 29),(R Z5406 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6386,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3234 u64 64),(R Z7109 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z565,(R Z4690 u127 127),Z565,Z565⟩,⟨Z1772,(R Z5679 u127 127),Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6572,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,(R Z7362 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R Z958 u23 23),Z5022,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1966 u40 40),Z5828,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2779,(R Z6766 u16 16),Z2779,Z2779⟩,⟨Z3763,(R Z7521 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4206 u79 79),(R (R Z7753 u64 64) u92 92),(R u65 Z68 65)⟩,⟨(R u90 Z1338 90),(R Z5301 u79 79),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2234 107),(R Z6186 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,(R Z6880 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u87 Z342 87),(R Z4512 u127 127),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u78 Z1565 78),(R (R Z5453 u22 22) u127 127),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6430,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,(R Z7160 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z618,(R (R Z4921 u79 79) u84 84),Z618,Z618⟩,⟨(R u107 Z1828 107),(R Z5707 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z6612,Z2628,Z2628⟩,⟨Z3613,(R (R Z7385 u16 16) u40 40),Z3613,Z3613⟩⟩,⟨⟨Z1004,Z5045,Z1004,Z1004⟩,⟨Z1995,(R Z5856 u127 127),Z1995,Z1995⟩,⟨(R u87 Z2817 87),Z6785,(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3817,(R Z7560 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4250 u79 79) u127 127),Z7787,(R u65 Z130 65)⟩,⟨Z1360,(R Z5353 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R Z6264 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6970 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z463,(R Z4588 u127 127),Z463,Z463⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5482 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6459 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,(R Z7279 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R u78 Z719 78),(R Z4945 u84 84),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1870,Z5770,Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R Z6662 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3654,(R (R Z7424 u24 24) u92 92),Z3654,Z3654⟩⟩,⟨⟨Z1132,(R (R Z5204 u79 79) u84 84),Z1132,Z1132⟩,⟨Z2046,Z5994,Z2046,Z2046⟩,⟨Z2869,(R Z6806 u24 24),Z2869,Z2869⟩,⟨Z3861,(R Z7619 u40 40),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4055 u79 79),(R Z7663 u24 24),(R u65 Z21 65)⟩,⟨(R u87 Z1182 87),(R Z5256 u79 79),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6056 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R Z6839 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4312 u84 84) u127 127),(R Z7826 u64 64),(R u1 Z200 1)⟩,⟨Z1421,(R Z5388 u84 84),Z1421,Z1421⟩,⟨(R u109 Z2327 109),(R Z6348 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3185,(R Z7053 u16 16),Z3185,Z3185⟩⟩,⟨⟨Z512,(R Z4648 u127 127),Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z6500,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R (R Z7335 u16 16) u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4998,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1930 109),Z5805,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u22 22),Z6728,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3724,(R Z7476 u40 40),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4114,(R Z7704 u64 64),(R u1 Z40 1)⟩,⟨(R u87 Z1199 87),(R (R Z5284 u79 79) u127 127),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2213 43),(R Z6108 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2973 124),Z6858,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 Z281 78),Z4480,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1519,(R (R Z5411 u84 84) u127 127),Z1519,Z1519⟩,⟨(R u109 Z2363 109),(R Z6400 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3301 124),(R Z7122 u40 40),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4702,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1778,Z5685,Z1778,Z1778⟩,⟨Z2575,Z6582,Z2575,Z2575⟩,⟨Z3553,(R Z7367 u16 16),Z3553,Z3553⟩⟩,⟨⟨(R u87 Z979 87),(R Z5028 u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1980,(R Z5837 u127 127),Z1980,Z1980⟩,⟨Z2783,(R Z6771 u16 16),Z2783,Z2783⟩,⟨Z3769,(R Z7533 u40 40),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z87,(R Z4216 u79 79),(R (R Z7762 u64 64) u92 92),Z87⟩,⟨(R u90 Z1342 90),(R (R Z5306 u79 79) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2238 107),Z6220,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),(R Z6900 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4558,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u29 Z1576 29),(R Z5467 u22 22),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2482 u108 108),Z6438,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3324,(R (R Z7182 u16 16) u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z698 78),(R Z4928 u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1841,Z5756,Z1841,Z1841⟩,⟨(R Z2649 u60 60),Z6620,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3617,Z7398,Z3617,Z3617⟩⟩,⟨⟨Z1042,(R Z5050 u127 127),Z1042,Z1042⟩,⟨(R Z2017 u40 40),Z5864,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2829 87),(R Z6792 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩,⟨Z3826,(R Z7582 u40 40),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4274 u84 84),(R Z7793 u64 64),(R u8 Z152 8)⟩,⟨Z1369,(R Z5357 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2310 45),(R Z6284 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z6981 u24 24) u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4599,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1660,(R (R Z5487 u22 22) u127 127),Z1660,Z1660⟩,⟨(R u113 Z2510 113),(R Z6466 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z7302 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z723 78),(R (R Z4951 u84 84) u127 127),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1879,Z5775,Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R (R Z6671 u40 40) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3671,(R (R Z7433 u24 24) u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1136,(R (R Z5212 u22 22) u79 79),Z1136,Z1136⟩,⟨Z2077,(R Z6007 u40 40),Z2077,Z2077⟩,⟨Z2873,Z6813,Z2873,Z2873⟩,⟨Z3874,(R (R Z7643 u24 24) u92 92),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u22 22),(R Z7669 u24 24),(R u65 Z25 65)⟩,⟨(R u87 Z1186 87),(R Z5270 u79 79),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2175,Z6066,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R Z6843 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4332 u22 22),(R (R Z7836 u40 40) u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1467 29),(R Z5392 u84 84),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2331 45),(R Z6356 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3197,(R Z7060 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R u43 Z530 43),Z4656,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1748,Z5667,Z1748,Z1748⟩,⟨(R u49 Z2532 49),Z6526,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,(R (R Z7340 u16 16) u24 24),Z3496,Z3496⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5013,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1943,Z5812,Z1943,Z1943⟩,⟨Z2770,(R Z6738 u92 92),Z2770,Z2770⟩,⟨Z3739,(R Z7485 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4119 u127 127),(R Z7717 u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z1236 87),(R Z5290 u79 79),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2218 43),Z6120,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2979 90),(R Z6868 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z291 78),Z4493,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5444 u22 22),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3305,(R Z7144 u64 64),Z3305,Z3305⟩⟩,⟨⟨Z593,(R Z4717 u127 127),Z593,Z593⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3585,(R Z7373 u16 16),Z3585,Z3585⟩⟩,⟨⟨(R Z986 u84 84),Z5034,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1986,Z5843,Z1986,Z1986⟩,⟨Z2789,(R Z6775 u16 16),Z2789,Z2789⟩,⟨Z3794,(R Z7540 u40 40),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4228 u79 79),(R Z7775 u64 64),(R u65 Z115 65)⟩,⟨(R u90 Z1352 90),(R (R Z5315 u22 22) u84 84),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2243 43),(R Z6242 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6923 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4566,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u29 Z1584 29),(R (R Z5472 u22 22) u127 127),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2490 49),(R Z6446 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R Z7229 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z708 78),(R Z4932 u79 79),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1859 u40 40),Z5761,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u124 Z2659 124),(R Z6630 u40 40),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3632,Z7403,Z3632,Z3632⟩⟩,⟨⟨Z1078,(R (R (R Z5193 u22 22) u79 79) u84 84),Z1078,Z1078⟩,⟨Z2022,Z5956,Z2022,Z2022⟩,⟨Z2841,Z6797,Z2841,Z2841⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4284 u84 84),(R Z7802 u64 64),(R u8 Z160 8)⟩,⟨Z1399,(R (R Z5362 u84 84) u127 127),Z1399,Z1399⟩,⟨(R u109 Z2314 109),Z6298,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7003 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4605,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1667,(R Z5492 u22 22),Z1667,Z1667⟩,⟨(R u113 Z2515 113),(R (R Z6472 u24 24) u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3417,(R (R Z7310 u16 16) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z749 u16 16),(R Z4958 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1887 u108 108),Z5781,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2720 113),Z6680,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3682,(R (R Z7452 u64 64) u92 92),Z3682,Z3682⟩⟩,⟨⟨Z1142,(R (R Z5216 u22 22) u79 79),Z1142,Z1142⟩,⟨Z2083,(R Z6025 u64 64),Z2083,Z2083⟩,⟨Z2877,(R Z6820 u24 24),Z2877,Z2877⟩,⟨Z3878,(R (R Z7647 u24 24) u92 92),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R (R Z7675 u24 24) u40 40),(R u65 Z29 65)⟩,⟨(R u87 Z1190 87),(R Z5275 u79 79),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2201,Z6076,Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4350 u22 22),(R Z7848 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1473 29),(R Z5398 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6372,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,(R Z7081 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u107 Z548 107),(R Z4672 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1768,Z5673,Z1768,Z1768⟩,⟨(R u113 Z2552 113),(R Z6542 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,(R (R Z7347 u16 16) u40 40),Z3503,Z3503⟩⟩,⟨⟨(R u90 Z927 90),Z5017,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1961,(R Z5822 u127 127),Z1961,Z1961⟩,⟨Z2775,(R Z6754 u92 92),Z2775,Z2775⟩,⟨Z3759,(R Z7503 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4193 u22 22) u79 79),(R Z7737 u92 92),(R u65 Z64 65)⟩,⟨(R Z1278 u26 26),(R Z5296 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2224 43),Z6156,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z6872 u40 40),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨Z300,Z4498,Z300,Z300⟩,⟨(R u78 Z1561 78),(R Z5448 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6418,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3314 u127 127),(R Z7152 u40 40),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4729 u127 127),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u107 Z1815 107),Z5700,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z6605 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3599,(R Z7379 u16 16),Z3599,Z3599⟩⟩,⟨⟨Z997,Z5040,Z997,Z997⟩,⟨Z1991,(R Z5849 u127 127),Z1991,Z1991⟩,⟨Z2804,Z6780,Z2804,Z2804⟩,⟨Z3810,(R Z7553 u40 40),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4238 u79 79),(R Z7782 u40 40),(R u65 Z125 65)⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z5321 u22 22) u84 84),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3079 124),(R Z6940 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4574,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1603 87),(R Z5477 u22 22),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2499 49),(R (R Z6454 u24 24) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,Z7261,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4937 u22 22) u84 84),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1863 u40 40),Z5766,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2677 u84 84),(R Z6650 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3639,(R Z7410 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1125,(R (R Z5200 u79 79) u84 84),Z1125,Z1125⟩,⟨Z2029,(R Z5984 u24 24),Z2029,Z2029⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6801,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨Z3843,(R Z7611 u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z182,(R Z4294 u84 84),(R (R Z7807 u40 40) u64 64),Z182⟩,⟨(R Z1407 u92 92),(R Z5377 u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6312 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),(R Z7015 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u78 Z498 78),Z4616,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1674 u92 92),(R Z5497 u22 22),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2520 113),(R Z6480 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3436,(R (R Z7320 u16 16) u24 24),Z3436,Z3436⟩⟩,⟨⟨(R u78 Z819 78),(R Z4962 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u45 Z1892 45),(R Z5788 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z6696,Z2734,Z2734⟩,⟨Z3707,Z7457,Z3707,Z3707⟩⟩,⟨⟨Z1147,(R (R (R Z5221 u22 22) u79 79) u127 127),Z1147,Z1147⟩,⟨Z2092,Z6032,Z2092,Z2092⟩,⟨Z2881,(R Z6824 u24 24),Z2881,Z2881⟩,⟨Z3882,(R Z7653 u24 24),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34720 ok34720)
