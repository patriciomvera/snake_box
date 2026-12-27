import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s24863 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1409059) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 122606552809508) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 747687701855387684) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590573)) (node (node (lf 110512261111943) (lf 98965710602256) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819193999) (lf 1044951125986181200) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 1071986461069115440) (lf 53331750395977) (lf 53331750395977)) (lf 8523833403)) (node (node (lf 26939175854089) (lf 112162668904506) (lf 26939175854089) (lf 26939175854089)) (node (lf 104465551376534) (lf 103364831576076) (lf 104465551376534) (lf 104465551376534)) (lf 1007709) (lf 3424537)) (node (node (lf 12550627467) (lf 950350789967396872) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 1098981673104474132) (lf 175926223028272) (lf 175926223028272)) (lf 1990819) (lf 3424597))) (node (node (node (lf 1335435) (lf 13691805772) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 1071972720931880998) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947140) (lf 9002812838871671652388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144045712696983758)) (node (node (lf 10403029131) (lf 864770299735310352) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9002677715489687502856) (lf 1466419) (lf 1466419)) (node (lf 114912791167120) (lf 114361826410552) (lf 114912791167120) (lf 114912791167120)) (lf 1711436585663037532)) (node (node (lf 114909770817673) (lf 13422559304) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015911276699) (lf 936836692953399310) (lf 105015911276699) (lf 105015911276699)) (lf 1728667) (lf 3260711)) (node (node (lf 106113677910161) (lf 950352989259120652) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115943859833552900) (lf 91270202982438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443613413) (lf 3228003))) (node (node (node (lf 9463472261) (lf 900827138461597726) (lf 9463472261) (lf 9463472261)) (node (lf 58827831861259) (lf 122607492333618) (lf 58827831861259) (lf 58827831861259)) (node (lf 8117504253868195217548) (lf 103365501911082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846332147)) (node (node (lf 95117487743109) (lf 11544100904) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 8560036922513145774088) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 1044939579771912254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816703)) (node (node (lf 5704425477) (lf 17046683744) (lf 5704425477) (lf 5704425477)) (node (lf 139100905971885) (lf 1062937482922655764) (lf 139100905971885) (lf 139100905971885)) (lf 778319) (lf 3211577)) (node (node (lf 10773348927599102173218) (lf 950357387842568212) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15503794375) (lf 130852622024752) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 3506545))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 130856044576824) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 104457765847088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980549813)) (node (node (lf 113809185431691) (lf 13825835086) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996881045) (lf 1044938476770623496) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728663) (lf 8781713142954398154832) (lf 1728663) (lf 1728663)) (lf 3514795)) (node (node (lf 1302679) (lf 954875282731991116) (lf 1302679) (lf 1302679)) (node (lf 1581247) (lf 1062930883168043028) (lf 1581247) (lf 1581247)) (lf 942183) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 14161281080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 107764757299268) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960235) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 12080930868) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 950373881590972452) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 9002776810074652622884) (lf 5302231115) (lf 5302231115)) (lf 1135037413930598572)) (node (node (lf 110512261177481) (lf 112159850332176) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583335) (lf 1071984268823871592) (lf 16040583335) (lf 16040583335)) (node (lf 5436448785) (lf 1098976173398360114) (lf 5436448785) (lf 5436448785)) (lf 16980598971)) (node (node (lf 44533509398541) (lf 138550948364346) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543145) (lf 103363488645132) (lf 4362543145) (lf 4362543145)) (lf 1007643) (lf 3473695)) (node (node (lf 10551960982613777399830) (lf 950357387037261832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575613) (lf 8781695095570539806740) (lf 12953575613) (lf 12953575613)) (lf 7047258181) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 14227767363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89464347790445215167578120) (lf 116009885696042) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114912724082829) (lf 1098968476816965668) (lf 114912724082829) (lf 114912724082829)) (lf 7449944145)) (node (node (lf 11476787339) (lf 92369580261406) (lf 11476787339) (lf 11476787339)) (node (lf 11289920812058490978322) (lf 936836692550746120) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728707) (lf 134153036005432) (lf 1728707) (lf 1728707)) (lf 16980549869)) (node (node (lf 936836693155233928) (lf 116561923440716) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150620029082) (lf 1062952875682791438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9224371956932425629850) (lf 3195179)) (node (node (lf 105563922088080) (lf 950349690858405902) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 1071947981517602854) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813) (lf 3211625))) (node (node (node (lf 10000375941) (lf 1135014319085289502) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 1044951123972915250) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898083468) (lf 1098971775351849002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 109962437656616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 936823494652854280) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 1044942878306795588) (lf 974937) (lf 974937)) (lf 2089153)) (node (node (lf 98966046916740) (lf 918828892587393054) (lf 98966046916740) (lf 98966046916740)) (node (lf 1135012671898730668) (lf 6567779561946705330196) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 2089183) (lf 3391803)) (node (node (lf 99517413531813) (lf 950367283447365652) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777927) (lf 855781796473192498) (lf 15503777927) (lf 15503777927)) (lf 13282128667113555558440) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1144021520219095098) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 116011631607876) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 130849266139184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664461493)) (node (node (lf 10671497359) (lf 17047060606) (lf 10671497359) (lf 10671497359)) (node (lf 846776247694688404) (lf 7674728314962298044424) (lf 846776247694688404) (lf 846776247694688404)) (lf 999917878626533526) (lf 3227913)) (node (node (lf 1261056275651919880) (lf 7600959383852160712768) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819325087) (lf 846774596413046804) (lf 12819325087) (lf 12819325087)) (lf 1892581) (lf 3342661)) (node (node (lf 10847144904496058220550) (lf 116011631378500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 130854501482606) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 13087408144)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 1098994318561935396) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 1044925280483147812) (lf 15772278987) (lf 15772278987)) (lf 8523735119)) (node (node (lf 900812293645844612) (lf 138548129792016) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130854635782310) (lf 720652915320127496) (lf 130854635782310) (lf 130854635782310)) (node (lf 6510223377) (lf 1098981675117740082) (lf 6510223377) (lf 6510223377)) (lf 16846315707)) (node (node (lf 10035389090457605734408) (lf 113262583201856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957909018) (lf 1098955282677432332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1810635) (lf 3195173)) (node (node (lf 88521357615247) (lf 950367282642059272) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 801730904363253796) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3375457))) (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 1044951123436044330) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 1071960076413943844) (lf 114912724033677) (lf 114912724033677)) (lf 7315726385)) (node (node (lf 9887797105876965343236) (lf 105563719991326) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308936883) (lf 738665108900970504) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1062963868517138488) (lf 64327135043605) (lf 64327135043605)) (lf 139104664527037)) (node (node (lf 10134659219) (lf 116562057658446) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187765) (lf 765699907515662356) (lf 106115557187765) (lf 106115557187765)) (lf 8389402717) (lf 3326251)) (node (node (lf 352291) (lf 116008006647822) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1044928582776586282) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167) (lf 3309933))) (node (node (node (lf 13221666949) (lf 1135014319756378152) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 14161510456) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 7674701312056231444522) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13724904574675183108148)) (node (node (lf 918828891648401540) (lf 11275075624) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864341) (lf 9002812823478508863496) (lf 64325255864341) (lf 64325255864341)) (node (lf 778263) (lf 1062963873886077008) (lf 778263) (lf 778263)) (lf 3187075)) (node (node (lf 954862087049461892) (lf 6862999535715749363752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244511) (lf 9002749779680795328532) (lf 35738356244511) (lf 35738356244511)) (lf 1585320401457348696) (lf 3375425)) (node (node (lf 125906229469349) (lf 1098994317488193556) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 104464342564920) (lf 57729796874309) (lf 57729796874309)) (lf 15638241449) (lf 3375485))) (node (node (node (lf 2751537159) (lf 1135017070347386952) (lf 2751537159) (lf 2751537159)) (node (lf 846771849111306380) (lf 129757338894444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465229) (lf 127555966140464) (lf 5436465229) (lf 5436465229)) (lf 8523800679)) (node (node (lf 10671480967) (lf 112162266251316) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319459988) (lf 9002947931467330224136) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 729173) (lf 3244301)) (node (node (lf 1269787) (lf 7822347338732888768584) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 882786895388934164) (lf 140200551866527) (lf 140200551866527)) (lf 1925351) (lf 3457357)) (node (node (lf 15503532199) (lf 130856044986478) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906181) (lf 1098992669026058320) (lf 128107668906181) (lf 128107668906181)) (lf 1941613) (lf 878307490117713936)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 116009617260582) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 7010564478907416199204) (lf 59928820162629) (lf 59928820162629)) (lf 140203773452495)) (node (node (lf 2885787659) (lf 810742500590780432) (lf 2885787659) (lf 2885787659)) (node (lf 4362477609) (lf 720657313366704136) (lf 4362477609) (lf 4362477609)) (node (lf 114912724066449) (lf 8781713126461723738162) (lf 114912724066449) (lf 114912724066449)) (lf 14020088513050675347548)) (node (node (lf 114909770817679) (lf 139650862661696) (lf 114909770817679) (lf 114909770817679)) (node (lf 103916399648939) (lf 7674701295563557027852) (lf 103916399648939) (lf 103916399648939)) (lf 2056415) (lf 3326245)) (node (node (lf 8191210140627843104918) (lf 1062965519663857672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 936838893184614436) (lf 1613893) (lf 1613893)) (lf 15906709733) (lf 3490145))) (node (node (node (lf 4630618117) (lf 878294296917508126) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 14160429104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 1044926379994775590) (lf 130306960629957) (lf 130306960629957)) (lf 1657385143260282928)) (node (node (lf 1207006482650996740) (lf 116558836432926) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16308986035) (lf 8560027915313891016712) (lf 16308986035) (lf 16308986035)) (node (lf 134705007206597) (lf 1099005860212703288) (lf 134705007206597) (lf 134705007206597)) (lf 14093884496544902398014)) (node (node (lf 12013756563) (lf 14227865684) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021045) (lf 103364831641620) (lf 139100906021045) (lf 139100906021045)) (lf 14832804045) (lf 3195187)) (node (node (lf 1400995) (lf 950349691261059092) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 107762877497392) (lf 5302198343) (lf 5302198343)) (lf 15638257863) (lf 3408241))) (node (node (node (lf 2617319431) (lf 138551552737404) (lf 2617319431) (lf 2617319431)) (node (lf 15772115115) (lf 116011630624824) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967695) (lf 1062947375842476080) (lf 131405666967695) (lf 131405666967695)) (lf 16443662517)) (node (node (lf 9961376916589078724614) (lf 12483657786) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702859460787) (lf 1044909887320424456) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777875) (lf 1071984267280367720) (lf 1777875) (lf 1777875)) (lf 3252619)) (node (node (lf 2080563219) (lf 7822284270745919422504) (lf 2080563219) (lf 2080563219)) (node (lf 1432179870104240158) (lf 801722100888240148) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 876645) (lf 3506497)) (node (node (lf 6641602578041397330052) (lf 116009886548010) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 129753110380600) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 3506557))) (node (node (node (lf 4899282953) (lf 1144052856904466556) (lf 4899282953) (lf 4899282953)) (node (lf 1062952877763625100) (lf 1071972722542493758) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523123217) (lf 1062963868517138480) (lf 44535523123217) (lf 44535523123217)) (lf 16376463576)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (node (lf 12752142502) (lf 666609714423037964) (lf 12752142502) (lf 12752142502)) (lf 14564368585) (lf 3293455)) (node (node (lf 10671579283) (lf 950340894362599432) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 1098959680723943444) (lf 17114325151) (lf 17114325151)) (lf 1990891) (lf 3490127)) (node (node (lf 1368199) (lf 122606552743972) (lf 1368199) (lf 1368199)) (node (lf 128107668906121) (lf 1071986464424575084) (lf 128107668906121) (lf 128107668906121)) (lf 139104127639757) (lf 10940039198))))) (node (node (node (node (node (lf 90119) (lf 1409187) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 116011094540324) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 8560036937906308562980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307497500845)) (node (node (lf 92918464454789) (lf 102264245534736) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583339) (lf 1062965524495695952) (lf 16040583339) (lf 16040583339)) (node (lf 5436448841) (lf 103366038847538) (lf 5436448841) (lf 5436448841)) (lf 17114833147)) (node (node (lf 44531361898505) (lf 113262180548666) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542185) (lf 936836692819181580) (lf 35737953542185) (lf 35737953542185)) (lf 761883) (lf 3522841)) (node (node (lf 837756402512576650) (lf 950352988990685192) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047669808) (lf 9002893894868871446548) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1597603) (lf 3473749))) (node (node (node (lf 1597579) (lf 13826023502) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 1098994318696153126) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 103365099323428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976937)) (node (node (lf 11476770955) (lf 7600977371862391160848) (lf 11476770955) (lf 11476770955)) (node (lf 32439150206995) (lf 87970057420808) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912656949392) (lf 127555966140472) (lf 114912656949392) (lf 114912656949392)) (lf 16980599029)) (node (node (lf 720655664502898824) (lf 138551887888456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 6567779558648170446862) (lf 102816351084699) (lf 102816351084699)) (lf 2056395) (lf 3309863)) (node (node (lf 105563922088080) (lf 116011094343692) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747322053) (lf 103365234393126) (lf 117111747322053) (lf 117111747322053)) (lf 15906676933) (lf 3309923))) (node (node (node (lf 10000343173) (lf 918841536971112478) (lf 10000343173) (lf 10000343173)) (node (lf 1342104577679573002) (lf 116011094655026) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707800064226900869260) (lf 936842186350526506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662515)) (node (node (lf 112709673787525) (lf 98967321215016) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 7674611221371986198536) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 1062953978281427006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114718399)) (node (node (lf 5704687637) (lf 139654889193596) (lf 5704687637) (lf 5704687637)) (node (lf 864795044787683500) (lf 1071944682177413140) (lf 864795044787683500) (lf 864795044787683500)) (lf 1040479) (lf 3227961)) (node (node (lf 10773348921001831055364) (lf 116008409301012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 134151156957232) (lf 13490512007) (lf 13490512007)) (lf 1071984270166769830) (lf 3178869))) (node (node (node (lf 13355786375) (lf 900827140340645946) (lf 13355786375) (lf 13355786375)) (node (lf 103915460059277) (lf 134154579509304) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191291231262545068174) (lf 114354578456624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443547861)) (node (node (lf 87420906365063) (lf 14228488276) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460773) (lf 1062952875280138248) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827015) (lf 8781713156148537688168) (lf 1827015) (lf 1827015)) (lf 3547567)) (node (node (lf 1237127) (lf 1144026467081896012) (lf 1237127) (lf 1237127)) (node (lf 12953575583) (lf 1071938082557001748) (lf 12953575583) (lf 12953575583)) (lf 843843) (lf 3227973)) (node (node (lf 1368103) (lf 14966587448) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 114361827065936) (lf 114912455614661) (lf 114912455614661)) (lf 16846266603) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 13087703092) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1044951123033391140) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 801730896981262372) (lf 13893214411) (lf 13893214411)) (lf 1067481769849749676)) (node (node (lf 756683911430455428) (lf 113259361976336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040386703) (lf 1099005866588143720) (lf 16040386703) (lf 16040386703)) (node (lf 6510223433) (lf 855787295239290930) (lf 6510223433) (lf 6510223433)) (lf 17114816755)) (node (node (lf 44533509398537) (lf 139650460008506) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405158271937314856) (lf 936825693676109836) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 104576584825608356753915930) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 116007603994632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575585) (lf 8781713109969049321492) (lf 12953575585) (lf 12953575585)) (lf 7047258149) (lf 3391835))) (node (node (node (lf 1089541) (lf 14228676692) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 116011094589482) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 855787294299766820) (lf 130305886871749) (lf 130305886871749)) (lf 7449944113)) (node (node (lf 7453250302387237781643) (lf 11544018974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 1062937482117349384) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 1044939574134423608) (lf 1990867) (lf 1990867)) (lf 16980549821)) (node (node (lf 936836693155217544) (lf 13690994764) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150619963546) (lf 8707800029585975410702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810525) (lf 3244331)) (node (node (lf 12886220944) (lf 950350790370050062) (lf 12886220944) (lf 12886220944)) (node (lf 125908377247941) (lf 93469226172458) (lf 125908377247941) (lf 125908377247941)) (lf 15369543845) (lf 3342697))) (node (node (node (lf 11074117765) (lf 1144021518340046878) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 1071972721737187378) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 936852087995236394) (lf 1695823) (lf 1695823)) (lf 68727329415221)) (node (node (lf 918813498284261508) (lf 112161460944936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 1044909887320358920) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 1062957276816310340) (lf 729111) (lf 729111)) (lf 2072769)) (node (node (lf 116558232961156) (lf 7527082316872943042590) (lf 116558232961156) (lf 116558232961156)) (node (lf 1135011022429913260) (lf 738671706507608084) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1826975) (lf 3506491)) (node (node (lf 95119098552453) (lf 1044951121959649300) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 1062947379332612146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257865) (lf 3449251))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 116012436914256) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 134148203675696) (lf 1712209) (lf 1712209)) (lf 139104664330421)) (node (node (lf 113810124972175) (lf 102266661453876) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675319574692) (lf 8560226073697495678984) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1777753) (lf 3293449)) (node (node (lf 1261056277933637652) (lf 900825485033406528) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 17114325179) (lf 8707664924895688933396) (lf 17114325179) (lf 17114325179)) (lf 1925349) (lf 3424585)) (node (node (lf 10847144904496058220550) (lf 116012436684880) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 119311039013061) (lf 134153036365940) (lf 119311039013061) (lf 119311039013061)) (lf 16040943819) (lf 878288798419763216)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1099000915631702052) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 1098968476816900132) (lf 13893197963) (lf 13893197963)) (lf 140203773485263)) (node (node (lf 900812294115631238) (lf 139647641436176) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130853293572238) (lf 7674476113383164837896) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858317001) (lf 9002947954557074407474) (lf 114912858317001) (lf 114912858317001)) (lf 16846250171)) (node (node (lf 88520417992845) (lf 116561118134336) (lf 88520417992845) (lf 88520417992845)) (node (lf 11585104751532957843482) (lf 936852085981970444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2056413) (lf 3227941)) (node (node (lf 105014166282395) (lf 950373879711924232) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 90170691354660) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3408225))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (node (lf 92919873962120) (lf 1062965521945559082) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960662733) (lf 1098981674178215972) (lf 130306960662733) (lf 130306960662733)) (lf 7315529777)) (node (node (lf 9887797105876965343236) (lf 109961766567966) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213615283) (lf 738665109437841416) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 1098992666072973368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9335178535360133824700)) (node (node (lf 10403094675) (lf 13825212494) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187757) (lf 87970862727188) (lf 106115557187757) (lf 106115557187757)) (lf 6241820749) (lf 3178801)) (node (node (lf 417827) (lf 116011094360078) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 10737877040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274535) (lf 3342701))) (node (node (node (lf 13221798021) (lf 107215270019136) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431499) (lf 104459175182392) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 97860293378096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13724936101521842143284)) (node (node (lf 1171471) (lf 138549740404776) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 103363220275208) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 1071971073140834384) (lf 974919) (lf 974919)) (lf 3195139)) (node (node (lf 116560313360516) (lf 7084360464600666636328) (lf 116560313360516) (lf 116560313360516)) (node (lf 69823350956091) (lf 6567806583544469602324) (lf 69823350956091) (lf 69823350956091)) (lf 1585320401457348688) (lf 3408193)) (node (node (lf 99517413499013) (lf 116009483894820) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 107762877497400) (lf 44535120437257) (lf 44535120437257)) (lf 15638012073) (lf 3391869))) (node (node (node (lf 2751602697) (lf 1144024269602144328) (lf 2751602697) (lf 2751602697)) (node (lf 1062952877763674276) (lf 130856045215854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523155985) (lf 129754989428784) (lf 44535523155985) (lf 44535523155985)) (lf 2007273)) (node (node (lf 13892706439) (lf 113261777895476) (lf 13892706439) (lf 13892706439)) (node (lf 12819259559) (lf 720654015100207116) (lf 12819259559) (lf 12819259559)) (lf 6510288969) (lf 3293453)) (node (node (lf 2080595987) (lf 927851480844189768) (lf 2080595987) (lf 2080595987)) (node (lf 1564831) (lf 936830091722686484) (lf 1564831) (lf 1564831)) (lf 1990887) (lf 3359055)) (node (node (lf 11342766215) (lf 134154579869812) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 1062977066146562152) (lf 128106595131529) (lf 128106595131529)) (lf 8389501029) (lf 918841536031588368)))) (node (node (node (node (lf 1335431) (lf 13690830883) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 116011094556710) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 7674647265562168016932) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439)) (node (node (lf 2885804043) (lf 864785696119324688) (lf 2885804043) (lf 2885804043)) (node (lf 3288670225) (lf 6567707497755597504520) (lf 3288670225) (lf 3288670225)) (node (lf 114912791199944) (lf 9003074055346641010738) (lf 114912791199944) (lf 114912791199944)) (lf 1711436586065756268)) (node (node (lf 88520417976457) (lf 112163608428616) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648923) (lf 8781587004781436207116) (lf 103916399648923) (lf 103916399648923)) (lf 1826971) (lf 3162407)) (node (node (lf 8191210140627843104910) (lf 1071972718918615048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 1044925284241702948) (lf 46734412161093) (lf 46734412161093)) (lf 16443580645) (lf 3514795))) (node (node (node (lf 2483200005) (lf 107213927727134) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580040) (lf 14965735472) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886822541) (lf 1044926379994841126) (lf 130305886822541) (lf 130305886822541)) (lf 1657385142991847472)) (node (node (lf 95117487743115) (lf 10603986974) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 747672308155727880) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1071986461069115448) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 882793497827508244) (lf 139100906021037) (lf 139100906021037)) (lf 16980353237) (lf 3227955)) (node (node (lf 1466531) (lf 950350790772703252) (lf 1466531) (lf 1466531)) (node (lf 4899528711) (lf 114359947362352) (lf 4899528711) (lf 4899528711)) (lf 15638257831) (lf 3441009))) (node (node (node (lf 2617368583) (lf 139651064365182) (lf 2617368583) (lf 2617368583)) (node (lf 8633913990596238000266) (lf 116012436029496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 1071954575231434800) (lf 131405532717255) (lf 131405532717255)) (lf 139104664576181)) (node (node (lf 9961593089371192508422) (lf 12886310976) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 99517816152213) (lf 1098953083654176776) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 1071986466303623276) (lf 1777863) (lf 1777863)) (lf 3285391)) (node (node (lf 10671546515) (lf 9371810772940340330536) (lf 10671546515) (lf 10671546515)) (node (lf 12953575611) (lf 81367618945044) (lf 12953575611) (lf 12953575611)) (lf 942181) (lf 3522881)) (node (node (lf 8412526040113757855906) (lf 14161281072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877828) (lf 130852622024760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 86871082516496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819194023) (lf 1044951125180874820) (lf 12819194023) (lf 12819194023)) (node (lf 6510223439) (lf 1071971067906097200) (lf 6510223439) (lf 6510223439)) (lf 2056315)) (node (node (lf 9346855575561) (lf 139650057355316) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752142486) (lf 9002677717688710758412) (lf 12752142486) (lf 12752142486)) (lf 1777877) (lf 3522833)) (node (node (lf 10671579275) (lf 116009215262728) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 855787293226024980) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3539279)) (node (node (lf 1892519) (lf 950357388916310052) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443769540) (lf 1099008062188847212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127639725) (lf 13087522846))))) (node (node (node (node (node (lf 155655) (lf 1409091) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 950363985986175012) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 6567806592340562624548) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127393965)) (node (node (lf 110510650499205) (lf 105562780467216) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419471) (lf 1071972723750453328) (lf 16040419471) (lf 16040419471)) (node (lf 6510223437) (lf 882803388063350834) (lf 6510223437) (lf 6510223437)) (lf 16980599027)) (node (node (lf 44533509398543) (lf 116560715481146) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543157) (lf 6567779557548658819084) (lf 4362543157) (lf 4362543157)) (lf 1007691) (lf 3359007)) (node (node (lf 1302559) (lf 116007603929096) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 9002947938064399990804) (lf 175926222979120) (lf 175926222979120)) (lf 8929278100447367282850) (lf 3490133))) (node (node (node (lf 1335443) (lf 14227767331) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 116009885630506) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 936838887815708708) (lf 114912724082885) (lf 114912724082885)) (lf 7449976913)) (node (node (lf 13624254603) (lf 918813495263854608) (lf 13624254603) (lf 13624254603)) (node (lf 11289668610479358230546) (lf 103364831543304) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 696403) (lf 129754989428792) (lf 696403) (lf 696403)) (lf 16980599021)) (node (node (lf 936828446616682632) (lf 139651399532616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010609527555859234970) (lf 9002812826777043746830) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1663131) (lf 3424553)) (node (node (lf 10805821584) (lf 950340894765252622) (lf 10805821584) (lf 10805821584)) (node (lf 125907840344261) (lf 936839992696242214) (lf 125907840344261) (lf 125907840344261)) (lf 15906676901) (lf 3342691))) (node (node (node (lf 11074084997) (lf 954870333990141982) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346338) (lf 950367285460631602) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898132620) (lf 801734195918815274) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846315699)) (node (node (lf 112711552868493) (lf 102265856147496) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 74770549178376) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 1098982775300456510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555359906676926)) (node (node (lf 117110136283283) (lf 6641584558137745408030) (lf 117110136283283) (lf 117110136283283)) (node (lf 9298023808194401697964) (lf 1098966279941685268) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 778271) (lf 3277113)) (node (node (lf 88255274414891845003001860) (lf 116011094409236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503843527) (lf 97867272749106) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3228021))) (node (node (node (lf 10134610055) (lf 918841538850160698) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884139) (lf 134155384815672) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297806) (lf 127550328602672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443547829)) (node (node (lf 9731956871) (lf 1409120) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 1071960074534895624) (lf 134702859460757) (lf 134702859460757)) (lf 1826967) (lf 3178761)) (node (node (lf 3825377289) (lf 116559776055380) (lf 3825377289) (lf 3825377289)) (node (lf 12953575583) (lf 1098959680723877908) (lf 12953575583) (lf 12953575583)) (lf 942187) (lf 3260741)) (node (node (lf 1324080283297005574) (lf 14161510560) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595147973) (lf 127555966599272) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483584058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1062965521542905892) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 90163711967268) (lf 15772262603) (lf 15772262603)) (lf 9298226494919463764140)) (node (node (lf 900799099506311300) (lf 116557896908816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583311) (lf 1071986467847127148) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 936852088532107314) (lf 53331750363153) (lf 53331750363153)) (lf 17114816747)) (node (node (lf 10035389090457605750796) (lf 109964048269376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1531963) (lf 801717703244398604) (lf 1531963) (lf 1531963)) (lf 1827037) (lf 3522847)) (node (node (lf 10551960982613777367054) (lf 122604673761288) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559201) (lf 9003074038853966594068) (lf 12953559201) (lf 12953559201)) (lf 7852630117) (lf 3490139))) (node (node (node (lf 872488965) (lf 1335392) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 950367284923760682) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 1044938478649671716) (lf 130305886871693) (lf 130305886871693)) (lf 7449747505)) (node (node (lf 1155085) (lf 98966650126366) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1098966279136378888) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 1098986069003108408) (lf 1728659) (lf 1728659)) (lf 16980484285)) (node (node (lf 1204243) (lf 138552156323916) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 8781587005880947834894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6510321749) (lf 3260715)) (node (node (lf 303139) (lf 950352989393338382) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 93469226237994) (lf 117111747289221) (lf 117111747289221)) (lf 9003074085041038983332) (lf 3178861))) (node (node (node (lf 13221601413) (lf 878307491728326696) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 1098994319501459506) (lf 12550774955) (lf 12550774955)) (node (lf 61028197556239) (lf 1044938479052324906) (lf 61028197556239) (lf 61028197556239)) (lf 68727329300533)) (node (node (lf 918828891648401546) (lf 113260972589096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 801715504221143048) (lf 31339638464533) (lf 31339638464533)) (node (lf 974931) (lf 1071964476071067716) (lf 974931) (lf 974931)) (lf 17047716032)) (node (node (lf 116560313360530) (lf 918821191845249054) (lf 116560313360530) (lf 116560313360530)) (node (lf 1135012671898681516) (lf 846766899831537684) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 12986944728738600517712) (lf 3162431)) (node (node (lf 125905692598437) (lf 1062965520469164052) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1098976176351641650) (lf 1646665) (lf 1646665)) (lf 15638257833) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 107215269396544) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 127557510332520) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 107764756545584) (lf 44535523156041) (lf 44535523156041)) (lf 9298262528114529304756)) (node (node (lf 13892722831) (lf 105565196386356) (lf 13892722831) (lf 13892722831)) (node (lf 1098981675319574676) (lf 8707800026287440527368) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6510288981) (lf 3178765)) (node (node (lf 1261056277933637640) (lf 7600977402648716738632) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819325087) (lf 9002812830075578630164) (lf 12819325087) (lf 12819325087)) (lf 1990885) (lf 3375437)) (node (node (lf 1384615) (lf 127557510103144) (lf 1384615) (lf 1384615)) (node (lf 128107132035269) (lf 1062963872007028816) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 107213927612432)))) (node (node (node (node (lf 1335429) (lf 13422362659) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 950352991003951142) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 801730897383931940) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114718443)) (node (node (lf 900812294115631236) (lf 7379409277394614468624) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130854635782286) (lf 720654014831771656) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858316945) (lf 8707908135768241799218) (lf 114912858316945) (lf 114912858316945)) (lf 9372081034555501134010)) (node (node (lf 88520417992841) (lf 12885688384) (lf 88520417992841) (lf 88520417992841)) (node (lf 94905178124557991190806554) (lf 1044938477039058956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1810587) (lf 3260709)) (node (node (lf 105014166282383) (lf 1004417075240370184) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 103365100175396) (lf 1630403) (lf 1630403)) (lf 7852564517) (lf 3440993))) (node (node (node (lf 1409392645) (lf 17046986878) (lf 1409392645) (lf 1409392645)) (node (lf 127554691580068) (lf 1071972721200316458) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301325) (lf 9002947946860493013028) (lf 121510062301325) (lf 121510062301325)) (lf 7047094321)) (node (node (lf 1207006482650996746) (lf 112160789856286) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 133602810945683) (lf 846766899026231304) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762089264516544363790356) (lf 1062977062656868408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2089087)) (node (node (lf 12013707411) (lf 138552290541646) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472891) (lf 801728704534691860) (lf 139101174472891) (lf 139101174472891)) (lf 8389369941) (lf 3211569)) (node (node (lf 1351843) (lf 1071972719321268238) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 12617777200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927719) (lf 3285391))) (node (node (node (lf 1105927) (lf 112163273670732) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 116011227922488) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 103366038798384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549875)) (node (node (lf 43432789811215) (lf 139649252048936) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995749) (lf 855758700152291336) (lf 103915996995749) (lf 103915996995749)) (node (lf 581655) (lf 1098992670905106512) (lf 581655) (lf 581655)) (lf 3219847)) (node (node (lf 1237015) (lf 7084387486198430908456) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 765693304271880212) (lf 69823350956063) (lf 69823350956063)) (lf 1585320401457315920) (lf 3440961)) (node (node (lf 125906229502117) (lf 116009618112550) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 114359947362360) (lf 57730333745221) (lf 57730333745221)) (lf 1049465172316979368) (lf 3416479))) (node (node (node (lf 4899086345) (lf 1135019269370642508) (lf 4899086345) (lf 4899086345)) (node (lf 1062944631225090188) (lf 134154580099188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 130854501072944) (lf 53331750412361) (lf 53331750412361)) (lf 2007257)) (node (node (lf 13892837519) (lf 116560312827956) (lf 13892837519) (lf 13892837519)) (node (lf 12819259543) (lf 720657313635139596) (lf 12819259543) (lf 12819259543)) (lf 794713) (lf 3326221)) (node (node (lf 2080595979) (lf 927853679867445324) (lf 2080595979) (lf 2080595979)) (node (lf 2089151) (lf 1062930883168108564) (lf 2089151) (lf 2089151)) (lf 1892547) (lf 3408207)) (node (node (lf 15503532199) (lf 950350791846445092) (lf 15503532199) (lf 15503532199)) (node (lf 128107668971721) (lf 1071984265401319528) (lf 128107668971721) (lf 128107668971721)) (lf 8389501005) (lf 1135014318145765392)))) (node (node (node (node (lf 1597575) (lf 13691543628) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 950363986120392742) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 8707664933691781955620) (lf 59928820162573) (lf 59928820162573)) (lf 16040911055)) (node (node (lf 5033517067) (lf 918828891647868944) (lf 5033517067) (lf 5033517067)) (node (lf 4362477585) (lf 666607515399782408) (lf 4362477585) (lf 4362477585)) (node (lf 941365585509941392) (lf 9003083062545895768114) (lf 941365585509941392) (lf 941365585509941392)) (lf 1711436586065756252)) (node (node (lf 114908697043081) (lf 113263120072776) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393267) (lf 87970460073998) (lf 138001394393267) (lf 138001394393267)) (lf 1728715) (lf 3211559)) (node (node (lf 8191210140627843072142) (lf 1098994316682887176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 1062939682751217700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241477) (lf 3539297))) (node (node (node (lf 4630683653) (lf 878304192522305566) (lf 4630683653) (lf 4630683653)) (node (lf 127554691563656) (lf 14161510448) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960629901) (lf 1044938478783889446) (lf 130306960629901) (lf 130306960629901)) (lf 1657384043480219696)) (node (node (lf 112709673787531) (lf 138549069316126) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 747672308692598792) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 1099008059235991608) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884494345342271550)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (node (lf 106115557138605) (lf 936836693356052500) (lf 106115557138605) (lf 106115557138605)) (lf 16980353229) (lf 3277107)) (node (node (lf 1351717) (lf 950352989795991572) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 127554087092272) (lf 6912860231) (lf 6912860231)) (lf 16040911047) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1135006073083625524) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 127557509644344) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 1098976173398310960) (lf 113813078204559) (lf 113813078204559)) (lf 16980549861)) (node (node (lf 87420906365067) (lf 13423181896) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 882808890184990728) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 8707908152260916215888) (lf 1777815) (lf 1777815)) (lf 3293443)) (node (node (lf 1237139) (lf 864790096044884020) (lf 1237139) (lf 1237139)) (node (lf 12953575611) (lf 103364025516052) (lf 12953575611) (lf 12953575611)) (lf 827459) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 14966587440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 134151156957240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449960491) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 92368640737296) (lf 92918464454791) (lf 92918464454791)) (node (lf 11476983951) (lf 1062965523690389572) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 1062977062656868400) (lf 53331750412305) (lf 53331750412305)) (lf 8523849851)) (node (node (lf 26939175854093) (lf 105565599039546) (lf 26939175854093) (lf 26939175854093)) (node (lf 11946737814) (lf 87970325856268) (lf 11946737814) (lf 11946737814)) (lf 1777865) (lf 3375385)) (node (node (lf 12550660251) (lf 950349690455752712) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 936852086518841364) (lf 35738356228145) (lf 35738356228145)) (lf 1925283) (lf 3375445)) (node (node (lf 15503515783) (lf 1004400584444756004) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 747687701318516772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307900154029) (lf 11275624488))))) (node (node (node (node (node (lf 155659) (lf 1597612) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 950367284521107492) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 765702100364902436) (lf 1663051) (lf 1663051)) (lf 1135037413930598604)) (node (node (lf 110512261111941) (lf 109960827043856) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819161231) (lf 1062977069569114216) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 1062947375842525234) (lf 53331750395921) (lf 53331750395921)) (lf 16980599019)) (node (node (lf 26939175837705) (lf 12483035194) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639465) (lf 9002749775282748817420) (lf 3825639465) (lf 3825639465)) (lf 614427) (lf 3408159)) (node (node (lf 10551960965571011592206) (lf 122604673695752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421857) (lf 8707908119275567382548) (lf 106115691421857) (lf 106115691421857)) (lf 7852597349) (lf 3539285))) (node (node (node (lf 1597587) (lf 14228414548) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 950357389318963242) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323595) (lf 1044925280483213348) (lf 130306155323595) (lf 130306155323595)) (lf 7449976881)) (node (node (lf 10403045515) (lf 927820694518611984) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357093109794) (lf 882793497022201864) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1745107) (lf 130854501072952) (lf 1745107) (lf 1745107)) (lf 16980598973)) (node (node (lf 936836693155233932) (lf 113263388508236) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150620029098) (lf 1044938477173276686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056347) (lf 3162411)) (node (node (lf 12886220958) (lf 116009215311886) (lf 12886220958) (lf 12886220958)) (node (lf 112713432342661) (lf 1062940782262845478) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845) (lf 3178857))) (node (node (node (lf 13221568645) (lf 1134996726899245086) (lf 13221568645) (lf 13221568645)) (node (lf 1342130965958639626) (lf 950373882530496562) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854107422429315212) (lf 9002812842170206535722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1126034063570387122)) (node (node (lf 112711552835717) (lf 105564391079976) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 103363220209672) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 936856487249707076) (lf 729159) (lf 729159)) (lf 2089213)) (node (node (lf 117110136283269) (lf 7084306415907579953182) (lf 117110136283269) (lf 117110136283269)) (node (lf 1135012671898730676) (lf 738671705970737172) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1827023) (lf 3359035)) (node (node (lf 10773348927598900822020) (lf 950363984912433172) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165191) (lf 103366039699506) (lf 13893165191) (lf 13893165191)) (lf 7047028777) (lf 3277173))) (node (node (node (lf 11208351879) (lf 1135014320964337722) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 116011228954686) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 129749620293680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443416757)) (node (node (lf 113809185431687) (lf 16912842876) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 7674701293364533772296) (lf 134702322458773) (lf 134702322458773)) (lf 1630359) (lf 3211529)) (node (node (lf 1261038683465875464) (lf 7822347327737772490804) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564859) (lf 801722101290909716) (lf 1564859) (lf 1564859)) (lf 106994141370981130044981282) (lf 3293509)) (node (node (lf 1324114368224616482) (lf 14966816928) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107132035271) (lf 129754989854828) (lf 128107132035271) (lf 128107132035271)) (lf 15906726059) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 13087752250) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 1071972720797663268) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 103365099257892) (lf 13758980235) (lf 13758980235)) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 9664462864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 104465014505614) (lf 1099009165123027054) (lf 104465014505614) (lf 104465014505614)) (node (lf 5436416017) (lf 1071960077353467954) (lf 5436416017) (lf 5436416017)) (lf 17114816699)) (node (node (lf 10035389090457605750792) (lf 112163071557696) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638576115755) (lf 9002812825677532119052) (lf 34638576115755) (lf 34638576115755)) (lf 1810643) (lf 3178789)) (node (node (lf 88521357615255) (lf 116011094310920) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115624304800) (lf 90170691289124) (lf 106115624304800) (lf 106115624304800)) (lf 7315693637) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1597536) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 950373881993625642) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 1062952877159186468) (lf 130306155323589) (lf 130306155323589)) (lf 7315726417)) (node (node (lf 1206973497100812292) (lf 102265185058846) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170899) (lf 6125057697579801018376) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1044949469739221048) (lf 1744981) (lf 1744981)) (lf 16980353213)) (node (node (lf 3422724115) (lf 139651667968076) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 738678309751390228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6510321741) (lf 3309867)) (node (node (lf 319523) (lf 950357387439915022) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 103365502828586) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892455) (lf 3244397))) (node (node (node (lf 11074183301) (lf 900827139132686376) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 1099000916571226162) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 1062952877561839658) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727329169461)) (node (node (lf 918828891447050372) (lf 116559507521576) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 7674647250169005228040) (lf 64325255864357) (lf 64325255864357)) (node (lf 679959) (lf 1044949475376562256) (lf 679959) (lf 679959)) (lf 3162371)) (node (node (lf 954862087049461892) (lf 954857690277511208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 7674584206371291693076) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 99517145063557) (lf 1071972719723921428) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 12617777208) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481) (lf 3219847))) (node (node (node (lf 1122313) (lf 1135014321366990912) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 129756533588076) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 114361826410544) (lf 53331750412365) (lf 53331750412365)) (lf 8523800691)) (node (node (lf 10671480971) (lf 109963242962996) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 8781587002582412951560) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 5973385289) (lf 3195149)) (node (node (lf 1261056277933621256) (lf 918844281589432392) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114325179) (lf 103364025581588) (lf 17114325179) (lf 17114325179)) (lf 1876163) (lf 3391821)) (node (node (lf 11342766215) (lf 129756533358700) (lf 11342766215) (lf 11342766215)) (node (lf 114912455598217) (lf 1071971071261786192) (lf 114912455598217) (lf 114912455598217)) (lf 9224444023324234301610) (lf 878304191582781456)))) (node (node (node (node (lf 1597573) (lf 13422362691) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 950357389050527782) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 846774597486788644) (lf 1679437) (lf 1679437)) (lf 16040943823)) (node (node (lf 1006739467) (lf 7084306408210998558736) (lf 1006739467) (lf 1006739467)) (node (lf 130854635749518) (lf 7674485120582419595272) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858284177) (lf 8781695112063214223410) (lf 114912858284177) (lf 114912858284177)) (lf 2072701)) (node (node (lf 114908697059465) (lf 138551351017536) (lf 114908697059465) (lf 114908697059465)) (node (lf 105016045559987) (lf 1062952875548573708) (lf 105016045559987) (lf 105016045559987)) (lf 1827019) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 1044951121154342920) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 855774099891798052) (lf 1663171) (lf 1663171)) (lf 6778560549) (lf 3473761))) (node (node (node (lf 2483134469) (lf 17047249022) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1098994318964588586) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 91263223595046) (lf 130306155323533) (lf 130306155323533)) (lf 1657385143260479568)) (node (node (lf 1207006482449645572) (lf 113260301500446) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550824083) (lf 7674584199774221926408) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 1071984262045827128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093884496544902529118)) (node (node (lf 12013723795) (lf 139651802185806) (lf 12013723795) (lf 12013723795)) (node (lf 103916399665325) (lf 87970862792724) (lf 103916399665325) (lf 103916399665325)) (lf 8389369933) (lf 3162419)) (node (node (lf 1368227) (lf 116009215361044) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 104464342564912) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3375473))) (node (node (node (lf 1006706695) (lf 113262785298510) (lf 1006706695) (lf 1006706695)) (node (lf 12550758539) (lf 122608297689144) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967755) (lf 1044932977064558640) (lf 131405666967755) (lf 131405666967755)) (lf 16443662549)) (node (node (lf 43432789794827) (lf 12081004596) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915996995733) (lf 936823494652919816) (lf 103915996995733) (lf 103915996995733)) (node (lf 974871) (lf 1062977068025610344) (lf 974871) (lf 974871)) (lf 3227907)) (node (node (lf 253975) (lf 7379562412976084877352) (lf 253975) (lf 253975)) (node (lf 69823216705567) (lf 9002776801278559600660) (lf 69823216705567) (lf 69823216705567)) (lf 843877) (lf 3473729)) (node (node (lf 125905692565637) (lf 122606687879206) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 127554087092280) (lf 57729259970569) (lf 57729259970569)) (lf 1925227) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 1144026468625399884) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763674252) (lf 1062965523287736382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465225) (lf 1044949469739221040) (lf 5436465225) (lf 5436465225)) (lf 1908953)) (node (node (lf 7600770206283894702214) (lf 12080382004) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12013854871) (lf 6567707499954620760076) (lf 12013854871) (lf 12013854871)) (lf 729161) (lf 3162383)) (node (node (lf 3959676955) (lf 1144026463994642508) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 1071938082557067284) (lf 17114325151) (lf 17114325151)) (lf 1892515) (lf 3457359)) (node (node (lf 127004935774343) (lf 950352990869733412) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 1099005863165591656) (lf 128107132035209) (lf 128107132035209)) (lf 13429788191944845590604) (lf 1144021517400522768)))) (node (node (node (node (lf 1204363) (lf 13690830915) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 1062965521677123622) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 8781451909986754379812) (lf 59928551661581) (lf 59928551661581)) (lf 17114718415)) (node (node (lf 9597722763) (lf 7379562399781945344016) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381381648) (lf 7674512142180183867400) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912791199888) (lf 104466221613112) (lf 114912791199888) (lf 114912791199888)) (lf 1711436586065690716)) (node (node (lf 114909770817677) (lf 116561655005256) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911276715) (lf 103364831592462) (lf 105015911276715) (lf 105015911276715)) (lf 2056403) (lf 3227943)) (node (node (lf 8191210140077751713934) (lf 116009215295500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 1098968479770247204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241445) (lf 3162467))) (node (node (node (lf 4630814725) (lf 878307491057238046) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 116010422566962) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1062952877293404198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852679219)) (node (node (lf 112711552835723) (lf 139648580960286) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 7674593206973476683784) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 936853188714823742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816751)) (node (node (lf 5704425491) (lf 16912449632) (lf 5704425491) (lf 5704425491)) (node (lf 139101174472885) (lf 1044923084413141012) (lf 139101174472885) (lf 139101174472885)) (lf 794719) (lf 3178809)) (node (node (lf 10773132748219717271556) (lf 116008409235476) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893181639) (lf 129753110380592) (lf 13893181639) (lf 13893181639)) (lf 16040911015) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1135014320561684532) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 129756532932664) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 12616925232) (lf 131405532684431) (lf 131405532684431)) (lf 16980549845)) (node (node (lf 9731956875) (lf 13691617356) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 936852085713534984) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728711) (lf 8781695128555888640080) (lf 1728711) (lf 1728711)) (lf 3350935)) (node (node (lf 10671546503) (lf 918836590108311610) (lf 10671546503) (lf 10671546503)) (node (lf 106115691405471) (lf 1044916484390125588) (lf 106115691405471) (lf 106115691405471)) (lf 876647) (lf 3178821)) (node (node (lf 8412526037914533249156) (lf 116010423418930) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877768) (lf 104466222415934) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7181262891) (lf 3408255))) (node (node (node (lf 110510650499207) (lf 11543904272) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040419495) (lf 1071972722945146948) (lf 16040419495) (lf 16040419495)) (node (lf 5436465169) (lf 1071984262045827120) (lf 5436465169) (lf 5436465169)) (lf 8389615675)) (node (node (lf 44531361898509) (lf 109963645616186) (lf 44531361898509) (lf 44531361898509)) (node (lf 12752044182) (lf 87970325921804) (lf 12752044182) (lf 12752044182)) (lf 761931) (lf 3408153)) (node (node (lf 12550627475) (lf 1004392885984198664) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028280) (lf 1062952876085444628) (lf 175926223028280) (lf 175926223028280)) (lf 1990851) (lf 3391829)) (node (node (lf 1384489) (lf 116009483042852) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 6567788577942053109796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127590605) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p24863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7c5788acf025e18fc0d9889b157e0aa439c86d50e3a358c0f3489b95ae2b24159837d04f62b9a159c2b315ce35545648d41014602a45498125152e03f41b0889a9a830acc57382831b0633b2159c2b30da21c6c0ed81ff1ae23502429c1af0b6a079a159c7331b02076c6ba81d11aaa2b240da8d7d10a6360c5768ced0c6217b4575825b0b6e1614159822d069e0be26c1c1db1aea07446aa81b50bce096c304833915bd36060ed81ff1592028c0548a93152e35fe07e829e9afb35f439981db1aea073c6aa81ff15920a7c67680f9050a032454b80fd152535f60ed8d7503a235540da85e704b635fc3044d759aaa2b5c1248ac9036a35f42cf81e100962264142828115ce0df44ae8ced0bce18246ba8d7f866a2b7a44cca9304922b2454b812501fa22626bec1db1af707b411d4d7982fe0ca26bbc1af054d35d6008825a9ae716943044d638b6a358a6b8c1af03ce07942da805b15de0a1454b4d69836618fc15343b5872610ec1da4d678722164c25883a08e6f06d402782e103c110e621c842b0a51076e0ed8ade8e071f3439b46e382da1b8c3814d6385062bba6aec523088934fe39d87c90e5534ee03484e89a2b0e4c1da494f8b6e17523e3c7b50f8d1cf61448ae683b71cf45788ac9036a264c0ed82e1153e2b5c68a804b04d2077468e859f15d22bac25882231a5e253a68aca931a2a3474574873d15e2164c0ed82e1153e12c412482d5159e18fc69d81db05c22a7c16a8acf025e1cf4578863f0366092469f4d4d825e18fc0d9875f1a8f1b4469fc737055134560ed82e1153e0b54567812f0e7a2bc431f81b3049209741358ac315da176c04c82470e561b6439d82a883b72b240ed859f0b4a35720edc73d15e235b45748593072206d40ed81df04ba09a4135802b009e2b0c5498aed153e06c404c85db083e12c412383a10e4e1f343af489d8f9e1cd239ec5a9036a1cf46a68d6684930afc12481b51a8e077c0258a93005634546b68ae91a7e2b7c12e826b15862bb444e8099083e091c6948d129a8f16946a34d5d95d635263188aec9a2b092415f81b503b616946b442499a7e092418682bf036a352456b8d63159e345457882d11ab934560da8d149abb2a7c027813503c215b415e4d4995ae35246a5cd4d15d935266a48acf057e352c57882d11aba2a7a6a5cd4b1591352669f8d5504922b0c56f8269152602641358aed061e2b9c5648d491586176c0ff8abf048e1ca436a871d03ce07942da805b15de1ece1468a968dbf1b7c3d94d518f9a1c6a69fc1b1158635540d98acf036235445614249857e34fc0da82490b4a35340ed4249857e34fc6b68ae9036a2bb444e8d691aaa2b0c6a381df0056012c5498099083e344c69482489a8f2bb46a38ac89adf2a4c1348ade9adb06d402985ab03bd35ae2c683910072107c1d0864f0bed35a657682bf159206d40ed8d478b3e351a44ecaed057e2b240da85d90bb62bbc5618d551a3a0764574804b1526110c142841f113934fe69f8acf15ae0b146b18adf15e209ac6b3caed159218c43398aea8e3f1b6438f47a58ace1b7c3d24d65809607826b1c2bf036a0b0c1628a9f15e2013c2d481e088bf0e54034845f0b7a0f2a68bcd17158535862ed82449abf0df456b4d3f9a7e2a7c15f8d5d826a356e02781489ab31c6c3e6873283fb161401481fd0052355e0b182fe9a7f34fc5618d511aab097456f4d53803e094c15e4d51857e06d46a8856b0ada2b7c18c82bd003e096a6a8c2bf036a078400880131a2e0af42bc825a9a9b09ac56f4d3f9a7e353456b4d4f9a86091454985db04da2bb26a6cac905a22b7c578826b15da352e6a28d49845a351e3188aea9a8b19cc11d4d3f95ae0b4469f8af09a8702641214d3f83fe0afc0da85a90c86078400b802b0096014c5498ae90132090c39387290da21b5438e8d3f1a8307b455f4d3f83ce16bc2da8d130b0a2bbc20f85e115d934f638e87cf0e5134ae1878d2b159d34ee36887c30ca11cf60ed82e315bd0a9609782a48db71b6c39e4d398f9a1cfa69bcd290dd934d61c980530b560ec2699c4af09622ba4698c39300a616ac1d94d2f89f6130a696c1af03cd34ae16a8ade9a531f343934d278e3a1f3c39c4d258366348e00282a888930bf426e86788887112428884428f6317dc05b87b10de71e3c3794d218de21d8e3e487629a3f190c15e4d1d836a014c2d581dc9a371f243894d198b2200ec0e34d1786322b7a68ac5a90c860af400981e09a271bb405b47a18db21e842b3489d95262a5c09280fd113934460d8805b03d133fe3ee870487e3151c67f43e587e20f942744d0f9a1e18d43198cb49a1f31943178c669a1b17a43104d0b8d261a442c244db99e6067c202c17b00510ffe20284db07fd34261c984bb0b4e0ed22f4c5eb0bd214a2683c7931a0b1f543bf47798faa1e4a370c6e10ef1134626b84d10d71340e2a383bf0816124c2314d018d12093419d832a99ff0efc2334cfd8d121aca67dc5490d1e1b1467cc285065533de3478645057933d655d8ac504222b2a193c6b90e161e6c3f14325864e149c1924cf382b605e40cf45f98bf217fc2c245fb8bf618042c24cf182fa0662677c53f09da14b42a84ced95de2bb43138ac899d714fc24884f50aa933a6297853f090e13d42a640a5814202942944ce7835a070a672c0490195) (q (ReplayFast.packedGroup 6 0x5ec0cc41c3807e070a124c539074612fa0f3c5c109d107462bc857d02720af20e0c2510b09034656f81d103ce03e40e08ac904922b9c0048ab715ae08541be80d10e1e1f343a68359030a2aa41c681a283a3002455b800303a22b3a0f3cac904922b9c6af81e684831c0c38741e795ae2b240018acf00122adc1608215053e10b406841c180122adc564824100062b3c0048ab703822b241248ae700062b3c1878ac303ce09f454b82a3152603f404b8009156e00dc13f8aef15be1c4c3e486f1016633b431584170bce099457585990c150a8e1248ae700062b3c1878ac303ce09fc0dc830d0db1079e1248ae700062b3c1878ac31592002455b81ad157e08041518a97050a2bbc2da81e70e361f34387860d15ad0a8e5648009156e2afc1008003159e09245738adf061e2b0c18681ad01a6016c14b81e50bda1c6c38e87cd0f9e1c3c36980d105461b545498037012e070c2ae800c8dab06e4051826304b518360018acf00122adc160820301a110ee27382fa849310ec0048249156d10ee0018acf00122adc0d6843b157e09ec144828715862bbc54b87290e561f2438981c08877000c5678009156e074421d8ac300122adc06881e90e1e2a5c3e6828d0da910ee1418aef0b6a34b438d87cd0e1e000c5678009156e07060e880d180122adc0d681bf038200ac01f803b006e16442ca8ae9153e2a4c5768af108763422001c60d157e03444ae8d2b0e1e1f34393871b15ae002455b8ac9042a06b46b881e703ca2b0c2af80028c1b183457380d112ba34ac38787cd0e4e002455b81ad04f60a24143889b15851b6667685e70146099c12d460d95ae2b241be80d112ba002455b82151a561c443e78741061510b644e871081a3345c56f80d115ce2b240048ab715ae0df41868215035a264c4ca831d06361834695870f0e221f343e787270e6a350c6b0829f15262bb407c842d04de0332306cac900122adc56b8215035a264c4ca82bf059a0b3c54f8af10db234cc0e1870f0f9a1c9c6a18d61048a2a4c57685d7085a09bc35885a10c1934ce0048ab71326265469c4d2b95be2b5c0048ab7159208546958d3281a30c5c56f40cd819a00440684d4189fa13a269cc5970b222ba4576805108723422699c009156e06b40e081bf0b2a1b645784d2b80122adc0d682d905ae2bc454f859500760712691c6ad0691257656b8009156e0b341678a9f15e21ece0dd87b291372bbc54b87298bba1e9a0f4c05b035a1ca40f485570abe070439f87a68e5306b438d871d0f9a1f3c3878729038215643d3489980ca13a23d9c13505be347a3d3c09b048d1d9e27e85d30cf10e861c8841f07411cfe694870e887b1e3c3b3442d885a10f4294473d826a01240a445f78bb617da39cc3c300510e7e1c884b1073d1b660048ab7005600fc01d8ae9153e12ec09a81508dab2bbc2da85dd0f651b4604b80fd015d09265648241842a2b5a0edc051097605420e8c2c115ad002656f81db001209041168aeb159209ac6a440098482074456181b50012176c2ee8aed15de169412481e100960a2c44c42498012157c56f82d50daa2b3a004c1db048208b457580090b622bbc56481b504920a2c44c804b03c216946a4424983b609041168aeb001216c4577873d03b62b5c0e88ac3036207fc1248ac906fa34ac122830b1a721c9a004cadf0da20b540048ace8da32b5c56486d115ce0df456f82491136257236ac1d1158606c412482e105c62a7c578812f0c7e351c36a46d18482076c1168aeb15920a243158aee8013076c120822d15d6074456181b105c20b8c54f8af10c7e161c36a86d10e4e1e7c12380090acd1b560ed8241045a2bac2c381ff04921e9c3e185c90ca20f3469946cf830205fc014434586ba0c92120c1d1157e2b0c0d881db03fe08ec2cf86cf04822b3c0f3871d0daa1ca439c8adf068a074456181b1049206d439b8a9f025e0aa42b2863f048e2bc404c82e31aca2a4a1a2c1d1158635546a5424183b607fc56b8abf04822b9c1248ac906fa074456181b10d9e079c36c871a8483076c11d859f036a09041a28adf05aa0784146804b11310d161208249068a1cfc56f47b383621c6c39381e90007000c123473f85aa0d844ae434586f62b7c16a8317068a1ab467642418d9e074455f8ac30362076c0ff824103ce07445618aef0bba06c438e86d50e523554123424183a22b0c0d887b31a9e348c120873e9a47074456181b10f663502377c7cf0ddd1ece0ed86cf03a22afc56181ff0e521b5438e8d110f651cfe0e88ac30362348a367c6cf03a22b0c39f8d55813235ba39fc1db157e16d4577855f03a22b0c0d881ff048e1ca436a871d03ca016c54b828d15ce074456181b103b607fc2af82470e4e1b4439f8ad70492349c56446cf957e16d4577855f03b62b5c0e88ac3036207fc1248ac90d9e012c0e78a9311320264146824715ce1c9c1be86d98da21cfc18546cf8ac2076c11d859f03a22afc56181b103fe09240da81e115be0b5439b8acf153e1b6409780030d9d348e123809b0f651b660e88abf158606c40ed81ff0492157c2b082470e521cac36a86d90e3a1cec69181e49a97074456181b11a83091c2ed8d4a9a4f0df4185489b871a2aa2367c2a91a4e0792159c6cf001907460ed81ff04922b2456b8d551aea0744159837d15be2b9c39b82e305aa) (ReplayFast.packedGroup 6 0x353226dc54b09b5070e2cb81c2812b152c04a479f835e1e9a1d0c58f07411e6e0108d52854b06cc152478f8362350a3c6c1b11ac11ae60d68d18831715140c541e5835e07922aac53f0aa90aa60d982a8854f06cc15342ab83660aaa123c1b1048d090e0d88242848b06c4122424b8362092a1cec3910739071e0d681c688a3150422844b7894a12da259c4a50965150e2a186b8830f15140c3418d8a8a063235dc5430d751ade2a186b688ab150422a444f8a82113a229c54108a507160d681c4837f06b40df450b8f36142a006c7c900191ba63e486e88e871f243a147618f9e1d82388c7cf0e211dc63df87708e4b1f2c39246d78faa1b5a3b7c7d50edd1e263ee87888e8f1f743a3474f8e9e1eaa3b4c74f0ed11be63c786f88dd71e3c37547458f6a1d122b3c7cd0acd0ace3e682b28def1f3437b45678f3e159a3c5c7a30acd142e3c6850a8f131e2428546d78f16142a006c6d7001936c634081771b6138062d981eb835e07aa2a6c53f0a9906262a281889bff13d42a7c53f0a9d12f627c853909791af62a186bc8547152c1514d67807a359a394c1b10e51347e0dd8d1e99ef06ec67b41e1836a07820efc1b503bd0ebe1c983ae87670e4c1d946478956191a09dc4ad027507760da81dc83b306d40ec44c5894e131225fc4a7097d130e25384c2882b0e5c20a40a1814233921d8c3930761118e2a3846287970e541e5425b8372096a232c54708c911862a3846088cf151c23344698a8e11a2362c5490d890af60dd82bc833b152c0ce41978a96065a0ccc54b0331066e2a5819a9b570da46d54cf38a9633ca6fec16106e6067e2a5819e9bf70ac42c24df9878213a26fbc1870a0e11426fac409084137ce00c814e9be313d43718cee9bdf102c22246e38dc61e726f6c041011537ae1698a9c812704840494de986ee14326f3c547077e13a26f2c5c707bd378e16882d3184537861f484e88f770da40b082fa8ed718ec3dd876a8ebb1d743ec4ddf8b3e17526eec5c50cf11c2e29f870a81c7037407180288aa314fc2a84ae98a8a2ba26edc70102d9376634386850b09375e28a85270d6537563e5876a9ba736140b34dd189ee05b239dc7c90e751c4e3898dcf899613241934dcd8a92183c1ba86c49aab18dc22785f11aa935d62a583bf092e35d26e4c54b1b91372e05684229b930de40cc44b5894a12d22dcc4e90b7217526d1c5451b450fc630783f09b8f0ee41ef47bb8f961eea260c4fb098137160da82ea9b8716e42744dc1855a1e16175878505d91b76006878f0db922762a2889c9b7f16642c24dbd82ae05aa6ddc35506fd1e1602781dc8ebb1e6c3c246fb8eba1bea3b9c7dd0ee52bb62db862082df1a2419c8aec82cf05bc26581669b7305ac6dbc7010ea9130625384c0897b129c25e4249894e09223dec7bf0f7933c61b4816119e134ce14c83848983197c2604cf182fa152c6998cf099eb30e41138cf49b6b0cac6d5816104fa0bfa3ccc7990f361d641c245c18a8a17022aec35102ae0dfc2ae87789b671dfc3a94cfb86d605f467d8daa9b630d5c193c543064d226e2a1889a9b5f09fc17c4dad828e05140144dab8a9605840be819e9b5314ec3594da7881614a26d2c525088d366629f85310cfa3662193c3270311368e0c4855d07052b3e21683808a1b14542868ace9b430dac5494d9f8cfe1d323a4c7d50e913676252839b09651d6e3ae875a8eef1efc3bb4d9b80ea05b26ccc6b9156e15426cbc54b06e233c26cac2d102d11536279848b0a99364e0758d029b2313540b44d8f80ea05a2260c53b098136360768d029b170a8417d4d33833e2bae07481aa8e0b1d443ac87dd0f361c143cc8d3303112276575889c8e1b1d743864d89979e2fac1678b949b0f05ac6c2c7950e031f2c38047d38faa1f4c34f47db8ea21d643ee879b0e0a1e640c485030aa117062e08188885b10b43ed47c58f921f12573cae70e09360e346868b0b093606255868b0c8d34be2538d2e9afb152434783710d8935d607584629ae3129c29c84c09adf06140d34d65894e130225ec3a30979358e24a840b0881154e298853f0ea21e443e883810aa618cc34f4d5f8b3218226aac407088d353e25384bc9a971e6c3cc4d4982ae1de204ac15f078613a2049c093001e02526a3c7050fba1d441c04d398b321752699c4cb0aa134ae32b86631a2f185430d85849a131964332858499db0ab41924af1979e0df45da4aef8cfe1a72576c2ad06512bae3c887dd0e0a2ba60ab81888e27150c3894ae78fba1e4256bc54b06c62b3e0b081988e2715443c887dd0e0a1f6c389471b8a861c6a37fc4f1094a1bfa564ccef15870dfc55fc7990f361d62393c52d0e4d2ade3c88a9f8fba1f6a54bc36902c22a4e15682fa8e4f050c393499386d2152c4c949958f2233ba4c9c16119e125761b082fa913b13d42a8489b8d721f6c3ee875106fd1c6e29883590e361f4c26487d50f2615423c0c37305f51dfe3ea87d28ef315141a8817703111d363c2879b0fb21a723a0c69d0db233ba39ac7cb0f011c9e25284ed096e341c677471b8a8619f41ac86b90fa61f543ef46ff896e05ac3bf87d50dfd1c4e0c484d70d711c2e34e85510db31de43e946d581aa043a369c4a70cc617a42c2460d8caa19742c245ed8f361c2a2e0c37f0abb1c14216c7dd0ea10d6633e869c8547))) (q (q (ReplayFast.packedGroup 6 0x182a55ccbf9178218c45fa40cf84be012c0674205840a309c601820f15710816102820304362b02102cad9040a30ea55dc7bd0f2d2ac629d853d1a292abe5588219041a08945574ab19562087c1038aba956330845584ed180860242007c00f0032052a767c5a503b9341e2768d0699131bec3ce4c2184262ff25b6cbd105822e5a5b3c01f02a12d265b38b6d18420b445a44b6d859e0b345b64b6799122d9c1698c149d9b01240a84ecb8a5e153a764c52f090a153a122cd2904893a2e74587929d8f14c42a74ec58a0a113a75ecd4f1d7a3592761c17d03493b065f2862b17d13afe6b28d4f026a3af602881489d77144c28a832a9d7333cc75b819f09b614941e384629d6f139c0af8463082600a275ac46708ca139c759c525033d092627c82489d6301f4072812281c73a94071440583de0a3a071c0e303373a940ce819b02be1012757c0df01ca00a2756c08300fa00a2744c04b1d113aae27a85509d53148c21f4ea782fa066a752c17902b6066230cc619073904ee0bc813a9d47093413b445988b2127a750c04101953a7e2378e9d8812114a37fc1430dfd3a6e12683249c2f057c70b4e7d866639f274cc5f50cfe1a7a74bc4150a51142e28587d88dff14d437f474d8e9a12da74ac68d0d893a4e68d86f09b3f13c429a864f1b3e39026f9c00f1be53a4628085509d1f14cc25b43f587ea0f9c2744e8d8a5a12da745c76f08453a262d2826d03c13a1e1cd84b49d07026c12143278a0614041934e7d86ba39ee126832a9ae70934138496584aa1612402caf3152a041c58e4801892237fa0a9c7a706fd05360a9801302991dc627787708193012c0644725815200a221ec27d033d08a61ad833104510f862f38d7284533a0c156867905f20bb4175804f0b3e08b40ee41418f3a1bec087413f8a5a153a006c8db0d96239421e814109ba259446d88e311ce237440088050a5a33bc24587910f261e543ce8cff1a0a1c946ea87010df6390446b8e8311b21b244748e471cfa22ac03a836305fe078c0f688c10b8e0a6c11483e11b22044401b839b096e04fc0064e458c9e2bba401c5c50c75050647388e312ca33bc3c98d051c82235c3ce86fb0f2a1c046ea879119fe10f446e848b0a5a201440088db0d9223a44018e7d115601d41b181611c8a0bfc25b84b3028204fc1cd800d1cf5200e40388031c8e23641ad8331055a0c9417c82fb04ae09640fd81f902ba00a468482ed009e0baa742c1f90051003603a85c705363a141ef810f001a0442722c6491c8910f627e843c9d0713741ad8a92887b236c365843c82df05f40b74e7b83da23026f8c17706ae1a04389476583da08d234ec5a10be717842c2443d91c6239c4b2843d11ca39ec677443d91ca1a744b288db07160e34677879d0df61e4c3bf8d050f222a7c24882bf0a6a0f343648e8311d212cc25b867d073200f434c85f50be60e743b2843d0ed21d1438b86f50d723a14460830b0ece174c743806f1be2055426b82ff0d6e08ac3118c269d0f100411e82dd08753a1614d8073021e044404b80b68a0f035428384529d0719243b3867911820a6c0398ac707ee31ba740c2590655370606a81868d3b25944728cef0f26341434e8e4111ad1a764728cef0f261e4467f88db1cfa0e3436488e90cfa391c34e86490ece370234ec77f0a6a1a7273fc7630739370633c85cf1006370446c4e4782ee391a73ec87f034222aa4b2c4f109ea259273dc79311ae34147204e79838e18663b487188c27186430985849cef168c1d84e75879613a2739c67f0f1139c620784469cdf352c2a84e6d81aa2c82735c68f0d8908e60f682389cd30efc2304e678fb2352c6ff4e658772354a70cc52d09da12041cd8e189cc7067c078c0ef01e200a2730ce3b0d65397e34483390d6539760f7806c9cb70ae43234e598ba2161272bc5ab1a2939563bb87969ca711bc6a94e518c22115422984d50a0f141c0c34e4f877e127a726ca9f0ee619f430886b709a61152725c5230d65392630786b69c8f0d5c5744e459bba3642721c04d07611d763ae86989b230f841ef84b11b21390629a81430c9e12da71fc65f1a9d38f60b0837705f538ee29184469c7307d42e14e3786ee1b1271ac5d30ba20ec2719c05d01191c263bb87089c6337642944e2f8b8a1002716c40d0b09380e1b98e029c570ac43234e298a0a1ada713c5090a8538961a78e2382fa067a710c4d507b9387e1df84629c3b0ee422847bf8b4218223c1c1630f7d1dc61cd84b508421dc43c14e1b81a6114a70cc4b51a0a1e4c2a746e1889e18dc37087c09c2f056c0144e158cfa150a709c5f50c71384627a85549c1f0ee422a4e0d8a0e1142683c54f1a0e12da09dc15b02751e2e36e878a9c1716741d84e0989f23592703c1150106136a702c1ed052d380e0f682fe9aaf07cc6ab4df78bea18da6b0c16d0e021e542aa4d5599fe1e442aa4d538812113a6a6c2ad05f1350e33c83990b8a0f6a68cc4fb0cf11f7632f86788fb703a46d547d58be21112213c1ed05f10eee2138528801b025c1dd800d0de11f3e0488043008e130a3e6c5490d99018e0b1806309d10eae1d58d4e8f97055427447c98c9217c434c47bf82ba00a23b6c4710bea108422787730ed91ed62a08d548da7195c36947ab8a8237da3a0c5310e811e9e29f87da8e0b14fc38247a3858a) (ReplayFast.packedGroup 6 0x5427f3c33b1d3536be1b582ad1b5d3f9624585549ab335640f24fe3877232bc7f0c7910ee6394a7b0c3671ec13f7e73787589fbb0d441aa890a9f6f14f406286051f6d17e671585f90d653f6e126828e9fb32afc6774fd7837606dc1804fd5957618ea561cac30aa9351e1568d469fa718b45ea4fd183a609c27e7c20b1ddd3e1e0b18f869e7b01fc0b18f3c9f9b23ec0a1893c9f9706ec0dc83249f9312647d64e098a7638226d4c66b1b513f1e0698f6e9f8b050c4774fc38092052a3bdc77b0e1a061a6d7c3251b5e39aa7a2c7d51e86020c7a24971891611ec4b8474d8a6a1d3244cc49907461102034c06911312276298889c9e9714c47a54fc180ba00a27dfc03103893ef649d8923073624b23e1c0430295159e2b387c29f770a841884fb9880e1e227dbc40b092a11127dac58b038d3ece14c88ce8ab70aac2ad81c69a8f0d9c19b8e9a8313351c0c44e6588da39927d8cd171f391f560f6837505fd1ce61d184f90e7201fc1fe469b881612543ea869a9f5f14d45774fad818a04aa7d5c5310aa11f861dc84750fc13ea630f8f9c9eff093413a478786d63dfa25bc4b7021a1bec3c34fa786d639aa334c6690cb616126e5c27304e217c46e54fa19a6a3e841d84fa58c1e39aa39cc3950e713e8e3bf869a9f43168c1394f9f83da3d1a7cec3750d893e6e36b87068e9b050c3a64f4383da3d0a7ccc04b1ec93e5e6118c83058e2dba7bdc5691ef5395e0298e569f2b013c0ef4f9383920bc27c8c13505793e3e0da81b904e107f60dd82b703f93e360e482709f170a6c62f4f89839209e27c1cf830b4614a434986069c170fb47054f8783f20c027c2c13506513e0e2d185e50c0d3e062d281de9eff187c7354f7d8bce181a7bdc5710c0d3de626e82fa9eef0f0c040840088a303542284f7583da3dce17c82ff02ba0af265dc1f905fd32d66338cb50c5632ea7b8c1571b810bd617a84e89edf07b41474e738a8a39ca7b6c3c308053dae3248d069ed311bc7654f6783ea08ea7b2c5a903bd3d8e1e384689ec3093414a4f5f8b621e827aec52508c53d6e36c8aee9eb3074c13c4f5786c20e3a742c2971d0a0a523b2c1c90ec9393e2008e4f07fd3d562328469077e128a7a9c5a11d2b3b4c74a86069ea307ec6c14f4f836a0ba27a6c52f1d553d2e6de8d851d55396626e8e589e930a644604da382ee0d446d14f4786ce35327a2c1ed0f06093c1474f43839208ca0f0c25b0ad607827a0c395095213a279fc0bb018200a279ec0e503f201b279dc1bb036e0bf279cc4ab057a0bf2036c3c300d9229e244848508e2229a770c827105600a2739c1771ce5211e423884900513a9e1b68ea69c3f03b424b8e1e9d8b05841b9819c9d0f14cc74345778aee06dc0dc857d0c420a425e0cd0f17811bfe32786fe9d3314dc74c47418c9e1d024b7c47b12dd2fd61628bf49a0f14b46834e4185a23b82067c0a3019d37260b08dc882df0da40b741c389e239020d6c1ad03850e8601c83a08fbf184476286ba8e2719f41aa87128e970c443a587490bda1f7c79c4ed98a9a122c3cb87bd0c791e2623a83b9089d133e67f85450cfe1de40bb84cf0f111db620485370ed9337e2048ed899bb1a043bb4ca1997e0df4650485b86ba0e3a42ac85510b11d36327874c90ab17d442a485790ae184442d4b5199ba31dc3138cde955f2d245bc82c116a1081655782049e7305dc79bc3571e6b150c799c4d703113cc627d84be994f050c4154c8f82c20bfa618cc8f194e0b04618475d8a6a1d7425b4e138912384a72cc1ed06ce0bfa350c5cd1cb11a6e34d85010d410ed602685a307693cbe0f682fc9e5b17bc2c2424184820aaa795c7a707053ca62978df09d9f012c7674f278f3233ba792c3f701213c1e783872a9e4718fc1554f218dd21caa78fc2e30cf13c760bb8ae89e37167c118804503b928ee16b82fa93f3093c014498d881219f43bb49879da60a524bfc98d12fe27e410d898692ff088410a897e931b28ec500821713193c661fb808e93bb3a4c0e349d793ae277278bc06100ba0a4a742c24f1d093c5668d873b038e156c1544f138c7e04bc15449e38bb6091a4ebc9d70412278a788c3cd09353c3e0f682329e1b07c411a4f0b8a6237c2749ce93015d0a9e3878703054d3be62a58ef89e1314b46f8495b86ae256a783c71f1a593c1631f873b05513bbe02c8eee9e070c3c1534f018136091a77fc5bf0c413bf62ee82469df703e40654ef9834e279a77bc05b1ddd3bd603080289de70aac00587a49de3016c0f241eb80b607aa122c2450e1d3bbe2da81ea9ddb17f42c24e0180b63802775c6110d753ba624885549dcf055c0c3413f89da04fa772c037037d3b8e39f82469dc30b346194cb9985232e410c8c6a9a4313f404840b180720e7469080b09dbf00dc6734edd87de34d276dc099048d3b661dc847508a13b5e07a8daa9dab0b341618c0a92db12144b6496f88e211dc4b7496d88f6122c4b64ed38bc2181a768c05f1da138fe27d853b1c7d38c629e8e309d8f0edc307846887e70fcc2ce8047076535de27e8678996313cc7634caf89e61552573c4c709aa153c57381888eef11ec30887770d6e1324269854f0fc3395422747778fc21f8c3bb8d4b089e131c2a74c6395861542610c5d10cf12fd631f8d76978332c46318631195d182e2f385a504c2)) (q (ReplayFast.packedGroup 6 0x3b12808ca9f0ee6184423f90109793034c6d54b6d96da2f22285c50b1d31434630f90b6959f2b3c35d485b8662216a701c1611c05433e18281431b79363e27b8d8ea19b096419750cb860a2cda864c09f19c9431e61d8219186d431624c84449ba301e46e850c3858a419a721c59d1c85194e34b8652873f00f41cf4f23825e3c8a860c4b10f460e8285fc2d1176542f61e6808c863b0c7416a8645057939d60fc8e74a17703c426d50b99a3a130a35ec3550d7942de6e485271c6d42d60748ec4a167385c274418982ee062280dd01b027d42c63428e2aa15f09347518113052936de6db8166a15b199c6b850ab867a0e3a854c08d01a1429e6d68d64a10b17c48094fd986821aca644cc891bfd17ae7ec9084893b185c24e44158bd61052852c17706a22272851c177113942863c98d050385226627e8de68e73427c29285150932092444c81331fe602f439c8daca13f149428a8499074e030c2204e618a7a18147304f958b523e52688c1bb036e0be23cfcd511a5234442af879ea13b166430344e786f203d436285230a4e11a4273819e9ba7374c2a8509b8582326a84cc4ab0579425e210862307b5425657e80fb154527762c889dc9f7f16547df5093836e06e414950918d020c42847cdc307ca423627d83b29a8335042ea4e7982f6065a6f1c03f1cf20e72654cca916dd320e64182c5059e305a641cc230592320a654cde31951422e29e86051cbd4226308847f0cfa384c3db86b78ee62a7c6a984d30d6d421e33686788db31b64765474b8d0205dc1ab874aa0ff05f483f4fdf9fbe0e02737c4c91cdd159e18285670ca142161a9837e9b171e4467f817706a21de40aa8d8aa10707243508234a1030c142e0507f86da340283ec27705c209d283dc3031a6541e61458daaa037413c3c847058ea2406c3828a9f1c4f13247134dcf9b9e1c243c84ac3860a13d456150778dba1cba83ac2ad065d41ce0ea860304ea41c605f80c7005141be0b0819983322bac0cf4d579f961a3c1958d570d9d2bc65788bde848315642b28241038d3cb625484ab0a3a147c7964beb96722fac1688bcea0db16741d94f018bb63c023c6cd290f192ebe5ef830f175d156e3958d1b0e76156a835c5db049541a61308f1a97472e545da8201174503fe07f8afca0cf18fc15450658022093c0ee41c584060712831c1610d8a149c0cf4d9b89ee366a830c68106a61aea82fc179032d417607a81ab1d8940ae1ae902aa0b71844827504b8a5a14bc49450499ada077c2cf84009d17102423785f51d1637fa644cc8902193e06824904a83b33e0413b81d8a0b3011482bc59f03bd415625684a702a13e561738f94a0a7015c01680fb00f5414626584d507bd33e60be868f19f235f2648c2091a5930ce6488c33058232a26c5c7910e8e362c188504f8ee62a7c22946ff860a1bfa822cf310cd9078616a825d0632411415e801f03c141366068c27041a3002825cb8f1726088c5cd4b4b96960b2c6145049a092086410a8bd6a0932ef410e8bb29ceb079c73a504786763a8a815c333071d113e3db87c10ee6352c6ff855509fe131c2274ff382660522714c4a7095619b23bdc48d1fe5114e22a845309a638a2283c47d0a0e1e44815877aa08b004c008831904ba096c2bc82bc9a27107c689496b81f23ffc247896aa0870a743cc8800a0830d5481fc30506fd06361aa818ca07b193c683503b9b063ec281cc5cf0b96360a6e7c1770d02373c2aa418d953e33fc0c645078ee633fc283477b9bfe155427f877aa06f14c46ff503586aa383623e818b9c1a1e440c543ab8cc613ec1d54d559aaa3c72779c3050ab93a362768e8c896713b42594e8789de3a1a6c8c4f71b2106ce0d98ef29a2700e468947138a621c4a75bc15b1d6d40ce36984bca06310342f74f5b8a623d6c7d5502f8cbe12f2816c2dd204b190c3364e49876e134c72484689e6f14c46d3470982ee2a7c67f86811e6d11461aa86110d790c9e2488801064e15520c5c0d508fa40942aa850309fe131c0c5870908a11dee265877aa057140c6ff477b81aa1dec22950298aaa37fc193c4cb09920c9a268c47d1c1906360c5818d0a121342813c48d195d409623e8dff1c1a1e42811c5cb07820fea810c61d08d13cce0a18d069b0f361c2aa46bd99fe2a7c35d86bd0a123cca80fc6bb0c1e119280ec5a90cd9406e1aa87510eb21e9c54f8d4b1d233a442684ed98b8e3b6280cc5f11d45405e3488693202b1a8433c41fd857207f2809c67d0d3d36566ca816ca0231af426987dea01f352c7d5500d84ae02aa37ec6fd0e0233fc3ca900c9ec7102c7b14969891625a22f6cd4b0bda4036755850315d135c627d8d709e9713d47a54e0d8ee633fc06a818d03161354706500b82ae0632804c4f51f55401e1ba8fd71f61401655f85549d3f034c74f500383f20a3a4b3c47b12cd400620780aa9fff122c248889e9ffb111c221840b09413fee29883589e9f06ec7a74dcd8b8a3732232c0ed092a102c2324ff98c0a1aca725c443088a12ec7254ff78cfe14c47d58da78db21a7a259c52d096512fe2a38da6875b0eb425f4d61891a01d46b0450781aa141c26a84549feb187c20584931cd13fce03a810e92d311ec4b44ff18c2224427f7c3931a9d0fc624b83f09fdb359426284f91a6937366e686369fd7168c68a4fe9809e) (ReplayFast.packedGroup 6 0x15d67d3860f06de1b24237852f10de37fc3c8879d0ee61d6c4738e9d049a034c6a38f6f10be41ec42845418af615d4310882308e6000c2a0877708de14bc6ff87910fd6114441b47eb88de14bc6ff87910ee63a7406988611ec2236a3bbc8230c2220da2a0c57b0aea18842a087770fd615ec2b786cb0c0d1fae001886906ba15ec2ba862110ae0ccc857902a8eef15ec2ba86210a8215bc411846f07260e543658fe30c0e21e443985f509fa33842278bf90c6e04847174541904611bc29780030fda18443658dff0f22413c06988671ec22162239c57b0aea208c421846f0a5e000c41e8473107e150430786210d861b1c3f88dff089e1e4431c877310760a6474e824d1f8e20e22a0c46f1f4e212c3f68611108a406c0698f61107511ce41186c910961fb487a435f80de17146e34335995e1af43c8418b89e62d2206ac4d1066a208c3f5847d07260e5424f877703161a5c1af80d5108620fc42286c7053a150409f884b10821e5c30884fd07f61ef4401435f83161ddc24f801d004603dc41187eb08fa15ec2ba86c70c422cb4308884b10ee06a4239418b8eee127c00e802301ee208c3f5847d000615ec2b7860706be1b343f78b2b08fa1fc40c58507069e3e923f8c8430bea21223f7c47d01aa210c424883f1f4e0a74307844f1c251dde24f801d004603dc41187eb08fa000c2bd85750d960d7c36486210eee0354421884b0fda21223bbc56f0af6181c23e8b2b1ec221521afc56f0af6181c4328867107a03542fa8b2a866b134441187f10fe605f43fa87ef0eee1a240be835f066a36d23bbc87910ea102429787770cf639f447347f783563a9a3f7c4d10fde1fca3fac7f30fe2208c3f5847d07260e5436486c71afa127c43788750c1e0a7427a8b49089e18ec43885c509fa0fea3f9c0030726005c1ca801d093e1fca3f8c0030726005c1ca801d093e1fc43f9cb4310c613f41fe83fb0ba6022a3f8c993093e14c441187eb08fa005c2bd80230aea06ac364862101961fc443b8dff0c221e448278b1b01fa31ea3f8c7ed106d1fbe0d589928fd7208c3f9846f0af615bc24f87eb0fea181c2fa87ed0fee1b240d58bec8fdb14bc4c647eb9046000c3f783931c7e223436387f70fe218444ca87ed20fe1faa268c4d1100e1fa2268c85b100e005c00e808d09a2208c23e8e03109e1284068485b9e62134642d88230ff613d423e8d210a9e1e4428384d10c1e0d3c3088e6b106d3cc627e90de9687000c41183cd09420f343f7847d002e007403a90a8900f201c42dc003101d201e3ed880710b6069c7988d21104611ec6ff879119fe1dcc6e0837b168539460e1880a968720dc411857b0aea394431080d31ec2003242dc017100e009c6e0814b1e623484411857b0aea418c2358dff0c421e4441b861108a22d0c4098ca710b6202a831c807104615ec2ba862108f620dc3088bee9e631f6c3fd4e6d8b8e371a403c6c7100e208a6e0c393002e009c27d85391a9e438c6e048079a420e4c00b8027106611ec6ff8793100e34146a3880b0292070c4158dc18a723cc266fd0b705160672239c4731cd905ae1a9816a96933b2472a8e648a8311ec09f87951baa1e4c3b7852d09e60ee4204839b212e3f8a285c67f0a821024285489d8c1e337c069886d86ee418a087c1610fa9000e44e8b49000621b487790eb10de14c4087882308fa37fc3c88cff0faa380c0aa883f02ee3702087c82308fa37fc3ce86fb01f2005c00e808b109a01cc06884a1053613f408790df01aa20fa427c07500e6213a877c6c9000521b6001889d0d9221b2875c6c70007208c5a48837105e11f427a85550f221c2487990ef21ea1b2c07c8017003a437c1b1816109fa0bec04690eb000543d63658848a1e720bc41b85311be21fec4178823169211f487780f9002e007486f836302c213f417d808d103201d4001c4a1000543c6297840919b943ae03a88709ee3199c25e4b4b82ee3dc25a4d0eb106e1b248774aaf955e2d2416282c9169543be44e8812a1d7227440990eb0fd243843fd50ed8e1a1f9477550eb9c8e1c343f288231dd70d5c7754c33990630ca423c2cd178921161c98017004e008c00e88451c7e211a690c82f0a6234823b6c6110ed943a63248aee8fe31b2c3f84d37816634dc4f150e586a63baa6c5c3751b15348629690e6913b22744118d211a921c343f28351106e3bae3408eea9a4334843fd854b02c230a44154d218ff620dc1a9882f15920c2470187fe913b34843fd889d21ca439e1c98017004e008c00e8ee11c7e20ca872cd4919fe1e44872489d82ee0d4444e882e9a43437c27e881902c2152400b84a9072a15d42b7801d1c061ffc6908d410612171c03c8ad8a1cb33bc4174d33861234ca871c66702913d06278874c985313ec7a045eb860a17aa557cb49155e0b0c1638c28a0b308c482c50e1834242d286fc54b02c23d0286ec0c3010a04aa86dc53b1a9d033608f80cc9f7f0b3c7df476d87720e6c3b6502d8b5240b286cc6431ee5435e2ed8eda952303f45484e159a9640da6e2cfab099238523c2cdc50f091e960d785b50f49435629e84bea163184435b4e9188f6184480d416b89ea0dfc3a887550eb22a7c3808d4b1d2205aa83ac20318c9196e32d90b0959f1a045674cfb9b5605f47d3868f19f60a1483a834c932b1af44ca50d381ea)))) (q (q (ReplayFast.packedGroup 6 0x3bf439887c512f2260416d87a50c7e26223e2c099109e286a374c98b14c2213c50c4071836a001c002865300e21f145288653000a06d400380710f8a1ba416d89c48dd3194c0da8007000a01c43e287c7131e041c01c8099057e29cc5218efd109e18fc3958a1b0e761ba42dd8d251a720f3403d47c78442263a3e2c2e104d6270c4bc8221118101c601c83910132129c3e282d504d623040388221061200344bd40718362262c51f8a6100e204bc83b8efc8f8b04f43d0c86714a1194e2c9800501320afc0da823110be1f1c00387a1096221c420b841b14e629ac77e83f71a721cac7bd87c50ca521c604c8d670ebe34a477e8a728f431f1c42f8593072221c420d8231000a02640d888730bba3bf439589c514d60b6c1fb8a431a7218fc2d787a090eb0a1c0554873836a001c53948718f8e217c1188039000a02640da80070b260e442cf81b1138a29cc16d85dd1486091c31f872b0ec61e841ce85af10d70f342ea47c790be0014270886b138a0b6c3e3486b94de0e86258809907421d7c434cd2913c5217e78d82d504d613843e3c2fd0b3e06d427085bb1e5a1e8e14482fa8737359c3af87a31a52278c52f4005894e00144fb8a2b07361f1c78d905907e609a413582e305c20b5451689a1146628dc51489bd2182289a3e3c00513ee28ac42886518956129c2d482e30d5619b21cdca29130628ac00289f70736217a2f9c4d91e3d0e6e25384ad009e0b840a842df85aa0bf2137c4a7095a3fa2101c3cd1a6107162d48678800f16dc0034005800a28a2066c4b1083e258201fc36d065d00160028a2a800f12ac25485990be500164ec8a25000a033408d81c5142a01040308215094e080c0038a31045e0fcc460808f145a09bc1fb803f146610645174007800e18d45174203838a2854030804102360f34047822f146221c451683d1145e001e003886a819b033400241db80ae040403d40cd819a21a44de40cd82ca260a003c26f086e0332002ca25042a080c0ed81c5142a129c4d08037037e1c3c38b87030dd60b7c4398983020e00141e68007145a41b4028885e800f00dc0ed81bf0e2e1bcc38a87c70e1e1c0c101859702ca26f417282d7146e289c31f8651073602cc0039066800b041c03d8165000a26f417282d7146e419c51348738b7626840de84a7045e0fcc4608a2d04ea16642ea83cd07ee00fc20d8a2e832b147c28e84ab0952137c2d084a10d9a184c23481950d8921c602384a70766168c43542df946228944d0803703b608540df87170de6071450a86d1135a0a2c3158a348407289410a81db038a285416f8983040608bc4614203944a28c4428820310d718c451942df85be217e0b289bc90a3136433c42df894e05320edc2bf059a0b3c1608a2b137a28dc51386731462087442f89a1095a076c16f8a2d10a2260a42fc04920a921461018a330ce628c41eb885084071ac442f41c583c621ac0e282bf0582200c5158317144d07160e2870f1aa221ac1018d2d03ca16d402d8a35051a26b216fc4a7095a010c16f81508b17129c25687c2838b162c0e2486b83c6138417f458b8b2a162c51b8673146107160e2802b007621ac4de486f808212a4256809f1f8121ae25384ad029521a625384ad1f85219e4e28165131d21964c081651375218e4df816513092186167909a8ebb13c43ae485f8b4238a242dc41d14f9216642b8317155d13be2778d9c88bb151c26f845d0a5110b61c1842d0d75215e6548e41169a0b3c5c048559ffa128a428c41f007d213e2ee8eef1a7a091a426c6cd0ce61aca425c135029521265cb8b8f06fa2e4a382c3550e09211e01b89dc908b0dc467c484386a2373a0d6c4f71ac100fe01f81ac9083126486e45f78b2217da401c4ad10050f8613083e0907f086c7df483d85963c8a41dc5e11abd0e7e2c9839e907309b476743ab8a720eaa2fcc53d0bf1208e8498e84900f14ec725480389c23ce23b8c5330ee11fd629a8e448fe713cc7f247f189ea36f23f7c2e11ab5053e09a82d7029d06261a881888fd7185c2f746918bf618660fd82fe875b1a4472d41ad8b2e18640d6421385b20c6c09c8d1e842314e41d6420f841e084467a822304422b02108c20f157a30dc1128c3a841f083c108820b041a2b62108c20f158a084c632420f841208441078aca840f1fac103904d0412084460847eb8fd6431c10a821d18711fae6008bfd0446300a103c201040e41d23d4cc93170a0b0c659477795b62a841618ad08af72be457d82c515ed15d655c85578aae189c3158bf28aaf2efc3118bbc8a83111425083a7088d139e0938f250245135638f81e489a30b1c42344c799ce155c0f54473879a0f2a210c61f09cd0ef63c8854e81af069c5f340d586f6069a001c82f09a2035406b83bd08421f6c001882310d211cc798886288e713d4237852f0a9e1e443b9889d1fc5108641184d101aa035c1de80030842184423790df09fa3f8c431442181aa1f6c06b43bd80061f6c43240d789a22084001880f09a203542a0882308e61b243638fa70c1e15d42fa846f0a5e03e41c983951bfe3f8c22787910f2a18e431b87730e02171472984d5098e035c43584fd080201bc044816d0446213206bc5f508de113c31b84090a5e37fc3c9876f0842162474580390f221dcc72983bd1d3a035c31c8fe3053217243d486ef015d) (q (ReplayFast.packedGroup 6 0x26e2121c1bb047e02b4290851d095212b411188c1046a08f4030804700520a2c05541bd801601c416c81bb00aa13640d9c0070cf101c60388a6b0c6629ba0d8c41b10b501c6535800b00aa06ec003863514d9002e02a800b1382290c01a8099047e01c44fd81b10e2e1bcc36880b7015e26bc20b80f90212116452341b1857e16c451f419590d21c3a038c4d905c628fc5268071148a04be16f867880e3129c698807102ca2622038c4a707e60fbc5248635148d0156005809900aa04bc03882d51496285c0d88a3e80e3002c521812f00aa0b7404c823f094e286c5398a7514a208240ca884f14da263c03883f314d104be02a8099057e04bc50789ff13ea06c677e82090b6a3c1a097c037025e1c3c2d8824b037d04be04c8d511a523bf45308a21042a3b6c2af8d2c80ab002c04c82bf00aa27144e089cf13860b5477e81b313710156005812f01320afc02a81b104860b645478a63037a2842121c09914e6294450181bd9dfa06ce39f85b083630b7416a8a7480ab002c09781b7047e12ac25484a70362015416a8a6d0b7608b42cf80711e5a16145348e570bfa347202ac00b0362192401a812f01320afc17881b31dfa1cac68d87430ec606f402a89fe837b0bcc11f80ad057e16c44e98a0b0b7628141be81e9037a09d20f4c38d11b506f62cc84a7061607fc110897d07e6281c2ea83cd073d06ce0db8099095612a45308a0f151216c42dd870f1a52091c2eb85db0b0a166454641b18c9213646ee41958c5629ca097c099047e0afc5258a431dfa1cac68d8a3f0b6227ec097862b149104be1718a4d036e16ec116859f00e23cb4522826b1a3901562ca81c6801704bc00581bd0542026415f89c305de16c43878d511a523bf44e78055137606dc2df824313c62732097c00b006e026415f812f032a3bf478a872a832b065400581b30362298418781e914aa0a344d841e983d2092e1008a1883d30afc0f48a188363092c0cac00b006e06f40d9830f0542026415f84ab095208542d882e905de1c3c38b87191aa234a4379874f1dfa06c40db89e3048e175c2ac855f054a0a244f88a8d070e168435885850b762a242e48635079a181c5428417016603e40ca81a8854b06dc53c8a770b7e090e25584a90d3906c604c8efd13c6091c2af8c911442287450f85a10d6206c407e828d135506c604c80b3082e3b4a005c2bf0ab6002c4dc812f048627d40d886db055215942b08edb1a7a3242121c00b137206cc1878a050512283c01a80991dfa1cbc379830f140a0a1c36889a8801706cc187800b04860a94005824303660a8415f84e105c61e8c187830d0132273c53c8a8f025e0aac1238f050e550aae2ed8a8d04d60e2469141b18e421cb402acc910abe3b6a005c55b01320afc77e872b0e761c7c005805513763c4c2c940558412214a005c0991dfa1cbc30781b3061e002c0ea81d300aa16ec2f9858680ab06d404c823f036202b4290851d095612a425384ad0b0a3cb42fe826b1fd627145338a69006a04bc1c886dd00aa21d4014400b8016026477e872f0e5608fc4608d1d044608841558f1b131e264417182df13390aae04c81b1057e272c5368a7b006a04bc17182ab1515002e116800b05c6161e3158a6c8017026477e872b0bba06c4005862b1515002e39d863f2186002c09789cb0b0e3d7a2adc099057e090c4ff824b1dfa1cac39d89c314a204bc171906714c50aae31f873b0722349436e42a594ce0a24539424b83660c3c52a828914c1090e150824189c20bf20d9c099036609044ff89c314a20b8c3748a62848306cc04c82bf006e090409789c2848309042ad824a8367026415f81b30ca60a920d9c2bf013206cc121870f0b6227144dc82e30ca6274431f82bf17ea3c0c4dd8289138d090e6948242836706cc04c82bf139e29cc0978737141e16c43878d290e06092c2b282aa8e6f02641718a8f0dd320f4329c6db0e5a090a2d8c037042a06fa2c9ca1b14460b8c4fa41b381323bf4395873b1a361cc42ee82bf0b26271432989cb044616c477289b905c627442c3863f0365194e39d82bf0ce635a44e8459381323bf4395873b057e0a9216fc0710b2608b427082df1479164e03886530b3e164c39b81dd009e1ba239bc26b1479164e32980710b261ba64318a388b27194c0388593015a41f22c9c59f03ba013c1cd89bf09ab02b428783990a3a111c25384b112c2059420f8a5e873702b428783990a3a111c2538999019a25e2038c653073202b42cf851d094e143c038844709aa164c4cc841f073607744b0804f096225e21cdc999083e02b4002809904ee41f416a8979073626222c9c0ad000a041c374827720fa0b5439b859302ca27322c9c0390132164a39bc09914be270c51f841f07351ba6056850f0732147422384a703ba230402782211386033452f44d580e2001432980390132167c0e486e9020e135452f8593883e34da26ac59f0ca601c40e486e902ca00142cf822d03921ba40ff8593072206d425584a90f4a16dc2c285d709aa26ec39b8a1a89ab016476d84d50e551ba6056850f0732147422384a71332107c4b084b112f21cdc4c74071800a194c2c98391013206d4003807103fe08b437487a5027a0594432899b0b6a3c1c77e47a5845a07fc00280990f4a0b844e78979109e26ea3d2c22d03fe001404c8a730bba) (ReplayFast.packedGroup 6 0x34f47784563979e2e541668b388ac31a242afc53d1ff1156e1568f868ab314e427d8d4e89ab12643028442893b181429e8ffc87e70fcc10d822118210fce6328217184d0f862988e99090a399a1cfc4851bed0e6e347832e87232a7c6a58dc4870f053442582ea86173b045da42f38bfe111a174c2e905e631741608c1285e70b3c1628c0a85d331ac60682c918a5042e16e8f648207040c082810b1529040e551810316390b8e5dd8aa9020e2c0a16fc6550c8d0ad629e844485670ad432342ab8a7212fa154c4fd07f90a9675e814c84af327c1c68bd08497215c7c88c3284872ebc5e34219818a1112100c4850db23a620d9cf95036504be6d3854e81ab035436482010d061a3c1a3812f11fa245427a881310221a2c346867b0a263d6c3a68649122613ec33c8d4f1d7e1a846b68c82841b423c2ea420389f63af2100c0d50d9223b20dfc143122504be34180d50d92245a06ac12f069e0354341868f06f60d1c3458f73037e069c5e781ed04020d44184894484030c244a8412f8d061a3c1bd83470d822f7c360837b0a4e41bc0d340d58d061a3c1bd834701aa1a2c10181bb19ee3e4401381370d161a34347851f0a921b040978f7316f60b441668cc5185619d42d4820084071a0c347837b068e0354360812f19160b0c1608b7b1856013c0a4813105f508060f3858483d716140fd8f7281ab0dec06a86830d1e0d1c0f0c305179d07761828b6e81ab03540dfc34f0a4e0dec83741b39ada16a482241b1809e415a097c6c1193d033613888e680e30584074819e80b312b484c40558d020d4c1bf889b1cde1d62005c00b000a04bc0ee81b3019a01c4460805900aa048413d823280ab06c402a81be819b06cc09780cd071206aa0d9c1b100aa06ca0eec1b100aa06cc066812f071201540ee851f1c6e069a0eec0cd068204bc1c486cc837f06fc3138633150906fe546862d150506ce4f7862713e104be0d88055036601540d882bf00e20164125812f037e1c543a28d2714be189c53041c789c20bea0d9ca770c4e29e20d8c0cd00e2002c00284d90bce1ab413288c10366308430440cd836207ec02c80cd001600142f381b9095612a42c285a105e106c650d81b1057e01c402c824b025e06fc3878d5100aa214c69685b3151106c6005800500b203340d885bb0b5e0afc038824b025e06fc3878d511a5a286a0d9c6b10f7d04be02c8055025e01640d9805503d506ce02c800b000a280c2cc85e704ca1ab4304412f941e18ac5054059825e016402a858714e504be26c8f1f00b301c400580050956016412e81e1118208b4120405980b2033602a8a6f0c4e29ca02cc00b000a182c20b83e1038e16ec834807100aa129c35686a91436263c4e28a7314ea041c0168fcf00b21c7439187610dd6359c097407180e2080410489ff00e208341058209001600144c58a5104ba3c6c52e407180e2033450f80550c4e2882066c0cd00e207fc00580050bce09842d281dd0022096c1f083391435033603889f5042a2862038c0550016001415f84a700e200d406681b304fa16ec0d88203042a085c4c583f314be1ae43138717136a29fc379809701fa107c05942038b7606c40f5ca0f0c4e28320d8c1b9095612a40d841b3819a06cc505822313fd06ce10a821914b9033603881ff001600140dc80ad0a3a129c28781b3038e080c0f5827b049e419468e85a9088e090c5378a75019a29a2121c4ab09c2078417d4203801600140d981c703fe080c121898f133a097468e839b1321090e101800b000a06cc0e3807103fe0884528825d1a3a298c26a8a5884070b8c4c7822114a107ae25484ad008a3bd20f4c51d094e143c72b8d3107da11120e3c1b9095612a42f385a50b0906ce2dd81b30442089452e41b38b7606cc4cb8223131506ce2b481ff001600140dc84a9095a011403089f903b901c615f800b000a06cc02a81ff00e225e411089c280e306e405685210a3e147425484ad09c2143c0228061005209f413d8257049e4194362819f138e34742d28071088e257c4a4835712c506ce0dc84ab0952129c12589b90432085c4e5897904fa16ec1f989a51392025c07e8597038e1c5c37980b300e206c62f38dbe835f0834700419580b606bc6a882b30ac607aa097c07b040629a2038c9cd083e272202ac00b000a138413f828305fd002e0058055025e01c426c82d9037606ca038c2bf00aa002c0d8812f05aa01c411f80ad04ea090c0ca837d03d20a942d889d2854b02643878d2913c627ba0cac099140a29dc0ca85b0848708fc05682750376148428e84ab0952129c256850f05e60e2414688db01563d2411a823307e60fdc75686a1088e1272097c0ad0362015411f82bf025e0bc41388a030b621c3c69490d714de17842d086a90c1104be00582dd00e208fc26c8a75048604bc5344243894e395c698842f07da06f6537863114d906c600581b114a20b544ff41b1801606ec02a84d90362294416c81b314bd06c601b8099057e16440ca81c680e3002c02a82bf00e20b5416c81bd0496090c15281b114b618cc52f41b1813216c438787171a521bcc4f18099094e27345418109016606c41f981651331090e1218a870c662a02121c23f015a09d40dd8099095612a45e08223048623042d682350b7e16142eb82a51dc63ed2152ca0d0c662822125c037006a))) (q (q (ReplayFast.packedGroup 6 0x3ee04b80fb015d26062dd8dde8f1f13c486743599a521e3a0b9c17306b236cc820497d9fe224624b9c2990b2925be4b78973090625d24bcc14309e23a3a4b8c5372025259e0bb8f9a92a324fc2fa892a89ef01d427b8dd50e0225424b1c1491fe63e124b0c1351d99255e75f8ebd02ba0bea1c5cbcf0716327a44fc1a520551ba630886e8912f255c44b8079113d255e03a807312ad257e32f814c92a338846c747bb85721eea22dc45b09d106660ad81790331192e308864a92930d9c7b742f38a7a0bca26ac0c509a90dc6347837080e30dcc038491388ca244a4a2c3751e8924a61b48cfa900b0dac6ab42e5900a42540808a908493092417284bc8423051c108489d875a219244dc30502cd21e670a875888db102423646b9872a0e5c326455b86ce34441d683671e8e156c0fd86cf0d7121de0aa81688fe30c143f846b9855a3d1c1b381b70d7121d632b886490e7000c2a38c288fa7055c840446d88da38723e7c4a700c61f3a3dcc6370dc21ee428287d290e30dd47ce8d110e4121a614c863890cf195c33188658e423e9a431c75b1a65217e27d8667214d216e039830902d9214e0e885e8909f3604390483d8a7240ca26bc3050993226c1bf84d7099236e2415c46300050ea61d484c28e1f17d43874829836e06e414748258932408a3f1c0031d5d1f1e1a78a928f8b047c0d547bf860a0e123d5c0c51cc116f62de8d0c8f4f0dec67847a586e60bec17f82af03f242ea3d1c23f05291e6629e8d628f172afc83d47858e9a110c22283a51c591e0605f80c71c2e398a1b6c17d06da39ea3bdc2d70f011d861b9906e8e9f05f41b681988e9b180c77645ef86ee17ba3a2c5a307fd1d0e18287988e7f03ac7598d74886b0ddc647419b86f24344752800303350dc61b8817d065d10a621484350a511cee139865304ed1cde1398f9904ed1cb61fa8e748e43187c0018d168e3b29ac536862f14dd1c6e0d5859386f2164a32ac4770ca91c662df82fe8e2b0dac7d382ad1a9a09fc1cd470f890a18e2381c5251ea91bae0b0807101d23cf484f84da8dd311c474e45ef9a8e33ea208c4110bdd1ae668590cd0b091196365893908ca24a427a8ec9127617d4364893d0cfa3cda346cf55093d0d962e28d76834306841b245ed9ede109c7a1824f055e3ab22b2c5230a4a39f22a0c62918e10d961b2838e88cb105c086c10d127104be298867f025d043649485650a82244c23284f5021a17b445c86e91a923bcc49d8cff0f22155435c88e28bdb1504489846509ea1b1c49d8fab0f3a1d6c7018d33119d0fae1848384821b150448984650a9222340d58491053a33ac3c8879d0f2e33fc37d87bd1a9222e41bb8161216e37246f4819d0c1e148429280d30c7204343bd85f1015a247c222844707c60fac27445418d9211962f6893d0d02209c41584f502c21194446849119d61e443ca879d0f2e0dcc54f8dd50df61ef470188cf053601cc0a0811101a602b40cf85150a42149434689310c22195431c891f0be213f404a854109b51a366818e491bca247a232c4f5127a1a04375891306a6119435d87e31a961fcc346855488cb183c308846512611bae87085ed8bda24f2265c7090f223ba426584c91b6117b645c83570bda1c243f187911dd633ac3f98931111a363448f46e9917219fc6c58faa8acf0d4c2b346dd8a4e1b6236dc6c317d11b660fc86c5200e09fc83946c18a26148c22046b9818a11ac29e86051f6e0ad44b385230cc23f62358c15d01be3ab234ec34111b51a3623d891f1b1a24c2338c0bd081e060406f900c8cdf031c7ac4561867615820e2c59f0389193623480028bff031c7e845e79c2a1f622b2c929120a193467889050c9a244c2f3893b034e22e42b288f51a8e238a2b2c9050bfe24f47d3815709ea3eac3ce875b0f2a1c043c8877319fe14c4182816d208641ec471806f111a233c7e4824d0c3e07b448f8971175a24c45d083b90aca1eaa2ffc829104a0d542b345e78c9a209c41586c70bce23d4678893d122613d445c815706aa1e9c33745e78d1214f415683390cc2397c84585f905d617fc2f3466fa07e244a326c4f50d9224f4365893b0c9a264c6d581a101a622347d587911dae24c423e8e4c8c9b1b2c49d86c9127a13d47d5867d1e6e17c44718333049a40ac13b80c50349192e23d904e8bb317f412882768b831254231458d886209e20bac29d0f3105ce0ab83550cfa4104325864d060a1d443a987551136170467f86bd0efe1c04264867102e605d480590131b2a36f42ec8057005e1e2a2b3c67d0a6213d438d8fab1b321e443c9879d0cde19c454f877f0eb61aec809837f0b1a17642b3468b8702226c3aa84d70992376a32ac4f700f239b21a2c1b903760d12329c04b20ad182e2408cae807f1a2401f460989ea374a2f9c30300a90cb6344832c8a670e541cb8461000513be29984ee8bcf1e1417681cf03ea052c0ae82fc8bbb317c5ae82c318a917261688b9e8b0316042e480288baf0aec18045c98576191a0cdc0f1033516d6024804b155d16ce2d98b5518920b2c62245b38b662d5c1618c468b670b441628b52858f16cc2da8b5b058e314a2dac2cd05822d622d9cc0d1daa2d1a2d8c01116cd16be16289fa8427016410985288b2b22ec70188d0828312440a08cea8b27058466f82fe8b0f124431e45659d06) (ReplayFast.packedGroup 6 0x140e0b083730ec2380c17d81711e920a8427587510eb21d1c6a58cef127a0d4c84844eb87020d4c47443eb8d8e026a1c8c09b067e1a72151c35505450cf61dc8a0a866305841b989d90ec109263e883910fb1026e124833d0136239216ac5151b490a8e3a8870519fe2a7c28185011e69026e124809b067a239a04dc2a301361b34198833d11b10a8e16a85311be20a8c124833d11550a8e16a816104920cf41b182ff071a14340ce82a301a6019c1a4846519de1e4487080f510fe273447043499e7621cc42f433781ea222a17cc93d19de1e443ce8cff0eb6352469988bf05df380c46a42d58136092419e88e884931b3404dc09b127e026c1248907066e2392124c2d5061a026c124837b105a20bc1a488bb03120a7414c888f09d6234216ac30d013609241bd834905aa234414c83091a661d4c3bf8e9912560bbc1bb8c6085df20bc416837b069e10d40b08e3d0ec2066415886dc85ab06140ff8594854f17d4480409b84920dec17c83490136239c1b58d4d0a6220043ce875b03da0faa04dc24906f60be41a482d5034e0dac68882ad1ef236846a68fa70d1e0c3415f8f9f0e2a1c84145827f1e9206042b78665038a2c745d98bab0f0619e4177809b10760124021883f054d0be612482d5066e17bc17c88bd1212272c44842f98a620cdc1ba8d110d62203c441853320860c2417c88c48d630dd468884f51f563d6c3c8879d0c9233fc3ad8d491a6622a417cc7650ece17442e682f88bdf0cdc12482d50bde22f441888331212157418484eb11a517be19b83751a2214c42f7880f1d5613ac3ce8863118917be27a8fab0f221e7467f875b1a9234cc3fd88a909d725147a186b10fa90b56124837b0bde09241bd871b066e092421082d51212240c23d90370f3a1d6c699810f11890b56124842105aa24d423d84f50aaa1e743ad8d33138d0b5633f853101d20de44148421000633cc2998071086a21b429381fb03f2185413f872105aa3cfc13a85f10b321a7c33c87d909d6403a16ac1d505aa36042c246d983721c9426d42498d92092448a463f8a621c2a299c3751a22199416c863f0e41139e1ba8d1109cd092612488fd066e236a124c249122d139e2e790390e41092629986d9061a0d24124889709ce13d429885510f2222c44428cff04022d2c4fb890e89cf069c79e84fd09ea14c42a887910f2622c467f877f0402055c0bb818715de243c0698649018a21042738678912f13d42988551118e1e4c3ca8913121a1dfc6ea870110e22bba124c3751a2213d429881a70a92199c27d89890aa21e543808249112e173c39085131fde40e244bc4fb0cce13d43e788971ffe2aa425190ad027a21dc51d424989ea14c42a8879119fe0dd4458815702ee061c0698a0d215a09240628a3b1da2048a438c0790916171c6c846d982c20ddc21a8cdf03563f5c186834908421d84074819903f2000c293886d1e7e21c471e86590c2a09fc0e982d90db209d42f8909d0cf213ac27e8969025e245a506c201121d14ce36485330faa0dd421384dd05b219e24c4c6671a3121c626d802901ba06ac151472190e2196632c8e2a8a6714cc1ba8d108a673e7c2e885d30b9a0d2417cc1ed1e860dd417c82b110e21c846c18e05002e26242994a0b89f6350c2ac45ef8bde0d2236bc4a50a6a1b5a4eec9dd1169142e29b850a875313e41d4476d8eda23ca504c13d09823f32503c13d098206fa502c3091c06230a501c3530d020c140a184c887d73d241f588c093f701cc4c149f98cfa1a04484477d8efa070a4adc353159d14160a18504908f3cec77a89ac907f2bf44238b8e8faf1a04189461d8c3a38e23b8c97112011b5623f86d48e6b2d6c63582d31819141629b8e870ee21cd428287d70d3d18fe7a882f8854f2f2c5ce8aab17f618fc153883e92ab380c463476b8b8e1dac32a4947928e256c4aa49f79fea24424fad0ed1c8d27c67d38dab0c1e386a4eec2491165276617d81711f751b661bb8161051633cc36c49d39a66230a4e8c29d10fd273e14c829d10f905ce1aa817292e317d44b8417382e6140c3e9439b86de0e6a4e6c47f20b5272e14e8188938f043c469418982ae06221e8c3d1138d27267a78d08938f333c56f83d7198d25be6ec86470bf525b64b6896e934b056c82f482b872a0e5c415400b801628f2113c9a518e2317c1138ac69387016c6ac8d7e9383046c75040c98146097c06449bf879a128a4dec0451ec92616022899907ee128404789851ec526ee27d84fd1a6126e62898d5c936b144c71d464d888e1a321ecc59f129d0f4e2bf83970e4219321e8c3d119920f6456e43d187a20f4c57049b19362305c1618b4c93630b041668b68843b08746168ab5044e308a10ec9b10436087457049b19946087c56949af8a9642ca4d6c78305f902e60258053088d02d605a80010171019607b80651a75002e00589a29357055c03a8d9480cb019407b49a994ea29a425889c4934b2694570822119452696112822315a519361ca864c87630f341d849a1879a0f4c7218cca933b047c5f3499b808a0184115808a930b01744c2499987ee106a4cbc061045e262a0f2c20b03c926461f68d34931b2aec764498b8082047478c4989822e38ca4c2c117011d106e2db82311bbd02c61e8841b0b1202c21acc3590dd91d16303909d0e89260e43e80751191)) (q (ReplayFast.packedGroup 6 0x234c00480cd0d922354468821309ea0d8c43e8491206e1e4c3bf8d05071a03bc462804911863d6c09781c30c9217d423288cb022314e441d404982c2186433e82ff11a214c43ff87fd0e0a1e9407888cb0fda17d4466869901ea19240cf804904fe1c0a077c0090d9203bc46a400984260e3400440f18e9a19ba068c4fd1bf103360d2821281430e2421a400986c2084c0d281610c32344417f81f9001220cc448893f00e60a6c2488ceb02821e743cb80d30df61ef40cf84db022214540bd80ad0efa23e438280a103a60d242f8874d019a412c2c38ed904a217144918d091aed00261b08213034a058417f844d1a220024068882f111e1e9414d80f101ea09f449985f9211224aa078c1611a2220bc3d2888f0e0a0bfc30c819f0a4a02843a6892b211224cc7aa861704fe342402440d1842606940b0895d00120abc22680ef13f20d8417f8d110a62075c80487930f2a1dfc6ea80d104fa03c402481d30f6615ba068c53102c21c1417f86191a22067c29284f5044e1e9405085f10e9a1a6424886490092096413f82510d1a1d1437580d0844f000c86f87c909fa2062050c16101421e920ebc16106c234443f487a509ea3eac3c881d7033e034c325833683af13d47d587950e0237543c9877f00221fa429883610e0a0bfc0fc86191a221454290834908ca02842f8874d0d32222443887ed110e226444540a183a609e4139866f014209444e482f080130024447850d11ed002622686c901de084c0d2816112ba0d8417f81f90a62075c004827d20121e4c3bf908504ee1cec6f68226801314c40b082ff033e33cc28a85250a4e05ec15e8d1f05f220ec2328cef0f261e743cb8d050efe1bec3de82e10fea25140398491022202b400485f11db2161c1b288ee801309dc13c827f1ada0114326800885c3070c47541d782c2220444184f5077a367c7ad819f08ca192428a883a81df0d8410981a502c2257430c854b1a223b0c6d587bb152e0db41268ed7056e0b8407780f10a26147c001858503ae09cc138874d213a3e0c2d08ce51aee131442b846511f21db4478444d8d92084c0d28943128213d47d587970f7a1e7437d879306c2058430c889300e614fc41b8d1112ae12440a0811101a602b417f8dab033e33cc0fc890b0a2a05c4292817b217619fc3be88fb0e0a217c0e9846504e209e436b827f0be21d3431c8f55089a24da3bec30718bd14361838f8a871341e47d342139eae026c109902b11a6231446188d10cfe3d0427a863f08ca192436489dd0712143441d4213a0561b244b4836302c2067406983bd0426050449f421386c605840ce80d315ae149c29282fb0a1a152c4ec89411eae42ac07a8213126620ec4e684650efa23da4ecc0d302810ef60698891111e224c29884f501ea0cdc41f83bc92d327dc4fd896913b127ee45d890712820a6c1ab8361176d25a6039853106c242ac4c38307176617b44b44987930e23aa4fbc88310f622444478f0b1125277646888d3118a235478588a893b322f44a184cb121116e66f085b893971a3c367832a8c13050c30449c797c618d45f24989880e387a4c3c8fb1be222b24b4c29b10f5255e14d8892928b0a6c44048978a4a1454220826d087d1db63b688ee8b1b10bc2c64853925e17d44a1484188d63eb44b6483f88f6124444546e39d7e35e475e466386660d74815824d034a3aec19284fb1d7e195c33186730dc63dbc08a8d7a8dc7093475d8737036635cc0628113130d179e17885e705d917b627a81570dc63aaa1e9c00301da0f4a2f3c2db21710d6e1ad809b1f9608a225ec4850bcd0d061d584fb0cce42b410889890bda12f40a2894f068120ee27d89568f0b0e8c25e85ff0932195c3c248258cfa13d431f41c184f209dc0ea81c08f93124414d80770b8e1d9476383de8adf026c17887c904e50f4e2b783d28d73034c7484259808a010c178422986ba35346a3858103f609fc114827d04b21ae46844823859e2cba006c00d1ead19be04d866e8fb3129c32f8e3f07ca19e23bdc1bb036a0baa3b2c54d0916171c7ea47598c4631ea390ccf305790506039829b028113de24684f68557129c15545e78bce25c21dec64b07791c6e04d8f888e2b04540d5470b85420c52382c2b105f51bf6324813d05e11bae07c89fa8dbb11c485846b190563ada34ec82b1d7103ee01680fa8d27058c72e469181363e4a342c09b1f1917fe27e88248bf3026c2ff45ef813636ba2cac09b1b51160604d8cec85db026c17642f181360bc2175c09b05d50d2e04d834a869b026c1a6434381360d0a1a3c09b068d0b7e34282de8a67026c7a7450381363be2275cd110d210fae79d87a4872301f4703438f813617e21a0c6b910450b661b986ea84270b64109433f86c23dd219cc05910a50be62bf858081e303d400180f08093026c0e982f1009209c2170c6931d0106261c7809b813606241a088e483130fac04d83410672062446c42d79c0623120c4c09b0cc20e441a0833f05f2130409e82d705c2140c29981891e923c3c79784f500de05540b486fd115506261c8853309d61d646a584f503123f7c2aa852f09162772299c35306a222fa275c39101360d04275450382c21dea17cc50305f214cc1c08f490ece13d44558d4919fe1e4467785550916247a299c7510eb233fc6a58cef1a9222e217cc35305f1) (ReplayFast.packedGroup 6 0xa9c3ce875b04ae23a411488ab055e23641a98e031e920e02157c8e110fe239411487a711550a9e09f9037204e33a412cc8e311ce237481788de84af238443f88e5045222ac1bd8257068627440d58bb484af0dec36389288453141c81a8e0d0c1e23a41a88fa711b1089e0d5819c84273e7c46b41b38366070a108c1b912c9083e05e840f056907ae0fd82fc83af075c63b8c7d0c4a31fa0ebc1d70c5e18a464041d78eb231e20e1cb510c5a18cc67141b38c5618d467041ad90462cda0d0c2c91725044613f820e801b1b2c006800911cd0036088800906f6068404d800c83431b24004811111d219f4232874111ad044636481110a623aac3c9877f0c9200247fd88e882230d84088883b0a7200242988eab0f261dfc474897111bd0446004811109f6437c0b086670ef6380c3d281470bcd044600488ab0a620d6c364800911b237c447440098d960022066c18104a60cb2004c111127e0444066809b11ee04440d086c9019a0ccc04d88bb1282241c417817706ae19f46cf846500120d84213833f054215b42bc831103d61d1c29585390fa2254480940098666241c6cf846509f60024468830706c2295c52981ad124201e42e38ad5195619cc3e741ad82ee20bc416812f125614dc74c850b0fa224cc4c48e728223068436480cd0666026c0888943117a242447c83570e960d841508257084e0c1c46941118222068687080088223033419986c90a62026c0d08111035a0d8c19f856d0af215fc0f584f51be214e41de41ad8012033404d83330d920684088836306c214c427a8df104021fec45a80c50a720eac41d81eb0cae09442fe81b304e904be06285390f0904461b1812f0a7204420d0c90b06c604bc33e84f506c214e431f86491075033600481a10199061e24288ca828b171c08ac07907bd033608a8009028a24ac49f88bb0a6e055c36489410cfa0334483835702ee27d46d88e4712661334383870d035a1d243f284070d76183c0768361052a11a411f870b087503360a281150d9220b4114893f128219f44a888f7019a14fa0a2c115028a1b240c38909117a250c794892c830f13d40e184f51f561e4c3bf8791030e1c243b8418789ea3eac3c9877f125e3a64485412f89ea04bc4fc818703870ef4457418789ea3eac3c88709054e3cda097c853125e242c242812e828b04540a28831117a24b427a852f1e9a1e4c3ca8d050e0208a447c866308ca050c4bc84b51b7a19247de83070ece234a0a2c145068a08a20a2c53100121b2408a866306ba09342b2846519de1e4c3ca8d050efe3754380850d0cfa070c47887ed0bea23cc34c8e1f01da23bc7b78871118504561578009022a24fc45d8365120e19fc36489411c8e0d5c4fa870d12661f9480f4115855e00240628f8f1eae1b241c485d9022a20cc1c684fb215a08441b08144822b00240c38f4306c2048408a882b0425061e0048361030e13ec8568dc1042205161a081451d5d061e29884f51f561e543808dd50f2634143c88a9f001211940c388af117e1fec454868103ae22cc03c86550916171c1c583a483af0d840048d8d03ae1ae41d2418786c213d47d587950e0237543c98d050f222a7c2988009030e27e412c8df1044e23fc03c86550916171c481838b87be102c0768e48844f203c1b080091b1a075c35c8902830f055c2528cff09ea14c4004883711aa242c7398177080e061c06981d7124a01e432a848b0b8e24dc1e983de83af13d400480c50932089c092806f03ae192468484b3073217fa1c4c2af06cb00240628f8f04510abe00480c50d920abc1c4836511ee24fc4838941117611943a5835713ea1c2429c838b12661f44162869a87131b2400482af018a17641b18dc10a720eac0f5436387121192157c6c90012031415788f7128224fc1b1853f8cc611921b1c67d20320332157c66300120d8c062846519de1e4c68285d906ba19c46b98e9b0a7e20cc157453f9ca20aba1b1c009018a3d5c2a28dc10a720eac364853f0bb207ae1b081eb0cae20ea088c11106c619241a7883a8adf0e8c2ff45459eae1194364853f06ca0e261c4838c8a7f002406285d906ba35cc12685651ada3aec2208119092a3f6c77f82948a1b070c47d44ef8cce1562262c013004e04d44d6444d81da1f8a1e9c3b70b810ef610088b4874b37c445b43898a5a0e221c6c4650a5a242445e8df112850e264c390a11d550d9649f89071b3e23da1b1c90b214622fa1a4c58307a50cde2e68f6680131b2c00442e18a3e14646e18dd8855f07340e581fc84b3231438488a883af13f468886790b9616140eb8705027a21da113c66503aa0e9430185cf0b59084e68881ed084e0ac484141eb9a2207aa0ebc2f105da07546fd40cd8c9e050c3ae404989de1bf470c4009809224fc36480cd0092002444889431212132c70188bc835b15144b38f1c834b18bc6384189872a0e4c1fd414181023db2088c90b09ea3d6a024c0091c060122077c2f1026a0baa024c0cd00121b240f68361084e0bfc150815502ba06940c489f71a3e1d9c02480ef1175012680487930f2a12443bf8701009222fc45688b31ff606b41688d8e809340243ca87010f261dfc29881111be20122088c90b11d623fc7fd84f5135503be4a0874b120d03360048e03113d012627a88fb1b3e3d6c09784650c92044442940098012))))) (q (q (q (ReplayFast.packedGroup 6 0x1376001903a89b7000c41e44d180061e92266c00309cd12d600186d88963000c42344af800625ba254c0031359129600189ae88fb000c85d446580061d32226c0030f010fae00183ea8877000c42f42d980060b62207c00309d50f7e0018d2a87a7000c39c43bd800619a21d6c0031c2d0e9600190828737000c402439780063ec21cac003202d0e3e001838e83fb000c0fe439380063cfa1c8c0030f050e3600186a08717000c718438980061b3a071c00301c50e16001861286cb000c6ec4363800634221b0c0030c190d760018dac86af000c369434d8006360a1a1c00309b50b1e00185fa8517000c2c24029800600a213cc003139509ae2ce807484cb05240a6805121b5093613c810e837f09340874187837e061c15086cd05420d1c32b85a10136006c43241bf830e0d0c150834d04d60d1c42c8d7109f6130c2d18e950d9906b60d681bf059a17220dfcbdd05a62e4a0c3c35b06860a841a6826b068e061c0d38265058e06fc1b5828a858f2cd459b82c1165d0a2e5b682c710920df42688b3684cb0d34135834701360c5c1ab828a830f000c0c3835b05420d3413283470136006c1b883570cf235f42cc85b70bc20eb42c2418780060d6c1a182a1069a09ac1a3809b0036137433a867710b2061c11e828b1b2e0e440d5428b834e06b40df884905a60b345ee41ad835a2d120c3c2a1068e0d3413583430cea2abc18d835b0136035442c86c50cee13740c382070516067c0d38f80830f000c1ad809b01aa0a841a6826b06860d1c33a88590d8a13f426e801b0be20eb438c874d119e234c46888c91196061c282435b85421b321abc5a120490d0e04d814d09f60d0c15083470136006c36686790b4221d21a1c003068616dc04d801b0b3217842c282a1068e19cc1d6434b9ffe25ac4504349868a27fc53182c9147d0d161a285af14210d1616082cf14990d0e15083471f4e1b321a0c14d155d0cfe19f8b1105922c3219fc2c1059e2c3a199c33318920b046234333859e0b24622430186020ccc64382cb19790cce18082d10586326a18ac27d02450c065c68b6b058a2dd2157c09b11ed002600486cb06950a9e60d8c35058a3092139c8a704e611ec23f88a484e7229c4518169892225d202ac2a11021006e150801b102100fe27a830518c500866778d850f1d006e404803f105a14c400d880d09ea0c142a890430f221e743f38cff0eb60dfc1a7882902d2034c07480210ff205c47734021837206ec1cd401b803620c4010882d101214c4182805504e620d2010c01b00421fe201fc01b106100861a8882d1de6428c42e401b80361b1c404882d106a1fe41519040803706e40dd801b101a05f401f401b90121b1c41a882d004a0054010801b029213042f58ee082eb05d47744273836e06ec1bb8161060106267c7810e82df09cc0874169837206dc2bb80ed051d059e2b0810e82ab1d543808751153e33fc5748e271b790236816823480eb144c7544027800606e4392401d8f663e4432286b2802f26343874003854200740018075092a160c00b8027011901d641780751026208436384850d2e439c09f8791153e007441b84850006005c1cb80270b060e5470f844d103211a430783350ff6043c83f9061101d0236226882a80eb1b341a4801c8047050c44d401d85420e4c00b8027004600743f48155027a059c770816909fa06ac046881900ea2a9c33a84b1155905a615087e902aa04f40b38ca71016009c00e801700463b842788813021e05bc0b487950e02437c3fd815710b61a443ff416f8fd2055409e8167194e202c3308833004e007400b80231dc219240b487930efe3ebc40782a100061e1c36641678fd20e4c25784fb1b82130c8738169104219243c985f51f450556150815510261ffc184807302ce1c043ca8169905e348440041558006151c00b84a9072a00740aa806f011a13f42e9818908d620bc69084f50a9e1e5438087cb02d1055615081ab00060e4c1ca882f1a4220043ca870102aa206427e816f07f9055600b802700ea363c54c815510e6052a0b7c49302dd0a86004810e84ef09dc087425b86ce160212bc2a31b7508a6344865f1c7e1acc3b38e76838b0ab417583670ab63de40e241e1875a396480a416f8ba6393a087c10f04ae236c0b788ab06aa23a41a888d91f4e0d3c363834d034e084c0f088d682df08a43ed822911ca13d412b88db021e0d3c46c835311d203a4038886d02f6185412d816f1ede155446088630f39096623d88790709043e0878257801a2392087c8e50452043c12b847b11c1095e242848b11be363446e416f845211ec242848b11c2237c6c988dc821f236c27a85550f2233fc0b788e904ae043c2f788d88427160413f8d4c821f13d46a488ab0d8e239c2988fdf021e3d220b7c259042622ac27a85550f221d1c54f82a10d7619f434088e702de2362150c22901d2183c0b083730fb601c446c81710d020bec15087a30629084e12c82bf11b6061442188d9034e084c1b388c106122f4212cc8db04af2b0c46b422991ca095c12c88d9054e0dec0d4822911d222ac1aa836713a22eda12cc22911d20a9c45588e510fe05dc6f888430e2614bc296848d04b108a615388ab11ca08a4364878711b61b1c46c90a511cd0a9e472825706f64174114c8e50452095e00688da845321fc47288e108fa) (q (ReplayFast.packedGroup 6 0xc1429885ed00de3d2c0a9834f030a39ac155837b034e13ec09e80170136006c107878707be0eac1d485ff098634d424d8bf105a6075a155c24902a60d3c735801720121e743ad83051e9604f429885ed0136006c107861507be0ea40f08d331305092619d8153069e005c1828257128613d473580170136006c107861f0c2a0f7c1d5893503c224b47b4878b11a5083e7d383df113907761bd834703ba1b1c7ee41dd920e054e00b84f502ae0c140a94017855e003404d801711d9056627a8d54801300241a3409d8cfe05dc1a8853109da33bc7fb8f5b0f2233fc3a384cf0ef20c44189809d02b2419c69f89e2811b129c29c82ab0a523ee44794017811a005c1bd8cf1068d05ee3248a0a811b005c0c2808d041e14ec260865f0136005c0c2820f09f60dec152815b0e9d023600b8185013623ac36388fb0d020d4c10784c1027a2814264401781360dec0ee801711d60d1c04686c711f502364218df1090a122c29688f111de40bc47a40178136005c47d81dd05460d541c0833b11f214c433e82490d3e154c31386bc802f0c3404d81dd011a1b1c47c8531037e0dbc7d387870c1e23cc23d8507206e113c44087910f261e543b9877f1baa0cf447a84ed071623bc0bd88f10bea005c6a9869f06fa1424573417b882e031424c817b06fa314458c8359016905ee31c8b0b188605ec05a438b88f6383c0698f6f11860a643b2433d88f6183c00d84fb07be19e42e2839f11e204bc47784f30679023604d808d04b31b1c47c408d8136006c34b836f1f4e1e1c30a88f304b20a6446181e103da109c1ef867301190b7e67788f4841f0774107809b11d623d4004834711da1b1c47d8353140a2b22107c09b041e0034476420f86f633c40eec09b1159075e0d38b9882f71e3437640d186e61a72038c3690655008e87080d10d9a01c40298e3f00961e6429e802301361ab4221844708d6101c0bd858703ba072c0eb41dd9c221e743ad860503ba1efc47741dd8f221e743b9875b0f121844259417b92262454488890d12fa1f8409f402381a210ec011890d0b8e2552011c43b0d9a01c4029804b0f3238fc06882df0386161c0ee802302f6083c3c8879d0ee62a7c3ad816107162324492891d061243941c187c711fd0e2e2e388cd11aa0ee43088e0f21ca1f7c0698e25118905ee0e7879902f5073e47785c7118505ee0e185ef0c920e2c3938931123e233c308876a8047014c02587990386073c01188f502f61efa011c1c3027e1e743ad802309661844302c7bf11e512ce3df88fa804704fc3ca87010f2634143c887730a7a18e42f88447136a101c35986491d1a12cc7e2878907ae008c47941dd8d9a01c40298e3f009e10ec06889391242171c46881cf0666077447b45878532161c306443b8d9a01c4029804b0f3238fc06882df038610ec3028915053218360e588d08c0b014c02587990c0a0b7c0e1853d0b0e244c486897d027e0ee472a87b48b0f014c02587990c0a14f414c853f0396111c46788d50b0e101c2968cdd1189181648882990396233221dc6cd0a7a38fc3cc863d0c7617c405e89b50d661924330838b0c2223cc3938930871723ec393893c85bf070c3db8a9f05be24544a0893321ca416c5e4890685bf1f046a587b70ee604fc49e8931123e18442a684ff0f11083e0e781c31c22075e0e189331242234405e876a8387070c49984771241070e245847b12390346366807100a6135205ec9410c2224ca038c6cd00e2126429e81b50a9614fc26a85c90432083c28e840d075a03441f28621036501c605e853d0a7e0314223852500e105ee27a900481bb0eb40cb40bd838602f406e817b049e40020e1cd310d9a06d41d681c305be26ec32f85390a7e03140eb89b90b2a35b216fc65f137614e42d581b5085e075c6b6859505c219e20ebc01903923af20e1c1b51a621b3432f8d71137614e425385ab0a9610ec01481df02f204d416f838b09d506ce0eb81b30c62070a1c5c571081a0e2a087c661055a0bb4175804f00050336066810e8433086408742118422043a097c12f021d03c6078810e8c07225c08746019d36043a273c4e7021d16362c6810e8bff210408745fd8e36043a257c4af021d17ee7bf810e8bf31a14087446588ca043a226c44d021d17be3d5810e86db0db408745e78e6e043a2ecc5d9021d17267db810e89ab1354087449d893a043a207c40f021d17066e5810e8b5f398408743a5874a043a2c3d047021d1616751810e8b073d8408745819fce043a2bfcf43021d15de7d0810e87270e4c08745658f36043a2b0cd01021d0b1e163810e8abf17f4087426d84da043a0e5c1cb021d074e0e9810e84d309a4087433b8676043a12fc25f021d098e131810e84cf099c08740c7818e043a130c261021d097612e810e84a30944087425584aa043a127c24f021d02fe05f810e83930724087427584ea043a2adc603021d153e300810e839b073408741d583aa043a138c271021d02ee05d810e81830304087425384a6043a2a2c55f021d14fe302810e818b031408741c18382043a295d07f021d14366a3810e8a170d9c65d45059cf200a2275c38d0cf10cce0a188f685ff0ccc6028c09058a301a0e2c39105fd000e00181c483c3000c0f042e180060b82108c003042104be001812e81e3000c07841c180060702273c00320e1) (ReplayFast.packedGroup 6 0x2de4cf89ef13d2107c05b42498542012c26f84d9049210042e9904884933a2426f84d920b20fec08e81ab13de276c31889ec816f267c4f489f3136e026405b40c98a3a143c1248447036a12ac23282a106f612641e684df09b2172c0648400849309a4150837b093206ac4f240c9835627a420b81b5094e12b40228249029627b44db8589007a0e743af8d29075609b4064886f13de001478089a6875714742878447030e27921bdc51d0a1e10fc1368440866b12142488888864f30544fe800085bf04d4014417b82f620fc12cc47f1265083e25681330871067e16d8f9081e70f1c079846282f720fc447412f811a23b208ac46f1be9039613f816e813b0c246e8408d91ee0234440819f022a22b404e80d51f3a1e1c307850711e502760468881033e035408a88ad11d60d447068fa911e5023647b82df011a23d407288f1013a23ac062819f0036005c30d81bf06de161419282b908c9027608a819f115a1b1c04e88f881cb067c2a482df022a0c9c3c88cff115a03946a488ea81cb067c2a482df064e1e5c3de860f090a023447a852d0f261dbc072870f04b103960cf801b002e0a64461861f037e0dbc47980e5081209e40e585c0811b067c16f80d50036005c36384fb11f2023447883e111d60f7c0df836f1d761b8a046c19f0d8e23e42a482df022a0c9c3ca8dd50f261dfc3c887730c1e0354456801b075604bc477848b011a05c40bd820f11d505ee279853106a22bbc573817a825f006c0974327803633bc3f98f4d11ea23bc47883d30ade136a16fc19f039f03547ce419f822a22b447d88f7033e23bc24587f3066a210c3c8860f11d606340698582833f045447b88fb115a005c0cf8881206a132c47988eb077e073c3c8818d0d7a034c307846906ce148c29281bf0655073e1aa8326833f23dc0cf879105be23dc0cf87911e9a23c4817900911f1067e08a88fb115a063422886bd01a60fc44794115822a067c1bd81aa833f0454440829d002e2ed208ac40511f61f6c475868106a60dcc0b088f709ea03a40cf852107e61e443ca8a9f1baa439435d854311e6183c26988991d6a380c47781cf08d6045446143f380361fcc76483f2880b23dc27a80d51c6e187c479847b0aaa1e743ad8e0313a50fce47882d911dd0da66d5871513250ca66db8382856f05841b48dab06560ca402e82b709690fae49089391c1224fa1ddc939098224fa1cac34507290ba607782e8875334440e2424b803e1312078c2bf0495005600a80f083b30764138438b8b9a3c321c0c1630a150396072840484270d9c1094067836e019a066c33b01990d163bd801a867b14cc00d41bb8376190c145432f8a9e12ba124c231130904160b083ea8207031c17f402780ba009a07fc24901fe2bcc0848b1c81ff041407f410182062eec590810115510bfe0e5824c85d3092c15d8c32815302a40dc80270722175a04fc53f0885019e04f806700510a9e19b836084c7198417840a588ae1052000c0011866061c60e80a5067a0ba431982a705421f145c840a59866061c05680a504e9032e2f4828a814b30cc1748001030e30743138c1f014a082413f8bfe814b0a14591828304fe30645ff837d1385000661982cf0582061c430859100020cf401b80a5188e0ba410a86271dbe327438b82850de61b4459240a59866061c11f8274800330cc0c3886105820b3c0008c33155e0a841a382e90b6a098c15f86270d9a327434786c31fe60cba000c2cf058230cc0c3886105d200042da83450c66324c35386af014a032c08f8bcc800330cc0c3886104c60bfc2ed82e9042a1644150841707020d1c34b80010bed0e0661982cf05820a84062838104c60cec1b886cc870306a45e6433f867e0b3c1608a4e867f284c16289fc867b0cfc19e42c994ca0b2450040018f5a1ebc6948d1b19ce0004123437f8c92026c00d82a107160dfc32f834710ce0e021c5c2a10c92026c00d80170d560d1c36689150e4e219c489438182a622ec45f882511790dfe00b815311761c9c45c435993c2277c16189b686970d2c1ac8c6718b20b0c5b0435986b20dfc1618b630c462d7a1bfcc650c4631a21accc5b0c46315a1a5c34b0c4e18c45c48c97058632da1a5ccb506960b0c5c3862b17150d2e64a862b193102461e68090867b2c141628b0686270d3436243119d26339a0f0c34b02a6078445d42259152054c463421f9972087c6f58ab2843f0fcc112821f181906865ee81a1178902de01c8d670ed21bd405b42d385722192157cbf117aa0b3c5cc42ab88660eea12bc257169e30d41688c2484af095c5c282cf16e5095e16682d31965061e0c38256844b08941f94187802e0cec0c342578d5a0022124cbbb160603f459041e18922122c44a41dd890a11ec49341d7830e005a0a9c1531de6005a0aad02f1191054e0ee815302aa005c01081d702aa005c18282570d8e24f20ebc155002e026c00d81d712760c1429890091e96095c2f6879d1f9a01bc3ad8fa70c2a1efc7d981ed1a8a07820ebc1550042005a0aac0171272055c37f833b127d054e0ee81530136006c0aa8fa703ae34cc46883df0c2a07820ebc7570f7a05547d3860f0136006c363820f07be1e1c30a83ab03c224cc4a8892b11a211c44344155802e0c141bd894106aa0dfc0aa813d09821b320a9c37b04921a5c36680170492))) (q (q (ReplayFast.packedGroup 6 0x1abc19d8059057a15cc2ea80650a9605841fa8899007a110c13982e280cb004c04d82bd0af215cc02c831d002241640c180e107ce029405c84930a2e188403282f50529029624f854711320bd429482f7014a0a42070c4430552138c1df8e96807300d4134818704ba026c82c82a1002e08b40e580390ba619cc33b86cd0d5e380c0d38ebf029a34c407081e110aa2cf45ea82d117e1038636686af0ba604ac09181cf07520384738849a839f1b343538673051a3ac406f82f9054d02be310854708b614a201cc035054206840e785b70d8e0d1c04d801b0572137201ac09b006a013c82b822d0136006c12587ee806b09a40c3825d002e07a400486970d56075418085b30132130401c89e30e5e34a43798035015d00e600b826903aa061c180825d0b6602642ed803905860ab4160c5d31a6100e601c82c08587005c0c3830104ba16cc2ed826903aa026404d8d6d20ae00ac15682c18b1e107c3d842ad995a2dc41658c84854f026c00d85d3071a40c4208849a849322c448c8f09122507a6186867304d2061c12e809b20b2005c0ea83010b6602642ed906b0e561cbc3988d290ec61bcc36f8035015e2a745bc8b5b005a041c6b580b316e2105c20e899116e502be00b8187060209742d9826903aa026404d905903d209241628a9b005a02ba124c777005a041c0598417083a107c3d48991170500d600b825d0b6609a40ea8099030e0c0404d90591a2600d416882c302ca2b4201ac01704d2075401a8187060209742d9809901364164124877718d632b408380b3082e10744c887a8849300d404c809b20b2005c1658c53159a02be08380ae83ab07542bd41eb867e09220d0c2a10ba2167c2cc859b0b3a19dc2e785690ada07ac0d0426f854e005a0f5c56d03d6005c13782a7834e00020f5c09b01421b3471f814c8343005c04d8aaf035a152c0b080a10d9a1abc35381a11326016415e84e9003204e44d2845d0795068669781eb0341028636380a1068d07ae00b82a703d62322153c30305321cd20f5c1ab002e2abc04d88d109162b0c12b834f02320a9a0d0c017122a231c48689130a5a15343ca8dd50e0221c43934001834207ac5cf82c1067e0002137c09b04de3e42153cdab0e4106b600b81a7035909be18c826d8e7a09d20e7c09b039d09261648a408483030417f421980360e0401441eb859e0b1419341e983d20b441618c5c83d32d941628b5883ab075458782c31621075616882cb1619071e18b8e6a837b04d43f7419f99fa00720a8c1b5037205ba0a0c90f08e22442038c07100b1042e3518694819f14b4304403d807a224a064c9b11f2d02de03988c481571e447a6403d911e00f400681ab132621ec0a98884807b220c01e8885007a0d1c340835301562234260813d001502ae0a9887b002e223c2968e030be621f201ec00d111d002e26b8016800f05841134005800a014c2538e570a3a12ac256850f000e026c00b82a104d2061c862800b06760af40a881ab06b1002e00284a7000e026c134818703d216ac25584d9210d001e0038673000e001402984a71cae06d428e84ad09be138426c803d0806002c29f82b509ce02fc0a0810b0961002e00284a7007a002c1da871c8017001c00285ab0956129c33682e7001500f600384a7000a16ac255803d015619b201ec03d01570b9c00284a71cae10c4005403d894e001472b83ef086206d46b685d9054d001e26c8679000e129c00284ab095a00f40cf82bd01560ed400540ab800a143c2568007095600f415e84a707da014c72b851d054208645378a3d0c6604140d189ea807b001415687671ad9001e25380051cae001c0da84ab08ca13840f54007894e001472b81b509c2071c17e800704f609da003c4e105fa12b40fc84e6800b02dc04d8a3d016e026c01e82db000a29442f881d5036a12ac0038223041229b450d85bb051602ac1288f2c81570a240e34007800e032405b81c9000a17d44654007816e026c01e81c9000e294446982210b16263a003c0b7007a0b6c120851f016e00f404d82e70a1e1acc130826d036a12ac163804f09be13642dd80aa800b02dc01e82db09c2071c17e800704f60012003c0b7013628f452880b7007a0b6c04d823f09c20bf402783cd036a137c26c8a6f04da001c055c40107f60eac4cd4007847e138417e81c70a4214742568007050e02ac2588a691346263c53989b3007202641108efd1e42076a01ec03d06f602da01ec0b701360f340da826f019e0014124886f04da06f41fb89c514d226cc5378a6b007a163c78084191cfe1caa0dec26d0379033e05b80cf001509be13784d909be19cc200426f816e09bc1bdc09b147909be12480b7013626a4137837b023e27921bdc1b5095a137c26c837b07f909be253888d016e129c15081c904dd033e06480ce86f701fc1c9426f85360a744ac4249816e002e04d800a816f06d4124837b008a137c26c905907f60e7412e83ab000a061c328826f016d0eae290851d095a01fc08b80ab005102de15081ab016d0e761bd9059008a09240da84ad09b20e742d48e29137a3ddc3548029049e09da1cec37b20b221421bdc26f06f609241ce818704ba001405b839d04ba061c26c84df0802167c0da8e290676172c79684ad09560af40e3828910050e7613787a080e3148428f807086f70a842908761034d) (ReplayFast.packedGroup 6 0xa7c019802f19962dfc2bb8d15194a0c14046835d02c601b2018c20b00b600c403d86e50dce354438884c6830700044d0417b8b3606ea06bc00101ae335a0bac37d0506330a06bc00118e6044c59481af0e461be402d80f917ce05d458b809701b2061406b41758002047c31a8cd0822700040ba800102a6044c13b8cd118e60a143168cda82eb04645f3416b844232920afc12117cd056e1048ca482a700045f340d780020a8406b414f8002271a0a0c001108a1fda006c88f001a06ac442836b0267000457840e380020f42070c00117c90346000824c819739543054037806e0c42011c1a7004606aa059c1a70ac502be2b9856d06ca1512052c36305620baa01ecc6f0a8231d201dc5d10b5900ae20680b8802f005c31981a4802f333c3188c6e801731cc66b862b19b5002631a8c7280030a8401e81a7000200ac00b81870016002401d90bf178500ee01d82d1014900ee5fb863117f5002659f8b330c622d02000c001037a0024005c03d06fd002605781ed00561122000c009015e00f4015823d00860dfc00b80011a32053a004c00b001206fc0598187002e00ec5a082cd17b100ee0058009061a032c01585910c622cfc5d885db0075032e00b8b33059a2eca01dc0af03fe00ec1228ce68167061c0158b8f173618c45ce40af830e02cc01e81a7005602ba059c03d044a0c1c00b40af976602965eb863117b102861f1849a813713d46c3403d82c2002c3a7800880171b1c01e833b0d2e005c04d8153001622bc45f80a5060a05aa04dc0cb007b0dcc05086ab0d5a1b2c01e825d02c2323c21e8191044e09fc057802b002e026c0d981210cf213ec0a68307043d02be365833b007a1b1c0b08c8f087a05c411f801703da231c46a88c506a61f5c3a48753207d02860b0803d0d5a00ac050819c807b1b1c01e86cb122a1b2c19d803d123202bc04d801b09ea23f406580b30356047c08980c1018a243c29785510f221a0436e80d1122102ce01e80cb216a00f4365891901961ab401588850aae1244675879120ba3b143b98a9f1222034c229403d86761a5c00b86c7016600f4005830509ea05d2005c017120e250434083531406002c09e83ba816702bc363833b0d961ab404d801b005602ec06080c5072202cc0a9809b0036155c0708133117e05041a780e28267054c04d801b02660d3c1a980e3115d04ce00b813302b502ce04d801b002e069c08f8113036602cc30780e1026605040adc6bb0a0200fa0a0c017125e12145614133802e1f943ad903e81c3054c483894112e6256a059c34f20060d0a057c0b301c21b1c05789410676241c3408353001502be36380e101660cec355802b013634640a68153002e0c14057816b117e24f4793829905dd02be0a988af015e3c9c14c82d681c302cc35682750d8e1b2c06589150d5600ac68c89130cf213f44dd890d1c32243c011849c81971b2c19d88fd122a1aac01586c71a320922059c6ad04ea1b2c00b8a07002e050c19d813d015e1a5c00b809b060a1b1c26080a514120eec27a835302ea00fc01e8023209502be2608904814b1b2c09e833b002e1b1c2608a0702a622fc45c8a03115d0286142857480cb09ec679404f858235b201ac1331d9900ae33b867300560a8403280a1006a04dc04d826501c100d603280a1026e00d42e986770ce600ac150834703ae1b341ca83190636013c27284e10136006c13a80af014a0e4c03e806b0465029600b81a9014902be00b80c5085206a40f082ae809f04dc0af8787038e0c5c18d809b003617ec226896d009d028603280350ba619dc339802b0542068404d801b01420d1c3e686cd062e071c0578e2308be13a42558864815f06b41a3831903ae026c13640a583c2128c15740a180ca00d433b867300560a8404d8e03035a04d41324065806a3cbc339801700562abc01a85cd0cee0a840d0809b0142019428986af0c8e0d1c366821106e10286339802b054209ba01ac6770ce6026c01a80090d5e02840528131054902960158673006a028400486770342005c04d80a503d602ba052c673006a028400486af0cee0292057c265029a004c2568e3f0fb20832050c1a1054200ac3398677006a002435786a70d8e028400b809b09822abc02c80e1015e152c6e185d511320f941fa825702f613540ee8939017a050c5bb8305028102be150802b0ce606b2050c017013616dc4a780a1155e016405980cb015e03860b081ac8197005c557809b0672152c0d640b38136005c557805903a206b43108161113102862db809b014204cc15240a18136028404d801b002e0d2432381eb0195029604d80a1826a0a9201ac2a1006a0cec366406582b60a92027c09b0036005c1c984e70fee11648648256806b06843398034807322ec24288b4806b026c00d889c80570194150802b034e152c33b8035013600e482b8013063a00446b68269030e416415081a102c2028436686af0676016415e84e91b8615e42ea83e7024a0644070402b8ce6026c01c8d6d20ae013c03280f9005609a412e9059030e005c0528b37175a2bfc5ec8bd307422f72052c0a5168a059455640a585a22bd45988b41167602642ed841f01661bc437a87630dbe35aa032c09b006a0a840d0801b00ca1b1c169834680cb0a840d5809b007235b482b8677002600d4134818704ba416415081a10d9a)) (q (ReplayFast.packedGroup 6 0xc9e1508918846f0a844584205840a08dc00a432587221c1218ec4fd2119001625380051a61038e07183ff01b10c6e0b08de6863339a406c430d840e00520e1c2a10ec1024e150859315d610841bc81610c3210d40fc83cb01b21f5400a85c70b26070c2a48dfd0a4213a433b8079034a024c06b414185420502180c1d301a10bbe14c82fe835709dc13685a50c0d06a62fa800282b30d440ac40d985420364180892503521a3c1b782e7034e04ca0d4c3010352248c06c8925124223fc804879119fe35244598421035506a606c86c71249036649081a911fe0bbc3c8870901b10bbe18081a911fe0c5c48e830d1c2233ac17785c9110d0c5e23d90e5156e3842188c29d02d506a60d48300861b0c0418681a98352264c459835506ce073a186c92311fe0c0440a8817061a159c490430d92423c2406cc0d911650c2e3a1900884b7050c182832883530a84180825b11fe0c2c0d48ed703550c2e150825b11fe1f6c0d341a38542068a12dc2a1034e0366180835306e6380c12d80d886030a84486423d839208f2100c367026500fe298803e8357247449083010f22080449281ab0d8e248a180c92103863842100ca9f0c9643940698dab11fd06ae49081c30602023454b88ff035613d481b82011fee1e7448d85f10eb603142fe83079a6600520d5c2a1038612840d5807a8603248481b879d0eb641ec17fce0300290bf615081aa84b70c2400a415586aa05543f990290453124419a902f110d055615084c1027a1e443ca87090e02055411487f1025d08a63c887090f2a38fc1cc84c1027a197c114888309ee1d9c47f4229898238fc028865f0a761a2468c82290b9a0e3a0aac1b90036096c406401591a200543c8900902aa234a00ac2a105fa005446a82ff118a0d4c34087470e120cc4454415591a213d46778e110aa2233c29788cb02aa122c46842ff85420bf400a88d506ce080c45481a704270d540e74203854233c200ac2a105fa00540d382031f4e084c461830500b5080e1508375002a069c45482fd118a0d440e740158542005467888c4802b0a841bc819911a213d43fe86c711a608047ad88cb0c921d8428a8527002a230c6cf8203119d00567ce861b02c2196400a84d085fb0a8446340b3854202ca17dc27f04d90be61aa82a307050bd6178855905590bbe242848b123502be18180d880030004057403d800200f200bc001002d02ce00080b280e3000403842ed80020c2a0a8c00102a1067e000819e856f000415b41038002040a174c00105d10b9e000836c85c700042d742d78002151200ec001003908a6000822884f3000413c42d380021b6a0c4c001031103c600080f0838300040e042d180021802167c00117450b36000858c843b000410e42cb8002258a164c0011bad0b1600085e68587000419642c180021762157c0010bb90ab60008386855300046c441d980020762153c001186509de0008276854b000442642438002090a14fc00117d50a56000839a8523000442b42758002201a139c0011f95032600080c884e30004618426f80023282136c00104e109a60008b1484cb0004536425d800230f212bc001185909360008cd4849300046604245800231b2120c00117c108fe0008cc8844f00046634225800229a210fc0010d6508460008ccc841b0004669420b800231d20f5c00115c907a60008cd883c700045f441e180022e520edc0011569075e0008c2283ab000464641d1800232fa0e7c00117bd071e0008b7c837b00044c741af8002279a0d6c001065506960008ae08343000463841958002328a0c3c001181d060e0008c6e82eb0004589416f80022c020b5c001176905960008aa482c70004584415f80022b1a0adc001164d054e0008324825b0004625411b80023132089c001188104160008b1e81f7000462f40e580022b4a06cc001193d035e0008cce80f700045f1406d800209c421b816e80d70f1430e405b80022f3a025c00113c900ce1e484e900d6170a018cd07122500b6000853f02dd002e1c882fa800700045f382a1000606aa004c00102dd000e000800319b631cc004824d0c5a267466840098002044c6398003001230fc149815b0002044c594805b18e6000c66d8ef70e461be43168cd104be057c0008113165203e458b8123012e0a846b780d8801300240168001162e044c5948c730006336c316800b19a208b44c083cd07ee2b8c0189052805b00040018cdb18e607fc316800b19a226041fb816b15c50026000800300160004025800319b631cc0a88a6f14e208b42cf85bb0baa02ec1c8862d07ea3342001c00118e605445378a71005a30fc0198009045a09fc14483d904ee330c27e804b0ca60a8405d8003194a08841c88de115c5000e0008673194a0df42668003020a251a004c00119ae00b461f815304fe09dc08f800919a100ce000802d01ca30fa016c001005a2f9a017c13702620bb2016c001005e047c58b812115c600b4639820b02262ca404b8277049a035c07c803103b60f341ec81c9048232940b28b7f00660a7c3998195025a0522019c00102e900c637386ef01f500be00080d702a2044c5378a71005e04941268277008a106c1f483f909d2093c1c8402f8002334406b8113165231cc0f1815101f2046c571820b018a030405d8183006230bc12f859f189e1e7c372873303b6) (ReplayFast.packedGroup 6 0x30e0618903001a434c07a81a3056d030e0e1852102c2152c1b184e90386149c1e4890708f638443c887730a4a14541b9819902c220341db836908fa354c22a890101a60e4c76281a3063e030c22043c98c1e184471b890a80ff021403f83428733069c03d41ed868e07b4044823a81eb0ebc07a8f5c8707031404f42fb9c0622ba177c305014a23aa151c60f0c3e141c481423d872a38fa0e9c00d056e119a0a3c2ef069e069c0994115866a074c4828115120613ec253880d014a005418482991766051c04981a6828f0c24483880d12160d6c17d84c10546051c1e44115920e13d411e89011ed21e4c3b7838312161b1c16c83cb073217d408a43cb8706242c36382d9120e13d411e89011ed21e5c3de846f0cce13ec6a785130bea373433c4383920e08f4480866709f60e0c1cc90db0fda0b621e4c359115d0e0e48384f5047a24047b487930ede1e4423781150be2184435b867b0cfa165416c423d920e13d42778399072a11d41dc823d1baa1e54708423d87b60f742e28079047a00520e9c335120e2034677879d0eb6029400a830903a60bee14c8bb30706069c1a7835b0386058432d840f0cc20b220e9c80d06ea04cc0d380e906b210d443680c103a60bea003c0c5000d0f0e06282b487830da427443bf875a00a41b48e5c876b049400380e9034d0ece1a380d986c6003406c43af81ea37f2024c1c900920eae1b183470cf10ea6006846281f303e485e408f81f2023a1c7c0f9137d0e2e07c83a8811703e404542fd81f2127a07bc0f901ed068e07c82fc825703e40d140078256001a093c127000d04a60948006863f0e3c00342b78716001a042c085000d0226044800680ff01fc00340c5818a001a061c0c3000d09e624a800682330464003411f823e001a08bc117000d04860908006823b047400340838106001a076c0ed000d03a6074800680fb01f400340e781ce001a075c0eb000d02ee05d80068183030400340df81be001a0fec31f03f909ce27185bc844b14fc112410b8c82042a08ac52f022905f60be82b6849709cc13c4025804a092a13ac53f04e90ad629f82b4811f0f3404743a9879a12821d3c3cd075d0e8e1e683b281b3100c06c43a1892603621cec3ed01b10e6e1f780d8872b0e8c06c4393874e03621c7c49901b10e2e24b80d8810b021406c438787c60362044c08901b1021e04380d886ff172c06c437b87d203621bbc5cf01b10dc61f380d886db0fdc06c407f80fe03621b4c3c301b10d961e080d886c713f406c41c180360a2a0a8c15103810d660b084d086370f1481042cb8d1238fc26080510595024e18d8092868f174c06c42178a7a14fc10b432f86ca0b1c10f4017802e000a16dce570cbe0d6416d80531c6a35b216dce5700a616ac5588fed06b234d40da82db068e087c2e5832e868f34d41ac85ab036a0d1a1acce5706b234d2092c125000d0d760df90d885d70bac42582f086b313e43ee41918d4a26e20c7c18f03210d1e2e58364832306440c98342867306d40dc802c86570cec23d833086530cb4243833082d311fc244816885b30d6c16c832906330dd40994251802a02960f681c904a20e941c580a485b30d6c0d382fd02c20ddc049873f126a152c49f84f51062070c07482d909fa1484436892d09d2183c76483b71fc109461288314803f011400f82bb09510c562bc85710ad615f426e85710afa15e400482c706b50c36128800885cb19cc077428597da2fbc3138bba84cb08d418641cf839e000a114c40101b107760ee892b08e224ca112c3650a7a087a0dec1bd044a0f5c1324223843a08140f68014820f041c0b7421b8d7e0d6a10bc683043d082e3188002839f073c105863103d107ae0b280e107ae09020afc15f03d60682109c29b053a0ce207fc12701fe001a0ebc28104d9048e09181d683b70c5413e81d785ca001a0c3c1870c66189410541878306189c10640fb81f6075c0af821b030d075e110821503b503ee07281d7042e03ea108c0e10446016a101c22100b507ae1eb8244839f189c31181a082ab07ac10883d703d105064d28504821f03447be826c8103020406c40af8faa0d6a046c15709ea0c24795400d877e0362003c0070656224c0068891111e0bf4298808d11060d4c6f881cf06e621ea046c0070656224c17e820306ce084c43d400d800e0cac4478893015e21ec006888d02aa00544e7830905f1003643d800d0656223c0878021011902be00682fd1325025644c80d8801b001c19588931106223c006887b1e12210c446848b045100361958883001a0234003832b11260d4c7018373015e0052006c883000e0cac447800d11260c5c1a3888a801b001c449888f10f637c43848f090a5e1e4444688891ee21fcc06c4007800e21ec195888f001a220c6a483511de633fc851808d0f2222447a68cef0d062224446866b05ad001e00381411105001e363888f0fce024c44884fd05fa13d41f0804b1fee222404a8377000e42dc2f88ea5050a139c13b425588d6120c18c41fd84aa094c0fe403781fa165c01b42a1850a09da003c2a1000d008e150802286ab0a841b4412f854204ba1a4c2a112f906661508198854b0a8415243478542417219fc2a10a05069e15081a686770a8448843398542254a19ac2a111f90cc61508914865b0a84487432b85422212194c2a1122d)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc06280150b8e0a6c0d040338a7e0b1401685a9006600740e583a30056006429e853f0716102c22380bf00b3006c1c88f2e806713ec01940498346016a019c53f0cbe436c2188276805714fc0628276803b08f41b1802d003214f429f801b003a1a240b380cd058614940bf80b900523d941b4808104ee10c411481ff054900760a683a10a7e006c00e8001042e0b5c0a9868709d614f429f802d0172077c82b85690c42073a00ec31f0d4600fc1d0802d003211ac29e853f00361b1c00e8361206200ac3078f6504ee02fc09782af053a0cc44898327067614b409f8df120361e4411b80d320220d3c0cc401d8ce600b41b2801d00a60114114401d8ce60064097853f00360d2c13b85bf017e12a200cc07106c600643518071063e00cc016801d009201dc21481bf00b1007600c8033005a007409b81bf1a3d007629f853d003a111c20685170a3a0064038801b09d20d941b0401d806600b400c80710726169c1c3801d03fa016200ec643005a159400d84a5037e14f429f801d016604ba019c071003214f429f801b011e042c01980b9088e06047b283870736146c09c8d1f01560e22019c08f021600642d48071063e190c29f801b0a2e1094206828b06ca09dc33980f10452170c01980450456022a0c0c10b00321a8c038831f0a7a14fc05c84470a523d941ce839b0a9614fc13b823b04fa04ac091410b8a7a14fc28e8005088d023e00c86a300e20c7c05f80c7009201dc21484ad04320162024c0c7017e006c290851b027201242734071803214f429f801b00e2149409c8d1f03020c8c190802d01723d941c481f3038901c600c80710d121a1c341810a80e30064038865f0032169c1d1801300a6080c68f4071803214f429f865d011e147402c8447018a031c0fe80710256012a047c0190ce61b1c29e853f003643541c580c5088e10341b0808f04ee03c4011857481e316fc141835c811f14fc06280d080ef152c09581ae803314f400d800102ce0af400c8013025e023c1b18077065e0c7417180f1018a077c07c8336811f006c0008167057a04dc29e853f05ae146402c82c9042e023c18f83a109d20dc413981a30ae9023e29e853f033e359400d800102ce0af409b801300320b5c28c805900ee0cbc1d182e103ce0b8c062808f03be03e411d408f840a08d40474077825e004c00c816700ee167c1744077841207342d5801505c6031404780770b8e0692104c53f059a16b2101c1bf005907fe1b782d083f7030418041e186de092a0e9c0e9024d06de01f852b05b106661d68cf3068602041df417b837e00fa0b2c00d01e905762dd886a82a71444291821e82a314ac01f4143802a045e0d18026822b123c03d4007863e001a079c40b01e603e2083c1f308690406246893281ff169421782db1da503ee21783b080bf05ac0838164808316dc435402782d6080c013818703fe059407f80fb001209dc2cf8041023a262c080829b00be276c2dc4041822a03ec0208ba7177e08245ec4115808205ac3198ba504122f5207dc1ff01f620e408a40ff8082275a07dc16b030e0594013826d20b206242cc80ff0b6e178414582b101f6050a07fc041053603fc08b8209175218b45d241179fa62f6a07fc165004e010408b829281f7266414680fe81233c5c048402781f6009c08ac041059d028e0518efa804f0104080802713aa276c10489e0820319dc0c34027830e416419f8045004e07fc0804027830e011412f836d01fe009c83481b902ba061c82c833f0082370c00f81508203018c0484041830e010407d810120b216ec02281b704be41a413d824f064a0542080c1ff030e010407d804b022a416419f85bb0b3e0bdc435837b1a8103ee0a9816a80cf143401f404182d6061c2dd80fb001216640db81ff0332019c0808315051609b40208061022a05ec15d82b1055200a410980ba80cf061c07d80090b3209b40ff85bb036e0a1c0a1831505ee05ec14582a90e0a0aec10980c100cd06660c380fb0012166413681ff0b7606dc4cb886b05360adc1b180bb018225fc0cc83910e5906664bd822113c103ee0c385bb03fe09f407d812301fe030c1b640fb84fe099c0c380fb132e0a14319862d17f104060808128830f08440b5416d86ce00fa0a9c20302c904560a18287051205ac0fd805b020a0844110821502ca07842cf8153022a05ba0a9c839132e051e0c380028287090c0a9803e822b03f4093886b06d9030e068859910d502de3088e52815701a4349409b870a1182024c391078100fe02482d9016e2034052803e809302dc055880d009213ec2608e3f0cbe19e46108051076217341124049818602dc19a890701561fcc3c98d05120a026c18288eb0392198402482eb04c6240402880c705c5030e05b815705f5026e48380ab0fe61e54380848b09ea366c0b6809b00de050c08a88ea816f241c19a80ab002a027603c87f30916171c3ca8dd50e02414404e403f91d60cd4483803f028e0c2a055c335120e02ac481847b1c221e743ad830703da02ac48180c3115e0cd4483847b1c221e44228890b0f3a1bec14e86d5054601bc05b8f9d0afe0352055c0c3034e02ac19a8319066a0a74061890709ea22bc0ab8ee90f2a1c0442d8015101a242c17782f88157003406188af066a241c07682b703a6118c307861f0816242c48086bd0155) (ReplayFast.packedGroup 6 0x1c2012c4ff0f7100760388014800b009420b80c500560b0429f855b000e00bc01f801d000a0984071804506b61b0c30f861b008e089c09681d102ea0c3c05a81d50de206ec3b18559049a359c42581c6808f0cac02381a104920df40ca40478c6a09140b18113013202c200ec007003a09b2017c025000e03140df826d018a00ac13080050c061b0417381ad051a069c0934025818a00bc1da8083005e031401283b5045e01f4015826d0312157c1c6824f0a7e00a40238127034e33cc1bc835a808f0a04054402f808e0054062802504da093c0c4802b0b320ed403880e9075a0124017806100ca00a2024c0e90506010403f402f802a01c4074802e808f005401580c50b320ed4038808501d221ac02085bb005f0dcc14b4025818a009402283b4804b03140158261000a180c01780470b3200941b1804101220ed2017c0df20010096062818904c2076419f8005009200943608029005e005403580708093143c28e8440805f03140ec833f004a00ba023c0c504620ed2017c18903b200a41598465005e370a01bc2ad002100ae062802b088500b657685b710d619cc03e82df109d009603180690249007e04b803680370f1c07384628027264c01f400980120e6c1ce800504720054002800907360e7410e400b83b609b2004c0050012004c166811f01a20094028800a80270014166838e80230a44178812e801300140088009009a09b2004c0250011002e06885a3001613041d340118022004c0128005059a03440168e0b003500460088047009a00141668123071e03b4788401183720044002802500520b3400f80d11c1604740fc8204802300440128005009202ec0684049804a00b600282cd003d00ae00280d0804b168c07d401f81a2002402680a280370474102827f0ae9002e1d8804d021d001e016803d0c6a18b40f4400580ea01dc1ad80530b5601d46b681b5000a002c003400580a616ac18e80751ada03542a480050cf238d41a3804f0a7235c401a8ebd1d7e03141078d810035001e03a80770b5635b400281b50ce6001c0d3814f02d5001e06a85491c7a409468f843503ea38dc25c817906ad001603a807706b6014c2d5807500ee0c740038d6d000a152401281610126007c05084e880170a5412981fd06d6002a012c1a700a616ac03a831d1ada009433980e102d618c4315800301fe078a012c1a7025e19e414f822d004a052200fc1610a9610c4015831f04f20d6c18e8337020e016a003c0751ada014c2d58005036a08c411580071dba10bc218839b04ee0e8c18e8d190cae007c2a58355086a05840318f7300460a040a0401f834e05ac10580e0800f16ac03a8d6d0456014c003803301120ec41cc80c5086a008c0e9400780ea35b40978049000e022424583050661001e0248075025e001c1828328800f068c03a85ab00a60c746b682310cf2007c0798006803f01d46b6822b025e01dc0da83950102053480e902d003e0abc273810902dd012602485ab00ea35b4118807700a606d404483b107460d6c24584771a1e0c7433c89330856195c04d83c508c9006e00d8445081a070203bc00105b501d602981c9036a00541ac8071834e009a035cf9505ba04ea02cc49104b100b601e80d70c56083200dc1470b6e005a00cc12b00f5001e23c810080030004363853f0d2e006400d84c1005a197402c806b018a02240688023000d01ae09781a300f6124419883bb0666432a02cc0350a7e0e0c08183a2806b123c019c1a300f500b609780010d8e14fc34b816702a600fc1e181a300f6124424783eb0662280c4a0401b8002006c062814d0346045411e401b800209d40a64019825e0004363853d0a7e006c00a8019006609d404f81911bde16c46f98d6d00a20a94014802d026a01ac0014033803204bc000853d0a7e00cc16b819f00ea35b415340338032031c82a8015025e1b1c29e853f0cbe1a8c3398f9912c200d4001802d097e01aa00cc015025e0004363853d0a7e006c00c8033013e0ad40c88d6d081a054c152802d06c203c40d94033800214fc0198f991ada01d416b4033825e000429f802d052219cc0d9801d84fe099200cc019018a0a6c15740198002027c6b680c8800314fc00c801d000204bc019801500b23e544de867302220d2a02cc05912be0002035c06b04e209fc103406b8692188c181819480b30064064812e8067000432f8033025e00640a680c8806704bc000801d003214f429f801b04be16a408581cb00660c7c02c865f0746111c7388517081a19d43398361047609fc0fb81e7069604c4014405980660c7c0e580010b52007412f822b0002006429e853f0036197c1d18e71095100ce0e5801d04be006429e853f006639c402c40338396007412f80010b5201ac01984c1074501ae00084bb0299016e23984e880030074000805b04be35b4171405b803204bc02d823d0681016e00080150a7e00642e3805b018a0b8c6b680d080b70054097829b03420a9c0d882ae8003007400c812f00020a9c18f825f05c600ce1cd802b8346017a000c53f05ae1a1c00d80010056031417180d1020616ac18e84ea805704bc00c82a70a7a073400d8001065e0b5c343806a803b14f400d802d003a00cc00082d70d0e016c0e6802b00360cbc035c38b071a01aa02dc53d0a7e00b40198153017200740ef90571ada)) (q (ReplayFast.packedGroup 6 0x1b7419d81c301ea149415b8e490289009600080d301d61ba419d402380020cc424284f51d961e546ea87910ee6006c0d383b7016e0cec006814505fd006e000801b046e0154198852f090a13d47658df10f2205b467f802300560b64017802502e2034c773402b897a0002012c16d005a00bc020817b0a2a1494012831b058e087c3f583608047000435a8331090a0d2419d904f01a605ec038804f0029006e0008331090a13d476587910046434c36e833a8003016400d80010056012400d86c705b100ae015803100ea006c16c815101d20c5c02d83af056e14941d4403180ea027400a8e03005701d400d82d9006a00fc0ac83511de600c40978661075600ac00a403f806a006c16c803f0d8e012201fc01b05b200fc086806702da014a01fccef0f221c244ca818d0c1e034c022402b8532023200dc05900da013401a801b06a205dc3e9855d061200ca00dc06d00b2005c34b817b0036009402b802b072e15ac025807f018200fa02bc05900ce04bc02680350102020c0b98048809b016403a90090f3a1d6c69982fe8067094409740318906122c03a40218c3e0d6a00bc1a30621000601982d90002022c0048e3f021a005c018812f004201d2018ce3f021a0d8c006829d006201cc00a83470d8e08a433c80870c921a8c0268e0300ad013603783051e66096c02e805f06a60132039c30900e601d4067812e80bb01740678056802f0d8c330867907560db400b400180020e3a047c0011e21022e00082fc8107000440f40818002206a03fc001035501f600081dc8073000401c40778002270203ac001125501b6000881c80d700047a9406980024272032c0011d29018e0008ed280c30004303405f800225da02ec0011299016e000892680b3000419640578002252a024c001125d00d600088b4806700cc018c001091e11ac018812b02ca05a2018c00109120c4419640238d0219f40db401b82da0122007c5250035002e2798127015a182c3ca8dd50f261dbc3c88773090214bc20480051cca108c069860f0be204a41af81b2800b032c236400180160014019800106b6003c002861f00b1007e361835a801f003c0058006802f0054184807301c9003e0058005006a0d1c00740018a7e002c00b8001003e16dc330853f0a7a0ce4005821f04d6089200fc00b0a7e051a005c00b001f007c00a400b8016002400784ef094e016c01180c7000a068c7f9800b035e017c214400f80b6002c063800500ba00c414e814d001e052c15f81c900ae0014005812b018e002407c82e503d5017e06a835a8063002c02d813d00460b64063800908d600c202ec05b027a002c01182d9018e0024235805d00630cc44898031207a192409781c905e9017602d814d00b604f4235805d105a0d147b5882680bb001414e805b0016008c16c80ad018e02fc23583ad00ba14c464480d3001e068c0a0405d8016031c05f83ad0392001414e805b00460b64056846b127214d40a5813d02f203bc0d181970c9213c406984b680b7016c01180ae80b7002c06380bf067a0e4202bc00b086e0024002841703462e3c5df8bb90b22378a011c00b086e00040e4830d0672008c2b981f1074900fe0f0803e80a70b2c01f4051840200fa027c949007d01360be803e80970e0401f404985a200fa023c9f1007d01162c1803e8083160401f403b9b5600fa017c561007d00b6344803e80571a3c01f4025857200fa011c0010392002c21b8009077a00ec112401f822e0012005c01f0016156c150855b01a2167c0e7401f8016156c068801f0012002c2ad82d5000a37f4095401f8016073400a859f030d002e004802f004600140128009003e002c0158023000a017c1c5836c8057062401180050c3e017c01380150462075c2e683128017008c002800b00be009c00a802b00ba06bc025835b005a03dc30f82ec805b093c05385f904ee0354155402b80460014012c10502d603f40b7400b8312008c002802b001601041c5802d00490106210835a805b021c0a1402b804606240138015039600960cd835a8047068c002401f805e0d6a002c005008a008c00f802500560bb2005c00b040900ae062818906b6152416c801f004a001418f860f009603840b582d3043618c4001842f055607ac120807d01060f541c4803f1fee04cc1984023802a007c0128186803f00ac011801e8057007c002831f005a171c00a811f0312009409081190012072c0e4804104c2152406a81bd00560aac361828f03de063c0d340418416057a016c01f000a002408f81190242009418f846b082e057c0d2826902b608fc1e780b5012e015c37886ed0e3e34a437b802d04ee046c2f8872901b6091c2ef86e0805b015c13081cf04fe079412e401f800a002408c8121023e009418f820500da09fc015815f043a09a40ad8257003e08fa015c15f0c560552012c047018a0b040c4800504f20c7c16c802b0b6e0094068806d01861664127827f0ce608cc00880830059009602382d90056183c06285c5000a09e418f846b008209dc2f886370f82352c6588933077200943704041800a011c16c802b063e167c02081cb045a03140c4824f05060712023c005008b0024062802f85c61984000402b818a0014004802b136a3e7434b835a80571a5c1ad8599018a0624002831f005617341ba83128057166400a815d086a) (ReplayFast.packedGroup 4 0x1a2003c00500361a5c0088007003e0d6c137861f00f9006e00d80110d2e060c01e802100f9006e00080110bea000c34b859900d2018c2f2818304aa01f200cc5e300c63e741ad40118d2e00441ad80010bea000c34b80610bc6018c7ce4011800217d400185a10b3219e427d83630b4a002400c8011034e00dc02181ea80331a5c1ad8027000a1a5c00b837901d20064035801b19e6166433c8011044613ec3e1402783520002012c017000900767a680008037169403240198d8e0192009c001090a01ea005c48300f5001600083310056006c1938375000a08dc00990b702c210840ce80250c1e3a7c19d4005830a0cc4015801b064e0154002833b1f52035405280150056009a002c001090a112c00c801d000a023c069800a803b07b400e401981160062015c331000200ac00d8327034e068c016886d0c1e062c017402d8002034c0758005067500ae000802d05b20cc47a687910f261e5c3b9877f0f7a069c198801b064e10840008363090a14dc00d8327067600ac204804721d219e2017c421067500b600d86c7064d00ae000801b064e01542e2837f06ee0e7c1a6860f1c6d0096000801b064e1dd43bf86c71d320b62011d0f10001006e000801b03460cc40d3848509ea3b2c3c887950ee62a7c6ea8023004a380c00a803b0d02))) (q (q (ReplayFast.packedGroup 3 0x1604e8004804f1a2c002400380060b62010c7bf0009007e0ac8004803717ac0024019885a001200bcef30009004e6d1800480230c24002400f85320012000c485000100361a980048017001400b80010016003c00684830306001413781930385003e0d3800b8002002c006c0ed001a049c009800e801b004407683a90a3a00340c48125010a1ac404a400d802203b41d484130a3a0034060807701b20d8c33983450949004600880390731003e00888bb018202ec4d2882d0052003c06e4011802200540c2807080230044012808907650046000818509060e62003c0510009000e00086970bea000c00385990032) (ReplayFast.packedGroup 2 0x2f403c800a800b380c000c0070002001400b8009002a20b4052812e8013055c00940059176000600380250052000400f800900461fe445f800b0036001401940098006000401581a700f6002471f402b8002001c00f88b8800f069c00340298d8e000a009c00f0022004a011c8bf004622da005c2b70015)) (q (ReplayFast.packedGroup 1 0x40b08f3b004a001400e879d0eb60084097865b06e60d6420781fa800b000c0008151005200144a08015001a1a04008800f005225040128019004e) (ReplayFast.packedGroup 0 0x30002003c17f40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24863 : (runProg 6 (evenMask 217) (s24863,get4 s24863 0) p24863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h30 h56 h64 h76 h78 h87 h88 h91 h92 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24863 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z990,(R Z6312 u92 92),Z990,Z990⟩,⟨Z1887,(R Z7401 u92 92),Z1887,Z1887⟩,Z2778⟩,⟨⟨Z177,(R (R Z4755 u14 14) u78 78),Z177,Z177⟩,⟨(R u87 Z1188 87),Z6654,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,(R Z7682 u88 88),Z2060,Z2060⟩,(R u45 Z3121 45)⟩,⟨⟨Z359,(R (R Z5140 u14 14) u78 78),Z359,Z359⟩,⟨(R (R u91 Z1412 91) u123 123),(R (R Z6923 u16 16) u30 30),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,(R u45 Z2300 45),Z3434⟩,⟨⟨(R u109 Z664 109),Z5974,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7263 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2519 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4160 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,Z6390,Z1006,Z1006⟩,⟨Z1964,Z7442,Z1964,Z1964⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z225 65),(R Z4863 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z6762,Z1254,Z1254⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z7735 u30 30) u92 92),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z397,(R (R (R Z5160 u14 14) u78 78) u112 112),Z397,Z397⟩,⟨Z1504,(R Z7062 u16 16),Z1504,Z1504⟩,(R u109 Z2324 109),Z3503⟩,⟨⟨Z811,Z6050,Z811,Z811⟩,⟨Z1756,(R (R Z7310 u16 16) u92 92),Z1756,Z1756⟩,(R u113 Z2553 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1062,(R Z6496 u92 92),Z1062,Z1062⟩,⟨Z1991,(R (R Z7569 u30 30) u88 88),Z1991,Z1991⟩,(R u113 Z2924 113)⟩,⟨⟨Z285,(R (R (R Z5073 u14 14) u22 22) u78 78),Z285,Z285⟩,⟨Z1309,Z6801,Z1309,Z1309⟩,⟨Z2204,(R Z7771 u30 30),Z2204,Z2204⟩,(R u128 Z3241 128)⟩,⟨⟨(R u12 Z474 12),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1563,(R Z7184 u16 16),Z1563,Z1563⟩,(R u45 (R u43 Z2393 43) 45),Z3582⟩,⟨⟨(R Z905 u22 22),Z6190,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1818 107),(R (R Z7340 u16 16) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4516,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z6558 u92 92),Z1128,Z1128⟩,⟨Z2043,(R (R Z7644 u88 88) u92 92),Z2043,Z2043⟩,(R u124 Z2985 124)⟩,⟨⟨Z330,(R (R (R Z5095 u14 14) u22 22) u78 78),Z330,Z330⟩,⟨Z1350,(R Z6851 u30 30),Z1350,Z1350⟩,⟨(R u107 Z2234 107),Z7837,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3337⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5482 u22 22),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z7234 u88 88),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u49 Z2496 49),Z3633⟩,⟨⟨Z934,(R (R Z6254 u16 16) u92 92),Z934,Z934⟩,⟨Z1863,(R (R Z7363 u16 16) u30 30),Z1863,Z1863⟩,(R u113 Z2708 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4138 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z994,Z6326,Z994,Z994⟩,⟨(R u45 Z1892 45),Z7421,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2782 u120 120)⟩,⟨⟨Z186,(R (R Z4760 u14 14) u78 78),Z186,Z186⟩,⟨(R u87 Z1192 87),Z6678,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2065 56),(R Z7695 u92 92),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3141 109)⟩,⟨⟨Z369,(R (R Z5146 u14 14) u78 78),Z369,Z369⟩,⟨(R u12 Z1430 12),(R (R Z6973 u30 30) u88 88),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u45 Z2311 45),Z3464⟩,⟨⟨(R Z747 u16 16),Z5986,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1655 128),Z7284,(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u49 Z2525 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4167 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1012,(R Z6410 u92 92),Z1012,Z1012⟩,⟨Z1973,(R Z7451 u92 92),Z1973,Z1973⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z232 65),(R (R Z5057 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u27 27),(R Z6773 u16 16),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7739 u30 30) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z404 u88 88),(R (R Z5166 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1515,(R Z7141 u30 30),Z1515,Z1515⟩,(R u109 Z2328 109),Z3519⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z6110,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1771,(R Z7317 u16 16),Z1771,Z1771⟩,(R u113 Z2557 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1067 u22 22),Z6514,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1995,(R Z7595 u92 92),Z1995,Z1995⟩,Z2946⟩,⟨⟨(R Z294 u78 78),(R (R Z5079 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,(R Z6823 u88 88),Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R Z7777 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5214 u22 22),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1569 u78 78),Z7191,(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R u109 (R u107 Z2420 107) 109),Z3591⟩,⟨⟨Z920,Z6206,Z920,Z920⟩,⟨(R u107 Z1830 107),(R Z7345 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2652 u60 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4552,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,(R Z6574 u30 30),Z1138,Z1138⟩,⟨Z2048,(R (R Z7649 u88 88) u92 92),Z2048,Z2048⟩,Z2990⟩,⟨⟨(R u87 Z334 87),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1354 u92 92),Z6863,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R u107 Z2241 107) u123 123),Z3353⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5754,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u91 Z1610 91),(R Z7239 u30 30),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u113 Z2506 113),Z3641⟩,⟨⟨(R Z959 u23 23),(R Z6266 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1873,(R (R Z7367 u16 16) u30 30),Z1873,Z1873⟩,(R u113 Z2718 113),(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4150 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z6342,Z998,Z998⟩,⟨(R u109 Z1930 109),(R Z7429 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z191 u76 76),(R (R Z4766 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6715 u16 16),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u56 Z2069 56),(R Z7703 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z379 u16 16),(R (R Z5150 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1489 u30 30),(R Z6999 u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2315 109),Z3489⟩,⟨⟨Z752,Z6002,Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7296 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4182 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,Z6430,Z1031,Z1031⟩,⟨Z1982,(R Z7458 u30 30),Z1982,Z1982⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z269 u14 14),(R (R Z5063 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u91 Z1284 91),(R Z6781 u88 88),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2175,(R Z7755 u92 92),Z2175,Z2175⟩,Z3202⟩,⟨⟨(R u65 Z434 65),(R (R Z5172 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1546,(R Z7175 u16 16),Z1546,Z1546⟩,(R u45 Z2332 45),Z3525⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6130 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,(R Z7327 u16 16),Z1780,Z1780⟩,(R u49 Z2576 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),(R (R Z6534 u30 30) u92 92),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2018,Z7606,Z2018,Z2018⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5083 u14 14) u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1323,Z6837,Z1323,Z1323⟩,⟨(R u43 Z2221 43),(R Z7783 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3318⟩,⟨⟨(R Z510 u78 78),Z5341,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1575,Z7200,Z1575,Z1575⟩,(R (R Z2458 u16 16) u64 64),Z3614⟩,⟨⟨Z924,Z6226,Z924,Z924⟩,⟨Z1849,(R (R Z7354 u16 16) u92 92),Z1849,Z1849⟩,(R u124 Z2669 124),Z3873⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4616,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1142 u88 88),(R Z6588 u30 30),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2052 56),(R (R Z7655 u30 30) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u87 Z343 87),(R (R Z5119 u14 14) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1359 u92 92),Z6872,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u43 (R u12 Z2246 12) 43),Z3375⟩,⟨⟨Z618,Z5796,Z618,Z618⟩,⟨Z1614,(R Z7250 u92 92),Z1614,Z1614⟩,(R u113 Z2511 113),Z3675⟩,⟨⟨(R u87 Z969 87),(R Z6282 u16 16),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1877,(R Z7386 u16 16),Z1877,Z1877⟩,Z2734,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4156 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z6362 u92 92),Z1002,Z1002⟩,⟨Z1955,Z7436,Z1955,Z1955⟩,Z2830⟩,⟨⟨(R u1 Z200 1),(R Z4800 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1219 56),(R Z6748 u16 16),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2088,Z7727,Z2088,Z2088⟩,(R Z3179 u64 64)⟩,⟨⟨Z388,(R (R Z5156 u14 14) u78 78),Z388,Z388⟩,⟨Z1497,Z7010,Z1497,Z1497⟩,(R u109 Z2320 109),Z3496⟩,⟨⟨Z773,Z6014,Z773,Z773⟩,⟨Z1731,(R Z7301 u16 16),Z1731,Z1731⟩,(R u113 Z2549 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4192,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u92 92),(R (R Z6454 u88 88) u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1986,(R Z7507 u88 88),Z1986,Z1986⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z5067 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u91 Z1293 91),Z6788,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2198,(R Z7761 u92 92),Z2198,Z2198⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1552,(R (R Z7179 u16 16) u30 30),Z1552,Z1552⟩,(R u109 Z2360 109),Z3555⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6174,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z7336 u16 16) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2604 113),Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4364 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1083 87),(R Z6542 u92 92),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2032,(R Z7639 u88 88),Z2032,Z2032⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z321 u23 23),(R (R (R Z5091 u14 14) u22 22) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1340,(R Z6843 u92 92),Z1340,Z1340⟩,⟨(R u107 Z2226 107),(R Z7788 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3322⟩,⟨⟨(R u43 Z525 43),Z5376,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z7227 u88 88),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u49 Z2491 49),Z3618⟩,⟨⟨Z930,(R Z6242 u16 16),Z930,Z930⟩,⟨Z1856,(R (R Z7358 u16 16) u92 92),Z1856,Z1856⟩,(R u49 Z2682 49),Z3878⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4732,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1147 u88 88),Z6618,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2056,(R Z7674 u88 88),Z2056,Z2056⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨Z353,(R (R Z5125 u14 14) u78 78),Z353,Z353⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z6907 u92 92),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,(R u107 Z2270 107),Z3388⟩,⟨⟨(R u109 Z657 109),Z5962,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z7255 u92 92),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2515 113),Z3686⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z6304 u88 88),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1883,(R Z7392 u16 16),Z1883,Z1883⟩,Z2768,(R (R Z4122 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z991,(R Z6314 u30 30),Z991,Z991⟩,⟨Z1888,Z7406,Z1888,Z1888⟩,Z2779⟩,⟨⟨Z179,(R (R Z4757 u14 14) u78 78),Z179,Z179⟩,⟨(R u87 Z1189 87),Z6658,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2061 56),(R (R Z7688 u30 30) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3134 109)⟩,⟨⟨Z360,(R (R Z5141 u14 14) u78 78),Z360,Z360⟩,⟨Z1424,(R Z6926 u16 16),Z1424,Z1424⟩,(R u45 Z2301 45),Z3439⟩,⟨⟨(R Z665 u78 78),Z5978,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7276,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2520 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4164 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1007,Z6394,Z1007,Z1007⟩,⟨Z1967,(R (R Z7444 u30 30) u92 92),Z1967,Z1967⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z226 65),Z4876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,(R (R Z6767 u16 16) u88 88),Z1260,Z1260⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z7736 u30 30) u92 92),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z400 u88 88),(R (R Z5163 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1509,Z7071,Z1509,Z1509⟩,(R u109 Z2325 109),Z3505⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z6066 u30 30),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1768,(R (R Z7311 u16 16) u30 30),Z1768,Z1768⟩,(R u113 Z2554 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z6498 u30 30),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1992,(R Z7572 u88 88),Z1992,Z1992⟩,(R u113 Z2928 113)⟩,⟨⟨Z286,(R (R Z5075 u14 14) u78 78),Z286,Z286⟩,⟨Z1310,Z6812,Z1310,Z1310⟩,⟨Z2205,(R Z7772 u30 30),Z2205,Z2205⟩,(R u128 Z3246 128)⟩,⟨⟨(R u12 Z475 12),(R (R Z5192 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1566 u78 78),(R Z7185 u16 16),(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u45 (R u43 Z2394 43) 45),Z3583⟩,⟨⟨(R Z906 u22 22),(R Z6194 u92 92),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z7341 u16 16) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2626 u123 123),Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4520,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z6562 u92 92),Z1129,Z1129⟩,⟨Z2044,(R (R Z7646 u88 88) u92 92),Z2044,Z2044⟩,(R u124 Z2986 124)⟩,⟨⟨Z331,(R (R (R Z5096 u14 14) u22 22) u78 78),Z331,Z331⟩,⟨Z1351,(R Z6852 u30 30),Z1351,Z1351⟩,⟨(R u107 Z2235 107),Z7843,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3339⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5487 u22 22),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1604 91),(R Z7235 u88 88),(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u49 Z2497 49),Z3635⟩,⟨⟨Z936,(R (R Z6256 u16 16) u92 92),Z936,Z936⟩,⟨Z1864,(R (R Z7364 u16 16) u30 30),Z1864,Z1864⟩,(R u113 Z2712 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4140 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,Z6330,Z995,Z995⟩,⟨(R u109 Z1918 109),(R Z7423 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z188 u76 76),(R (R Z4761 u14 14) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1193 87),Z6682,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2066 56),(R Z7697 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u109 Z3143 109)⟩,⟨⟨Z372,(R (R Z5147 u14 14) u78 78),Z372,Z372⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z6976 u88 88),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,(R u45 Z2312 45),Z3465⟩,⟨⟨(R Z748 u16 16),(R Z5990 u92 92),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1661 128),Z7287,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2526 49),Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4168 u14 14) u78 78),Z35,Z35⟩,⟨Z1018,(R Z6414 u30 30),Z1018,Z1018⟩,⟨Z1975,(R Z7453 u30 30),Z1975,Z1975⟩,(R u56 Z2847 56)⟩,⟨⟨Z244,(R (R (R Z5058 u14 14) u22 22) u78 78),Z244,Z244⟩,⟨Z1279,(R Z6775 u16 16),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7743 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1516,Z7159,Z1516,Z1516⟩,Z2329,Z3521⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),Z6114,(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,⟨Z1774,(R (R Z7320 u16 16) u88 88),Z1774,Z1774⟩,(R u113 Z2558 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1068 u23 23),Z6522,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1996,(R Z7599 u30 30),Z1996,Z1996⟩,Z2953⟩,⟨⟨(R Z295 u78 78),(R (R Z5080 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R Z6824 u88 88),Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R Z7778 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5239,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1570 u78 78),(R Z7192 u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,(R u109 (R u107 Z2421 107) 109),Z3595⟩,⟨⟨Z921,Z6214,Z921,Z921⟩,⟨Z1833,(R Z7349 u16 16),Z1833,Z1833⟩,(R u124 Z2662 124),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4556,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R Z6578 u30 30),Z1139,Z1139⟩,⟨Z2049,(R (R Z7650 u88 88) u92 92),Z2049,Z2049⟩,Z2991⟩,⟨⟨Z335,(R (R Z5116 u14 14) u78 78),Z335,Z335⟩,⟨(R Z1355 u92 92),Z6869,(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2242,Z3357⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5756 u112 112),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u91 Z1611 91),Z7244,(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u113 Z2507 113),Z3654⟩,⟨⟨(R Z960 u27 27),(R Z6270 u16 16),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1874,(R (R Z7368 u16 16) u30 30),Z1874,Z1874⟩,(R u113 Z2719 113),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z6344,Z999,Z999⟩,⟨(R u109 Z1931 109),(R Z7432 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2827⟩,⟨⟨(R Z192 u76 76),(R (R Z4767 u14 14) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6725,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2076,Z7721,Z2076,Z2076⟩,(R u109 Z3151 109)⟩,⟨⟨Z381,(R (R Z5151 u14 14) u78 78),Z381,Z381⟩,⟨(R Z1490 u30 30),(R Z7003 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2316 109),Z3491⟩,⟨⟨Z753,Z6006,Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7297 u16 16) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2530 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4184 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z6434,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1983,(R Z7459 u30 30),Z1983,Z1983⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z270 u22 22),(R (R Z5064 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1287,(R Z6783 u92 92),Z1287,Z1287⟩,⟨Z2176,(R Z7757 u92 92),Z2176,Z2176⟩,Z3209⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1547,(R (R Z7176 u16 16) u88 88),Z1547,Z1547⟩,(R u45 Z2334 45),Z3545⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6134 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1781,Z1781⟩,(R u49 Z2579 49),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4332 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z6537 u92 92),Z1076,Z1076⟩,⟨Z2020,(R (R Z7633 u88 88) u92 92),Z2020,Z2020⟩,(R Z2972 u60 60)⟩,⟨⟨Z300,(R (R Z5086 u14 14) u78 78),Z300,Z300⟩,⟨Z1327,(R (R Z6839 u30 30) u92 92),Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R Z7784 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3319⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5342,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1576,Z7216,Z1576,Z1576⟩,(R (R Z2459 u16 16) u64 64),Z3615⟩,⟨⟨Z926,(R Z6234 u16 16),Z926,Z926⟩,⟨Z1850,(R (R Z7355 u16 16) u92 92),Z1850,Z1850⟩,(R u124 Z2674 124),Z3874⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4620,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1143 u88 88),(R Z6590 u30 30),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2053,(R (R Z7656 u30 30) u88 88),Z2053,Z2053⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u87 Z345 87),(R (R Z5120 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1397 91),(R Z6885 u16 16),(R u91 Z1397 91),(R u91 Z1397 91)⟩,(R u43 Z2247 43),Z3378⟩,⟨⟨(R u45 Z631 45),(R Z5797 u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z7251 u92 92),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u113 Z2512 113),Z3680⟩,⟨⟨(R u91 Z970 91),(R Z6286 u16 16),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1879,(R Z7388 u16 16),Z1879,Z1879⟩,(R u56 Z2745 56),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4157 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,(R Z6366 u30 30),Z1003,Z1003⟩,⟨Z1956,Z7438,Z1956,Z1956⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z206 1),(R Z4803 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1220 56),Z6753,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R Z2096 u112 112) u120 120),Z7728,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z390,(R (R Z5157 u14 14) u78 78),Z390,Z390⟩,⟨Z1498,Z7024,Z1498,Z1498⟩,(R u109 Z2321 109),Z3498⟩,⟨⟨Z774,Z6018,Z774,Z774⟩,⟨Z1742,(R Z7302 u16 16),Z1742,Z1742⟩,(R u113 Z2550 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4196 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z6456 u88 88) u92 92),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1988,(R Z7526 u92 92),Z1988,Z1988⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z276,(R (R (R Z5068 u14 14) u78 78) u112 112),Z276,Z276⟩,⟨(R u91 Z1296 91),(R Z6794 u88 88),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2201,(R Z7763 u92 92),Z2201,Z2201⟩,(R Z3235 u64 64)⟩,⟨⟨Z455,(R (R Z5181 u14 14) u78 78),Z455,Z455⟩,⟨Z1554,(R Z7181 u16 16),Z1554,Z1554⟩,(R u109 Z2361 109),Z3557⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6178,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1793 43),(R (R Z7337 u16 16) u88 88),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2605 113),Z3828⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4368 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1093,(R Z6546 u92 92),Z1093,Z1093⟩,⟨Z2034,(R Z7640 u88 88),Z2034,Z2034⟩,Z2979⟩,⟨⟨(R Z323 u23 23),(R (R (R Z5092 u14 14) u22 22) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1341,(R Z6846 u92 92),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z7791 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3324⟩,⟨⟨(R u107 Z551 107),Z5381,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1599 91),(R (R Z7228 u88 88) u92 92),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u49 Z2492 49),Z3619⟩,⟨⟨Z931,(R (R Z6246 u16 16) u88 88),Z931,Z931⟩,⟨Z1858,(R (R Z7359 u16 16) u92 92),Z1858,Z1858⟩,(R u49 Z2688 49),Z3880⟩⟩,⟨⟨⟨Z164,(R (R Z4751 u14 14) u78 78),Z164,Z164⟩,⟨(R u87 Z1185 87),Z6634,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2057 56),(R Z7675 u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3105⟩,⟨⟨Z354,(R (R Z5126 u14 14) u78 78),Z354,Z354⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z6915,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,(R u124 (R u107 Z2271 107) 124),Z3399⟩,⟨⟨(R u109 Z659 109),(R Z5966 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,(R Z7257 u30 30),Z1625,Z1625⟩,(R u113 Z2516 113),Z3688⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z6306,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1884,(R Z7393 u16 16),Z1884,Z1884⟩,Z2769,(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,Z6318,Z992,Z992⟩,⟨Z1889,Z7412,Z1889,Z1889⟩,Z2780⟩,⟨⟨Z180,(R (R Z4758 u14 14) u78 78),Z180,Z180⟩,⟨(R u87 Z1190 87),Z6662,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2063 56),(R Z7690 u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3137 109)⟩,⟨⟨Z363,(R (R Z5142 u14 14) u78 78),Z363,Z363⟩,⟨(R u12 Z1425 12),Z6935,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2309 45),Z3460⟩,⟨⟨Z724,(R Z5982 u88 88),Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7281,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4165 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R Z6402 u88 88),Z1008,Z1008⟩,⟨Z1970,(R Z7447 u92 92),Z1970,Z1970⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z227 65),(R Z4878 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1275 u27 27),(R (R Z6770 u16 16) u30 30),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7737 u30 30) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z402 u88 88),(R (R Z5164 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1513,Z7126,Z1513,Z1513⟩,(R u109 Z2326 109),Z3510⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),Z6102,(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨Z1769,(R Z7314 u16 16),Z1769,Z1769⟩,(R u113 Z2555 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4232,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z6506,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1993,(R Z7578 u92 92),Z1993,Z1993⟩,(R u113 Z2937 113)⟩,⟨⟨Z289,(R (R Z5077 u14 14) u78 78),Z289,Z289⟩,⟨Z1311,(R (R Z6819 u88 88) u92 92),Z1311,Z1311⟩,⟨Z2206,(R Z7774 u30 30),Z2206,Z2206⟩,(R Z3263 u123 123)⟩,⟨⟨Z495,Z5195,Z495,Z495⟩,⟨Z1567,(R Z7186 u16 16),Z1567,Z1567⟩,(R u45 (R u43 Z2395 43) 45),Z3585⟩,⟨⟨Z907,(R Z6198 u30 30),Z907,Z907⟩,⟨(R u107 Z1827 107),(R (R Z7343 u16 16) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,Z3845⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4524,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1130,(R Z6564 u92 92),Z1130,Z1130⟩,⟨Z2046,(R (R Z7647 u88 88) u92 92),Z2046,Z2046⟩,(R u124 Z2987 124)⟩,⟨⟨(R u87 Z332 87),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1352,(R Z6853 u30 30),Z1352,Z1352⟩,(R u107 Z2237 107),Z3351⟩,⟨⟨(R u12 Z579 12),(R (R Z5494 u22 22) u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1606 87),(R Z7236 u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2499 49),Z3637⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z6258 u16 16) u30 30),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1866,(R (R Z7365 u16 16) u30 30),Z1866,Z1866⟩,(R u113 Z2713 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4146 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,Z6334,Z996,Z996⟩,⟨(R u109 Z1924 109),(R (R Z7424 u88 88) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2785⟩,⟨⟨(R Z189 u76 76),(R (R Z4762 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1194 87),Z6690,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,(R Z7699 u30 30),Z2067,Z2067⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z377 u16 16),(R (R Z5148 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1466,(R Z6982 u92 92),Z1466,Z1466⟩,(R u109 Z2313 109),Z3467⟩,⟨⟨(R Z749 u16 16),(R Z5992 u92 92),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 Z1667 128),Z7288,(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R u49 Z2527 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,Z6422,Z1019,Z1019⟩,⟨Z1979,(R Z7456 u30 30),Z1979,Z1979⟩,(R u56 Z2850 56)⟩,⟨⟨Z247,(R (R Z5060 u14 14) u78 78),Z247,Z247⟩,⟨(R u91 Z1281 91),(R Z6777 u16 16),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7752 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z3199 128)⟩,⟨⟨Z406,(R (R Z5170 u14 14) u78 78),Z406,Z406⟩,⟨Z1517,Z7160,Z1517,Z1517⟩,(R u45 Z2330 45),Z3522⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6118,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R (R Z7322 u16 16) u92 92),Z1775,Z1775⟩,Z2574,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4276,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1070 87),Z6526,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2012,(R Z7600 u30 30),Z2012,Z2012⟩,Z2964⟩,⟨⟨(R Z297 u78 78),(R (R Z5081 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,(R Z6829 u92 92),Z1321,Z1321⟩,⟨(R u43 Z2217 43),(R Z7779 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5287 u112 112),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1571 u78 78),(R Z7193 u30 30),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R Z2456 u64 64),Z3606⟩,⟨⟨Z922,Z6218,Z922,Z922⟩,⟨Z1837,(R Z7351 u16 16),Z1837,Z1837⟩,(R u124 Z2663 124),Z3866⟩⟩,⟨⟨⟨Z139,(R Z4572 u112 112),Z139,Z139⟩,⟨Z1140,(R Z6582 u30 30),Z1140,Z1140⟩,⟨Z2050,(R (R Z7653 u30 30) u88 88),Z2050,Z2050⟩,Z2997⟩,⟨⟨(R u87 Z336 87),(R (R Z5117 u14 14) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1356 u92 92),Z6870,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u43 Z2243 43),Z3372⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5789,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u87 Z1612 87),Z7246,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2508 113),Z3671⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z6274 u16 16),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1875,(R Z7384 u16 16),Z1875,Z1875⟩,(R u113 Z2720 113),(R Z3992 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4153 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z6350,Z1000,Z1000⟩,⟨Z1939,(R Z7434 u92 92),Z1939,Z1939⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z193 u76 76),Z4775,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6732 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2079,Z7723,Z2079,Z2079⟩,Z3153⟩,⟨⟨Z384,(R (R (R Z5152 u14 14) u78 78) u112 112),Z384,Z384⟩,⟨Z1492,(R Z7004 u30 30),Z1492,Z1492⟩,(R u109 Z2317 109),Z3493⟩,⟨⟨Z758,Z6008,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7298 u16 16) u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2531 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4186 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z6438,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1984,Z7477,Z1984,Z1984⟩,(R u56 Z2859 56)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z5065 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1290,(R Z6784 u30 30),Z1290,Z1290⟩,⟨Z2177,(R Z7759 u92 92),Z2177,Z2177⟩,Z3211⟩,⟨⟨(R u65 Z440 65),(R (R Z5176 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1549,(R Z7177 u16 16),Z1549,Z1549⟩,(R u45 Z2335 45),Z3546⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6158,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1782,Z1782⟩,(R u49 Z2588 49),Z3823⟩⟩,⟨⟨⟨Z88,(R Z4340 u22 22),Z88,Z88⟩,⟨Z1077,(R Z6538 u92 92),Z1077,Z1077⟩,⟨Z2021,(R (R Z7634 u30 30) u88 88),Z2021,Z2021⟩,(R u124 Z2973 124)⟩,⟨⟨Z309,(R (R Z5087 u14 14) u78 78),Z309,Z309⟩,⟨Z1338,(R Z6840 u92 92),Z1338,Z1338⟩,⟨(R u43 Z2223 43),(R Z7785 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3320⟩,⟨⟨Z512,Z5363,Z512,Z512⟩,⟨Z1582,(R Z7217 u92 92),Z1582,Z1582⟩,(R (R Z2460 u16 16) u64 64),Z3616⟩,⟨⟨Z927,(R Z6238 u16 16),Z927,Z927⟩,⟨Z1851,(R (R Z7356 u16 16) u92 92),Z1851,Z1851⟩,(R Z2677 u120 120),Z3875⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4644,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1144 u88 88),(R Z6594 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,(R (R Z7657 u30 30) u88 88),Z2054,Z2054⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u87 Z346 87),(R (R Z5121 u14 14) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1398 91),(R Z6901 u16 16),(R u91 Z1398 91),(R u91 Z1398 91)⟩,(R u43 (R u12 Z2249 12) 43),Z3380⟩,⟨⟨(R u45 Z633 45),(R Z5818 u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z7253 u92 92),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u113 Z2513 113),Z3682⟩,⟨⟨(R u91 Z971 91),Z6294,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1880,(R Z7389 u16 16),Z1880,Z1880⟩,(R u56 Z2748 56),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4158 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z6370,Z1004,Z1004⟩,⟨Z1959,Z7440,Z1959,Z1959⟩,(R u87 Z2832 87)⟩,⟨⟨(R u1 Z213 1),(R Z4805 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u56 Z1221 56),(R Z6754 u92 92),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2098 u120 120),Z7730,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z392,(R (R Z5158 u14 14) u78 78),Z392,Z392⟩,⟨Z1499,(R (R Z7056 u16 16) u88 88),Z1499,Z1499⟩,(R u109 Z2322 109),Z3500⟩,⟨⟨Z775,Z6022,Z775,Z775⟩,⟨Z1754,(R Z7303 u16 16),Z1754,Z1754⟩,(R u113 Z2551 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4212,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z6458 u30 30) u88 88),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1989,(R Z7534 u30 30),Z1989,Z1989⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z277,(R (R Z5071 u14 14) u78 78),Z277,Z277⟩,⟨Z1305,(R Z6796 u92 92),Z1305,Z1305⟩,⟨Z2202,(R Z7764 u92 92),Z2202,Z2202⟩,(R Z3236 u64 64)⟩,⟨⟨Z459,(R (R Z5182 u14 14) u78 78),Z459,Z459⟩,⟨Z1556,(R Z7182 u16 16),Z1556,Z1556⟩,(R u109 Z2363 109),Z3559⟩,⟨⟨Z883,Z6182,Z883,Z883⟩,⟨(R u43 Z1801 43),(R (R Z7338 u16 16) u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2613 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,(R Z6550 u92 92),Z1126,Z1126⟩,⟨Z2035,(R Z7641 u88 88),Z2035,Z2035⟩,(R u124 Z2983 124)⟩,⟨⟨Z328,(R (R (R Z5093 u14 14) u22 22) u78 78),Z328,Z328⟩,⟨Z1342,(R Z6849 u30 30),Z1342,Z1342⟩,⟨(R u107 Z2230 107),Z7833,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3325⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5433 u22 22),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u87 Z1600 87),(R (R Z7229 u30 30) u88 88),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2493 49),Z3620⟩,⟨⟨Z932,(R (R Z6248 u16 16) u88 88),Z932,Z932⟩,⟨Z1859,(R (R Z7360 u16 16) u92 92),Z1859,Z1859⟩,(R u49 Z2694 49),Z3881⟩⟩,⟨⟨⟨Z173,(R (R Z4752 u14 14) u78 78),Z173,Z173⟩,⟨(R u87 Z1186 87),Z6638,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(R Z7678 u88 88),Z2058,Z2058⟩,(R u45 Z3108 45)⟩,⟨⟨Z356,(R (R Z5138 u14 14) u78 78),Z356,Z356⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R Z6920 u16 16) u88 88),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,(R u124 (R u107 Z2276 107) 124),Z3432⟩,⟨⟨(R u109 Z660 109),Z5970,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R Z7259 u30 30),Z1630,Z1630⟩,(R u113 Z2517 113),Z3707⟩,⟨⟨(R u91 Z982 91),Z6308,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1885,(R Z7399 u88 88),Z1885,Z1885⟩,Z2770,(R (R Z4126 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z993,Z6322,Z993,Z993⟩,⟨Z1890,(R Z7413 u92 92),Z1890,Z1890⟩,(R Z2781 u120 120)⟩,⟨⟨Z183,(R (R Z4759 u14 14) u78 78),Z183,Z183⟩,⟨(R u87 Z1191 87),Z6674,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,(R Z7693 u92 92),Z2064,Z2064⟩,(R u109 Z3139 109)⟩,⟨⟨Z365,(R (R (R Z5143 u14 14) u78 78) u112 112),Z365,Z365⟩,⟨(R u12 Z1427 12),Z6944,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u45 Z2310 45),Z3462⟩,⟨⟨(R Z746 u16 16),(R Z5984 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,Z7283,Z1654,Z1654⟩,(R u49 Z2524 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4166 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z6406,Z1009,Z1009⟩,⟨Z1972,(R Z7448 u92 92),Z1972,Z1972⟩,(R u56 Z2844 56)⟩,⟨⟨(R u65 Z231 65),(R Z4884 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1276 u27 27),(R Z6772 u16 16),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7738 u30 30) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z403 u88 88),(R (R Z5165 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1514,(R Z7140 u30 30),Z1514,Z1514⟩,(R u109 Z2327 109),Z3517⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z6106 u16 16),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨Z1770,(R Z7316 u16 16),Z1770,Z1770⟩,(R u113 Z2556 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4246,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z6510,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1994,Z7586,Z1994,Z1994⟩,(R Z2942 u123 123)⟩,⟨⟨Z292,(R (R Z5078 u14 14) u78 78),Z292,Z292⟩,⟨Z1315,(R (R Z6820 u30 30) u88 88),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R Z7776 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z505,Z5198,Z505,Z505⟩,⟨(R Z1568 u78 78),(R Z7190 u88 88),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u109 (R u107 Z2419 107) 109),Z3589⟩,⟨⟨(R Z908 u22 22),Z6202,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1828 107),(R (R Z7344 u16 16) u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2647 56),Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R Z6570 u30 30),Z1131,Z1131⟩,⟨Z2047,(R (R Z7648 u88 88) u92 92),Z2047,Z2047⟩,(R u124 Z2988 124)⟩,⟨⟨Z333,(R (R (R Z5100 u14 14) u22 22) u78 78),Z333,Z333⟩,⟨Z1353,Z6857,Z1353,Z1353⟩,(R u107 Z2239 107),Z3352⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5632,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z7238 u92 92),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u49 Z2505 49),Z3639⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z6260 u16 16) u30 30),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1869,(R (R Z7366 u16 16) u30 30),Z1869,Z1869⟩,(R u113 Z2714 113),(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4148 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z6338,Z997,Z997⟩,⟨(R u109 Z1925 109),(R (R Z7425 u30 30) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2787⟩,⟨⟨Z190,(R (R (R Z4763 u14 14) u78 78) u112 112),Z190,Z190⟩,⟨(R (R u87 Z1195 87) u88 88),Z6702,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2068 56),(R Z7702 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z378 u16 16),(R (R Z5149 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1477,Z6990,Z1477,Z1477⟩,(R u109 Z2314 109),Z3488⟩,⟨⟨Z751,(R Z5994 u30 30),Z751,Z751⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z7295 u16 16) u88 88),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u49 Z2528 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z6426,Z1025,Z1025⟩,⟨Z1981,(R Z7457 u30 30),Z1981,Z1981⟩,(R u56 Z2852 56)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5062 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u91 Z1283 91),Z6779,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2155,(R Z7754 u92 92),Z2155,Z2155⟩,(R u128 Z3200 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z5171 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R Z7173 u16 16),Z1518,Z1518⟩,(R u45 Z2331 45),Z3524⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6126,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R (R Z7323 u16 16) u30 30),Z1778,Z1778⟩,Z2575,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4280,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),Z6528,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2017,(R Z7601 u30 30),Z2017,Z2017⟩,Z2965⟩,⟨⟨(R Z298 u78 78),(R (R Z5082 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,Z6833,Z1322,Z1322⟩,⟨(R u43 Z2218 43),(R Z7782 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3317⟩,⟨⟨(R Z509 u76 76),(R Z5321 u22 22),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1572,Z7196,Z1572,Z1572⟩,(R Z2457 u16 16),Z3613⟩,⟨⟨Z923,Z6222,Z923,Z923⟩,⟨Z1841,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1841,Z1841⟩,(R u124 Z2668 124),Z3868⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨Z1141,(R Z6586 u30 30),Z1141,Z1141⟩,⟨Z2051,(R (R Z7654 u30 30) u88 88),Z2051,Z2051⟩,(R u43 Z3011 43)⟩,⟨⟨(R u87 Z340 87),(R (R Z5118 u14 14) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1357 u92 92),Z6871,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u43 Z2244 43),Z3373⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5791 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u87 Z1613 87),(R (R Z7248 u30 30) u92 92),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2509 113),Z3672⟩,⟨⟨(R u87 Z968 87),(R Z6278 u16 16),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1876,(R Z7385 u16 16),Z1876,Z1876⟩,Z2731,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4155 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,Z6358,Z1001,Z1001⟩,⟨Z1943,(R Z7435 u30 30),Z1943,Z1943⟩,(R u87 Z2829 87)⟩,⟨⟨(R u1 Z195 1),Z4789,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z6742,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2082,Z7724,Z2082,Z2082⟩,Z3158⟩,⟨⟨Z386,(R (R Z5155 u14 14) u78 78),Z386,Z386⟩,⟨Z1493,(R Z7005 u30 30),Z1493,Z1493⟩,(R u109 Z2319 109),Z3495⟩,⟨⟨Z772,Z6010,Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7299 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2532 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4188 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z6442,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1985,(R (R Z7502 u88 88) u92 92),Z1985,Z1985⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5066 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u91 Z1292 91),Z6787,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2178,(R Z7760 u92 92),Z2178,Z2178⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5177 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1550,(R (R Z7178 u16 16) u92 92),Z1550,Z1550⟩,(R u45 Z2337 45),Z3553⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6170 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R (R Z7335 u16 16) u88 88),Z1784,Z1784⟩,(R u113 Z2602 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4344 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1082 87),(R Z6540 u92 92),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2025,(R Z7638 u88 88),Z2025,Z2025⟩,(R u124 Z2975 124)⟩,⟨⟨Z315,(R (R (R Z5089 u14 14) u22 22) u78 78),Z315,Z315⟩,⟨Z1339,(R Z6842 u92 92),Z1339,Z1339⟩,⟨(R u43 Z2224 43),(R Z7787 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3321⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z5373,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1588,Z7225,Z1588,Z1588⟩,(R u49 Z2490 49),Z3617⟩,⟨⟨Z928,(R Z6240 u16 16),Z928,Z928⟩,⟨Z1853,(R (R Z7357 u16 16) u92 92),Z1853,Z1853⟩,Z2681,Z3876⟩⟩,⟨⟨⟨Z160,Z4648,Z160,Z160⟩,⟨(R Z1145 u88 88),Z6614,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2055 56),(R Z7673 u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z348,(R (R (R Z5122 u14 14) u78 78) u112 112),Z348,Z348⟩,⟨(R u91 Z1400 91),Z6906,(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u43 (R u12 Z2251 12) 43),Z3382⟩,⟨⟨(R u45 Z634 45),(R Z5831 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1617 91),(R Z7254 u92 92),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u113 Z2514 113),Z3684⟩,⟨⟨Z972,Z6298,Z972,Z972⟩,⟨Z1882,(R Z7390 u16 16),Z1882,Z1882⟩,(R Z2759 u22 22),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4159 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z6386,Z1005,Z1005⟩,⟨Z1962,Z7441,Z1962,Z1962⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z221 65),Z4859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1222 u22 22) u23 23),Z6758,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z7733 u30 30) u92 92),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z394,(R (R Z5159 u14 14) u78 78),Z394,Z394⟩,⟨Z1503,(R (R Z7059 u16 16) u30 30),Z1503,Z1503⟩,(R u109 Z2323 109),Z3501⟩,⟨⟨Z776,(R Z6038 u16 16),Z776,Z776⟩,⟨Z1755,(R Z7305 u16 16),Z1755,Z1755⟩,(R u113 Z2552 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4216,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z6494 u92 92),Z1042,Z1042⟩,⟨Z1990,(R Z7535 u30 30),Z1990,Z1990⟩,(R u49 Z2902 49)⟩,⟨⟨Z283,(R (R Z5072 u14 14) u78 78),Z283,Z283⟩,⟨Z1307,Z6800,Z1307,Z1307⟩,⟨Z2203,(R Z7770 u30 30),Z2203,Z2203⟩,(R u128 Z3239 128)⟩,⟨⟨(R u12 Z463 12),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1558,(R Z7183 u16 16),Z1558,Z1558⟩,(R u45 (R u43 Z2383 43) 45),Z3581⟩,⟨⟨(R Z904 u22 22),(R Z6186 u88 88),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1815 107),(R (R Z7339 u16 16) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z6554 u92 92),Z1127,Z1127⟩,⟨Z2041,(R (R (R Z7643 u30 30) u88 88) u92 92),Z2041,Z2041⟩,(R u124 Z2984 124)⟩,⟨⟨(R u87 Z329 87),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1343,(R Z6850 u30 30),Z1343,Z1343⟩,⟨(R u107 Z2232 107),Z7834,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨(R u107 Z556 107),(R Z5456 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1601,(R Z7233 u88 88),Z1601,Z1601⟩,(R u49 Z2495 49),Z3632⟩,⟨⟨Z933,(R Z6250 u16 16),Z933,Z933⟩,⟨Z1862,(R (R Z7362 u16 16) u30 30),Z1862,Z1862⟩,(R u49 Z2700 49),Z3882⟩⟩,⟨⟨⟨Z174,(R (R (R Z4753 u14 14) u22 22) u78 78),Z174,Z174⟩,⟨(R u87 Z1187 87),Z6642,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),(R Z7679 u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u45 Z3115 45)⟩,⟨⟨Z357,(R (R Z5139 u14 14) u78 78),Z357,Z357⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R Z6922 u16 16) u92 92),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,(R u45 Z2299 45),Z3433⟩,⟨⟨(R u109 Z663 109),Z5972,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7261 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2518 113),Z3708⟩,⟨⟨Z989,(R Z6310 u92 92),Z989,Z989⟩,⟨Z1886,Z7400,Z1886,Z1886⟩,Z2777,(R (R Z4128 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24863 ok24863)
