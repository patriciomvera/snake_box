import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s16080 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 104463000387596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16980123837) (lf 16040927463) (lf 123158389325852)) (node (lf 94567463469188) (lf 7181295691) (lf 1080995317913796814) (lf 954855490180513816)) (node (lf 1946378259) (lf 729159) (lf 2056427) (lf 16107421726)) (node (lf 130303739076749) (lf 6510321693) (lf 3375445) (lf 136353669906516))) (node (node (node (lf 9463472261) (lf 134149948997646) (lf 9463472261) (lf 9463472261)) (lf 106115490054304) (lf 128108608430249) (lf 12886278179)) (node (lf 1006739465) (lf 100949364644900102929465358) (lf 16577880243) (lf 1135012669415194648)) (node (lf 10551960982613777399830) (lf 1630359) (lf 14093884494345342271550) (lf 15033761888)) (node (lf 16308920467) (lf 1827023) (lf 3539297) (lf 1144024269400817736))) (node (node (node (lf 11208351879) (lf 107764756545596) (lf 11208351879) (lf 11208351879)) (lf 8412670170696942895236) (lf 16846266603) (lf 1966147)) (node (lf 46731190542357) (lf 5436465225) (lf 16443547861) (lf 14227767324)) (node (lf 123156108132504) (lf 14564368537) (lf 3391773) (lf 1573036)) (node (lf 1098981675118133396) (lf 1013431976714698912) (lf 3449251) (lf 9298113886230101524552))) (node (node (lf 900803497552822404) (lf 128107132035271) (lf 139104396091565) (lf 113262784528460)) (node (lf 1253401) (lf 1745107) (lf 13872496543863466033208) (lf 1008898686111711262)) (node (lf 92370185240710) (lf 104576584825608356753915930) (lf 3350935) (lf 1966272)) (node (lf 16845889707) (lf 7047258181) (lf 13087473688) (lf 104462731952136)))) (node (node (node (node (lf 1335429) (lf 114358605185036) (lf 1335429) (lf 1335429)) (lf 8523341855) (lf 16577847527) (lf 10603487262)) (node (lf 1171471) (lf 1053955576127045770) (lf 132507192107241) (lf 1144006674530418712)) (node (lf 1269907) (lf 974931) (lf 14020088513050675347548) (lf 900825489194156062)) (node (lf 8707709974640019669132) (lf 8389369933) (lf 3539285) (lf 136354475212896))) (node (node (node (lf 10000375941) (lf 855774099891798052) (lf 10000375941) (lf 10000375941)) (lf 1663171) (lf 136904835899561) (lf 13087637580)) (node (lf 5435940873) (lf 131405532717199) (lf 68727597867093) (lf 105563719712796)) (node (lf 88521357615247) (lf 5973385289) (lf 1148555359906676926) (lf 17047027838)) (node (lf 12013838485) (lf 12986944728738600517712) (lf 3309923) (lf 139650862661708))) (node (node (lf 1122313) (lf 13893181639) (lf 16040943819) (lf 17047249022)) (node (lf 14295441557) (lf 6510223437) (lf 8523800691) (lf 16912449564)) (node (lf 417827) (lf 16711885001) (lf 3359007) (lf 14228488276)) (node (lf 12953526441) (lf 1925349) (lf 3391869) (lf 14161084424))) (node (node (lf 1138699) (lf 128106595131529) (lf 1957999) (lf 139651063988300)) (node (lf 10330573028832560988168) (lf 1744981) (lf 9187586568371679461560) (lf 11544018974)) (node (lf 128105521160329) (lf 2056413) (lf 3342661) (lf 116561655005256)) (node (lf 1126004373065121946) (lf 6778560549) (lf 131954482806808) (lf 7674485122781442850828)))) (node (node (node (node (lf 1597575) (lf 936836692953399310) (lf 1597575) (lf 1597575)) (lf 17114325151) (lf 15503777959) (lf 900827138461597726)) (node (lf 5301854223) (lf 100344237589254090412032012) (lf 132507124990184) (lf 12886147096)) (node (lf 10478020865789331144716) (lf 974871) (lf 1139548161054572732) (lf 1116998271308333086)) (node (lf 909351) (lf 16980386013) (lf 3391835) (lf 16913399932))) (node (node (node (lf 13221666949) (lf 936856485370658884) (lf 13221666949) (lf 13221666949)) (lf 97926681079912863791333380) (lf 132506789159081) (lf 1597632)) (node (lf 663565) (lf 8781650092566125297806) (lf 16712114419) (lf 123156577386524)) (node (lf 8191210140627843104918) (lf 8120967257) (lf 3326211) (lf 136352328122488)) (node (lf 12416491669) (lf 1585320401457315920) (lf 3285391) (lf 1135023667215827028))) (node (node (lf 92919001325703) (lf 13893165191) (lf 1941613) (lf 123158390112352)) (node (lf 2080579607) (lf 132506252353743) (lf 16712130791) (lf 116561118134300)) (node (lf 1466531) (lf 761931) (lf 3490079) (lf 16912842876)) (node (lf 16711622825) (lf 1990887) (lf 3383707) (lf 7674476113383164837896))) (node (node (lf 13624254603) (lf 7969930299079227113608) (lf 140203907735787) (lf 1144037463741677664)) (node (lf 101715631349897) (lf 102762974726248130400632852) (lf 8523849851) (lf 1135001674701570078)) (node (lf 1044936279962468488) (lf 2056395) (lf 3375437) (lf 15033172044)) (node (lf 21207416893) (lf 15638241445) (lf 13087637532) (lf 7674512144379207122956)))) (node (node (node (node (lf 1597587) (lf 7674701296663068655630) (lf 1597587) (lf 1597587)) (lf 106115624304824) (lf 136905372803303) (lf 1134996726899245086)) (node (lf 927828394254614662) (lf 100344827939109294114897932) (lf 7852679219) (lf 138548666662936)) (node (lf 10478164998020038557708) (lf 2023641) (lf 2089087) (lf 9371900839435329765406)) (node (lf 1466419) (lf 778319) (lf 3440993) (lf 139654889193596))) (node (node (node (lf 9597689991) (lf 16375873652) (lf 9597689991) (lf 9597689991)) (lf 125908377182341) (lf 9150634525732254580904) (lf 14228676692)) (node (lf 12013707411) (lf 44535523156041) (lf 16712114405) (lf 139649252048924)) (node (lf 123705863954585) (lf 8120901657) (lf 3375385) (lf 136350717116492)) (node (lf 16443023509) (lf 123709622460577) (lf 3252619) (lf 1135043458425127032))) (node (node (lf 110511187370117) (lf 99135754527527676485877828) (lf 132507057873069) (lf 139651064529022)) (node (lf 10268893319) (lf 131956429430990) (lf 2039929) (lf 1144024264971190300)) (node (lf 125905692598437) (lf 679963) (lf 3162419) (lf 1572940)) (node (lf 136901614182553) (lf 1990851) (lf 3506559) (lf 936836692550746120))) (node (node (lf 7453250302387237781643) (lf 8560262142083443753096) (lf 140203907735759) (lf 86871619387416)) (node (lf 7969822190145161576596) (lf 9003002018649834406036) (lf 17114816755) (lf 10603823134)) (node (lf 1053936882281627786) (lf 1810525) (lf 3408207) (lf 123159127523406)) (node (lf 1548461) (lf 16443547845) (lf 109964249595932) (lf 9002749775282748817420))))) (node (node (node (node (node (lf 1106053) (lf 7674728317161321299980) (lf 1106053) (lf 1106053)) (lf 139101174472877) (lf 16577798375) (lf 16107724828)) (node (lf 9463480452) (lf 5302214667) (lf 1144046262788374734) (lf 1008898685709058072)) (node (lf 1946378251) (lf 974937) (lf 2072701) (lf 136350046027806)) (node (lf 846771849111306380) (lf 6241820749) (lf 3391829) (lf 138552693194836))) (node (node (node (lf 10000343173) (lf 10738630676) (lf 10000343173) (lf 10000343173)) (lf 565315) (lf 136905372803301) (lf 12886278211)) (node (lf 122893) (lf 100949364644900102929432590) (lf 9224480056519836713138) (lf 1144019868669952024)) (node (lf 10551960982613777399822) (lf 2023575) (lf 115457101795695841518534718) (lf 1966248)) (node (lf 12416606373) (lf 2089183) (lf 3162467) (lf 113262583201868))) (node (node (node (lf 13355835527) (lf 7674728344649111994430) (lf 13355835527) (lf 13355835527)) (lf 1026937276495052932) (lf 15906726091) (lf 1966275)) (node (lf 10268876947) (lf 6510223439) (lf 9298276040563618513108) (lf 15033171996)) (node (lf 123158188531870) (lf 15101272265) (lf 3440925) (lf 13423181896)) (node (lf 1098981675520786580) (lf 1013431976446263456) (lf 3506553) (lf 9371900862525073948744))) (node (node (lf 900812293645844612) (lf 114912455614601) (lf 139104127590573) (lf 116561319460940)) (node (lf 31337759285257) (lf 1728707) (lf 1121531563521933528) (lf 131952670916638)) (node (lf 126455112851618) (lf 1827037) (lf 3547567) (lf 16644571256)) (node (lf 855787295240175770) (lf 7852630117) (lf 900827138058944536) (lf 9002947931467330224136)))) (node (node (node (node (lf 1597573) (lf 134149814779916) (lf 1597573) (lf 1597573)) (lf 12953575583) (lf 16040911047) (lf 10940039198)) (node (lf 253967) (lf 59928551710789) (lf 132507192107217) (lf 11543969816)) (node (lf 1269899) (lf 778263) (lf 14020088513050675216444) (lf 105563720089630)) (node (lf 1062952877763625100) (lf 6241755165) (lf 3359063) (lf 138553498501216))) (node (node (node (lf 11074117765) (lf 1071947981517602854) (lf 11074117765) (lf 11074117765)) (lf 1613893) (lf 128108474212521) (lf 1572899)) (node (lf 663567) (lf 131405532684431) (lf 68727329300565) (lf 1376284)) (node (lf 88521357582479) (lf 8120901717) (lf 9408965512754617893054) (lf 109964049055816)) (node (lf 16443138213) (lf 12986944728738600517712) (lf 3211625) (lf 954876383585796174))) (node (node (lf 1677795335) (lf 15503794375) (lf 16040943787) (lf 109964250579016)) (node (lf 14295408773) (lf 6510223433) (lf 8523800679) (lf 17046683676)) (node (lf 1351843) (lf 14564270233) (lf 3408159) (lf 15033794656)) (node (lf 12953526425) (lf 1990885) (lf 3416479) (lf 14161117196))) (node (node (lf 9597722763) (lf 128107132035209) (lf 8523735147) (lf 131955624009812)) (node (lf 84122774184073) (lf 64327135043605) (lf 1121531562716496056) (lf 94568603811870)) (node (lf 828755251310133384) (lf 1810587) (lf 3375433) (lf 123158724870216)) (node (lf 1126003272882405530) (lf 15906709733) (lf 1135014318682636312) (lf 8781289767206029213708)))) (node (node (node (node (lf 1204363) (lf 1071944681774759950) (lf 1204363) (lf 1204363)) (lf 139650863194270) (lf 1908841) (lf 107212987531294)) (node (lf 113810124955787) (lf 100344827885064449117683724) (lf 132507124990160) (lf 116558433779736)) (node (lf 10478164980977407000588) (lf 103367511432038938879508502) (lf 1139548160517701820) (lf 1135012669817847838)) (node (lf 516111) (lf 16980353237) (lf 3318163) (lf 17047617662))) (node (node (node (lf 13221798021) (lf 13154648132) (lf 13221798021) (lf 13221798021)) (lf 97926681115941660810297348) (lf 136904835670185) (lf 13423370312)) (node (lf 663561) (lf 8781650092566125265038) (lf 16443662549) (lf 16107503644)) (node (lf 8191210140627843104910) (lf 6510288921) (lf 3375377) (lf 138551351378044)) (node (lf 16443187365) (lf 123709890961617) (lf 3482023) (lf 1144030866470584404))) (node (node (lf 110511187370119) (lf 8486430125394151096454) (lf 1639378441399517284) (lf 16107724992)) (node (lf 2080563207) (lf 132506252353737) (lf 17114783987) (lf 136352327729180)) (node (lf 160535408844834) (lf 1007709) (lf 3522847) (lf 17047060606)) (node (lf 16711622809) (lf 1892547) (lf 3408255) (lf 76974940848136))) (node (node (lf 11476787339) (lf 8560226109437932765320) (lf 132507192090831) (lf 139654084452478)) (node (lf 119307817394313) (lf 134704470204565) (lf 17114833147) (lf 1144008873956327454)) (node (lf 1044936279962452104) (lf 1663131) (lf 3391821) (lf 1966156)) (node (lf 1581245) (lf 16443613413) (lf 1335324) (lf 81373255860236)))) (node (node (node (node (lf 7158066364012550996100) (lf 7674728318260832927758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 869299194305118368) (lf 132506789404873) (lf 1135014319085289502)) (node (lf 113259295359110) (lf 1695823) (lf 111830139851395719213236274) (lf 139648178307096)) (node (lf 1302559) (lf 1777815) (lf 14093884496544902529118) (lf 1409192)) (node (lf 168228701880338) (lf 1040479) (lf 3473761) (lf 954873085050912840))) (node (node (node (lf 10134560903) (lf 114360215797796) (lf 10134560903) (lf 10134560903)) (lf 1026937276696404162) (lf 7449976939) (lf 15033983072)) (node (lf 7748434236364146507923) (lf 53331750412365) (lf 16712114389) (lf 1409052)) (node (lf 123708011454623) (lf 15101272277) (lf 3408153) (lf 138549740404812)) (node (lf 846777896962130068) (lf 1013431976714764496) (lf 3375481) (lf 1144050657679884408))) (node (node (lf 110512261111941) (lf 99135164195684672269221896) (lf 139104127639725) (lf 109964249628744)) (node (lf 10671546515) (lf 131956429430984) (lf 66528440393785) (lf 139646433067036)) (node (lf 11611185285) (lf 1007691) (lf 3309881) (lf 13825998926)) (node (lf 1116998273120665752) (lf 1990819) (lf 3539327) (lf 10738532360))) (node (node (lf 1155085) (lf 1663051) (lf 140203773485263) (lf 11275534360)) (node (lf 7969822186296669536392) (lf 9002984002601856041108) (lf 17114816747) (lf 113260301500446)) (node (lf 95119232770189) (lf 6510321749) (lf 3440975) (lf 16107814990)) (node (lf 2072765) (lf 15369543845) (lf 13086851100) (lf 93467883945996))))) (node (node (node (node (node (lf 1138821) (lf 107761535320076) (lf 1138821) (lf 1138821)) (lf 16980091053) (lf 15638257863) (lf 138551552344092)) (node (lf 11543879818) (lf 15772278987) (lf 1144046262788341966) (lf 1116985076766146584)) (node (lf 10671579283) (lf 729111) (lf 68727732019261) (lf 138549069316126)) (node (lf 1062952877763674276) (lf 8389369941) (lf 3424597) (lf 139652204838996))) (node (node (node (lf 11074084997) (lf 104463537258516) (lf 11074084997) (lf 11074084997)) (lf 1614019) (lf 132506789388489) (lf 109964250382408)) (node (lf 5435940877) (lf 100949364644899552838074382) (lf 2007157) (lf 92369580179484)) (node (lf 10551960982613777367054) (lf 9076798002143725928598) (lf 1148555360443678942) (lf 16644374648)) (node (lf 12416606357) (lf 1826975) (lf 3195235) (lf 136352327729228))) (node (node (node (lf 11208417415) (lf 130855843250256) (lf 11208417415) (lf 11208417415)) (lf 1630279) (lf 15906726059) (lf 16644595832)) (node (lf 14295408787) (lf 53331750395977) (lf 2023543) (lf 1966108)) (node (lf 123158188531864) (lf 16711950553) (lf 3473693) (lf 1409100)) (node (lf 1515577) (lf 106994141370981130044981282) (lf 3187075) (lf 9371900865823608832078))) (node (node (lf 900812294652502150) (lf 128107132035269) (lf 1135039063399416036) (lf 123158389325900)) (node (lf 10330573011789929414664) (lf 1990867) (lf 1121531563521933496) (lf 1116985077168799774)) (node (lf 126455045701766) (lf 1810643) (lf 3227973) (lf 16913006716)) (node (lf 1126004373065187498) (lf 7852564549) (lf 107212584878104) (lf 114358336749576)))) (node (node (node (node (lf 1138823) (lf 81373390077966) (lf 1138823) (lf 1138823)) (lf 17114341567) (lf 16040911015) (lf 10603749406)) (node (lf 5301854223) (lf 59928551661581) (lf 132507192074449) (lf 954857689203769368)) (node (lf 33537051025429) (lf 974919) (lf 14020088513050138345532) (lf 927847086958428190)) (node (lf 352271) (lf 8389369885) (lf 3424599) (lf 139653010145376))) (node (node (node (lf 13221601413) (lf 855787294031331388) (lf 13221601413) (lf 13221601413)) (lf 46734412161093) (lf 136905372803273) (lf 1573027)) (node (lf 106505) (lf 8781650092566125297862) (lf 13724936103172250681444) (lf 109962437656604)) (node (lf 105014166282383) (lf 5973385241) (lf 3252619) (lf 12886278220)) (node (lf 16443138197) (lf 1585320401457348696) (lf 3178861) (lf 1144027567935701070))) (node (node (lf 1677795333) (lf 13490512007) (lf 15772246187) (lf 13087801420)) (node (lf 954846693886673028) (lf 123709085573321) (lf 16712130803) (lf 109964048269340)) (node (lf 1368227) (lf 16711884953) (lf 3440927) (lf 1966252)) (node (lf 16711688377) (lf 1876163) (lf 3441021) (lf 5239505895649074839560))) (node (node (lf 10403029131) (lf 128107668906121) (lf 8523735143) (lf 1144030866671910996)) (node (lf 88520954929289) (lf 102762974726248130400632900) (lf 1121530463204868280) (lf 927836091842150430)) (node (lf 1044936279962468516) (lf 1827019) (lf 3408201) (lf 16107765832)) (node (lf 1126004372394033306) (lf 16443580645) (lf 1144021517937393688) (lf 78074720927756)))) (node (node (node (node (lf 1335435) (lf 10738581518) (lf 1335435) (lf 1335435)) (lf 106115691389089) (lf 66527500755017) (lf 954870333990141982)) (node (lf 113810124955783) (lf 100344827939109294114947084) (lf 132507124957392) (lf 16107372568)) (node (lf 10478164998020038606868) (lf 1777875) (lf 9335178535360133824700) (lf 7822320294045380313118)) (node (lf 909375) (lf 138553499295956) (lf 3375457) (lf 138555109113976))) (node (node (node (lf 7231862348606289805445) (lf 1062963872007028816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125908377215173) (lf 9150666052579048063176) (lf 1597516)) (node (lf 1225023080049508360) (lf 8781650092016033906830) (lf 139104933028053) (lf 136350717116444)) (node (lf 8191210140077751713934) (lf 8120901705) (lf 3457297) (lf 139650863005822)) (node (lf 16443187349) (lf 123709890961569) (lf 3391859) (lf 1144037463540351072))) (node (node (lf 110512261111943) (lf 1646665) (lf 1639370194860933196) (lf 138551552901244)) (node (lf 10268893331) (lf 123159329751240) (lf 17114783975) (lf 138551351017500)) (node (lf 1315106069256880132) (lf 761883) (lf 3227941) (lf 1008922876307046484)) (node (lf 136902151184553) (lf 1990891) (lf 3441023) (lf 720654014831771656))) (node (node (lf 13624270987) (lf 8560262138234951729288) (lf 140203907735783) (lf 1144052856904466556)) (node (lf 119309428007049) (lf 9003002018649834406084) (lf 16980599019) (lf 12886196254)) (node (lf 11611234443) (lf 2056347) (lf 3457357) (lf 17046683724)) (node (lf 12953559213) (lf 15906676933) (lf 1597468) (lf 936836692819181580)))) (node (node (node (node (lf 4630683653) (lf 107761669537806) (lf 4630683653) (lf 4630683653)) (lf 106115624304800) (lf 132506789404841) (lf 1144021518340046878)) (node (lf 113260302033034) (lf 100949364644900102929465414) (lf 16577896691) (lf 105563317436440)) (node (lf 34636696870935) (lf 2023635) (lf 14093884496544902398014) (lf 1573032)) (node (lf 1466515) (lf 778271) (lf 3490145) (lf 1117002671636545608))) (node (node (node (lf 11208302727) (lf 114361155321906) (lf 11208302727) (lf 11208302727)) (lf 954873085387358340) (lf 7449960523) (lf 1966115)) (node (lf 1220629) (lf 5436465229) (lf 16980549861) (lf 1572892)) (node (lf 123708011454617) (lf 14564368585) (lf 3424537) (lf 131956429095008)) (node (lf 1098981675520901284) (lf 8302034753247350751392) (lf 3408249) (lf 1144052856703139964))) (node (node (lf 110512261243017) (lf 99135754527527676485877768) (lf 139104396091621) (lf 927851487487967304)) (node (lf 10671546503) (lf 696403) (lf 66528440295481) (lf 11275583518)) (node (lf 15369347237) (lf 614427) (lf 3244349) (lf 14228652116)) (node (lf 12819259563) (lf 8929278100447367282850) (lf 107212584484888) (lf 7674611221371986198536))) (node (node (lf 1946263557) (lf 5302231115) (lf 140203773452495) (lf 900812294651969560)) (node (lf 1269787) (lf 9003002017000365523092) (lf 2089211) (lf 116558836432926)) (node (lf 130303739125925) (lf 6510321741) (lf 3457359) (lf 123159530176596)) (node (lf 16980091053) (lf 9003074085041038983332) (lf 116559171977244) (lf 7674674273965792755724))))) (node (node (node (node (node (lf 1204357) (lf 9002947933666353479692) (lf 1204357) (lf 1204357)) (lf 1564735) (lf 15638257831) (lf 139651063988252)) (node (lf 11543879812) (lf 13893197963) (lf 1144045712696983758) (lf 1134999475275661336)) (node (lf 1302683) (lf 680007) (lf 68727329366077) (lf 139648580960286)) (node (lf 1062952877763674252) (lf 6241820701) (lf 3473749) (lf 16107962464))) (node (node (node (lf 13221568645) (lf 107762072190996) (lf 13221568645) (lf 13221568645)) (lf 1630403) (lf 132506789388457) (lf 1597612)) (node (lf 122889) (lf 131405666967695) (lf 66528306159701) (lf 10603446300)) (node (lf 86441664369572064459407374) (lf 6510288981) (lf 1148555360443547838) (lf 16912810108)) (node (lf 16443187379) (lf 1843297) (lf 3228003) (lf 138551351017548))) (node (node (lf 13356032135) (lf 5302198343) (lf 16846282987) (lf 16913031292)) (node (lf 10268876933) (lf 5436448841) (lf 8523817079) (lf 16643981340)) (node (lf 303139) (lf 15101272217) (lf 3522845) (lf 13825835086)) (node (lf 20938432536) (lf 1892581) (lf 3219847) (lf 9372081013107238862932))) (node (node (lf 900812294652502148) (lf 114912455598217) (lf 1080994218402152620) (lf 16107724876)) (node (lf 10330573028832560988180) (lf 1728659) (lf 1121531563521802424) (lf 1134999475678314526)) (node (lf 128104447385737) (lf 1810635) (lf 3293509) (lf 17047224446)) (node (lf 1126004373065187482) (lf 7852564517) (lf 954870333587488792) (lf 720654015100207116)))) (node (node (node (node (lf 1204359) (lf 747685508603494414) (lf 1204359) (lf 1204359)) (lf 140200686117023) (lf 16577781927) (lf 13087522846)) (node (lf 647183) (lf 100344827939109294114947140) (lf 132507057856721) (lf 1008900884732313624)) (node (lf 33537050976269) (lf 581655) (lf 1139548161054703804) (lf 954868684722700318)) (node (lf 319503) (lf 15101305045) (lf 3359067) (lf 16644964472))) (node (node (node (lf 11074183301) (lf 1098982773421408318) (lf 11074183301) (lf 11074183301)) (lf 55531042054213) (lf 136905372803241) (lf 1572931)) (node (lf 5435924489) (lf 8191291231262545068174) (lf 139104933028083) (lf 11274911772)) (node (lf 8191075032088930599054) (lf 6510288969) (lf 3293443) (lf 116561118822484)) (node (lf 12685090981) (lf 1585320401457348688) (lf 3260781) (lf 1117009268706312276))) (node (node (lf 4899151881) (lf 15503843527) (lf 9224444023324234301610) (lf 116561320345684)) (node (lf 1237015) (lf 132505178595529) (lf 17114800375) (lf 12885524508)) (node (lf 1400995) (lf 9150593986187708924056) (lf 3473695) (lf 16644407416)) (node (lf 12416524441) (lf 1925351) (lf 3359103) (lf 720652915320127496))) (node (node (lf 11476770955) (lf 8560262142083443769540) (lf 8523735119) (lf 131956429316192)) (node (lf 88520954912905) (lf 102762089264516544363790356) (lf 2056315) (lf 131952939352094)) (node (lf 1044928033423917192) (lf 1728715) (lf 3424585) (lf 14227767372)) (node (lf 1548349) (lf 15638241477) (lf 107212987154460) (lf 7231790286609372577804)))) (node (node (node (node (lf 1597579) (lf 7674674275065304383502) (lf 1597579) (lf 1597579)) (lf 869299194305118368) (lf 1621361843598311524) (lf 131954482855966)) (node (lf 86871016292486) (lf 100344827939107644646129676) (lf 132506990739664) (lf 136349643374616)) (node (lf 10478164998020038606860) (lf 1777863) (lf 1139544861982818492) (lf 1144001175227039774)) (node (lf 909327) (lf 794719) (lf 3408225) (lf 139654620758136))) (node (node (node (lf 1105927) (lf 1071986464424575084) (lf 1105927) (lf 1105927)) (lf 117111478853765) (lf 9150666052579048063144) (lf 13826023502)) (node (lf 10134659219) (lf 1712209) (lf 16980582645) (lf 138549740404764)) (node (lf 106113677910169) (lf 5973286937) (lf 3522833) (lf 954873083440300104)) (node (lf 12684927125) (lf 123709890896033) (lf 3228021) (lf 139654084427902))) (node (node (lf 92919001325701) (lf 57729259987013) (lf 139104396091627) (lf 139650862964862)) (node (lf 10671562903) (lf 131955422773448) (lf 1144050661371822310) (lf 139650862661660)) (node (lf 11611218085) (lf 680011) (lf 3309861) (lf 13423345736)) (node (lf 136902151184537) (lf 1925315) (lf 3473791) (lf 78074452492296))) (node (node (lf 13624500363) (lf 8560262142083443769480) (lf 132507192058063) (lf 92369177509912)) (node (lf 7969714099905612644488) (lf 8117540287063797563540) (lf 2072827) (lf 109961766567966)) (node (lf 15772000427) (lf 9224371956932425629850) (lf 3359055) (lf 116562057658446)) (node (lf 16980123837) (lf 15906676901) (lf 13087801372) (lf 10738565132)))) (node (node (node (node (lf 4630814725) (lf 114358739402766) (lf 4630814725) (lf 4630814725)) (lf 106115624272032) (lf 136904835915945) (lf 1597608)) (node (lf 113260302033030) (lf 100948774286038799349235726) (lf 16443662515) (lf 954868684320047128)) (node (lf 10551960965571011592206) (lf 2023623) (lf 14093884496544365527102) (lf 14228455508)) (node (lf 1990835) (lf 1843423) (lf 3514795) (lf 1135017070146060360))) (node (node (node (lf 13355786375) (lf 104466221613116) (lf 13355786375) (lf 13355786375)) (lf 1026930679425286276) (lf 16040960235) (lf 1966243)) (node (lf 46731190509587) (lf 53331750412361) (lf 16980549845) (lf 622620)) (node (lf 105563922088088) (lf 16711885013) (lf 3375389) (lf 1144037461929738336)) (node (lf 1098981675520901268) (lf 1013431976714764448) (lf 3424633) (lf 7822347338732888768584))) (node (node (lf 756688309476966532) (lf 99135754527527676485861384) (lf 132507057823917) (lf 1144024269602144328)) (node (lf 711652314142883974) (lf 942163) (lf 13872496543863466164312) (lf 927833892818894878)) (node (lf 8412490009117514285188) (lf 1007643) (lf 3277117) (lf 15033958496)) (node (lf 12819194011) (lf 7315726437) (lf 107213659242520) (lf 93467615510536))) (node (node (lf 5167620109) (lf 7181279307) (lf 1144046262788374758) (lf 92369177903128)) (node (lf 2080612379) (lf 729171) (lf 2056435) (lf 123155906297886)) (node (lf 130303739125901) (lf 8389402717) (lf 3539279) (lf 16107864148)) (node (lf 12953559213) (lf 7449944167) (lf 116561319460892) (lf 7674701295563557027852))))))
set_option maxRecDepth 524288 in
private def p16080 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa861cc82a08b1b171c2c645758b6615d229ac5b30a690c4e2e083128ae717042df449b8b96126a298c5cb0a6115a62e5857286c317441b045618ac215a21e2c5c50789126e2da849a878b168c1e2458f8b520f122c6c5a507890d862c783608a6316441b043138b1a0c4a000c531000104861ce81208a430ccc1d5c3970755128e1cd8520810f05340434279829a09e2242c3a3090908ee112823a85cf0b9425140bb85ce02ea0afc14b02bd05960a6816487830e7c1e043bf873e0efa1dec39f07790eee1cf83ba82c705340b14161829a058217ec2e105f90bde17082f685f70b8417d428984520a2211ec225047908fe112823e855f0e8415743c3873e0f0a0bcc14f02f10ac61d082b0855b0e8415642b387420aca15ac3a1056914ae1d1852a8a4b0e8c2924529874614a2097c3a5025d04c61d2813082670e9409945278746149a490c349085a13a209ac3a50269231e12583248753047c1ae829e81d30ccc1cb80e9118e0ea248fc5bb09c110de1f684c307a210da48ec45711dd246e1d082490649225e26781d309ce13ac258889691630e5c45848fb86720e3447d43ad872e0eb248cc39d01a20482131c26300c9242e05e80f88adf17042b74563921613922a3c5630a8d22561cf88948b9f173c182830310a1245e25b891583a6139217cc34105f115ae2bb856a85df0b74177491380fe045a488c3870182228a487c36f0649240e1c58902919f0cfc4674593896e139a297c0010b2614ba486c38101fe23361ce88cc85f312fc17c487d829e21f2485c48908151d1603f87448a9309242a445378ac614da2bbc5d10aed22060a7888092130e4444fc4f7096e227a467c2e1119d224e18d88928a2f0b841c984bf0a2d233e25a88ce91bf0cb446f42f985c20e4c17c4907859e2162480c2e105f1172648085c890a30e6c428486581ca14f61c5807f0a7a2194089490586720e3416e80c109520bc447a84e091f70b7406088fa818b032c062801a920701fc08948b7872e0dfc27888b69203172c2de485190a20482473c3a311cd23fe1b4836b03cd23f616e88fb89520bc247bc39f11ed23e6153809c91ef0d1c1df48f590d616f2479c2dd045a0bb2478c5bd09c116ee45a85ba8b1717442c5831291df134c26a83dc91db0e7c1698343077523ae2eb857d8b6615f2474c4a50b71239e279852691cb013c07448e3897e0e4c28848e1872216e246fc0c101cd237603f87f691b70cc41c083ac916f147445b83ac909f0e94108884e85f3032417c48d985ca0dda2dcc1f70b71235e02780e491ab0c6c468c3a511a1234e19782cb07552346105884e919f0e4c17c48b1870222c2446c2e11119233645880d10b4204842a9c5630aa5232e1c083331162232607388c78b3223162e0853c9187134426683dc913f07ec28845b989ee14422dbc5b90b6d152623c82ac86eb0e8c107813106ea149a27dc89f0a9113e627d84f907b923061d184fd042214aa2cfc2e105f10bd617082f48b3b167c2ce48538a8214ea033c85301cd0196032800300cd225e2118896917f0e740458124917b013c12d48bb896212e41ee489981820b7444c48b988e211d41ee45cf8736173a44fc5d10b29173e1d685950ba215242e7889e915f0e7c45748a3865a0b7445148a5869210b42754583914a160a45bc595116b17442e748b38142044a458c333075922be19f838f077d22b612482769157172c2e448a98b2e213212fc25f0b06172c2b645858b821612453c2dd064e0bc4436884c914b172c2e948a385e2039c450c5830b9614ea44fc1210622147244ec4fd099e226e1d1820d0a4d226617885850b82150c08a4897899e0e8c20c83dd09f611c429245518b3e15422a0c5cb0a8122561c883be91270c8c273489189e2142a443c5490ba214fa43dc39f10f510461438856881f104420783248b630fac21b4087880e221a042c085000a021a1dcc31706320ee22afc5b10abd223e200847e911b0e3c17c488b869210cc27447dd8006025a2b3c5930acd0f9e126801a82a706343ee4147828e0f9c0a944ed867a0c92224c03108911396272831909d9222608581090035221e0208164910b0f5423f45598212079a28bc33d05f1143e2e285588817143c1b48516848708941214253844e010c155840b04a5220e232844108860dda440c44502f121fe112803307f608fa120c22500660fec12045658b7215922d3c14b00660fec0af45558b721552296c52d0b4e0f1243ec44b02f121ee1c7833b0779027e2e88548813b0274006809e90f3127c1f684c287730e7c1dc852506e20ab243bc39f05c20cec19248598742216243ac44b090121ce0f588718a0213fc1ee4279849609340b2427384f20c5c1394449844a0bcc1fc8242888f1124223837690df0d2c07d486d8b2e21ae2e5858290d30e1c177811310cf1614432c5c10a85218e1c08113075621862a085cb0b2d217e13e829090bb0d0c1cf82cd10ae0d9c1dd485b839e032407d430b86220c2c28e485984920aca42bc24910ab0e7c16682ae890b13f42944483890a0f3c24148538a92174429c48518a3a07962a8859f0bb1078e0f2837503c5118e1f6843488b7116c23183dc909f041c098484d872e0c9c1bd83ac90970df4164829090930df41cb82c907530ccc1d4407180da01c41bb4155828e0552423c0290105) (q (ReplayFast.packedGroup 6 0x23bc21f844b13ce144a503c00500260332502c003001e0332501c21d0432072c0734a0191fe144a4ffc1c904311d163a286ba93fb04dc09849fb827a22524c8c051003504662068990822304441aa811893f30cc41d649f785420d441d549f5886222ca4f9c37d075527c604a8093003527be01689ed80d6020a4f5c06f010527a624b82a7092100be017803305ed15360a8814f03c50d5e2a7857d0a9a0e74046824706260d5c14f49e786d20dac0f445bb89e213842dd851a93cb000c04149e380fe0b1c05a49e1850e006a415c3730269063e0c7882a93bf00a401682f693bb01ac04d49db8a0e0a5244dc4fd11352766218849493af082c08381e693ab041c099493386360c8413a492586f624ca082c1051249274e10581328ac30c9c1c382c900fe0eac2d4859706ba15a443582950ac20bc24e8c06f139f0084041499984fa0a823f7c07f045a1fba4b6c4610a250dd61a1899881b7037406d420f841e0efc18c831b06e9083e1b58369041e25b41078526937b03fc48c4127812226f40934971848e25c205bc0b701bd019e0688067123125c60278970939b10142018324939715a414a48c9919221224e4c22d05dd247e278891f0a39271e263869a926308b449849c185a20f02440c17f110126de0bb83dc91d30d0c1df48db8fce02b43ea48b384920b3c13b40e781ce1d2238dc0650fa51a36272831f097209dc2a1c9b704dd1176293852909a6117445c84bd0815039e073868a88fb01fc116880481cf1d04346813b0d76150c07386e90d1e11f43a7468d8e361a32454c54111511c6e3a081410e3607dc450c20b04311c6e0e4871a8b7f03042df468d8d761d04346868a910f12a4270468d8d1a1d323a3c349085a09ba346c9c10d1a1d2c0608387109a165c43582f1094a0734272842f0e351d0e20381648d1f034407f832d01820e1c45082f10b02162404f85471166047a2b0c4a511b5150e09d86e9065a03041c8838701a2150c2b087428a87034407f834307761d1416681130a861d1a2b0c04f11d222822a1c08d110d039e374832d01820e1c07f80d10e8a044c2a188c50b0a039c07282f1009e129438d8743038a1a3a000c561000102060158080938b01cc00d49c3896e13924e0c74b1162165c435875111f61d3a4dfc2090b9d26f64af82a293770d9c1dd49b9840208624dbc027048526d61148376917f082445f49b386f60eaa2d1c09f0b2a168a4d8c42909c926be1918134935b131c27049ab884210ac1ee49a989fa079a4c1c08d13060a824d3c43309d526961ae829492ff023405a4755811a047a347c04901c625fc434468d8d1e1a3419987548d1f0cb4193868e88fb12a43a8447b88fa11ec1ee49a381fe0482498c38310be24c417649a185da23d647a84de933f14fc04f8577130f261c08f4803845a200a4cec08b0245266e06482f6933310c41698276932f21841d6499584920ab248ec35b0529045607f811488bb117448e4993805a08f207cc32301f124ce49982f0932301040b2498f899e13aa4c6c4cf0a49262e03f880287f70fec1214879837621e40e149898afa166a4c3c30f053d261646d829493070d7408f498184920b624bfc22b05dd174619d85d092fb00f40b6497b86860b4c1e1495b80fe256a4b3c0d101fe259a4bcc42f09c925de115829084bf08b41c1825f05dd25d6234851a92e700b411f494f929e175a4b8c0d1011a03944b7c8c5075125b61918130916f0b3c45b496b885e0744272425d848e023412e83a891432284178425d8ade09724b4c08f0169259e045811e92cb00e403049638422258627e852692bf15f42a7495d87220eea4adc38b0a8215a4089835d052125662bb88b5053a255e1ad851a92ab016c11b827092a70f744a8c28508e60ab24a7c57d0541253627884c70a35252e0458209024a079428e40238046018243ec3d1098515ee039887c875315342bd83a89293131c28e444788de128a154c44705520a2245bc249055d16ae26388b68b1b091c14f4417882e16342d5494786420aba2a8c551024925161a283ba92870c5c1dd49418412243249fc0d101fe047a49ec09f0b2a0eb249dc107026924e62788508926f0dec254884d10db21b4176493587020eb407f8595013e047a443c887023d24ce4358597075924c62ba858692570bbc4358597075514ae495852a81b7036c00d492f898e24b6278851c825f041c097492b88d20a8a434c349086621a413a45cd8b9a142a478c3f9047d228e19684a9070a0bc4451886b062223c2494c3450785249e1ae829e924b036c05d4923881a059246dc4510815234e27985288b1f14bc2c748cb87de08fa450c8a101c9229e1c7833b0775226613e829c912f104c0b9452187021482434c31f09d1218e21984e490b7092413745c5867e17122e8c38f077d172e25285088b8f008c01382f68b8b0e3c1dd43a987320ea22e0c34d112d16fe1cb88ca8b6b0e1c44c45b385ba21a22d4c39710c516961bd88a68a930b3c2a445a3872e234a2c8c39711b50ec61a0885a82470e74091419b872e0ec20a4c149033508c611182308467088c119429f87320a7a178c2dd05e10bb616e82ec875f0e5c1d7451d87361472093c39d024d047e1ce811e824b0e74092451f8736147a28dc39b0a35148e1cd8522854b0e6415242a387320a8a14ec3990539) (ReplayFast.packedGroup 6 0x13aa185c8b5013e082418588be9423134427547e98b2a0eba39bc04f0e6d154605687e88a1b08242788a110aa21764182859d0a19154650885d901221542493c577013e02340928123061e249a553c1cd043129f615d8a7c9547073c55149b58812135a20dc42508360f72171c2e31369163e16f858e954b014c437437b86f60bb2551c05d10dd2a86218826e8a4f13142934983811a260c18782a291b30e844ac88d8953f0b0c1be83ab0b2a027c2bb898691b30f7443888d8942b0d541d5498784fa02344c349f78a9e027c2be859513ed265e1c08997142923d647a82f0953b030417848f1821e0a4a17ec59f05fa0cf443f44f989f2149a2d7c317055d157e2af85ae81ab0bdc478859e8187030c06a4a9b897e223254cc1f90e812a5e104812284b7091c15c825a87e70fd41f982f48aff15fc2a9811e92ef022415745d584fa25da2c1c5d50ae6137a2abc92f0b06155a443c32b110d042603f822d0b65035608480d4952b0b343bd4a93810a1d143fb4a91813a2052547c041012d2a364ef8082805f08dc2e389df005e00d21dcc3b908f20b441b38369055a0c7c2924a8b866214322abc3850aad14361bf83ac851f0e24286835b051d267e046827d133e045a543c22d150d2a260e78a6c950f0cac1c182ec93eb01744fa4a4d81160824526423b87ea08ea542c2d1114d268619589a0889b0b341dd4289889a0a22541c2bd10bd2a06209885a8ba712a42e94a7f857a0a7a446c33b111929f6186889894f70d0c12482cd04e10f9e11383e6917b0b1c45e49c18676277c5344543859a09241a18543149d0ee623c82d113820ee41dd4a79873a09f404682bd12be047c18385310a9529de0e183f3147d142e254850a94eb08244974a7389e625b21e7c3c7079d29c61e983d909ae09da330c3d3044e0f5c114866094df00e404b43fb83920882019c03307f50fe61fc823a94db055c0e14a6b80d6025a02ac97d00aa05ca207c4a109ad01160b08163008a103a534c33b111a23c4516424d849a13b2231c14b029e060a14cc1731356118a149c29306a20a62231c17302d6101c23148fd83ba0612465c15703150fa61f483f506ee1404232456784ca232a2abc32b11f9110e0ee818287d30fd42218464803f007c1f482330ace155c0aa4a67888a11921e7c3cf08c9299601c805e8ba713c42e94a6384920ad20b2c16d02ca05ca52ec3d514b9174e2e9892e87ab0f2c1ea846494c311bc047899893e70aec4f9451d898e082428e4a5f82ea07a2459c097007222ca52ec3f30985296e1d0824909d92966106848492fb25f40b94a5788b20f7252aca3302ae25f64be806094170fbc50584909497083410d4981841a0862466c4c70f2521b631f8643003509ce13a898104e50a2e455886b07120cac25482ed0516292a162c2c5045a21b41d5428b851614220b2c03d02c91476466851c94a70d7c0914a518006001404b4a4f86860b34456495f84fa023408f895f053d24761a9891c949b027c45a812306be25222e4c5c90a1109de11382e3064903560ce80d5017503e618c80f8848709dc13883ef0485292e16e83830a6117f62fe85ff003517ce2fa85f30035183e47589988c17182c307801a8c33186430d801a9493036402980f6948f0d0c16683bc93930e0c4e445bb898e16ea489c38b122501d61b3807484bf0ca412f4a33839228ca4dcc1ff13fd25560e689b8926f0cf44aa449b864e24da08ac38102290b7e16f849a94770e8c51d4a45840228e24fec0d713f902de01d80b6810301bc040454987461522495c32706f624aa45cc0d7117128b619d8a2c93f70d1c4fd420f8276083a521c3911289290627b88e383f6238a4f0c2b3056209444f048b9826e234227cc4d509a613e445c852889db0b8427642a986ee01d603a82a8947f070c0dd849f0985166e16482990b3626ca51ec27d141928ee1718227069a133c1924a39896e102a2e9c5d31156142251bc33b071e0bd24cdc1ff044119ce11283411335198623f82b48cbb11bc3394121862204820efc1df06ed0afe15f82bb058a197215fc661057e196a2cdc5750b3528d6230820508151d1e11282270e8d28ce0ab817294631934116864e8cbf19a432f822d0cd9216e167885a945f11a42098490945b0e3c17b4a2b80fe1baa2dac32d0b6928a607f8a1889f70ebc27d8122888f154c2ed8446919b0d4c1af88cc944f0fd41214a258e621cbc2548732944706a40f341eb82a2053c0f5488180de2202510c2e707b906be0d78a2082bf0fc40b3802502bd103620681629443068c0f34a1f833e0b9a22ac43b08a9287639482090db91b7e047808b0dbd286e197879a943313c42e74a17898e175a50ac0ff0702044a509c4eb09ce106445d49b3864e26ca075c34d09d502de07580b6808f011c02082ae942311bc28f4a0d848e0afc14f4a09804227b2501c43f08c925fe19f8393096a0bd24acc477049e0ab2473c2bd12fd219e17888671205175e1978247057e11bc0cd89590b290a762eb85d90afa167414e8301075509a627480fb02f7009c1f78269047d02060bd8080897b239c25e81f70432072430f48e7829e07dc0a881e287f30fd41fc840a897b07dc50488e709a6135450684bd0816116c5014a0f80de1f763ee8082941b07dc27988e2941711e416a8496941307dc47384f30a52))) (q (q (ReplayFast.packedGroup 6 0x15a42ca857700fe09f42108a7f147a02d411582450eda012419e827080630b841bb83a5094a18fc321833b071e28dc446803100d21d8409d820f08b621ec3c987910a0e041c46880db134a024c3bd846f07d220da034c4a5146e223405e822b06ee1b1431f864300d20444220877b012602544d7445b827622521bbc377020e274c3b0444987f61a5412282490eda0cdc45e44418a8a15d4362877308430e2c03f8a8284bf097c3b94377894a1b141fd86950f0e0e5c1c08333038e0eac2ca85970b3222d42a088c506ee1dfc16e80c1125608ac3b0820b084224ec1b3831b019e0c8446f80e5038a0124027876d0e4609c4434878f0952136c3c8858b097a1e4c3b982d912060d7c4ba4421838e1dfc08386c507f61a54060892b04560e0419983ab0b322314252863f0c86082c49d80cf11be03940e28049009e1db4391886912661e3c210842b095221c43c881f30a2a079c220819f13550dde3b0820b12760c8c1bb89630f250dde25283fb0d2a1e1c19981c70d8a0e041d585970ec2082c49d845b0ee60e4c3c880dd06420c6c0838595116a0e94224878f06ee1dec297c4f111d5116e18d86c505ea14bc2cf43778c7e190c1bb8367050e03142cf43778a32233417082b508d2253428d879109de0e4c1bb444986460c84067831b094a2a6c27488c908b60abc1fd869505b6112413282fa88b70fec22d869491931e1c0e386c507f61a541c0833307561654464877a88b70d9c224859e840b116c1024901869a074c07d48cf92061dca464c46f011e0a82445c255045a0b1c3fa89931061156e3bd827d129d0fee02887870ec204f43a681ff07f61c8a07cc335095224c2028c76101f201421cec4d1099a116a197c05701f503f60458a9680a303f43628381038e0eac2ca80510f2622e4185870085ff12ec48040fd81fa1b141c0839d00a21e4c1cd830505fe0c0c1978331064e1db43c7877f038e156c3c884f10a620ebc13d85951172027c45a87010eaa146c3bd846914c5156e362897f119e14be3b9822b017a256a0e3c2c90ee503f645c87010b2e152c362838100a21e4c1d683050412268a07cc7610d8a0e041ce80510f2603e43c884f1117226fc38040f981fa1e3c07c84b50efd03f6362838100a21e4c19883ad01fa165207cc1cb01f103f652681c681f31b141ce832701120e0407e8207117203e4380439d8d8a03fc0e3c8b90e0103f636281c701fa03fc4fe8700838f0c9c3628089070201443c98201043604dc0e3870084af02f448141c7841203e649e812280a3014445c876080d301a4362405180a21d8206ac0ff00fe0af44cf40d3930e14fa028c0510f0e04f40e581f314950146028889b0ec1014638080510efe1d84267878f06620c7c19183190d8a0e9c07f863f0c86032417c81cb0f2203ec54580490b4214dc06981ef0e9a13f410680c315661db43b980d505b62a7c4f1836712ee1dea069ca8b0b2e15043628381022e01a603f877280a30c6419184cf0f1e0cc43628701074e23243c884a9124a02f42628a8b0b3215cc44381c501f603e426f80c309fa165404f80bf0936007416e839d01c2190431e888b028607cc4ce876d04ae1c8c0e3858b00a2015c2ad80d310da01a4297499d86320c8c0e280fb018618fc3218ab30e99232625e876091171b1407f8849840e2672224c7870ee621242cc88c5066602f446480e5038a0124027876d0e460d244458433089209ca54dc76103aa1c8a4d2c2a7090516a608384fd042207a227ac31f062e074c275446780fe26942d4423f840212fc1c98a9b146e102c28880cb07ea13d411f88ed08cd2ae605080e480db01b40414ab782a2053c0f64ab580fe1fb225ec20d09792ace029805914bf006c4448a5e956311cc4ca4127848e0b040934aaf827206424e9c13b13a5253e237808f129e146a44cc577116a2264186851a8b57080c10c457d88c20812183c3310b550a962a5854f0a6215f418382a4955b10bc2714aab899e258a554c4cf0a4929a60ec888a901f0e44289c46103fb13dc0fe851281ab171c06a4737871e171c53441978e6e1a020c8c3470785063e0c8818f102506460cb8191101d29f6006800500c51286006800500bd09b624e84a1038103d607a826d00c928e64f78a0904e1239619b88e491ef04f447b49878aee027c07f89868b630f3c2d84a23866224d227dc0ff09f515ee108810712c21214191857b026928561618aaa935f031444642a9855226ba4fbc10709fa23042bd81e8836f06dc511490186822402017c33d005d255e09e80e6854315dc45a82a091d722d42bb846f14fa146a220c445088207a2291c2ad0562094404b44e7869a139a102c20514710a8e1be82c9075d04be09c80d7025d0a8615182a1061a255a0cdc2c306a21654554819a824b0494091830f06220d741af82a511d6148a2bfc2c3124e0c042ca857e8a4b13f4292498383aa088225ac393096a16e2033c0c100cd15fe0928123060a28521a8c577013e260a180c54f13ee15f418082a283370ebc0cd83510afd2aae1bf83ae80eb0dcc03a437b864e0dea4e4c329139129261a58a4890cf0e1c433435785820d5a529c595061708241854975848a0c344ba82b48617027c529830a951f01cc547457f860a15fa529c08b14a52aa61aa83ae8aff02342bf82a0924f0b0c49348bf885e) (ReplayFast.packedGroup 6 0x28600083fb0d2a1b1445383c10efe04ec3478700805f01a400086c507f61a54050870101fe1a3c3bf8773005e01fc10389190a96153c04585410a6a240c05a80bd01c60124027874d0e4628b40e4876d146602941328816805f1b141fd869500020284380868f0efe03fc06880690ee601fc017876d066e013c432838f067602f439b89c10fa500be01781f50e9900be05087010ee61b141fd869500021a3c3bf8069071e0cec01780c5089a1dea062c07f130e14cc47340af871e0cec226402f81421c040528723015e072401740af87f61a5439180490ee61b14000868f0efe01a4057807f01fe240c29f89870ef60b342088a7b049224dc04182f30fe100be1fd86950e4601243b980a10e021b14000868f0efe01a4057807f071e18fc32180bd01c628b401784bb09661d340ab8a330532099428081770ffa01b40f440a58d8a1dcc03f838b07f61a54000868f0efe03fc06880690112047c2a5854f0a8215a429a8903016a02f40718a2d0e4608ac4f781c910be2a543fe40a180d2000436283fb0d2a04ec10588d10636033c22d8791071a02843bf80c1065a244417881c50b12151c3b9807f022207bc10b40a180d2083c3c9813b11a20c6c22d879109e20374105810702660e3c457878f119a1dcc0508a470ab50286362877300fe21ec1c783fb0d2a18fc321876d05ae013c04980c50e6e27043e740698ee60fec34a86c50f0e14842ca809f12ce00041fd86950d8a1e1c1c083330a42165c4358a9d0efe029419e8701014201fc2a0811312b60444115806905ee12fc0f78107014200041fd86950d8a1e1c1c083330a42165c4358a9d0efe1d3425d81ad0ec2040c10589a880d31b141fd869500fe1e1c29085970a82044c08881ef06660e0403480a50e020e94050800110d62a743bf863f0c860e4c3a684bb09821d84081820b0b52036c47f41138e02041c03480a5074a028400083fb0d2a1b143c38381066614842cb886b153a1dfc31f8643017a145c25d84c10e9a07e4081821109fa16a40f380db82ea05dc06d88ef09da06741f341038f221e1c3c78793060e1d8410389b90e4501a605286c500020fec34a878707020ccc290859710d62a743bf8003000a08dc03481030e9a056c01a805b0e45040e31f8643018901a6052800107f61a54362878707020ccc290859710d62a743bf8237067a1c040508085004200ac4ef827300d20b641308103010e1c8c0b58761034e082c0fa88fe82070fb41b5836906ce18fc32182b508021d8410581f503ce279c24f89b680d30cf413882490ef6023c03440a58e020fec34a876d05b6013c052810300421f92081c70107f61a5436287870a42168429b876d009e278c16d807f0fea051410581930ffd0296362807f05b60fec34a87870a42168429b876d009e278c05280890c7e190c04180db0fea0514105893a814b0fec34a876d009e003400280610fa201bc0a940a18d8a01fc3c3800107f61a540508701014a1db416d804f100e1f8c074c02100c202a60068082814b00041fd86950d8a0e0419985210b2e21ac54e877f067a01fc2b48541014a0d74425822b0e9a0bec17a80bd022207bc3b080cb0416279c0ba808310150296362807f020e0cf431f86431206244c05e81ef0e9a167c17d876106d208ac11b820b03d2079c42f8175033a1dec06d886d012a24ea050c6c507f61a543c385210b2a027c4b340018d8a0fec34a84a500021c0406880ff014a02a4027876d01d21e1c1c085210b2a165c04f85410ad2047c05080310226045c3b9877f017a0cf42cf82fb072608ac3c881018a0e0a4a074c3fb0d2a02a4027876d009202940008701094a1dcc36280ff07f61a5403f80af0efe030419685b3006208ac29f8a7b130e1dea057c6c500fe0e2c07f83fb0d2a034451b888d045602f44ad89030a961514220811f0aea1dec044829104f6215a054c0a50d8a000438080ff07f61a5406884a501521dfc3b9838b00fe02bc51b888d045602f44ad89030a9615b429d85450882047c07285750ef6022419b829108921db413d8854815f1b143b9807f07160294000870101fe0fec34a80d10f0e050429080e90b2a165c0e2809f0a82246408b820703de085c3b040a98d8a03fc1fd869501a2030419680e50a76150446740a58d8a000438080ff07f61a5406884a5015202bc3bf80c1065a039429c853b013e150408f80a5006102be15b81c7114e1e1a054c6c501fe0fec34a80d1015e02a408f854b0a8200c43bf81c70f0e1dcc12b888c80630e1c0608112800300c415b80010efe1d840808791038e1e1c1c8813b0781040615b84a90f1e012c026c34502760f0a025c1c70f0d00c6000877f00621e1c0258761094a01343b6810111c21e42080c6c507f61a5406084a509521e3c0e684e50826097a026c13b094a0d0c22d879109521e3c0e6889311a1012e018878700021dfc25283fb0d2a013c3b6872306861d840e4845b0f2212a4431878e80631dcc36283fb0d2a00043bf89b30b2e15a42a080c1065a0e1c03f8467022207bc28385610f2100061bb808900621e1c0e3876107f61a5419982e9094a1b14320863d0a42165c2d085370ee601fc05a804d009e012c391874d03ea000405e81c914d900062b485410702119c4ad890307c608cc0808103000101a61fd86950d8a14842d085370b2e)) (q (ReplayFast.packedGroup 6 0x4417d82f501060da41bc81b7075a165c2b485f30c6a108403f801f0ff1097e01785e1066218e42fa825b81822492093c39309c5029605289d4816b0d0c112800b044e00444bd853505a609c409e805e805f02d42b38645053a18dc12d825f0cb2133c0178525054209dc10384690a2a033c2fb81270c95097e12d8645113a192212dc64504b60b641a8825f0016004414e813d00c20edc00b8083016a026431b83030fca02342a84351802e004405a80990a3218dc237863708fa0f5c1e9848684bf0a7412d86450a2a0b6405a86370016005c008809901060d44301825f0ccd11f6046881286a30d14112800b044e004409e83b706a10c0e1a282250016089c00882b7125204f4181835184de15b41384303857a0b0432d425b84b60b6616c8637011a004405a801701320a7432282250ca614543258a3110390b6632284eb0539096e322829d016a18dc00b8011013213ac12d808d0bfe002c00b8083156a198a12dc645053a0d141dd82b711ee18dc16c85dd065a02342fd86030a2a096c2fc42d980160a7432288f7003213ac0668011016a005c04c8637011a020c55a808d0a721792150c64507ae0f4c26784810a49048e07f8122816b02d431d8645054204e427582250016005c16c85dd0bd2179c28a80830bca11f42f142d98a2e002c00c84eb019a089400b80010c72145406080830c6a1fbc31942a18016005c041851711ba18d214ec0b50c7509d615087e8816b191431b852f016a023c14e84690c6e0b0c13a84cf12c2081c2bf86130c3626644c48a1484eb11a431b82c30336184c30d861d09e209d214ec2c3053a186c55481250ce90a7614e8aa90c910a76161812509e20b0c309846f04eb0df413e829d1132146c2ca8303075502d616c8011002e02641d38637044a089c2ba82d5069210b413a8049011e140c16183510c26148c1be83270bde0eac03f85a10a6e02d21a8c22512fe140c16184ed136616142ca835108d2153c31444ed89da03143314585818a0b0c4d9859506a211a42a785f08aeb089416187470aea023440d8811044a25fc1d38143113a049432f45758a06089400580170c26148c308822d0106262c2f742d9874e0b640088017013218dc2ba808d0c2d15d6161881e8a5f19142ba852f0b0a191a2c4c1f3154d161610589548aeb1914297863705860894113864d0caa0df44bf864f0bee0c9c03f83ab0b2e16842b48537084228c432583490ca610b413a804912d115b6219805e8a5f18dc55586350c920b0c1bf83af0a5e1652180c1f5154d0496048846f04120c04092456b81222a5a2b3c00b0032005c008860a8ab7034407f8754823f0e0407f82c3011a0c041a8811e85770aec2fd454f88c212422a3c66d095219d22a2c225097e28da29dc08d104114ce29985de8a7303044064535844a089c1a182d3154114ce027862483ab0d240ea89a6858b0c9c1624523844a002c00c8017002218544bf861884bf023412f452181a229e228bc00b0032005c00885f28a2b0b4c3a344ed844a002c00c8017002217f44bf860484b7013c12d44eb844a1382271c4f709b5138625d8a3681bf258c06f433789760cda26dc3a5020e0b8a025c331009513061c7867288b707fc465433786820cda13bc39f068a09da226c20914510d8e1b183651399112627b8a0084bb034412e444188be295a20cc34509c50fee4208827021e20121f3c20d09f1080610083e687d3028c3e7429f80d627944ee425b848e08b413e825b0ad60a7a148c57505210f9e0e6822086ef05ac3a1817282671d0411f811b02662a4a11fc75115261d044fd823e82671d444fd8132847f04fc11f80e686b3079407e435782761742122c2450545044603f82a310c2044219bc0c905f50c4e1a288be860b12ec44640c5857a0312179c57105290bc60428a2b0fed0b5e16883c28533235444a4133827604cc378429386ae0c4c1ac875484e703fc069c0d3120509ae1a288ed05a610b4452838f0d19099619b88d684c30234160824701a225bc472425f80fe1f9a12ec337009e097212bc31f099a254a065c4e50196159a122c861122508ce13582da842f134420c84ea841f214c46f40df8022006406f8276823f047c2ca83050755019e07f832d00cd07be1678994838f0fb4261815387a210e2099ca4101cd049e07f812681ab0e2c06a41138a460272081c2eb1065038e2d382fa81bb032444640db86860b344dd8994814b05140a180d71275028619584a9098e247a026c0c105dd012e2548924805f133c4b040018d8a0fec34a804b0b8616744588787000201343c74001809616f436280010f220fec34a85c30b3a22c43c3886b005e0adc47d80a480030fec34a86c50096170c2ce88b10f0e16f4435802f056e0004521878f06720284052c8a70efd02861c38a9c809700bc15b80010d8a0fec34a80a500961e3c19c80db0f0e03743bf83870d1e2a743808581116a1d8409d820f0f26233427081c501c61e441c880a081c707bc4978207042d012e017804b009b00bc15b800107f61a54362804d0ec1029606d8787014a1d8206ec0db0f0e00bc15b88a681b7071c01740a5805e0adc00083fb0d2a1b14052804d0f1d029601782b700021b141fd86950672229c050877f06f20e4454e85b50f2216141af85cc809b013445387010d1e1dfa017c02f0ec1) (ReplayFast.packedGroup 6 0x27fc3b7807f032e019416883b905361dbc29787e10fca0b1c1048714832707d42a6876f001614d40c988ed05a60da44f38425110205dc1f3849309d6121a0c9c09d03ea27fc0cb80650fae064c3f0453b857a0b1c3df4535813a07d44ff807f0a6a0b4c29cc7ed01562022212c45f084a125a29ac07f032e1c6a282c1f5039202140cb853485e7068c0c240a9800602a206ac38b0f8e1c643e280ff057a148406a850505e514de0fa821c85e701fc1c5827d130e0bca166c2cd078514d603287ce8a5f1dbc3e287c305a20b1c027880901d21f92288c76f00fe013c3fb80e90fb501a636086930a5e144403481f7041613dc08381e70432069c51a874880d31dbc3be82c900d114463be852f097a1442297c6930f0614bc10585890efa22c42ca88b50a5e0e5415487850f0214ce1838195832a2532297c6930a5e1df4288c5110f0914be3be88b10b2a027c0008a5908f21bf42ad87768a5703fc0f2c0fd03ca29d2292ca5112c907fe0ff82188a47168c07e45178a2e1e1208fc8b90df901460288a5908d211e408f87768a2f0e0407f82090b9e13c43c1444d8702113228ac32306362ab20d7c171035e05ba288c9410df914362bd85a881cb039442742a989fa0aa2283c20d137113ee07f80fc8553041c1d2821112c60aa424243ef87de19f2066c18b03060fcc533407780ee033200fc87f003d0e861a3813901ae03da171c00b07420b8a0a9c3cb02a501e61b3836b00f1089e1138229055a002a27cc19d0ab113b60e689c2870710741ee42d987060b62275c4930802125a107c0ff01a2083c01844e387e20fdc4f444db887e1224447405d80ba10cc0b944c1939a10e2257c0b3014e154223ec3c710f9114e24182eb0a8510861e8888488331b84104873e87df19fc116868087c7072c0e4806481b3036455243d989fa13e218ec0c10a7a237a05cc0b903790aa618e82a8865f073c19743cd898a0c3429543ab85a224a21bec34d03a6164a150c21105410a9e01c82a7013701cc04d437986a21f94053881086a302ac05987d4869f1f6405687f4865b12bc1734303829e077451040d381a61fd215ac2270016004423c82b485eb0fbc1f682f4826b251c09a4007800e018a090c12112590bde0b68173007a248a013c027144d0bae1e383c908fd00460088017012d0b6619488f285ab0b1c40142c586ce0ab215fc073012d0aee1dc821283bf1e7c11687b0819b07840ef40b981720332150c10713510a762548a86853308444fb425b864e096a026c32d00990a361be82c4851304ec14c4285899e10620b4c285156103d60b480f484ef1984005407586de01d203bc077051108fe19588f480ab000c02a419b857a257a0bcc37d0b3504961c8896c81d7134420380ea81a720d41468830816b0f8c229855f03e100be1c084fa8033055c0e7816a801718c4017863b0016191c05a86490032143431b40b5816a006431b8a5908d2066a05ac02f0c7502660ab8878805f0f6400583cd005e136404c8225098628b405e84c1071e0cec00c85170c6e02d41dd82b70a2e006431b82730ccd02d61128a2d017a02d445382b701a60ce4139812481a703fc06985e48133002c3238637005e00640bc80110236005c04c84a90a7505e61128a370c7104962f2865b058225c2005c0190c6e05e400585f70c0212f430382bb0249002e00c80ff02f200bc31b823f003203fc0178637097a002c198838105860eac2ca8a9f124e0824334400b8016005c04184bd0022006408d809902f218dc1eb83d30cca19c4046807f090e11bc3f5423f8ca219341988a9e82f305e428180190236203c11f427187220f044ae825f868e04fa0bcc63104be006425e81790c6d097e0fb84f7003219bc1c889fb0a2215142f48603094a1a3c33541798cba066a00cc0190ace041c00b801102f218c20dbc4a90b7505e604d89d2824f28b40da8a3681cb0c8c4b140198c76159c31888b90031037e0e2890a8033006401783a7074a136431b80170022082c072834f013624ec0938633064612940f98a1702f200bc06f854682f30f4c1eb80170022026c49d832312c6121c31b82c3020e0e9c27b82d503d221140bc8a350cb9049e12f80e58416041c00c83a5005e18dc11280170022026c49d831b03e6049c0db84db05ea0bdc27e84a501ca178c4e385d70bd906de005801100c20e9c11288ff057e0b543f281b7034e069417d41b78022002c03083770a65049e00f836911fe06dc0d582fa803f0bd40dc82f68033007c252802f066218dc112800b0032005c0088271024e0cf417d82f5017a0de416183ab0b2e15a42f986470c6a09f403f89db022109c631b82c30bea09c400f88b10b2e15a41c084a5005e09dc31c84a90c8d09de0f986350c6e09f403f898484e3007c01783310c6e002c00c8017058609c42f389b30b2e15a42f28083019a1774210807f05d61fca138c2c3094a0894093833d0bd60bec2ee85e506fe02f413e89f300fe04442cb85071395007e12f85e103e600bc19e820b020e0cc41d28637044a002c00c80170022007c07282f701060de447f83ad0356165c2b485f30c6a0b0c13e807f052a189c228818a81cb07cc26c80bd035a06d40dc81e709fa29c406785f5066222c42cc86490ae62314263861f01ca137c0248896803f0cf41748255066208940058019002e)))) (q (q (ReplayFast.packedGroup 6 0x24c0528207125a147c262830d0992132c23580e50eae1d64165828d045a12ac20b8258812718c4061834d01ae0254049801b065e1c72132c08f04e9088e06481d309760cdc43f81c2837b05440a581bc843f087c0c541eb89a2231a0a2c8b900990446015808281cb092445b8349121d0136030810701ca13dc0f5804d04220dd4000404d87be039422480e7000215f452080690eb2096c458859710d601341f282230182140c2b48595116a0e0431587630ece131c25384f300fe0b24088835d06be07c414a851b0aba10ec236852c81cb051407383a701c905160738449028a1d9c4588595116a1d8c2998764828b039c3b38001074e039c0a2844907be041c3b282650eba12ec19f83e70e3909964588599118a165445a825b018212942868131040e24b426283110b7e09940e289210ead143628a871c89e722c42cb85410182240c3ac444981ce1a42212c4f311c50f7e3a080e780c2039c0e488a081cf039c000806107be118451a820b0892069c2d543df87be1c9a073c3df00c21d441058a4101ce08721efc061041627fc1ef8001074e1094545859710d623ec02885510a1a1ca42a2c0610416153427e82a10b52260444d8485034e069418c854505f6117c11a8a0a8a1b018428687528aa31374212c20b0b121c921efc0610416153400083df09fa0a842d48981084a12140d181a70af611e42a2809b08be02a40c5450982ae13ae275833c87bf1a6c1ef84dd9516165445a853287bf082c2c4869685172a2c2cc85730b2e22ac1988381072e12a4025850909be043414583de86730ce44b541d980460dda02ec1d900b9007e1c7801e885b0184544426d80c209b2092c0610249070603081c0837f01840df41c380c2070a0dec061037906ee03081ba8607112c181409980c202621d4c06114ed0cf60308a3e8327023c0c94339894a12ec12d805086270b0c3d142c183a212e44d84293864e286a0f6c151029e07b2148c2dd070a14c208ac0bd019204544548050846f0cf411b4235867a08d2135c09d0a761fb2130c58706ba0a4212ec4c5062507ce16883ab068a09ac21680f11159040e41181031071023612382c107320ce4068808d04c209741d484dd052501860f98a98807f0e142a8403b80c200ec01f8876851f15a4455828e8aa30e243b7454f815602c43e6450b870a142a199c0d1066624d22a3c03f04dd007e19d801e83ab0754167800b11850b9e0a588c30a0a22ec0d182e68a8b11e4005847508e223bc18183d882e710041f88438804300840b940418082026a119c48f046514f61fa8972809f19dc02786ac859b0d0c166453b8116023c38645398d6a028435b45358db608b436c452f87160e343d3452180fe1c2a010c02112f9111e10484470ad501c61708070876f21c4290438782ae05ba0acc15909d50d66407800085ab0d644a442a7870e0e2c3b7427185a209c20fcc21106e906be03f82d4823313f44b1845d084a084408383d903f2134c2388119076e0a9c0d745258baa28b2290c9b703d109ce15e8272833703fc0cd4455844e27821efc3df08a9145e15e898683db13f40f6451189fe287a026c38700990db602886d082d30b3c0b4407586da01d21f4c2e911150ae60e48a5484af134412b40f9857203e212ec2c104b9029e46d80a707d110d61c7833b031606140378a8c80e301c454642a9871e0aa217ac2f5086914062808177089d09d6161846f04e90e0e13e8510835f2adc0d784270705144615c858c82f7074c25d889302f5139645d896a848b01fc15182450b2e0d742b4884a82f712ec064833703a624040bd84e488af11e44c64269867e12ec064833703a609a211bc23705f50fce17083f311050f9e21781d107ce13a211ac23505f50df61a589f483f713dc25b81d306fa245c0fd889f0846158c205836b08ae123c0f58227118514164618a1287cf134413c432d89ee13340cf832c865311e44834109865204221bac37507ce234a275c3c7084e0592197c0c7065d0dd627e837483f307e42d4445d84221212212c96304220c8c49d41ed8422041c0f642b5804229f4041422984520ad21f3c47900150ede22f8427092d03960a280e486eb07ec22e419388de0af4307894c823f084405240698eba01463608051023e01a2028c76f0326014425e82a30b2a0c2c3c2405180a2145c0c9405180d222e437e819300a201a213cc42f02ae05920c9c0690396064a10fc9eb0309064e0348171027a1df206aca53054501a6360869300d20354105813b03250356034800101aa065e281880f02650356000806901aa25ec288876883271dbc03f800100d225ec10f8505043905c60f9822081ab01a40008193042a03541688171068623b406d824906ce0abc528811904862994218885b006605b20b8c0690002035416881710ede01fc0cb80e90a4a14e2125c0a906ed065e3f282c70ed105c6027876881ab064c10a820d00d2000407380d506860b4c38f89d9086205c424b802708b20636137824b090d05c6218837504f205c206ac1930ede083403480d5013a01fc29d8197009e0e7c1f380e90a721f2c3f683b7031a01dc3fd43e7873e1f243f287d7031a0edc03b87de832f0e2c3df87c10e2a13c407f85208327039c0fa80690002064c1688197068623b4124836713ce0abc0ba8a5114de090a0cbc00100d2) (q (ReplayFast.packedGroup 6 0x1b72009c1b10366068c47f859e801b005c00680050026029205fc0bf03921c8400786aa817f07d410680bf0542069c0d281a312c20c6417d85450b5205d403640bf839602fa01bc7210d5600dc39340c7951a0332036c06d047200b404d406d8106087c1fa809a8023004413b404180da0fca018c00f00c200dc0e5809f0062260405a8a8b0082165204fc00f006e072c0bd8061130203fc0638207013d031e01b81cb03fd02d62268796806303241a084bb044600c4551832314d100c60e18031037d027e1c08a190f2e2a2c2ca809f0116048a01bc0b500160e9c01b80bf80c208340a0821c816b022c19940a58a9a297a04dc183031605dc2324093889a1d4a01bc44d0d3500c60d480e2803301fc1648569070200644558569123a172c2b480bd05f608ac478828e801f01441938381075a165404f801d001e00dc07f8031097a1a6c0e58093109216aa049c00f003a12f43a94037801e007400584bd0e0d003e028832707020eb42ca809f09f6007400083810016003c0288327075a16642b983a7006e07140e589ad0282129451a82f0806f00740008381001e131c0288327075a16642b98595116a00dc51a84610b56129410384df145e128a01bc38104ca018400e800100a2002c5158085006e202437c8561017a024c16786fa8127021437c805107f20fec11686f6806f0b2437c400f803a003c25e879700a20c9c1c083ad0b2a027c27d800f012500661c08466801f007400583a7006e07ec00c4007801e001a03ec4e7073a102a01bc0a5003a01440fb80bd0ac2026c01b84d90a060c9c1c083a7075a16944cb81150b2e01f443581f105de15741f285550aca16dc0aa8231095a0954165849905b620f40d4883a814b026c00e83a7014900de005801d013607dc02883a7006e02960eb834d097a0cb425b84ed148a227c0de81c311260d8c07d815f0466089c102409b803a002c1d38018806f02f42b086f8803b00dc03081cb13020144193801d0097002c1c08705075a16541858798803b00dc0e5806113020e040288001003a03fc19383ad0136165401b81cb00820c2c3cb804b017a1424394409b864e0eb42ca809f00822124180404186161d4a00ec001006e0144020832707020eb42cc85730b2e22ac2ca800b0c1a1824383870309e20074025810d0a1501061a681cb042e002c37482790db900de01b8051109a0c9c018869900a20c9c42685990ae61654018804101360714052820d09fa1a5c2938886814b1a5c4e388868137014419383a70016050442685950062010403086970136292c34d4041913a0c2c34d40318b3223142cb85410b2a027c07f80c101a224fc55c8030806f010402883a700160504030889d039a000401b821a813721342ca88b514ea250434c40418126014400580410952096c33c409380161c0a026c06109f101060058704806f081c1938381075a165404f88b5006e03fc486869b02421a6201bc00b0cf20ce436e401d898e22ac45a832705ba0e041cb84a90096253424d84f11122137c05f83ff07c20d84145843d0b5a143c1e2814905bd00660a082008017013400c800105f205e4005847908b9002e0a28019009a0be40bc83a7023e01842d480730112035c15080c303da002c00e85910b2a15dc01b81eb0126010405a809a81271cac1c1875880830e94026801905f205e40a281ed074e047c06b8211018601842d4807300160a840cf8107019208dc11a801b049a13541db8740806f0d041d8832f132100760308019009a0be406c81788033006400080a503da07e200cc1450eba013406b8179028a0e9c08f8019000211e4460831903da030c27e8107072a0b8c4f8832f003a16442cc85730b2e21ac19884c501261ccc512872d0936137c14e822b15021d5a00ec093028a1cc200cc1450eba05141d3804d02f2047c03085a9013600e4020801d00321d0200ec145074e01340bc811f007200dc0d680d701ca16442cc85730b2a15dc2cb833100c20a840cc808909fa0844049875b079a1ccc51286230c42126c025822509be007411780bf082a031a112c04b110e02f40e2886f0ead06b60a282c30eb503960bc806101b316a40a283a7023e024c0a28041009a026c01c874100321cc2063ca0d06b60a04141858e816b06b40d380d8814b05140528766812702940a2804d016a2aac32b81fb012502d60a2804d074e02d408f81ed099e230406b8a3b00c2030c0e982a10b520a640cf80e513e211ec063815b0972070a072c1d3069a21d404d8401007213a40d68900816b05143db80a5809a0294072800106fa051438e40a5816a029412b4179828a089205ac1450526095c2818179048a1d741c083ad0b2e15a405a4245828a1d620bcc1450ead02d603f828d045a212c0bc824504fe02d2113c3d307ae11fc1134257828a1464112c62d012507ae0a2875a814b0be40264093828a1d9c04981450ec9024e04984dd014903960a2838104ca1d6a052c1450ec5024e0008093028a1d9a049c04d03a601841a6814501ae0e941c0809305c2032413484bb066e0bfc11181eb120208d455184c5099a070c11285a706ce0da41b5844104ce230c12b83b702ee081c2278469094617642ce82a306260eba049c1450eca05143ae838104ca13c426c8145009a035c1d283a7064e21342ca85990c5618bc3ad88b50ade) (ReplayFast.packedGroup 6 0x2141c783bb023623e404587450fd9006602887408023053c4db400d8dae08243544003800600644848019000615f400c889d0006003425b81bd007a000c00c804f0406003409b801100f9006600c83590005006605980190282013a00cc01d003e013c09b8018803f007c07f801d000627ec05387890f1a131c185820901fa111c2c085530ef200042ed8513094628d41b3839308d21dc425281ef00a20b643b5401f803a000c4fd86c2803b000c00f801d009e04dc353401d8006007400fc2f9001d007605386cb01aa1afa00cc00313f61bfa001c0190006027c0ab800d003a0d1402a401d807a0066006807b0006027c03b815700ba088c00e80190f15000e04c804b013e055c030800d003e26040ac802100760cec1c780410006171c1bb4099816e012e025803d801a07d4059803c80ef0064364404b80321e2c00c88b9016a1b24056833100950106453838f02ae01844768435091e0ae200cc019013e00340208171068a04f40ab805580ee09e41a2807702ca10cc03080c900a901de20f8a1080ab0594214809a8083003400c8061013e26041cf80bf02ae007c0578159004200ec170838f114e0b440648077030500ee05c833c804310c4068401f813e055c006804100420cec1c7801f05720bd42018407007605aa010c09f02ae003404c8a3300aa008401183a908b502660ab8099017328140ec4041813e055c1a180b9003e0e3c030839f086a010406640b9813e055c030800d0172055c04c842b140e211c04d40b99466016c0b283c708fa02e419e40d191da0d0c169838f13b2125c2a182f7087e00cc0c640c981d2092a063c8711112006c0f381a1076d02fe006807b003102de006807b80c204f411040198032027c00681f502ae000421780b3130628cc0b2814101e6085a00cc0b300c2003400c803d8282088200cc09f007a02d405b801900f600f200cc20702ae0184006800f00620d0406481bb03ba061422880ad06621644183859700321c5a05bc9b9013d02d6283809e807b027c0068001014e01840ab80b5085e25e41608a3302da12ec258803d00a2248c4c1800d12f21294217816d002e124424a845108b20adc0ea80b70c02110407580b3028102de1c289b30b2e21ac455837b127214d205ac6c3014e0dfc36586c7060e27e42ca88b50329027e04f87268167003410581fe813f0004027800d013e018409e813b015e005c10386ab071a029c33d861f0e521b741cd84f101fe26f406888510a96154c2628309098e14c42ed872504f6147c1a28a1308d21164280409f813e038402781410d560514390409f809e027c09e867a813f013c35580b3013e1b72059c137028a1a0a04fc09f0e41029e0fa80a6815f003410c407b80f61e22056c703016a1e52053c00d130101ee3c686ff0a561e2a036c0cf1295019e20889ce809f00344cd4045898e12a42c1892e803f056c002806106760e3c0634017802a00240418462801b072c00684f7039207d400b83910b72238c0da81a700a2007c10a88e907c60fe43ed88331046013c06083ee803f203c14484bd072207f40fa81e302fe2874359883f104a043c40040178396003427b84bd039207d40e28017097e069c4eb801f0d55005e0e5800d09ee12f40e481c5008a082c00b88e3003d01160068a35001a07d40e584bd0392011435580e70e7901160e58503038a050450e8017105e20b400f81f1072615742aa8147105206c417e401f80a2003c37086830832019a00bc6a50d5e1ae406a86b080270cac0db400d801a005c09d81f504160872006c1cd002e011409e8215039207d40e2800d003e2874036805106760e3c093801311da10d4032853d0fc202b4400406d817e01b406080670dca228c373401f801a005c022813d0392071400f8051143a02fc03680670dc501b6342868901421a1a00fc215002e0e7c0fa833b071e049c009806d086a042c1f9400d802e011409e81c903ea08542a681c512c2135426980b3001a08a41ec844102ba062c21a807b00a219ec10786dc801b02cc022821512c21354262831903ea13f40068529002e04f40e481c5014e19ec05b8051071e031c057801e816f02dc37289050dcd02de06880ff063a1ce4482873a8167072435540a790ea12040f1843f05e501160e68017039214dc2e88051014e06c40d9804512f602ca022c5d100a20114059c24102050116106839f059a23a41a1809d09060d94022818e814f072c00b8537039202dc05985d1140e281404b8847014d02ce2e8839f03ea035c4bd80d9062a0c5c07180e503ba07040e380b307660b4403b40b3892e05fc1a780b101661f3a072c183030a02a4535818f09160f041b382af06a21b7c40840e382c6058423e80a90886070206cc0d70ba208341cf81f507860efc16b8365013a01140c7848b030a05dc0ee848708fa070206bc5d100a208340fa80d901ae038c0b18161078e02a404d40e38ba2038c0c78a51043e08f452e810281af108417584c31406035a071c5d1059a114c04e818e81b310dc2d880d791fa070205bc1cb002e1744106839f039207d41f184a112f623a41a189cf06ca0f0c0c1818b04c607741ea83cf14ba070426b80b7064902fe29c86b8802f072439081cd002e002c364801700161b1c26e8017001602fc3654037898e13c425485c9110d005e0e581c9006e))) (q (q (ReplayFast.packedGroup 6 0x2d6001875e80c3018406c404180c20102058c061016902be03080ea814b018405240ad80c21532055c06113cd02a603080b88147018447f405d80c2017200cc061003100f6030803c814301840f4409780c2079a040c34701ed01f603080c680db02a4491405f87da00a202cc409081d005e15e8016809701fc1c58109139208b41304017871601fc1398517017a15c42924015804a019402f82d30686151a004c00115562274554806108ea11c400a8009091a24a409f801700f900261a28061050a00244c7401588ea01842448285002e12c404c4009836601ec00a8009029e012a028c0510d3d010e104830b0b2a27e41aa835305a900de1c28036803f053c00f402982a2127c02a4013879602ba006c2bd103d001e001813e800b0ee400182710026001c01480030d7a000c37a800304e214bc1dc8007001a001402183b900a7000c3b3404380fe03fc263830b01fa082429f85710aa6240c2ed80bd1292128c516835b08d208ac14b84510921003638586cf00861e9a003c01300060b4400680070f4a17143b7400d8da617141b64007800a000c003800d0026014c16883b9114e1c3c3d9879b04260824045807f00b1014e16883b9149e07cc07680ef00a61ebc44682bf14b6216424e89b48027001c001801300da0df40f9873080db000c3ac8013000e000c00282d10772053c03687bb128a0d9c4ac84f5122a254403d406d80061bd4174801300da00fc0038003000a0b441dc808b0412020436682c7045a084c40c884314a208f2040c209011613c41cd82d1029e03fc03f81230a9615042b4886b0522045c13d895901021e74066807b12290206163822d02020b62036c007000609c416883b90e261ee436a87bd0f4e07cc03f808b04121e7c1098059858e206450787fe80270ba40038347000609c400283b90656004c38986d50f7a1e9c29780ff01fa152c2a0886b120602f402c82ed094a039439940598456216c0ef4013800e0d1c001800507721d9c37a84f1098e12a4174803f06560c2c0f2894b0b020d7407f830f05da1b3c08a822b10b61b32006c2d110f6000c13883b900260034014c36d0e1e1ecc29587b0801b0b440038347077a0d9c0018271000a003436a87a700fe0fa4014879e801b004c00183b9001a1c2c36780438a561ea2006c01305a2001c1a383bd06ce0eac001800507720034354852107d21c24014c0c3149e016445b803900750036254832b00521b5c00684c709e201b4050402981fe01fc43383e9017a02b452482bf116d004e1688007068e0ef41b3887b0756000c00287af0f4a1b4c03f83e90f3a02dc5278a6f116d001e001813f05a20014003801302320f0c1b385ae802704fc03987dd14de293c087834e800f001c0398a8f14de039a003c37913a2028c05580b10fcd001600182d107720184003800500e6294407584db022500161688005023a0aba002c00700c2010c07582d1062e0c84124824f078604fc0028427085e0202002c3b90e6a001c030804301c61cbc003806104e2010c06f846905a20c5c1e1813f064203ac00280c7139e00a407d8733038a004c3b18423012d02b6366879d0a561e82040c32f0871010e16883b909b60432003c04307e20b440a780cb0102009404b800710ba05ca003c859000e1152040c08105a2042a04bc2d1029e0eac1a2813f021a112c056404381960b440398097008625445288a6f01a20fc40a780dd023e007c249411f87e20f4427f8153068a02ba06ec3430126090c06e887a8227044c08ec36702330eec12f83c08177068405d40df85a20432050c0a101be155a08ac335098e13c41cd838905ba0a742c088b506c2162c08e892e821f1cac163872c815b074c05640dd827e12cc06e404f809e0db2086c2b305620c5c4dd410b821612bc3f2410b895e153a00fc401003d04163af800b0d79028e3fa80a31021040e1cc82a481e715241b88456809f1b4c36a804f0dad00460dc81ab0209003e008800e816b02d40074017802e003a075c21f001d0296052800e81cf0e1c00740e5885a003a071c435001d027e04f800e8133026400740e1824a003a06cca73001d035e0c0800e81ab056c00740d182fa003a066c177001d032e0ab800e8193116400740c78316003a05fc45f001d02e60c1800e816f05d4007401f88960152008c01f002102d600f80c68167007c4f840a5803e0292057c01f05cd02b600f8504814f007c272409f803e046204dc01f0605026600f84408127007c20d4085803e236203ec01f0b8101ee00f88ba80ef007c438405d803e21ca02ac01f07b9006e00f801a809f0e142e9404b81060062020c463001d00f60c2800e8077007c0a789c48063118400740218afa003a00fc0030c6100760308187001d000e001800e80330624007c01d0e961aec00586e90d761d0400c800f096a1d4444e8092803b00643a0801d003e229c0e683050976032a00fc01909c2007200cc74f00321d2c35d8021001616442ca88b50e82003c34586e9003e109428e8752803f007c3a0402180321aec3a0874b0016003c37482f9003f00c43a840198e9e0064174801d9526255c3a040198032007c00e82a90dd1007e00e8021003e1bca010c01d003e1bbc00e833b071e04cc1dd86eb05a2064c376401f86ae1d0200ec01d02661aec07f81e50ea500763a08a590676) (ReplayFast.packedGroup 6 0x164007801381c6008a007c0070a920a1c1b78329011203cc00b81690696046c03080b51446033c48d84d3012622ca002c00f00260064000800500b90066009825500120002009c0b5001e014c009800100b2008c23c82cb011600bc10384848027027c024400f8026003c01180b501fe0e04291401589de13c407080c680170af45304007800e027c029800701c6002c009c0010023001402c400b8002001c00580b501ce065c06384f104fa064c15e80b9002e253c0e8825c800f00040038011000a027403288148023008c0458037066602d2007c00b0169001600a80d90026004400782d1003a00640028aaf003500761a182491472019a00dc0130022003c00d84a1139e01f200dc01501b2004c008800f00b602ba00ac2550026004400782d1002a006c15a8019155e001200dc057015d005612a80e900f9004e01480d9150a0ee40098345068e065c00d841300d2005c0128027007e12a426380148027004c00e800f002201f4239819700de007c15583210052036423b8a85029e0ee416884970826001442383a11276081c0ee81c100f6005c0348335004a0114013401f801e004403e801307720b4400e8477016e211c0028473073e0eec1e1849706ca0d9c157804f025a0c94051826d00be014400f4029950a004400782d104920d0c53d8243005a01f2013c029009a01040234025804e00d40208774803b0b440078492802b268411f822d0096030401840138022003c01e4011804a00cc01582d1002a0d9c4ac836906ca052c007839f0216007424b849309c601cc002847301aa025402780b30162004c00883190135009600a836705a200e41578251004900e601c8025804a00cc00782d100c6059c24b4033805600541c7803306ce003c1688249068622dc53d826f007200940b3801d14ca030c01d402b802a0e3c0198367005622dc5048a7a8027052c1f8801300a900ae015808300d601c2009c01300d901c6168801506ce0abc1908317056211cc4ac836906ca052c007849707e2015400983f1073e01b606584c08007000c2974065800614ea030c0030c59017600187ac80b3000c3ad404d80061e9a025c0030d39011e00186a0806f000c348403580061a8a018c0030d9d00a600186d4804f000c36b402380061bd200ac0150037003c1688496802b0b444a288ed002a006c143802302ce0444085402387e210e40b984050565006e1688943055d005616883c1002a23b41688945000a0254096801b06e2035402680a480370fc44ac80cb0871005600a800f0039005601589ec801f000c00782d1002a122400d810d025a0aea007c01505a212240118367055a0c7c4ac836b06d20fac0508445001e00a4051400f8a22003a011c2d1002a122406d810d07d60eec18b834712a2009c01c806501ea008c20e8167038600a40dd40278006005424482d107760c5c156837306e202b405080970232005416880d1114e0674440848901b608ec08680b3006a0694043816b0171006e1e183c1062e0b1200ac01505a2125401383670062006c02389228063009c1b5801500b20b4424a8477087e0fdc0688055033e0172013c003004e0ee4109803105a20f040138015025a035c085403185a2005452788a70476125402c804b004e10fc06c8451003600c4030888103c200dc206406180da02a202cc14d0296006a025c4770131009e168849508ee009c0568098804f005452782d1092a009c02580050155012e1b5836905ca0b441dc839f0096094c0278131076a0c942668059012d013e18d812b0785012e1b583670269009e1688495087e0f041dd83170636009c025882b055d012e1ed83cb05a201d4094808480830b1c025402780060b4408c401b82de02e200ac015017e035c030401588a20b4401880c9017e229c013854301b2005400d80650082125423b809900ee00de00180a905a2125423b8041114e0ee400280a7033e005c0838069012e081c17b804f038a06bc01b401b85a20d1c0c883bb01e203bc1b381c3037625640144015817e0b444538543004e052c01280d1092a11dc04c8015068e06441dd80ed01de006c01c80cb00c5006e1b58367004a052c03c82af04a202ec00d40158196005201bc0030f5200dc3d3406185a2229c2a1849500c2064407882f70569018616888a70a8603a2028c3c70792121c16888a700a20ff4016823d04920d0c42e8a09048501461e383c9090e108c213803d00de211c4e780030386076c1d080048093000c36b800b0f69005e00187628013000c06f809f07460ee4004833b071e005c29084fd00e209aa00bc0030012037c04080170eb1002600183b901be002404f80d9009204fc02880ff011a1e8c3d58061021202f405c81cf019613aa046c003054e1d7400180e50eb1014600183b900120142040c00301b9012600183b901be002404f80d900920146388870b0a421c34387806101f21c4a024c0030772037c06c80490f461eac03f822d1066264c3fb40498006037c153800901b201243d780e50f49012606c824701be0a9c04680e7018a066c13980e50092033c05e808100a1039e001875881cb01fc28b822d0ae22a0a071c0030209037e00186bc813f027c05c40dd87721d6a04fc211015a027c00040618722018206cc0030ead012e060804a819b000c0a140c780061d9205cc0030e39)) (q (ReplayFast.packedGroup 2 0x4bc44a829f018e000c07380530326002c00b8579115e01a415e807f04fa15a454182950456114411680d905a6034a008c023000a000400780ff011e039c029838b04fa11bc00a8103152d003e00980050122046c14d80cd152100160008011000a004c05a8053089a031c0108043002d0016008800501b2) (ReplayFast.packedGroup 1 0x6f8007000a0a6c000800f011e000c00482d3155e027400680e68007001c002829b0002003c1a380110272)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16080 : (runProg 6 (evenMask 217) (s16080,get4 s16080 0) p16080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h24 h27 h64 h78 h87 h90 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u88 := (R u24 Z1201 24)
  have u20 := (R u24 (R u23 (R u8 Z1207 8) 23) 24)
  have u32 := (R u24 (R u23 (R u8 Z1209 8) 23) 24)
  have u56 := (R u24 (R u23 (R u8 Z1211 8) 23) 24)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16080 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7015 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1558 90),(R u113 Z2602 113),(R Z4172 u78 78)⟩,⟨(R (R Z294 u72 72) u78 78),(R u45 Z1904 45),(R Z2836 u87 87),(R Z4946 u20 20)⟩,⟨(R u45 Z625 45),(R u43 Z2212 43),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5254 u27 27) u56 56) u91 91)⟩,⟨Z1140,(R u45 Z2333 45),Z3707,(R (R Z5695 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7172 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1677 u88 88) u128 128),Z2664,(R (R Z4273 u20 20) u32 32)⟩,⟨(R u8 Z354 8),Z2020,(R u113 Z2934 113),(R Z5019 u32 32)⟩,⟨(R Z747 u16 16),(R u107 Z2239 107),(R Z3236 u64 64),(R (R (R Z5358 u20 20) u27 27) u91 91)⟩,⟨(R u93 Z1299 93),(R u109 (R u107 Z2419 107) 109),Z3764,(R Z5760 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7781 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1781,(R u113 Z2712 113),(R (R (R Z4499 u27 27) u56 56) u91 91)⟩,⟨Z472,(R u8 Z2056 8),(R u90 Z2992 90),(R (R (R Z5132 u27 27) u78 78) u91 91)⟩,⟨(R (R Z825 u72 72) u78 78),(R u107 Z2272 107),Z3452,(R (R (R (R Z5444 u22 22) u27 27) u32 32) u91 91)⟩,⟨(R u90 Z1358 90),(R Z2485 u128 128),Z3861,Z5805⟩⟩,⟨⟨(R Z189 u72 72),Z1869,Z2775,(R Z4624 u102 102)⟩,⟨Z565,(R u109 (R u107 Z2129 107) 109),(R Z3075 u64 64),(R Z5203 u20 20)⟩,⟨(R (R Z983 u87 87) u91 91),(R u45 Z2312 45),Z3613,(R (R (R (R Z5668 u27 27) u32 32) u56 56) u91 91)⟩,⟨(R u93 Z1507 93),(R u49 Z2525 49),(R (R Z4076 u27 27) u91 91),(R (R Z6862 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7026 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u23 Z1592 23),(R u113 Z2612 113),(R (R Z4205 u27 27) u91 91)⟩,⟨Z300,(R Z1939 u102 102),Z2867,(R Z4951 u20 20)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u43 Z2217 43),(R Z3179 u64 64),(R Z5268 u32 32)⟩,⟨Z1146,(R u45 Z2337 45),Z3715,(R (R Z5699 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7299 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u113 (R u65 Z1723 65) 113),Z2669,(R (R Z4340 u22 22) u102 102)⟩,⟨(R u8 Z360 8),Z2038,Z2958,(R (R Z5063 u32 32) u78 78)⟩,⟨Z752,(R u43 Z2244 43),(R Z3261 u128 128),(R (R (R Z5362 u20 20) u27 27) u91 91)⟩,⟨(R u90 Z1341 90),(R Z2456 u64 64),Z3773,(R (R Z5767 u32 32) u102 102)⟩⟩,⟨⟨Z141,(R u107 Z1815 107),(R u113 Z2719 113),(R (R Z4512 u27 27) u91 91)⟩,⟨(R u90 Z501 90),(R u8 Z2064 8),(R u43 Z3011 43),(R (R (R Z5136 u27 27) u78 78) u91 91)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u107 Z2276 107),Z3460,(R (R (R Z5448 u22 22) u27 27) u91 91)⟩,⟨(R u90 Z1450 90),(R u113 Z2507 113),Z3874,(R (R Z6026 u64 64) u128 128)⟩⟩,⟨⟨Z194,Z1879,Z2787,(R Z4648 u102 102)⟩,⟨(R Z590 u16 16),Z2155,Z3102,(R (R (R Z5210 u22 22) u27 27) u91 91)⟩,⟨Z1035,(R u109 Z2316 109),Z3641,(R (R Z5674 u27 27) u91 91)⟩,⟨(R u93 Z1516 93),(R u49 Z2532 49),(R Z4108 u56 56),Z6895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7062 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1614 93),(R u113 Z2617 113),Z4220⟩,⟨(R u23 Z320 23),Z1965,(R (R Z2888 u88 88) u128 128),(R (R (R Z4992 u27 27) u32 32) u91 91)⟩,⟨(R Z692 u16 16),(R u43 Z2224 43),(R Z3207 u128 128),(R Z5274 u32 32)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u109 Z2358 109),Z3735,(R (R (R Z5703 u27 27) u56 56) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7377 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1754,Z2673,(R (R (R Z4476 u27 27) u32 32) u91 91)⟩,⟨(R u24 (R u8 Z369 8) 24),Z2046,(R u90 Z2976 90),(R (R Z5083 u20 20) u78 78)⟩,⟨Z773,(R u43 Z2248 43),Z3327,(R (R Z5379 u20 20) u32 32)⟩,⟨(R u90 Z1347 90),(R (R Z2460 u16 16) u64 64),Z3823,(R Z5777 u32 32)⟩⟩,⟨⟨Z175,(R u107 Z1828 107),Z2734,(R Z4572 u32 32)⟩,⟨(R u43 Z519 43),Z2083,(R u107 Z3033 107),(R (R Z5151 u32 32) u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2299 45),Z3465,(R (R (R Z5452 u22 22) u27 27) u91 91)⟩,⟨(R u90 Z1454 90),(R u113 Z2512 113),Z3881,Z6725⟩⟩,⟨⟨(R u65 Z227 65),Z1885,Z2815,Z4708⟩,⟨Z608,Z2178,(R u45 Z3108 45),(R Z5220 u22 22)⟩,⟨(R Z1040 u88 88),(R u109 Z2325 109),Z3671,(R (R (R Z5682 u27 27) u91 91) u102 102)⟩,⟨(R (R (R (R Z1541 u22 22) u26 26) u29 29) u32 32),(R u113 Z2552 113),(R (R Z4132 u22 22) u78 78),Z6911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1673 u88 88) u128 128),Z2659,Z4246⟩,⟨(R Z348 u72 72),Z1969,(R u49 Z2902 49),(R (R Z5000 u27 27) u91 91)⟩,⟨(R Z697 u16 16),(R u107 Z2229 107),Z3211,Z5302⟩,⟨Z1254,(R u45 (R u43 Z2393 43) 45),Z3760,(R (R Z5707 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1777,Z2678,(R (R Z4492 u27 27) u91 91)⟩,⟨(R u65 Z440 65),Z2050,(R u90 Z2987 90),(R (R Z5087 u20 20) u78 78)⟩,⟨Z810,(R u43 Z2252 43),Z3432,(R (R Z5394 u20 20) u102 102)⟩,⟨(R u90 Z1353 90),Z2479,Z3854,(R Z5786 u32 32)⟩⟩,⟨⟨Z182,Z1858,Z2764,(R Z4588 u32 32)⟩,⟨(R u107 Z547 107),(R (R Z2099 u72 72) u102 102),Z3052,(R Z5164 u78 78)⟩,⟨Z922,(R u45 Z2308 45),Z3553,(R (R (R (R Z5664 u27 27) u32 32) u91 91) u102 102)⟩,⟨Z1459,(R u113 Z2518 113),Z3885,(R Z6773 u16 16)⟩⟩,⟨⟨Z244,Z1889,Z2821,(R (R Z4925 u27 27) u91 91)⟩,⟨Z614,Z2204,(R u109 Z3143 109),(R (R (R Z5250 u27 27) u91 91) u102 102)⟩,⟨(R Z1091 u87 87),Z2329,Z3682,(R (R Z5688 u27 27) u91 91)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R u113 Z2556 113),(R Z4156 u78 78),Z6944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7016,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1560,(R u113 Z2603 113),(R (R Z4176 u56 56) u78 78)⟩,⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R u45 Z1905 45),(R Z2837 u87 87),(R Z4947 u20 20)⟩,⟨(R u45 Z627 45),(R u43 Z2213 43),Z3158,(R (R Z5255 u27 27) u91 91)⟩,⟨(R Z1142 u88 88),(R u45 Z2334 45),Z3708,(R (R Z5696 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u49 (R u1 Z1688 1) 49),Z2665,(R (R Z4275 u20 20) u32 32)⟩,⟨(R u24 (R u8 Z356 8) 24),Z2021,Z2942,(R Z5020 u32 32)⟩,⟨(R Z748 u16 16),(R u107 Z2240 107),Z3237,(R (R (R (R Z5359 u20 20) u27 27) u56 56) u91 91)⟩,⟨(R u90 Z1335 90),(R u109 (R u107 Z2420 107) 109),Z3765,(R (R Z5761 u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7797,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1782 u102 102),(R u113 Z2713 113),(R (R (R Z4500 u27 27) u56 56) u91 91)⟩,⟨(R u90 Z488 90),(R u8 Z2058 8),Z2993,(R (R (R Z5133 u27 27) u78 78) u91 91)⟩,⟨(R (R Z827 u72 72) u78 78),(R u107 Z2273 107),Z3454,(R (R (R Z5445 u22 22) u27 27) u91 91)⟩,⟨(R u90 Z1359 90),(R Z2486 u128 128),Z3863,Z5806⟩⟩,⟨⟨(R Z190 u72 72),Z1870,Z2778,(R Z4628 u102 102)⟩,⟨Z579,(R u109 (R u107 Z2139 107) 109),(R Z3099 u128 128),(R (R Z5204 u20 20) u56 56)⟩,⟨(R (R Z984 u87 87) u91 91),(R u109 Z2313 109),Z3620,(R (R (R Z5669 u27 27) u32 32) u91 91)⟩,⟨(R u93 Z1513 93),(R u49 Z2527 49),Z4088,Z6872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7036 u64 64) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1601 93),(R u113 Z2613 113),(R (R Z4206 u27 27) u91 91)⟩,⟨(R u23 (R u8 Z308 8) 23),Z1949,Z2869,(R (R (R Z4954 u22 22) u27 27) u91 91)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u43 Z2221 43),(R Z3181 u64 64),(R (R Z5269 u32 32) u102 102)⟩,⟨(R Z1147 u88 88),(R u45 Z2338 45),Z3716,(R (R Z5700 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7317 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1731,Z2670,(R (R (R Z4473 u27 27) u32 32) u91 91)⟩,⟨(R u24 (R u8 Z363 8) 24),Z2041,Z2963,(R (R (R (R Z5076 u20 20) u27 27) u78 78) u91 91)⟩,⟨Z755,(R u43 Z2245 43),Z3263,(R (R Z5373 u20 20) u32 32)⟩,⟨(R u90 Z1342 90),(R Z2457 u16 16),Z3794,(R Z5768 u32 32)⟩⟩,⟨⟨(R u8 Z146 8),(R u107 Z1818 107),(R u113 Z2720 113),(R Z4556 u32 32)⟩,⟨(R u90 Z505 90),(R u8 Z2067 8),(R u43 Z3016 43),(R (R (R Z5137 u27 27) u78 78) u91 91)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2277 107),Z3462,(R (R (R Z5449 u22 22) u27 27) u91 91)⟩,⟨(R u90 Z1451 90),(R u113 Z2508 113),Z3875,(R (R Z6098 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z1882,(R u23 Z2802 23),(R Z4680 u56 56)⟩,⟨Z593,Z2175,(R Z3103 u128 128),(R (R Z5214 u22 22) u102 102)⟩,⟨(R Z1036 u88 88),(R u109 Z2317 109),Z3652,(R (R Z5675 u27 27) u91 91)⟩,⟨(R u93 Z1517 93),(R u113 Z2549 113),Z4116,Z6898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7065 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1623 u87 87) u91 91),Z2628,(R Z4224 u102 102)⟩,⟨Z341,Z1966,(R (R Z2890 u88 88) u128 128),(R (R Z4996 u27 27) u91 91)⟩,⟨(R Z693 u16 16),(R u43 Z2225 43),(R Z3208 u128 128),(R Z5275 u32 32)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u109 Z2361 109),Z3756,(R (R (R Z5704 u27 27) u56 56) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1755,Z2674,(R (R Z4480 u27 27) u91 91)⟩,⟨(R u24 (R u8 Z372 8) 24),Z2047,(R u90 Z2982 90),(R (R (R Z5084 u20 20) u56 56) u78 78)⟩,⟨Z774,(R u43 Z2249 43),Z3392,(R (R Z5380 u20 20) u32 32)⟩,⟨(R u90 Z1348 90),Z2472,Z3830,(R Z5778 u32 32)⟩⟩,⟨⟨Z176,Z1833,(R (R Z2756 u22 22) u56 56),(R (R Z4576 u32 32) u56 56)⟩,⟨(R u43 Z530 43),Z2092,(R u107 Z3037 107),(R (R Z5154 u32 32) u78 78)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R u45 Z2300 45),Z3467,(R (R (R Z5453 u22 22) u27 27) u91 91)⟩,⟨(R u90 Z1455 90),(R u113 Z2513 113),Z3882,(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z1886,Z2816,(R Z4720 u56 56)⟩,⟨Z609,Z2201,(R u109 Z3134 109),(R Z5221 u22 22)⟩,⟨(R Z1041 u88 88),(R u109 Z2326 109),Z3672,(R (R (R (R Z5683 u27 27) u56 56) u91 91) u102 102)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R u113 Z2553 113),(R (R (R Z4142 u27 27) u78 78) u91 91),(R (R Z6916 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7152,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1674 u128 128),Z2660,Z4248⟩,⟨(R (R Z349 u72 72) u87 87),Z1996,Z2916,(R (R Z5001 u27 27) u91 91)⟩,⟨Z724,(R u107 Z2230 107),(R Z3232 u64 64),(R (R (R (R Z5315 u20 20) u22 22) u27 27) u91 91)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R u45 (R u43 Z2394 43) 45),Z3761,(R Z5755 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7478 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1778 u102 102),(R u49 Z2682 49),(R (R Z4496 u27 27) u91 91)⟩,⟨Z455,Z2051,(R u90 Z2988 90),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91)⟩,⟨Z813,(R u107 Z2269 107),Z3433,(R (R Z5395 u20 20) u102 102)⟩,⟨(R u90 Z1354 90),(R Z2482 u128 128),Z3858,(R Z5787 u32 32)⟩⟩,⟨⟨Z183,Z1859,Z2769,(R Z4592 u102 102)⟩,⟨(R u107 Z551 107),(R (R Z2101 u72 72) u102 102),Z3056,(R (R Z5171 u78 78) u102 102)⟩,⟨(R u90 Z926 90),(R u45 Z2309 45),Z3586,(R (R (R Z5665 u27 27) u32 32) u91 91)⟩,⟨(R Z1464 u91 91),(R u113 Z2519 113),Z3886,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z247,Z1890,Z2827,(R (R (R Z4940 u20 20) u27 27) u91 91)⟩,⟨Z615,Z2205,(R u109 Z3145 109),(R (R Z5251 u27 27) u91 91)⟩,⟨Z1127,(R u45 Z2330 45),Z3683,(R (R (R Z5689 u27 27) u56 56) u91 91)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R u113 Z2558 113),(R (R Z4160 u78 78) u102 102),(R (R Z6970 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7021 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 Z1563 90),(R u113 Z2604 113),(R Z4184 u78 78)⟩,⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R u109 Z1930 109),(R Z2838 u87 87),(R Z4949 u20 20)⟩,⟨(R u109 Z657 109),(R u43 Z2214 43),Z3167,(R (R Z5256 u27 27) u91 91)⟩,⟨(R Z1143 u88 88),(R u45 Z2335 45),Z3710,(R (R Z5697 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7271 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u113 (R u65 Z1714 65) 113),Z2666,(R Z4280 u20 20)⟩,⟨(R u8 Z357 8),Z2022,Z2946,(R (R Z5057 u20 20) u78 78)⟩,⟨(R Z749 u16 16),(R u107 Z2241 107),(R Z3258 u128 128),(R (R (R Z5360 u20 20) u27 27) u91 91)⟩,⟨(R u90 Z1336 90),(R u109 (R u107 Z2421 107) 109),Z3767,(R (R Z5765 u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7841 u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1784,(R u113 Z2714 113),(R (R Z4504 u27 27) u91 91)⟩,⟨(R u90 Z495 90),Z2060,Z2999,(R (R (R (R Z5134 u27 27) u56 56) u78 78) u91 91)⟩,⟨(R (R Z829 u72 72) u78 78),(R u107 Z2274 107),Z3455,(R (R (R (R Z5446 u22 22) u27 27) u91 91) u102 102)⟩,⟨Z1413,(R u49 Z2505 49),Z3866,Z5842⟩⟩,⟨⟨(R Z192 u72 72),Z1875,(R Z2781 u102 102),(R Z4632 u102 102)⟩,⟨(R Z587 u16 16),(R u109 (R u107 Z2140 107) 109),(R Z3100 u128 128),(R Z5205 u20 20)⟩,⟨(R (R Z988 u87 87) u91 91),(R u109 Z2314 109),Z3635,(R (R (R Z5670 u27 27) u32 32) u91 91)⟩,⟨(R u93 Z1514 93),(R u49 Z2530 49),(R Z4092 u102 102),(R (R Z6873 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7052 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1602 93),(R u113 Z2614 113),(R (R Z4207 u27 27) u91 91)⟩,⟨(R u8 Z309 8),Z1962,Z2872,(R Z4960 u22 22)⟩,⟨Z677,(R u43 Z2222 43),(R Z3182 u64 64),(R Z5270 u32 32)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u45 Z2339 45),Z3719,(R (R Z5701 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7362 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1742,Z2671,(R (R (R Z4474 u27 27) u32 32) u91 91)⟩,⟨(R u24 (R u8 Z365 8) 24),Z2043,(R Z2968 u26 26),(R (R Z5079 u20 20) u78 78)⟩,⟨Z758,(R u43 Z2246 43),Z3322,(R (R (R Z5374 u20 20) u32 32) u102 102)⟩,⟨(R u90 Z1343 90),(R (R Z2458 u16 16) u64 64),Z3810,(R Z5773 u32 32)⟩⟩,⟨⟨(R u8 Z152 8),(R u107 Z1819 107),(R u113 Z2726 113),(R (R Z4560 u32 32) u102 102)⟩,⟨(R Z507 u78 78),Z2080,(R u107 Z3028 107),(R (R Z5148 u32 32) u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2278 107),Z3463,(R (R (R (R Z5450 u22 22) u27 27) u56 56) u91 91)⟩,⟨(R u90 Z1452 90),(R u113 Z2509 113),Z3876,Z6713⟩⟩,⟨⟨(R u65 Z225 65),Z1883,(R u23 Z2805 23),Z4692⟩,⟨Z596,Z2176,(R Z3104 u128 128),(R Z5215 u22 22)⟩,⟨(R Z1037 u88 88),(R u109 Z2319 109),Z3653,(R (R (R Z5676 u27 27) u56 56) u91 91)⟩,⟨(R u93 Z1518 93),(R u113 Z2550 113),Z4120,(R (R Z6900 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1657,Z2636,Z4232⟩,⟨Z344,Z1967,(R (R Z2891 u88 88) u128 128),(R (R (R Z4998 u27 27) u56 56) u91 91)⟩,⟨(R Z694 u16 16),(R u107 Z2226 107),Z3209,Z5279⟩,⟨(R u24 (R u23 Z1157 23) 24),(R (R Z2381 u78 78) u102 102),Z3758,(R (R Z5705 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,(R Z7384 u16 16),Z87,Z87⟩,Z1771,Z2675,(R (R (R Z4484 u27 27) u91 91) u102 102)⟩,⟨(R (R u8 Z375 8) u16 16),Z2048,Z2984,(R (R Z5085 u20 20) u78 78)⟩,⟨Z776,(R u43 Z2250 43),Z3395,(R (R Z5381 u20 20) u32 32)⟩,⟨(R u90 Z1349 90),Z2474,Z3835,(R Z5782 u32 32)⟩⟩,⟨⟨Z177,Z1837,(R (R Z2757 u22 22) u56 56),(R Z4584 u32 32)⟩,⟨(R u107 Z542 107),(R (R Z2097 u72 72) u102 102),(R u107 Z3042 107),(R (R Z5155 u32 32) u78 78)⟩,⟨(R (R Z906 u20 20) u22 22),(R u45 Z2301 45),Z3491,(R Z5494 u22 22)⟩,⟨Z1457,(R u113 Z2515 113),Z3883,(R Z6732 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z1887,Z2818,Z4732⟩,⟨Z611,Z2202,(R u109 Z3139 109),(R (R (R Z5248 u27 27) u32 32) u91 91)⟩,⟨(R u93 Z1076 93),(R u109 Z2327 109),Z3675,(R (R (R Z5686 u27 27) u91 91) u102 102)⟩,⟨(R u93 Z1547 93),(R u113 Z2554 113),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z6926 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z7157 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1675 u88 88) u128 128),Z2661,Z4252⟩,⟨(R (R Z350 u72 72) u87 87),Z2017,(R u113 Z2921 113),(R (R Z5013 u32 32) u102 102)⟩,⟨Z736,(R u107 Z2233 107),(R Z3234 u64 64),(R (R (R (R Z5353 u20 20) u27 27) u32 32) u91 91)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R u45 (R u43 Z2395 43) 45),Z3762,(R Z5758 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7722 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1779 u102 102),(R u49 Z2693 49),(R (R (R Z4497 u27 27) u56 56) u91 91)⟩,⟨Z459,(R u8 Z2053 8),(R u90 Z2990 90),(R (R (R (R Z5128 u27 27) u32 32) u78 78) u91 91)⟩,⟨Z822,(R u107 Z2270 107),Z3434,(R (R Z5408 u20 20) u56 56)⟩,⟨(R u90 Z1355 90),Z2483,Z3859,(R Z5788 u32 32)⟩⟩,⟨⟨Z187,Z1862,Z2771,Z4596⟩,⟨(R u107 Z556 107),(R u45 (R u43 Z2103 43) 45),Z3061,(R (R (R Z5196 u20 20) u27 27) u91 91)⟩,⟨(R u90 Z927 90),(R u45 Z2310 45),Z3601,(R (R (R Z5666 u27 27) u32 32) u91 91)⟩,⟨(R u93 Z1503 93),(R u113 Z2521 113),(R Z4052 u78 78),Z6812⟩⟩,⟨⟨(R u8 Z258 8),(R u45 Z1892 45),Z2830,(R Z4943 u20 20)⟩,⟨Z618,Z2206,(R u109 (R u93 Z3147 93) 109),(R (R Z5252 u27 27) u91 91)⟩,⟨Z1128,(R u45 Z2331 45),Z3684,(R (R Z5693 u27 27) u91 91)⟩,⟨(R u93 Z1554 93),Z2574,(R Z4166 u78 78),Z6995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1572,(R u113 Z2605 113),(R Z4188 u78 78)⟩,⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R u109 Z1931 109),(R Z2839 u87 87),(R Z4950 u20 20)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u43 Z2216 43),Z3176,(R (R Z5257 u27 27) u91 91)⟩,⟨(R Z1145 u88 88),(R u45 Z2336 45),Z3712,(R (R (R Z5698 u27 27) u56 56) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7277 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u113 (R u65 Z1720 65) 113),Z2667,(R (R (R Z4324 u22 22) u27 27) u91 91)⟩,⟨(R u24 (R u8 Z359 8) 24),Z2032,Z2949,(R (R (R Z5061 u27 27) u78 78) u91 91)⟩,⟨Z750,(R u43 Z2243 43),(R Z3260 u128 128),(R (R (R Z5361 u20 20) u27 27) u91 91)⟩,⟨(R u90 Z1337 90),Z2435,Z3769,(R (R Z5766 u32 32) u102 102)⟩⟩,⟨⟨(R u65 Z130 65),(R u43 Z1789 43),(R u113 Z2718 113),(R (R Z4508 u27 27) u91 91)⟩,⟨(R u90 Z499 90),(R u8 Z2062 8),(R u43 Z3005 43),(R (R (R Z5135 u27 27) u78 78) u91 91)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2275 107),Z3458,(R (R (R Z5447 u22 22) u27 27) u91 91)⟩,⟨(R (R (R (R Z1434 u20 20) u26 26) u27 27) u32 32),(R u113 Z2506 113),Z3868,Z5862⟩⟩,⟨⟨(R Z193 u72 72),Z1876,(R Z2783 u102 102),(R (R Z4636 u56 56) u102 102)⟩,⟨(R Z588 u16 16),(R u109 (R u107 Z2141 107) 109),(R Z3101 u128 128),(R Z5206 u20 20)⟩,⟨Z1031,(R u109 Z2315 109),Z3639,(R (R (R Z5671 u27 27) u32 32) u91 91)⟩,⟨(R u93 Z1515 93),(R u49 Z2531 49),Z4100,(R Z6885 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7054 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1608,(R u113 Z2616 113),(R (R Z4208 u27 27) u91 91)⟩,⟨(R u23 (R u8 Z310 8) 23),Z1964,Z2878,(R Z4961 u22 22)⟩,⟨Z688,(R u43 Z2223 43),(R Z3206 u128 128),(R Z5271 u32 32)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R u109 Z2356 109),Z3733,(R (R (R Z5702 u27 27) u56 56) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7375 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1745,Z2672,(R (R (R Z4475 u27 27) u32 32) u91 91)⟩,⟨(R u8 Z366 8),Z2044,Z2973,(R (R (R Z5080 u20 20) u78 78) u102 102)⟩,⟨Z772,(R u43 Z2247 43),Z3325,(R (R Z5376 u20 20) u32 32)⟩,⟨(R u90 Z1344 90),(R (R Z2459 u16 16) u64 64),Z3814,(R Z5776 u32 32)⟩⟩,⟨⟨(R u8 Z159 8),(R u107 Z1827 107),Z2731,(R Z4568 u32 32)⟩,⟨Z512,Z2081,(R u107 Z3031 107),(R (R (R Z5149 u32 32) u78 78) u102 102)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2294,Z3464,(R (R (R Z5451 u22 22) u27 27) u91 91)⟩,⟨(R u90 Z1453 90),(R u113 Z2511 113),Z3880,(R Z6715 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z1884,(R u23 Z2807 23),(R Z4696 u56 56)⟩,⟨Z602,Z2177,Z3105,(R (R Z5218 u22 22) u56 56)⟩,⟨(R Z1038 u88 88),(R u109 Z2322 109),Z3654,(R (R (R Z5681 u27 27) u91 91) u102 102)⟩,⟨Z1519,(R u113 Z2551 113),(R Z4124 u78 78),Z6910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7131,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1672 u88 88),(R (R Z2650 u20 20) u56 56),(R Z4240 u56 56)⟩,⟨(R (R Z347 u72 72) u87 87),Z1968,(R (R Z2892 u88 88) u128 128),(R (R Z4999 u27 27) u91 91)⟩,⟨(R Z695 u16 16),(R u107 Z2228 107),(R Z3210 u128 128),(R Z5291 u102 102)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R u45 (R u43 Z2383 43) 45),Z3759,(R (R Z5706 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z7392 u16 16),Z88,Z88⟩,Z1772,Z2676,(R (R Z4488 u27 27) u91 91)⟩,⟨(R u65 Z434 65),Z2049,(R u90 Z2985 90),(R (R Z5086 u20 20) u78 78)⟩,⟨Z809,(R u43 Z2251 43),Z3399,(R Z5384 u20 20)⟩,⟨(R u90 Z1350 90),Z2476,Z3845,(R (R Z5785 u32 32) u56 56)⟩⟩,⟨⟨Z181,Z1840,Z2762,(R Z4586 u32 32)⟩,⟨(R u107 Z545 107),(R (R Z2098 u72 72) u102 102),(R Z3047 u91 91),(R (R Z5156 u32 32) u78 78)⟩,⟨(R u90 Z920 90),(R u45 Z2306 45),Z3495,(R (R (R Z5663 u27 27) u32 32) u91 91)⟩,⟨Z1458,(R u113 Z2516 113),Z3884,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z1888,Z2819,(R (R Z4905 u20 20) u78 78)⟩,⟨Z613,Z2203,(R u109 (R u93 Z3141 93) 109),(R (R Z5249 u27 27) u91 91)⟩,⟨(R u93 Z1077 93),(R u109 Z2328 109),Z3680,(R (R Z5687 u27 27) u91 91)⟩,⟨(R u93 Z1549 93),(R u113 Z2555 113),(R (R Z4152 u32 32) u78 78),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7162 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1676 u88 88) u128 128),Z2663,(R (R (R Z4268 u20 20) u27 27) u91 91)⟩,⟨(R (R Z351 u72 72) u87 87),Z2018,(R u113 Z2928 113),(R Z5015 u32 32)⟩,⟨(R Z746 u16 16),(R u107 Z2238 107),(R Z3235 u64 64),(R (R (R Z5357 u20 20) u27 27) u91 91)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R u109 (R u107 Z2409 107) 109),Z3763,(R Z5759 u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7775 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1780 u102 102),(R u113 Z2708 113),(R (R (R Z4498 u27 27) u56 56) u91 91)⟩,⟨Z466,Z2054,(R u90 Z2991 90),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102)⟩,⟨(R (R Z824 u72 72) u78 78),(R u107 Z2271 107),Z3451,(R Z5411 u20 20)⟩,⟨(R u90 Z1356 90),(R Z2484 u128 128),Z3860,Z5796⟩⟩,⟨⟨(R Z188 u72 72),Z1863,Z2773,Z4620⟩,⟨(R Z559 u91 91),(R u45 (R u43 Z2114 43) 45),(R Z3073 u64 64),(R Z5201 u20 20)⟩,⟨Z932,(R u45 Z2311 45),Z3602,(R (R (R Z5667 u27 27) u32 32) u91 91)⟩,⟨(R u93 Z1506 93),(R u49 Z2523 49),(R Z4060 u20 20),(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z262 8),(R u45 Z1898 45),(R Z2835 u87 87),(R (R Z4944 u20 20) u102 102)⟩,⟨(R u45 Z622 45),(R u43 Z2210 43),(R u109 (R u93 Z3150 93) 109),(R (R Z5253 u27 27) u91 91)⟩,⟨Z1131,(R u45 Z2332 45),Z3688,(R (R (R Z5694 u27 27) u56 56) u91 91)⟩,⟨(R u90 Z1556 90),(R u49 Z2576 49),(R Z4168 u78 78),Z7010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16080 ok16080)
