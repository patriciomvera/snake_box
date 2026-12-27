import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s29763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 8560226095687728234544) (lf 57349)) (node (lf 15369412773) (lf 9371810764144247308312) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443753096) (lf 8855337974269622157364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 6493992579054663139336) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778631) (lf 1116999920173121560) (lf 10268778631) (lf 10268778631)) (node (lf 130304007577765) (lf 1116992771199516700) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762089264516544363790356) (lf 1080973869248512072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 6567833600744187363340) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027202697) (lf 16107462768) (lf 14027202697) (lf 14027202697)) (node (lf 93694038668630720082395158) (lf 7822239229252087496734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 1004410478573158414) (lf 1827037) (lf 1827037)) (node (lf 8523833459) (lf 792714902036152340) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560971784) (lf 819738698689249304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953567408) (lf 12080218164) (lf 12953567408) (lf 12953567408)) (node (lf 7852597349) (lf 14966669354) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 13959954512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3195245) (lf 12751192120) (lf 1597579)) (node (lf 11208532105) (lf 9372026936926361485336) (lf 11208532105) (lf 11208532105)) (node (lf 100344827939109294114897932) (lf 864791189114060854) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177957) (lf 9127264264) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 123156241842204) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 123151745384476) (lf 16174686381) (lf 16174686381)) (node (lf 1827033) (lf 9372026969911710318676) (lf 1827033) (lf 1827033)) (node (lf 13724918087124272316468) (lf 107761535320076) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 8265069173412979130398) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1062965520469164052) (lf 6241820701) (lf 6241820701)) (node (lf 140203706269886) (lf 129752305074196) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10671579275) (lf 7822131139562495524888) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 679992) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 8707655926492527198244) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 114362363281476) (lf 10000343173)) (node (lf 1342130966025822242) (lf 900814488306286620) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1712209) (lf 8855392018564662329398) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 6493920523659648335884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797121270128132100) (lf 11543273516) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 1144050653250650140) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 14966390792) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 954868679756480547) (lf 117108257235077) (lf 117108257235077)) (node (lf 104465551409306) (lf 139649520484396) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457348696) (lf 134154579869812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178765) (lf 792727003643379754) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 17046683724) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1071984269629177960) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 96768163708966) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 878296495538143256) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 819754091852234780) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 1144019866924712000) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 6493992581253686394892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879440525) (lf 13087719478) (lf 11879440525) (lf 11879440525)) (node (lf 7852171301) (lf 10603823134) (lf 7852171301) (lf 7852171301)) (node (lf 16711885001) (lf 1044957718492545036) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393785) (lf 801728704534691860) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893331) (lf 1144024269602144328) (lf 10268893331) (lf 10268893331)) (node (lf 106115691372703) (lf 927836086473424940) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 1004399485067329574) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 11812470832) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 9371756720948718764056) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 7822239241346715402292) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 7231754255613330292744) (lf 15638257865) (lf 15638257865)) (node (lf 3408207) (lf 8560226092389193351210) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8707908134668730171440) (lf 155659)) (node (lf 8412526040113556504708) (lf 927825091357147160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996939) (lf 1008905279020564532) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 6494019600652427411464) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778629) (lf 1335324) (lf 10268778629) (lf 10268778629)) (node (lf 1062946280693907596) (lf 927847081589604380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117540287063797563540) (lf 8855392028460266979400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255348851) (lf 8560081960708442816524) (lf 8255348851) (lf 8255348851))) (node (node (lf 936845489046913160) (lf 16644333688) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 93696104730989123407757334) (lf 7379562407478526738462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 1071979316391034894) (lf 1827027) (lf 1827027)) (node (lf 1999084) (lf 801722101290909716) (lf 1999084) (lf 1999084))) (node (node (lf 119307817394313) (lf 927825091356753944) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953452704) (lf 131953475846196) (lf 12953452704) (lf 12953452704)) (node (lf 7315693637) (lf 950367285326413872) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 1071986464424575084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3441009) (lf 13959299128) (lf 1089541)) (node (lf 11879620745) (lf 819741997224149020) (lf 11879620745) (lf 11879620745)) (node (lf 61028197523471) (lf 8855301946572114755638) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152620) (lf 8707745983091911983112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10403045515) (lf 774706000279396382) (lf 10403045515) (lf 10403045515)) (node (lf 16174817457) (lf 954876376337989660) (lf 16174817457) (lf 16174817457)) (node (lf 1728711) (lf 116009215262728) (lf 1728711) (lf 1728711)) (node (lf 16443662517) (lf 114358605185036) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944596496389) (lf 1008906383028650038) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 9371954882630858309662) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810645) (lf 14161182740) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 801730904363253796) (lf 3227907) (lf 3227907))) (node (node (lf 1946329101) (lf 9371657641756916432920) (lf 1946329101) (lf 1946329101)) (node (lf 117111478853765) (lf 123158187999296) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1071979319612260414) (lf 7449944167) (lf 7449944167)) (node (lf 3309875) (lf 9002812838871671652388) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 9003056057440805912656) (lf 11074117765)) (node (lf 11611234443) (lf 1116987273641295900) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412361) (lf 9371954895824997842998) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 738678309214519308) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1171471) (lf 900827139401121836) (lf 1171471) (lf 1171471)) (node (lf 3825639475) (lf 7379472335485979164702) (lf 3825639475) (lf 3825639475)) (node (lf 8120967257) (lf 116009215295500) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 7674638246268285353998) (lf 8523800631) (lf 8523800631))) (node (node (lf 954846693886673028) (lf 1008911880586788928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557138461) (lf 8855247897879028072492) (lf 3557138461) (lf 3557138461)) (node (lf 8302034753247350751392) (lf 1004396186398179364) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162383) (lf 936842191719497770) (lf 3162383) (lf 3162383))) (node (node (lf 10805829785) (lf 123155503644696) (lf 10805829785) (lf 10805829785)) (node (lf 15503777927) (lf 123159530176596) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1071986467847127148) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 6567833617236861780010) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 819738698689306648) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 954862082686615580) (lf 7315267629) (lf 7315267629)) (node (lf 16175079633) (lf 9150512907644345892928) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 8707601870102859120652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026924169) (lf 13422362659) (lf 14026924169) (lf 14026924169)) (node (lf 134702322573461) (lf 131951999451166) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 1098994316951322636) (lf 761939) (lf 761939)) (node (lf 13872496543863466033208) (lf 1062937482922655764) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671546515) (lf 139651063988300) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 8265096202707324796972) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1044957720237375526) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 104464342564920) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 7822239225953552613400) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 9371765743541136310324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016101) (lf 6124958618387998687240) (lf 16712016101) (lf 16712016101)) (node (lf 3375445) (lf 127554758180906) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 130853695766576) (lf 1204357)) (node (lf 1324114368157466630) (lf 8265096191712208519192) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 93467615510536) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13490135177) (lf 105557411520540) (lf 13490135177) (lf 13490135177)) (node (lf 62126769446957) (lf 1144019866924613660) (lf 62126769446957) (lf 62126769446957)) (node (lf 974937) (lf 1008919572671742028) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 96766418878476) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 864790088998453300) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8265006123018195828766) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 1098959680723943444) (lf 2089087) (lf 2089087))) (node (node (lf 972861642219094152) (lf 1116976278524887064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1071979318672736304) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 91270471270436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 16375513144) (lf 4630585349)) (node (lf 96768164659336) (lf 927828389891653660) (lf 96768164659336) (lf 96768164659336)) (node (lf 100949364644900102929432590) (lf 8265042165009354391606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574823) (lf 6051171644292049518604) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (node (lf 11289650596080848748562) (lf 1144027563506122780) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2023647) (lf 950367282642059272) (lf 2023647) (lf 2023647)) (node (lf 16712114357) (lf 129751768203276) (lf 16712114357) (lf 16712114357))) (node (node (lf 46731190509573) (lf 1144014369366499382) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023577) (lf 105564659515436) (lf 66524816023577) (lf 66524816023577)) (node (lf 778271) (lf 122607358967856) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 1044925284241702948) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399830) (lf 7822194189957278826520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1099000917779185732) (lf 7449927719) (lf 7449927719)) (node (lf 3195197) (lf 8781532974780047196196) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 130855843250256) (lf 13221798021)) (node (lf 26941055131685) (lf 13422362652) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 7822320312737077985344) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341966) (lf 87970325921804) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671480971) (lf 1080971124496269356) (lf 10671480971) (lf 10671480971)) (node (lf 7852171315) (lf 8264916051025648255006) (lf 7852171315) (lf 7852171315)) (node (lf 8120901657) (lf 1004393985764278284) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 9529917454) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1144019866924638272) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1004407181514620964) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 11409817642) (lf 3195157) (lf 3195157))) (node (node (lf 15100813471) (lf 6715425574329711493144) (lf 15100813471) (lf 15100813471)) (node (lf 57729259987013) (lf 131956428636256) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044900) (lf 15973736558) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375433) (lf 8560081977201117233194) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 1144013269854748700) (lf 59926403915789) (lf 59926403915789)) (node (lf 679955) (lf 9150539929242110165056) (lf 679955) (lf 679955)) (node (lf 132507192107241) (lf 6494019602851450667020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805682313) (lf 13826023502) (lf 10805682313) (lf 10805682313)) (node (lf 134152566751380) (lf 7084360459103108497438) (lf 134152566751380) (lf 134152566751380)) (node (lf 778315) (lf 122606285078542) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 6567779561946705330196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 14966636582) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1310776) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927599370608674) (lf 9371765728147973521432) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 81372987424776) (lf 16175145161) (lf 16175145161)) (node (lf 3539285) (lf 7674647272159237783600) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 134152364916786) (lf 1204359)) (node (lf 15503515783) (lf 8855446045267516456984) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 8855446060660679245876) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 8781442887394336833544) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739467) (lf 13086851100) (lf 1006739467) (lf 1006739467)) (node (lf 167133284139057) (lf 1117002666804314140) (lf 167133284139057) (lf 167133284139057)) (node (lf 581655) (lf 8855446074954330406990) (lf 581655) (lf 581655)) (node (lf 66528306159701) (lf 7674701295563557027852) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82814444134824463330082835) (lf 1116999922052169780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 8265042151815214858270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321749) (lf 116008409301012) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 107762072190996) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080612379) (lf 6641539518842936737816) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 14161428530) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 8707628904894762926116) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 8707800055974254477374) (lf 2483200005)) (node (lf 127555161342088) (lf 1116979577059786780) (lf 127555161342088) (lf 127555161342088)) (node (lf 8191291231262545068174) (lf 1080963973643862070) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 78074720927756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42333143932933) (lf 954870333990141982) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282405043) (lf 1144030862041055260) (lf 12282405043) (lf 12282405043)) (node (lf 2023575) (lf 1062972116733624328) (lf 2023575) (lf 2023575)) (node (lf 16443547829) (lf 1062937482520002574) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190675) (lf 105564055633984) (lf 99516071190675) (lf 99516071190675)) (node (lf 12752142506) (lf 116559775957036) (lf 12752142506) (lf 12752142506)) (node (lf 1826975) (lf 116011631378500) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 765703206855852070) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615247) (lf 9371720692151699734552) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912811079) (lf 13825065036) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 14966980688) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 1597475) (lf 134156257230956) (lf 2617319431)) (node (lf 3020251173) (lf 15033171996) (lf 3020251173) (lf 3020251173)) (node (lf 132505178595529) (lf 927847081589702720) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 1062937482385784844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892837519) (lf 13087703092) (lf 13892837519) (lf 13892837519)) (node (lf 7852204085) (lf 98966650126366) (lf 7852204085) (lf 7852204085)) (node (lf 14564368537) (lf 1004407179904008204) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 8781695092272004923406) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691192343) (lf 954873085252239432) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 9371765739143089799212) (lf 69823216672799) (lf 69823216672799)) (node (lf 942183) (lf 1062972118612672548) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 882802294725836848) (lf 3424537) (lf 3424537))) (node (node (lf 15101075617) (lf 7822230218754297856024) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 139654083887216) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 6051162634893771505672) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539273) (lf 11408965674) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1188989884648439812) (lf 1008889885857439768) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304007577771) (lf 927841584031383580) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 9372026958916594040896) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 8560054939110678544396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027071629) (lf 15033720928) (lf 14027071629) (lf 14027071629)) (node (lf 1499191) (lf 9150395795362336374814) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 116008006647822) (lf 1007691) (lf 1007691)) (node (lf 136905708437720) (lf 6494019607249497178132) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573011789929414664) (lf 711652306021744664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543153) (lf 9372062976718496792620) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1044957720505810986) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1062957274937262148) (lf 3227941) (lf 3227941))) (node (node (lf 12148121765) (lf 7822284261949826400280) (lf 12148121765) (lf 12148121765)) (node (lf 7969930299079227113608) (lf 9371810779537410097204) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 1062937482117349384) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 7674728336952530599984) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 8707800048277673082928) (lf 90117)) (node (lf 15369281669) (lf 7822320290746845429784) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 9150485879449511854132) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 7231862342004387381256) (lf 15906726091) (lf 15906726091))) (node (node (lf 1122439) (lf 1144021517937393688) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1144014369366392860) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 8265069196502723313736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919390896) (lf 792710503989641228) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027202721) (lf 16107044931) (lf 14027202721) (lf 14027202721)) (node (lf 93696104730989123407855654) (lf 8264961087021922041886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 1004417075643023374) (lf 1810643) (lf 1810643)) (node (lf 8523833451) (lf 7674638249566820237332) (lf 8523833451) (lf 8523833451))) (node (node (lf 88520954929301) (lf 864774695634042904) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953567392) (lf 113261777895476) (lf 12953567392) (lf 12953567392)) (node (lf 7047258181) (lf 116010288349232) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 1062977066146562152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3244397) (lf 936856480001851448) (lf 1335443)) (node (lf 15637733541) (lf 9372062965723380514840) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 7600923349557583544374) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 7231979435594699227144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 131954482479132) (lf 10403029131) (lf 10403029131)) (node (lf 12953460909) (lf 131948912148508) (lf 12953460909) (lf 12953460909)) (node (lf 1777863) (lf 9372063014101892137072) (lf 1777863) (lf 1777863)) (node (lf 13724904574675183108148) (lf 8560226075896518934540) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 8265096195010743402526) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241755165) (lf 1062972117538930708) (lf 6241755165) (lf 6241755165)) (node (lf 1148553160883421374) (lf 130851816718356) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302683) (lf 8264852997332330070040) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 12885524544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1728568) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 8781442902787499622436) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 127556503011396) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 94563100622876) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523156041) (lf 9150539923744552026166) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 6567707499954620760076) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11610988683) (lf 13087637548) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 8120901717) (lf 1004380791624548364) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 90169483231246) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136316053) (lf 954868685058244672) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362510381) (lf 6715425585324827770924) (lf 4362510381) (lf 4362510381)) (node (lf 1585320401457348688) (lf 1310803) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 801734202898137130) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104910) (lf 10201169944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 116562057658446) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1099005867393450088) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 11140530214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 10200834072) (lf 9597689991) (lf 9597689991)) (node (lf 3288703013) (lf 864790088797028380) (lf 3288703013) (lf 3288703013)) (node (lf 132506252353737) (lf 7822347334334842257472) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 7231862344203410636812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14026924173) (lf 12885426211) (lf 14026924173) (lf 14026924173)) (node (lf 7852171285) (lf 113260301500446) (lf 7852171285) (lf 7852171285)) (node (lf 14564270233) (lf 1062965519932293132) (lf 14564270233) (lf 14564270233)) (node (lf 66528306077753) (lf 87970862792724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671562903) (lf 113262784528460) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117047) (lf 1008900880974053420) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 1004410480183771174) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 97867272749106) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 8264961099116549947444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 7674476113383164837896) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440975) (lf 8707800044979138199594) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 127555160834096) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008889885857775640) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 7822347327737772490804) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 7231889363602151653384) (lf 15772246187) (lf 15772246187))) (node (node (lf 1122437) (lf 1597468) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 954868679756480540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 8855446071655795523656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 8707655913298387664908) (lf 7852679219) (lf 7852679219))) (node (node (lf 936845490254889100) (lf 16643981379) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 105015642841255) (lf 864777994974527518) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827019) (lf 14161133582) (lf 1827019) (lf 1827019)) (node (lf 1999068) (lf 9002812830075578630164) (lf 1999068) (lf 1999068))) (node (node (lf 720660063086346376) (lf 954846689523630104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 136351522422836) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1004417077924724784) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 15839002732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3457393) (lf 15570108472) (lf 872488965)) (node (lf 15637815461) (lf 864777994168942620) (lf 15637815461) (lf 15637815461)) (node (lf 100949364644900102929465414) (lf 9150449851752004452406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 1974449) (lf 1008919572671741980) (lf 1974449) (lf 1974449)) (node (lf 2023635) (lf 1004396184519131144) (lf 2023635) (lf 2023635)) (node (lf 134706483601589) (lf 8707908114877520871436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004497941) (lf 1008913531129298998) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 9372062969021915398174) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 14966489108) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 90170691354660) (lf 3252619) (lf 3252619))) (node (node (lf 10478164980977407000588) (lf 94568200896536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404162) (lf 131954281152576) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 14161526846) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 97867541135396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 127557308317776) (lf 13221601413)) (node (lf 15772000427) (lf 12080021532) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434569) (lf 9372026953419035902006) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374758) (lf 747685508469276684) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 43432789794827) (lf 954870334929666092) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 774706002426953758) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288921) (lf 122606285062156) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 8560081961807954444302) (lf 16712130803) (lf 16712130803))) (node (node (lf 954862087250813074) (lf 1008913531800387648) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1423172670111186972) (lf 9150395803058917769260) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1013431976714764448) (lf 950356289404665892) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293455) (lf 1044928582776586282) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910169) (lf 131951596797976) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 131955623329876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 1099008066416705644) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 792726996664057898) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 819744752580083736) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 1008905279020367900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080987069898670280) (lf 9371873836529263165504) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488510795824) (lf 8781388846397831544844) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587983) (lf 13422362691) (lf 11879587983) (lf 11879587983)) (node (lf 134702322458773) (lf 136350046027806) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 14161117196) (lf 761931) (lf 761931)) (node (lf 113643491687329514818043960) (lf 1071944682177413140) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546503) (lf 1008922877850550356) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 8855392013067104190508) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1062965521677123622) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 127554087092280) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 7379562419573154644020) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 6493893499862860808200) (lf 15638241481) (lf 15638241481)) (node (lf 3391829) (lf 129753781469226) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 134152230699056) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8855392002071987912728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 8855392017465150701620) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 7231916385199915925512) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1646729) (lf 105557613084700) (lf 1646729) (lf 1646729)) (node (lf 167130062790700) (lf 109956263641116) (lf 167130062790700) (lf 167130062790700)) (node (lf 729111) (lf 1080977167783411788) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 882782497342423052) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 878307492533633076) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 9150449838557864919070) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 950350790772703252) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 9932570644) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 972865490711134344) (lf 1143997876691763224) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1614019) (lf 12214435894) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 14161412144) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 6494019616045590200356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 7674728344649111994430) (lf 1409392645)) (node (lf 127555161342116) (lf 954849988058529820) (lf 127555161342116) (lf 127555161342116)) (node (lf 131405666967695) (lf 8855337975369133785142) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856897103) (lf 6124958620587021942796) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158069854242) (lf 1008922871206674460) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1826967) (lf 1004417075240370184) (lf 1826967) (lf 1826967)) (node (lf 136905641205941) (lf 130851279847436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 1144021519950659638) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259563) (lf 109962706092076) (lf 12819259563) (lf 12819259563)) (node (lf 1843423) (lf 97867272970290) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1062939682751217700) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 8264916047727113371672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276495052932) (lf 123158724870216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 14161576004) (lf 6912794663) (lf 6912794663)) (node (lf 3244349) (lf 8707800041680603316260) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 129757942218856) (lf 7231862348606289805445)) (node (lf 3288703019) (lf 622620) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192781) (lf 8265042170506912530496) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712696983758) (lf 882793497290637324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892706443) (lf 12080021539) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 8855211861385427648542) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272277) (lf 950356287794053132) (lf 15101272277) (lf 15101272277)) (node (lf 17114783987) (lf 8781532962685419290638) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677910035) (lf 1144021520621748288) (lf 1677910035) (lf 1677910035)) (node (lf 35738356211743) (lf 8264961094718503436332) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 950373881590972452) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 801737501433020464) (lf 3277077) (lf 3277077))) (node (node (lf 12953329817) (lf 7084360455804573614104) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 136354475212896) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 16376291444) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408201) (lf 8707655929791062081578) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40133852209157) (lf 878307490654584856) (lf 40133852209157) (lf 40133852209157)) (node (lf 7315234829) (lf 864791188308672540) (lf 7315234829) (lf 7315234829)) (node (lf 1745107) (lf 9371900858127027437632) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 765688906225369100) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879424137) (lf 14228414548) (lf 11879424137) (lf 11879424137)) (node (lf 1098977826827436180) (lf 810734799445983262) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680011) (lf 950350790370050062) (lf 680011) (lf 680011)) (node (lf 136905641238745) (lf 738671706507608084) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31337759301641) (lf 1080987068958376032) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592313) (lf 9371954890327439704108) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 1004399485335765034) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 1044939577892864062) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 7379562404179991855128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 765699906710355976) (lf 16712016073) (lf 16712016073)) (node (lf 3359063) (lf 11811618864) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 882809985133166648) (lf 1597575)) (node (lf 127005875298439) (lf 9150593950447406153752) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939109294114947140) (lf 9371954894725486215220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177963) (lf 96766150443016) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 113254932439068) (lf 2885787659) (lf 2885787659)) (node (lf 1369155863667154988) (lf 1144024264971190300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 974871) (lf 8855446078252865290324) (lf 974871) (lf 974871)) (node (lf 66528306045013) (lf 104463000387596) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10134659219) (lf 1144013269854748707) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 954849988058906654) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321741) (lf 950367283447365652) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 8781587009179482718228) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080595987) (lf 6715326495137909162008) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 131953610063926) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 122608297689144) (lf 16443613413) (lf 16443613413)) (node (lf 3260721) (lf 93469494558756) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 114361960628286) (lf 4630683653)) (node (lf 127555161325704) (lf 1144001175226662940) (lf 127555161325704) (lf 127555161325704)) (node (lf 8781650092566125297806) (lf 1144014369366573110) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 720657313635139596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217674757) (lf 1144021518340046878) (lf 42334217674757) (lf 42334217674757)) (node (lf 133602945179827) (lf 1117015860944044060) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002143725928598) (lf 1071979315988381704) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443416757) (lf 10738581518) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235091) (lf 107215269232704) (lf 117108257235091) (lf 117108257235091)) (node (lf 12752142490) (lf 123156845821996) (lf 12752142490) (lf 12752142490)) (node (lf 1843297) (lf 116012436684880) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 792724804620124198) (lf 3211529) (lf 3211529))) (node (node (lf 105014166282391) (lf 98966247473176) (lf 105014166282391) (lf 105014166282391)) (node (lf 4899528711) (lf 14227767372) (lf 4899528711) (lf 4899528711)) (node (lf 15638257831) (lf 1062977069569114216) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 130852890460196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 139651063988259) (lf 134156391448686) (lf 4764803079)) (node (lf 59926403964965) (lf 16107044892) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 954868679756578880) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946225) (lf 10738565132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 12214255651) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 950367282910494732) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 127552879132686) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563219) (lf 1008916280780783688) (lf 2080563219) (lf 2080563219)) (node (lf 12953575607) (lf 900814488574951468) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 1071979317867429924) (lf 843811) (lf 843811)) (node (lf 3473689) (lf 1044931881311469616) (lf 3473689) (lf 3473689))) (node (node (lf 1008911880453079192) (lf 8264952076524132401176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 139654620758136) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 6272523563778688778248) (lf 16175145191) (lf 16175145191)) (node (lf 3391821) (lf 7674728333653995716650) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205143286557491204) (lf 1008889885857701912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 954863182198259740) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9372062987713613070400) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 8707628891700623392780) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202701) (lf 15033172035) (lf 14027202701) (lf 14027202701)) (node (lf 34638441930803) (lf 9371756724247253647390) (lf 34638441930803) (lf 34638441930803)) (node (lf 614427) (lf 122605076414478) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 7674611227969055965204) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988180) (lf 774702701744455704) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 100067638165556) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1071979318270083114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 13154648132) (lf 3260709) (lf 3260709))) (node (node (lf 11611185285) (lf 8265006119719660945432) (lf 11611185285) (lf 11611185285)) (node (lf 8560226109437932765320) (lf 7600959377255090946100) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 10738532360) (lf 8255299691) (lf 8255299691)) (node (lf 3440987) (lf 8560172052492199690288) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 9002947953457562779696) (lf 155653)) (node (lf 99517413499013) (lf 8265042148516679974936) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302231115) (lf 9371846808334429126708) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8781388844198808289288) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778631) (lf 86863767650332) (lf 10268778631) (lf 10268778631)) (node (lf 792728653582860428) (lf 900825483422728220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134704470204565) (lf 8855365006862502707272) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 7231916387398939181068) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 792721504878035080) (lf 16107724912) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 93696104730989123407855638) (lf 9150404802561591132190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1044957718626762766) (lf 1810635) (lf 1810635)) (node (lf 16443613405) (lf 8707655917696434176020) (lf 16443613405) (lf 16443613405))) (node (node (lf 88520954912905) (lf 900803493189877784) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624206496) (lf 116560312827956) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258149) (lf 122607358115888) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 1071984265401319528) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3285391) (lf 13153894456) (lf 1597587)) (node (lf 15637815463) (lf 10603446300) (lf 15637815463) (lf 15637815463)) (node (lf 61028331806735) (lf 7822284278442500816950) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177901) (lf 7674701293364533772296) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 136352529055772) (lf 11476770955) (lf 11476770955)) (node (lf 16174686381) (lf 136347495530524) (lf 16174686381) (lf 16174686381)) (node (lf 2023641) (lf 950340894362599432) (lf 2023641) (lf 2023641)) (node (lf 16712114419) (lf 8707800028486463782924) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220629) (lf 107214598144054) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 9150539910550412492830) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 1071972719723921428) (lf 15101305045) (lf 15101305045)) (node (lf 1148553160883421374) (lf 765702107344224292) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269907) (lf 8855148807692109463576) (lf 1269907) (lf 1269907)) (node (lf 97926681115943859833552900) (lf 113262583201856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1826872) (lf 15369543845) (lf 15369543845)) (node (lf 3227955) (lf 96768029491236) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 129755526299716) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 954857684640038940) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 9371900852629469298742) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 8707529812508821061644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11610988677) (lf 878300894926897196) (lf 11610988677) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 6641602572536254922782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385241) (lf 950340894631034892) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 6567833601843698991118) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 954868679756505152) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362510365) (lf 7822230229749414133804) (lf 4362510365) (lf 4362510365)) (node (lf 1585320401457315920) (lf 1728672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 93469226237994) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843072142) (lf 113259898847256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 123159127523406) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 15570985064) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 129753513033766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 900818886352863260) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 8265069192104676802624) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695729) (lf 7674584201973245181964) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805698697) (lf 12886237248) (lf 10805698697) (lf 10805698697)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 1062972117002059788) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 882793497827508244) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893319) (lf 116561319460940) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 1080958476085723180) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 1004417077253636134) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 1062947379332612146) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 7379517368183718068248) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 8855256909476329340980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 76974940848136) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457359) (lf 114360618450986) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 9003074054247129382960) (lf 1106053)) (node (lf 1324087979878400006) (lf 1143997876692156440) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13893197963) (lf 8265069185507607035956) (lf 13893197963) (lf 13893197963)) (node (lf 1071986469458493610) (lf 7674611221371986198536) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10268778629) (lf 107214463729692) (lf 10268778629) (lf 10268778629)) (node (lf 1062946280693858444) (lf 1008911876090232860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 9371954905720602493000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255332403) (lf 8781442889593360089100) (lf 8255332403) (lf 8255332403))) (node (node (lf 936845490254889096) (lf 16644595832) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 105015642841239) (lf 7600923336363444011038) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826971) (lf 14966439950) (lf 1826971) (lf 1826971)) (node (lf 1933532) (lf 97866467393556) (lf 1933532) (lf 1933532))) (node (node (lf 7969714099905612644488) (lf 1008889885857382424) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 139650057355316) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062965522348212272) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 15973220462) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 15838576696) (lf 1409359877)) (node (lf 15637717129) (lf 900806791724777500) (lf 15637717129) (lf 15637717129)) (node (lf 100948774286038799349235726) (lf 9371810780636921724982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574827) (lf 114358336749576) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13624270987) (lf 878296495940796446) (lf 13624270987) (lf 13624270987)) (node (lf 16174817457) (lf 1080977167783411740) (lf 16174817457) (lf 16174817457)) (node (lf 1728663) (lf 950356287525617672) (lf 1728663) (lf 1728663)) (node (lf 16712114405) (lf 127552744914956) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 1080971125167358006) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 98967589650476) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 122606956314666) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 855774099891798052) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 6641602569237720039448) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 136352327729216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 14966833214) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 1098968476816965668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 129756331606096) (lf 11074183301)) (node (lf 1053936882281627786) (lf 12214255644) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192783) (lf 900825483691229248) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 765699906978791436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 43432789794823) (lf 1008900885470511148) (lf 43432789794823) (lf 43432789794823)) (node (lf 3557187621) (lf 7600833264370896437278) (lf 3557187621) (lf 3557187621)) (node (lf 8120901705) (lf 950349690724188172) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 96766553096206) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087049461892) (lf 1080971125838446656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 173727132581932) (lf 7379517379178834346028) (lf 173727132581932) (lf 173727132581932)) (node (lf 1013431976714698912) (lf 1004399484933111844) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391763) (lf 1062942981286101034) (lf 3391763) (lf 3391763))) (node (node (lf 123705863954585) (lf 136349643374616) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 136353669906516) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 15839420524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 7231916403891613597738) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 819738699561877528) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 1080962874132037660) (lf 3020201997) (lf 3020201997)) (node (lf 696403) (lf 8265096213702441074752) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 90169349013516) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027071631) (lf 13423370312) (lf 14027071631) (lf 14027071631)) (node (lf 99517749035156) (lf 139648580960286) (lf 99517749035156) (lf 99517749035156)) (node (lf 1007709) (lf 14966423564) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 1098966279941685268) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282224791) (lf 1080980471888609364) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 9371900847131911159852) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 1071979318001647654) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 129753110380600) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 8855256894083166552088) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 864790089602433076) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 8781289765007005958152) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424597) (lf 134151828045866) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 11945836594) (lf 1597573)) (node (lf 12282290311) (lf 9150539907251877609496) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 9150539922645040398388) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749317144620) (lf 7674638242969750470664) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13490135177) (lf 107215269134364) (lf 13490135177) (lf 13490135177)) (node (lf 1369155863667154988) (lf 927851479636181020) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 778263) (lf 1080987063388209228) (lf 778263) (lf 778263)) (node (lf 1108019665060905138) (lf 936825693676175372) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3422740499) (lf 954870335466537012) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161190) (lf 9371810767442782191646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920077649821850) (lf 1004396185324437524) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 14093884496544902398014) (lf 104463537258516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 972865490711117960) (lf 6346391613663047041048) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1630403) (lf 113261912113206) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 14966718512) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 7674611236765148987428) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 8560172060188781084734) (lf 2483134469)) (node (lf 1044931881714614408) (lf 1008893184392282140) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 6493893502061884063756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1080980466318344220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023623) (lf 1044957718224109576) (lf 2023623) (lf 2023623)) (node (lf 136905641074869) (lf 134149814779916) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 83418980840614172431630340) (lf 900825489529700416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819194011) (lf 11543347244) (lf 12819194011) (lf 12819194011)) (node (lf 1827023) (lf 10738098232) (lf 1827023) (lf 1827023)) (node (lf 3514795) (lf 1071946882005975076) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777367054) (lf 8855211858086892765208) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 136352864600136) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 14966882372) (lf 16040927463) (lf 16040927463)) (node (lf 3277117) (lf 8781587017975575740452) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3506559) (lf 130857453863016) (lf 1105927)) (node (lf 26941055131661) (lf 13825064988) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 8855337980866691924032) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 936836692819181580) (lf 1974385) (lf 1974385))) (node (node (lf 10671480967) (lf 12080930868) (lf 10671480967) (lf 10671480967)) (node (lf 3825639461) (lf 9150359766565317345310) (lf 3825639461) (lf 3825639461)) (node (lf 14564368585) (lf 1004399483322499084) (lf 14564368585) (lf 14564368585)) (node (lf 16577880247) (lf 107761669537806) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579607) (lf 109964249628744) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956087) (lf 8855256905078282829868) (lf 69823350956087) (lf 69823350956087)) (node (lf 942181) (lf 1004417077119418404) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 96767761121328) (lf 3375385) (lf 3375385))) (node (node (lf 15100813465) (lf 7379508360984463310872) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874311) (lf 139653010145376) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 5239505895649074839560) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424585) (lf 9002803834970951778346) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1188963496369373188) (lf 900827138058944536) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318390292645) (lf 900819985864507420) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 7231889365801174908940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14026907785) (lf 14228676692) (lf 14026907785) (lf 14026907785)) (node (lf 1098977826827436180) (lf 7822230222052832739358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007699) (lf 1004399483456716814) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933528) (lf 9002749779680795328532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31337759285257) (lf 1144037463741677664) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592305) (lf 9150666019036560490540) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 1004410480452206634) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 12751994942) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 864774696439644184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906121) (lf 8855301945472603127860) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063176) (lf 792721504474628104) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424599) (lf 7231979457584931782704) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 936853181466918968) (lf 1204363)) (node (lf 1035927981061849222) (lf 9371954879332323426328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 9372026952319524274228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 855758700152291336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033271307) (lf 116559171977244) (lf 5033271307) (lf 5033271307)) (node (lf 12953460909) (lf 113254932774940) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038938879508502) (lf 9150593983432754987092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306044981) (lf 7674728317161321299980) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10403094675) (lf 1144021519816441908) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1008893184392658974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1004410478975811604) (lf 6510321693) (lf 6510321693)) (node (lf 140204243271902) (lf 114359142055956) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2080595979) (lf 7084261376612771282968) (lf 2080595979) (lf 2080595979)) (node (lf 55530505183301) (lf 136351656640566) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 116011630624824) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 7674638258362913259556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 8707800059272789360708) (lf 4630814725)) (node (lf 1400875) (lf 11543085084) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 9371873831031705026614) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 6051198665889813790732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217805837) (lf 11543085091) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 1144037459110920220) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1099000913752653832) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 6125057700878335901710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 927847081589604387) (lf 117110136283283) (lf 117110136283283)) (node (lf 12752076954) (lf 131952938975276) (lf 12752076954) (lf 12752076954)) (node (lf 12986944728738600517712) (lf 129757338665068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 1062940782262845478) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 100065759117336) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217785703672605851654) (lf 15033172044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1062977070374420584) (lf 16577847527) (lf 16577847527)) (node (lf 3440961) (lf 134151425392676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 89620398440472) (lf 2617368583) (lf 2617368583)) (node (lf 3020251149) (lf 16643981340) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353743) (lf 1008911876090331200) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 6125057699778824273932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722761) (lf 12215148598) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950553) (lf 950373879980359692) (lf 16711950553) (lf 16711950553)) (node (lf 9372063017957968363702) (lf 738678309751390228) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080563207) (lf 1080973874818842696) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 7600959372857044434988) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 14161313828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 1062946279820984368) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 8855247886883911794712) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 7084369478396991160372) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 6493884492663606050824) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 8560172049193664806954) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188989885655097350) (lf 1008913529116033048) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 130303739125925) (lf 1008906378532012060) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 927851479636213832) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 9002776796880513089548) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587977) (lf 15033983072) (lf 11879587977) (lf 11879587977)) (node (lf 31339772796967) (lf 7084369466302363254814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007643) (lf 950363984509779982) (lf 1007643) (lf 1007643)) (node (lf 136905708339416) (lf 93468420816916) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 84628054252196339615170568) (lf 10200776728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115691323553) (lf 105565196386356) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1044949473497514064) (lf 3309861) (lf 3309861))) (node (node (lf 15369347237) (lf 8855301930079440338968) (lf 15369347237) (lf 15369347237)) (node (lf 8560262138234951729288) (lf 7822320306140008218676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 6125057697579801018376) (lf 7449960523) (lf 7449960523)) (node (lf 3318163) (lf 8707746005082144538672) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 114361021104176) (lf 90119)) (node (lf 125906229502117) (lf 9371846792941266337816) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181279307) (lf 954862082686812212) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187370119) (lf 107213926793244) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907620) (lf 105558217064476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 8265096218100487585864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085497268139327664) (lf 7674638245168773726220) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 936836692953890952) (lf 16643981347) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 93696104703966975552176150) (lf 9371765731446508404766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1062972117136277518) (lf 1810587) (lf 1810587)) (node (lf 16376496348) (lf 96766955749396) (lf 16376496348) (lf 16376496348))) (node (node (lf 119307817394325) (lf 83567984214040) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115624206496) (lf 123157382692916) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852630117) (lf 1004407182319927344) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 15570567272) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 1044949469739221048) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 810734797835190300) (lf 15637733513) (lf 15637733513)) (node (lf 61028197556239) (lf 8265006136212335362102) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906676909) (lf 8560145008904202862600) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 139651063988252) (lf 13624254603) (lf 13624254603)) (node (lf 1581233) (lf 139646433067036) (lf 1581233) (lf 1581233)) (node (lf 1777815) (lf 1004384089891045384) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 8781587004781436207116) (lf 16443662549) (lf 16443662549))) (node (node (lf 15944596496403) (lf 954870335600754742) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 9150593953745941037086) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843421) (lf 1098994317488193556) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 792723705108496420) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 9150296712871999160344) (lf 1269899) (lf 1269899)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 1004417078864248894) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 801730897383931940) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 130855037943876) (lf 10000375941)) (node (lf 1342130965958639626) (lf 1080958476085461020) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434573) (lf 8855446061760190873654) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 81373255860236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 94567463469188) (lf 878301994438541356) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 6715389548831227346974) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 1004384090159480844) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 7231916388498450808846) (lf 8523800691) (lf 8523800691))) (node (node (lf 810731505810817156) (lf 954870336271843392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362444829) (lf 8264952087519248678956) (lf 4362444829) (lf 4362444829)) (node (lf 1013431976714764496) (lf 1826976) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293453) (lf 882798996190953514) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 139651802185806) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 15571083368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 130853024677926) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (node (lf 3288702989) (lf 98961147199516) (lf 3288702989) (lf 3288702989)) (node (lf 16174948553) (lf 8855365002464456196160) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 8560027917512914272268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879440521) (lf 13087801408) (lf 11879440521) (lf 11879440521)) (node (lf 134702322573477) (lf 123155906297886) (lf 134702322573477) (lf 134702322573477)) (node (lf 9150593986187708924056) (lf 1071979316256817164) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466164280) (lf 936836693356052500) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282175639) (lf 123158389325900) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 8265069181109560524844) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1044951123167608870) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 11946688562) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 819738700165857304) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 9150404814656219037748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145189) (lf 6051171642093026263048) (lf 16175145189) (lf 16175145189)) (node (lf 3490127) (lf 8707908131370195288106) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 129754184122416) (lf 1138821)) (node (lf 1324114369164140578) (lf 8265069170114444247064) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1053955576127045770) (lf 8855364995867386429492) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 8560054936911655288840) (lf 1941613) (lf 1941613))) (node (node (lf 1253513) (lf 107214597963804) (lf 1253513) (lf 1253513)) (node (lf 1450033) (lf 1080969471201902620) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 9372026963314640552008) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 9002803818478277361676) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845490254872712) (lf 17047249022) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 135802505322675) (lf 7822284265248361283614) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728715) (lf 116009215361044) (lf 1728715) (lf 1728715)) (node (lf 16376496348) (lf 1071938082557067284) (lf 16376496348) (lf 16376496348))) (node (node (lf 972865490711134356) (lf 1080947480969052184) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1062972119417978928) (lf 7852564517) (lf 7852564517)) (node (lf 3195179) (lf 16375873652) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 15972810808) (lf 2483101701)) (node (lf 15637815433) (lf 86866519113756) (lf 15637815433) (lf 15637815433)) (node (lf 100949364644900102929465358) (lf 7600959378354602573878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 129751499767816) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11476885643) (lf 10603487262) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1117005965339246620) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 122604673761288) (lf 1827015) (lf 1827015)) (node (lf 16712114389) (lf 9003074034455920082956) (lf 16712114389) (lf 16712114389))) (node (node (lf 46732801155093) (lf 1144014369366392867) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 100067101294636) (lf 66524279119897) (lf 66524279119897)) (node (lf 1040479) (lf 116010289201200) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 936838893184614436) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 6715389545532692463640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026930679425286276) (lf 139650862661696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1062972120760156228) (lf 7449927751) (lf 7449927751)) (node (lf 3506487) (lf 11006312484) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 9003083079038570184784) (lf 13221666949)) (node (lf 1417261) (lf 12885426204) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 7600959383852160712768) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374734) (lf 792721504743063564) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1216014781350232070) (lf 1008913530458210348) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3557187605) (lf 7822194193255813709854) (lf 3557187605) (lf 3557187605)) (node (lf 5973286937) (lf 1004392886252634124) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 855761998687174670) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087250813060) (lf 1144019866924613667) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 173726327210012) (lf 819749695282135084) (lf 173726327210012) (lf 173726327210012)) (node (lf 1013431976446263456) (lf 116009483042852) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424531) (lf 1098971778305130538) (lf 3424531) (lf 3424531))) (node (node (lf 12953329823) (lf 139648178307096) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453701) (lf 139652204838996) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 15839518828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 7674638261661448142890) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 878301993096364056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 1116991671687872540) (lf 7315234853) (lf 7315234853)) (node (lf 942163) (lf 8855392024062220468288) (lf 942163) (lf 942163)) (node (lf 13577312604388730732592) (lf 91268860657676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202703) (lf 1597516) (lf 14027202703) (lf 14027202703)) (node (lf 134152566751396) (lf 6715425577628246376478) (lf 134152566751396) (lf 134152566751396)) (node (lf 761883) (lf 950340894765252622) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 10738630676) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6715326495144419672198) (lf 1117009268907638868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1144019871287656606) (lf 8855446056262632734764) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892515) (lf 14161330214) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 134151156957240) (lf 3473695) (lf 3473695))) (node (node (lf 10773132750418740527108) (lf 9150404799263056248856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455598217) (lf 7600923348458071916596) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081641) (lf 78074452492296) (lf 16712081641) (lf 16712081641)) (node (lf 3473749) (lf 801737494453698608) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 129754318340146) (lf 1138823)) (node (lf 15503646887) (lf 9371900836136794882072) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 9371900851529957670964) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 8560081958509419560968) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1138699) (lf 109964249595932) (lf 1138699) (lf 1138699)) (node (lf 167133284016172) (lf 954873077803057180) (lf 167133284016172) (lf 167133284016172)) (node (lf 974919) (lf 8855392031758801862734) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 9395699724) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 1008913530995081268) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161174) (lf 7822320294045380313118) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 950356288330924052) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 7674728321559367811092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1004410480989077554) (lf 15638241477) (lf 15638241477)) (node (lf 3211569) (lf 8560054952304818077732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8560226103384309628990) (lf 4630618117)) (node (lf 127554490237064) (lf 1080950779503951900) (lf 127554490237064) (lf 127554490237064)) (node (lf 8781650092566125297862) (lf 1008906378532192310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 8781289767206029213708) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932939) (lf 954852741804097566) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289920812058490978322) (lf 1117009263874179100) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1630359) (lf 1062965519663857672) (lf 1630359) (lf 1630359)) (node (lf 16443547861) (lf 6493920524759159963662) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371454885892) (lf 900827140743299136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12013887643) (lf 113261241024556) (lf 12013887643) (lf 12013887643)) (node (lf 2089183) (lf 14161281080) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 11007164452) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572064459407374) (lf 9150359763266782461976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302198343) (lf 139651399532616) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1062972121565462608) (lf 16577798375) (lf 16577798375)) (node (lf 3309885) (lf 114360215797796) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 130857722298476) (lf 1006706695)) (node (lf 59926672416811) (lf 14227767324) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573321) (lf 9371846814931498893376) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 1044923083876270092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 12080144436) (lf 13892706439) (lf 13892706439)) (node (lf 3825639445) (lf 9371720695450234617886) (lf 3825639445) (lf 3825639445)) (node (lf 16711885013) (lf 76971384438796) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 114358739402766) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910023) (lf 927851487487967304) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 9150404810258172526636) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 1062965521542905892) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 855780696961564720) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454617) (lf 810731500911099928) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453641) (lf 136355548954736) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803303) (lf 720652915320127496) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457353) (lf 96768432144426) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143286557491204) (lf 107212584878104) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292621) (lf 100060658843676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1990867) (lf 9371954901322555981888) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 7674611223571009454092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587981) (lf 15033172003) (lf 11879587981) (lf 11879587981)) (node (lf 134152566636692) (lf 8264952079822667284510) (lf 134152566636692) (lf 134152566636692)) (node (lf 679963) (lf 950357387439915022) (lf 679963) (lf 679963)) (node (lf 136905708437736) (lf 90169885884436) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330428896601853558792) (lf 1144046259834699888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 9372026947921477763116) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1004417077522071594) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 936856485370658884) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044026257412) (lf 7600923333064909127704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443769540) (lf 9150449850652492824628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 87970057486344) (lf 7449976939) (lf 7449976939)) (node (lf 3539287) (lf 104465416306736) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1062953972912341048) (lf 1335435)) (node (lf 11879637157) (lf 9150666008041444212760) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939109294114947084) (lf 7379562420672666271798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 936823494652919816) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 116561319460892) (lf 2885804043) (lf 2885804043)) (node (lf 1450157) (lf 116553870311452) (lf 1450157) (lf 1450157)) (node (lf 1777875) (lf 9371954912317672259668) (lf 1777875) (lf 1777875)) (node (lf 66528305913909) (lf 8707745985290935238668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 7822347315643144585246) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 1044957719029415956) (lf 6241820749) (lf 6241820749)) (node (lf 140204243140798) (lf 127553281785876) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671579283) (lf 711652309108768792) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181701) (lf 139650191573046) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 134154579509304) (lf 15906676901) (lf 15906676901)) (node (lf 3326257) (lf 8560081973902582349860) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8781587035567761784900) (lf 9463472261)) (node (lf 1342096881098178570) (lf 819749693805658140) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8781650092016033906830) (lf 8265096208204882935862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 6272559594774731063308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887652997285959254020) (lf 11544059948) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 1144046255204073500) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 14161084424) (lf 6510288981) (lf 6510288981)) (node (lf 9150688575524852891828) (lf 7231862345302922264590) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99516071190661) (lf 927847081589628992) (lf 99516071190661) (lf 99516071190661)) (node (lf 11946770586) (lf 136350985551916) (lf 11946770586) (lf 11946770586)) (node (lf 12986944728738600517712) (lf 130856850292846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 11141382182) (lf 3326217) (lf 3326217))) (node (node (lf 8191075032088930599054) (lf 105563317338136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 16643981388) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1071984268823871592) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 6494019617145101828134) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 107212584484888) (lf 4764852231) (lf 4764852231)) (node (lf 7315234859) (lf 17046683676) (lf 7315234859) (lf 7315234859)) (node (lf 15101206735) (lf 1080969471202000960) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913457) (lf 6272631652368769122316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805698701) (lf 12214362166) (lf 10805698701) (lf 10805698701)) (node (lf 3557072917) (lf 109961766567966) (lf 3557072917) (lf 3557072917)) (node (lf 15101272217) (lf 1004417075508805644) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 765699907515662356) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 1144024267454660680) (lf 3691241495) (lf 3691241495)) (node (lf 17114341567) (lf 8265042159511796252716) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 14966620196) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 1071953479075741744) (lf 3522841) (lf 3522841))) (node (node (lf 319523) (lf 9150395792063801491480) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 7379517383576880857140) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 630578718380752904) (lf 16712016103) (lf 16712016103)) (node (lf 3359055) (lf 107763548586026) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188989885655097348) (lf 1080971123154092056) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130303739125901) (lf 1080963973643681820) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 1008916274136842312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 93467883945996) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027071625) (lf 16107044899) (lf 14027071625) (lf 14027071625)) (node (lf 34638441930791) (lf 819741998700740638) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608356753915930) (lf 1004407180038225934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905574121688) (lf 6567833605142233874452) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560988168) (lf 810731499300290584) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624206496) (lf 109963242962996) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 14161362986) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 1062963872007028816) (lf 3326245) (lf 3326245))) (node (node (lf 12148056197) (lf 9150449835259330035736) (lf 12148056197) (lf 12148056197)) (node (lf 8560262142083443769480) (lf 8265042163909842763828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 6272631650169745866760) (lf 7449960491) (lf 7449960491)) (node (lf 3375457) (lf 107763951239216) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p29763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc528ead1b30dd1474e34b870a827b051409e8026a3a314e40b681a3038d473e09282f0a39b14a438751cb8d2e1c228e4c13b004d471e353857aa38b1ba4171817aa22b13245fb869f22290c560bd90ff0dd10c4e18984b90629470e290812d238305548965075a0ea06c28dfc6d9237b14dc38f51bb8a0e0cea89cc539227146e61b49100a22306c4888837aa2cb03248b251b786d245028dac091210546662999198a3671fb441d51b18112020401351af855a0e228d6c69f0dd146ae236839b08fd435e86b83048f57213c3d550d7a1ae1eaa8d4c3b70fe7213c3f9849ca34f1b4c36b857aa29b45341bd51a589fa44ea231c53308c6136c2a347c18f861f028d1c8530fcb20b43f251a18d7643ba8cfc1250d2e0bc28cec12d02f5466e264851d0a814666234854ca15342a419e519786060c2408a82b6a32b14e41b590688917050c2455193899a46462e786eca31f0ae4178453d898e115429e518d88ee14528c5c4610879462636886f8a30f178c2bd91858c361c1a8c1c53906ba41a28c0c529091544de28e9136a1ef11cc87b517fa26e055440581b10ee71f0c3b9517d85c23eaa8bdc76d060a1eb641f87aca2f31474265913702f645de4018759907e1d628bac6cf0d9615ea894c84f2251202624e8755109e1fca403c7bb0f7e213c4048769100e06c42778540a2e70b4442787ab060920d641b8834a2e3190c21b5153a2a61da28b7c4330c9945b600e80c68d2b11dc34a47258a6e0dac392516b81b210e28b4c4730915459e7b483791ead459605a8104a2c711cc24351619012201a87ec6010ce243f283cd07902f50f0e1e184baa2bf149c385515d8c5619b28abc6cd0a6e1a943569156a2b70ae419c515985720cea8abc71d22ab18ec31f857aa2a314bc8a85153909e1ffa894c52f225145462a087ff109e44a63b4884d2251453e0d080d1037d44b6262846d2259453640388090f7d452e09282eca29313842f686fca28f1ffc8a2c84f1099450e368816d22830ae418b513f8a5e1b241aa8714a27b1ffc5fb513b8a5e1b241ac8714a2730d9c0b69068a26f132c2a051218a66448289ac3bf07fd44ce1f487eb8fd61f4e42587d2a2631484897c46d097e120c8408bf6a25b120c0bd912b8fd6212c3ab51298362126c38a51278d9a449629b835f0e3d448e3f5884b0ed5448626e9116a23f16d438e511d82ce063a88dc6a50d5a15ea3b8c8090ee144661a881b08ec7212c3b151178a4e152a88ac6e92227201c4048842a2231da442787baa21f059c36c8316a21b058c83450a58a664292885c6b52213135c37c41f3807a07ca883c33109a205fa882c0a5214d1e0603c8781108e1ce22e2c5c50b8612ea881c6090c95440636c871ea1ff210c3aec8090eb943f62c98628a1f70a4c862d0c50eed43662dd90d8a15b170430490ad043943e609689aa8f1f17fc121455180ba07743c782110aa2155c0f890eb04851e3e0ee87810f06211c42487750f1e07c42a98242a11f129484747b5904a1ed2121c09f048543de292848aa1eb1b44879c4e10be61bea878c0ab049943be294870aa1db417c06350eb8f1a1dd2874c7850ee9439e2d685d48c2b195c30a50e58786009a86ec09f21b9438e2ff8240a1c307742c782e103e1437e04c80be826b11f409a50dd83ba094411f508789aa12ea37fc04f210d1bde37b84a50dfd20663cc88371031436e0d381a5004d4366034821c8e8721243a150d7909e20e286ac7910e56428a393c7270015434e0d48a3ca1a3069419d50cf8f02211c3ca8292a19b197c2e84823906e208a865c8331092205a1d2c38d0b1a11f41d250c989aa122a3d0c8470f41431e0bf87378e6e1d7a30ac5f70b5218542ae881f108e20321d9c393076501b603684baa18b21243cb48158aba1e0c424880e8f0b211c3c0472b8e561e12399c55d0e662052861c6030a294306300864aa17f1e044238794a17b07942d186910412004416250bb8f0642e6424878ea16f181412647a782260ac2396c72d0f4d42d61c980510b4a0eba859c39300a216941d8478d908e1e32858c6050c5142be3c187a390921e8a856c01704991d1e3fe8746a157208c3bcc8370ef142a605590a78c120932852c52509a61522851c1e100ba0842850c84f0ed1427e2ce8706a13b12743b6883f0fe9426e34882e70d7d426602c85ad0421425e11c82310b3217d284ac0b10a29424e2bd86410c5142462e086010ca5423e299871c8faf20b43eb508d8a66136c2328548a11714cc26e854aa0f714d483d50898c121932200c1a1004d0fee20084a307f5421e1c984850b420eca303c6070a2942162718190a107138c0c9508190021fb642587ea8ecb148424081ab0fda20fc3b2507f8a3a06ac29f907d8ec6212c40047e7880a107239ac7350fcd125624d84950e2941ee1df843c8ca30d7c576464f8ca215a432750798ed2213c3aa507789ca064a83ac71520e71dc44048854832b182c28a418b832a129c0c5507182d2067c0e3506f8b2a17d2836c53103324192835c61f0c4e15ea834c1a30381419e26883290dd141961a9906297ef14ac25f85190a812f9e8328be718560c845fb506593fe27bc18f89de97cf0cac1928be6a0c7057c0d85061899614f282fc0a3014e1452120c1e1048141760ee81f29bc3417401a802f1bc14176731802b1c05) (ReplayFast.packedGroup 6 0x68c0df5279899615128a7c4e10be6453c1fe52778b420eba78bc39b1e2d431682e90c5053549d6202842ca4e7161482e52718a7e4204241526f8b820872936c48d216a0bda935c60f0e1149a6291812d233a0e6c849472f8e5e1fd2933c6e1093949961ec87f2a4c7165c1d752618cae10aa92fc7590fb61344905919ca4bb44ac0bc5257814a031a92ad2570dc90fa62e783e8a4a71f6c929925507321a5c246479f8e661e7a92dc0510b4a082292cd1130a89495e24b83e2a4ab173c37752538faa1f6c2e783e3092e1bb2928d23b0e39493e202842aa3370b941118318a3170f6437651798b9208ea8b8c2b90625453e25a86faa25f458c8b48145075d42b602783aea12744ac240507f8c6a10aa425c5f307f521262cb83aa908f08040ff83b2907f20b4342483d8082011424448378a4a151a419c4d9229d20b63009092904b14ac8bc48078a56201a3b2c46d0ec92086295907e903b1464897481388b245c2408c535231507ce2c881f2901f14ac8cd424383be090a406c1e921591e9e0f187a68ca30d7432841b38a6206ca106c1df041915162958544856b078c15a42b383c60aca15bc1e3056d0ac60f182b08423077c108420f83be083a11fc1e1047d09160f08244848f078412343a1871a0e821d1c38d074507c60ee81f083ef07740fb442d8a5a10b2241c46d090511fe236847e8a8714ac2a147158a5e1c520dbc531036d06be29881ae836b14c40da47178a5e1c5a389c52f0e251c6e297871a886314b4218442b8a5a10aa217c52d085d07d60ee81f483df07740f74729906e1ca23e7c8490f9d1ff642488328f8b21243e247b190921ec23a8c8490ea11dde42487768ff7212441047dd905a1f723e5c83f0f95046641f81188fb720fc41e47cd90961f32398c84b0e611ee642587da8e9b1ee43a647f98f7220723e4c7b90f911d3e3fe874e8e971ff43a5473d8ffa1cf23a9c8250ea51fde42387f6877b211c1de4727908e1c9a3a4c8470e911576408855c8fef20342ae47f5902615723e7c80f0ab913fe3fd84fe8f9b1fe427f449d8fee12723e5c7f509390ef63e583bc8e9f1f341de474d8f9e0ef208cc74f02311cc63a6811880171cc400547298e52002a926c5ad0427077c109453d8a5614f2925c15f036314c40d8453f8a5614fa38cc52f0e31419e3629066a0cb14c483243a78a520e9a88fc537223d445e0ec9198a21b14e488643a58a6e445a01dc03b074943660f390d88f1f07843c750f183d243c2882c1e92209426e2d1909aa17b0b9c85e51d18b824222104c1e504110eae1c983aa87630e4c1d8412388f2048a10ec1e704391536299854c8a9714cc2a545498a6615222a3c5330a8d1236239848c891311cc244440f872e103a1d6c39307590ebe1c983ae887314d421c454f8a66153a1e5c395079509360f4824c887714d421d44378a6a10da21ec535087910fe29a843e8e3b14dc38e47218a6e1c82162c1eb0589071629c81c4837f14e40df50698a7241a20e0c5390381070e29c81c28e4714dc39151bf86ce47421b1c363237d49263698694a0e314e483851d782c206328c3c6f90dee475c3659186838f14e40e3524786a248a2922c3c10975490e1df845b07fd4186265852b02fe45dc83050c789962fdc863880aa483138491fc5ed0de948f64118026874f11cc35b83a6a23f1b5c88f523b8d6e1a9c8aa52398c36469a8a7c18f032604ec8d848238a72453a3e3c8230f8d1f4e3e987daa46f059c0c852358fd60f8a89bc52b226d48ce04883f8a463058c8ca45418a561502917c17f21fe1bb2916c1cd227148ae15c82eca45314c40aa81b0a44f11249045225824a45a23eac83f0fa9479e8f386f6a44745dc0bb52218d621c223e1c62124411d7e3af83e50f861f62909d21307c51d9e3e18766a443186c2bd44638a4e118a90fc44316c5213e3768839109b213c297884d0e29487629991168f4b20dc3d2521b8da2486635886f8a2a34544249849120e9485e35886f6a2d714e41df845b22d5485636286ec8917136424551018a720db488052138fbe1f42240c46d0901484629984690a8d483e290920d825a44b2888c53122211da6298837b0f761ef4427883f0ed220f40d8920b89361bb2904c3b707cd481e41e883f105148160ea908ca4071da442788390dd9480635790eea303135c8c051ffa1fa1c228fed1b9165d47ee27286f89feb0e6c7fa51f98d9a1be28fbc39b07c547d602681488f531ea4397c00b0ffa1cba887c369221d47ce28e819922ff14c48bf448b8d76122a8f8c1a7214f07a485351ef8b2615ea8f6c15502f544662989118a3d70244233810ca2331b0424d9119062d47a68368b2ea3cf19c438451e585720bba831c53106b2418a8dcc5372371478e2368125090545c61df91708eb71f5c3ad47df909e1f7a8f0c6b10e1542de2938533039a137c2a5418183d242da0bbc181092605da8c0c4732301477e23684c302661a7c2908482905720b441551dd894e12e437c51858a2a461420751d78d9e175c37a510f8572443a243c52b23ad0e9e1d384868e3f14dc366871ea19311cc29486bb219142a636c90a90e4946063579180a33b13148ce448b88e614a424551db82c614e40e481bf0326063c06881392361476622c907aa3af45348cd50a986d2068c85491d0a0eb14bc83a431589a2)) (q (ReplayFast.packedGroup 6 0x4e445964177947a04b49a2852117ee20043f68483166242c44ca815302ee172c16c8b4a8b974e44598417786c204b40d1939106760b040a58f1282a728f44ca90b1268a2cec0968b3106c614842368bf70ffe200440187ed0eb2120c24086970b1a26e48ef869902a61b840bb8155158a0d6c8fa41778a5605e43f9803107a6016c9c5415387320e345fb88030eb21ffc3ef812d104a05dc92f849902a6055c0aa8071006217242e785cb11522b5c564807907f61ce4220845b0e4e1fdc5668acb081218b421549b98d2e2b540aa91f3104a0d4416c91f5169526568589345147a26544dc89aa96b302ac01349b996622cec4dc8b2f06522cfa4dccbf710061d64096852110021fb4241869702f605440d1835d067a071c87886050e1126562908655166226544d98ad116a62dc4096934706524b5489687550d2e42848a291a5272e2dca4cac52117ee20043f6899521f2120a4cacbf70ffe4514850865516621a5c5ac8995135e46949cb89b896b31a5c5fb88030eb22cc49a3938d16b24e5e385835f0702141428391bd0e42040c075833d096a1b5c21c9088a71b2fdc4018759025a05e440087ed0a42120401888250ffe4284295846d272e2d5c56391df0dc206640d787f300ae4e329cbd14521420ca48d28ad496b32de496a8b58a72b0d6c1c053938b261c229b2c6f70e12164c38486cd25b61c72858ca3d268a42c2892c31b0dee08941c050b196624e242909125216226cc5a9812d02b24e4c34b86b126ca44b29c9c655272542c6290865517ee20043f69395090604940968133135a1ac417b87090b3e42c29cac6550d2e4e4e858870925bb164c37b52d186ca1c7a858c1a306ba0cf48588708a24b148489289b315a22d4c096815503324e4c3b5876d0fda1d64240817b02f24b4496e8b5f07362d8a9c9d063224e2dca892c52117ee200440187ed0eb244944ca812d268e120c41281790d2e4b745649303159544965fb87ff2726451485089af234a449436689b8a72747cc1a89386a7230d84956538f8572456436c91f1867247c4391538d87a64e2e03c873b0f620d329c4c35b270f0a9c1c05385825e0c8489653838a0a151a9c0c32f2229479e8ab86cd23ce1c729bfc32102f54df63ed9066a6f702941265379a5661ffa9bbc3050f561d529bac04507654dce1cb8514a6e30aa41c0536f86a20e029b6c151062d4dae28c853ea6d3190c21b5367a2a62fda839d0730e314d961908b46a6c712e40e353618b6a16542bd5125a34a44944dc535f8c1602c41265141894e12941ad9140a6bb0554097832102f644b43aa84ef2142418a9adc7af0f5a1dc49acc851234947d615c915905e20bbc08e91f4a6af012410453558d861ba22f5c5e10bd615ea005c74d00154d4e8338a48a6a3166c9a7c6010af54d368899066a69717cc37e52dd80e205d496e914ea693200c3ac87ff0f5605640bd817f024a01c41788239055e082c183534782b205540e78ac6a68b4d144d884cb16d14d1626284bf13654d0e3e4877ea6833ffc23e8f068c8f191c322857aa67f45a48b1870702824cf62ce83aea677173c26686c30a5e10141db863508561f8c3f2932110a613d438953398332418a99bc19903614a1e1e584ba884311fc9438420a66b11fc999d1b30dc94ae63f1885125714c863ea87cb07ce054499053318f962142997c5a107554c3e29484d922d248ec987871ca65b1dcc422507da0fa1502995c84322c21502994c621075d4c9e19186e8a64b1f6c3745323896a0ffa990c07103254c7e0b38192a63b0efc21b531b904620ca98cc4f9083d4c5e3ed87d524a94c563109238a627129425c818ca623012c1d6530f8972063a986c5ef242d4c2e02585a107614c261db924ea60f1394982c5ef0df94c0e28c84bf089e0e6c941530181ae009a97fc5ef0ded4a2e9458482a5fb01a410e52fb8d9a1bf297cd1530a7d4bde047818aa5eb1b3438e52f3811e064a978c2c30d294bbe25184b703214bb62f4857aa5d713940c852e98be2119c15583fb0476013c973c5a507654b9625c8192a5c71f9440252e1888a493a96fc5c90dc94b761cc8480a5b7180431452d987321a5c8b152d78ec606aa96ac15906524672969c7e510a61c62899c39b0a3e44cc24051d5a3aa120a968c69709054b3e02583aea59b10ac8d18712a5971164950525da4ba120a964c2170db6171a963c5f30bd20eba95fc6c3257d4b161b591bc878700640a3406780ce0f0a8f1c69723c54b0e197817b2583126c37452bf8c6a1c4a95ec6970e0d4aee8ef869f23a90aee36a82bb0d294ae621592b789f21c4a95ac4fd0e294ace8509145234b4694831483789a620da958c40b0c7a10da957c63d0af54ab60d191588ff71fec40b52ab8b921a02954c6c30e254a9e0d181c6a54b00740a347eb8fd611fa951c0ab214d489636187148c0f1a5c91244358c0e10d4207521586524852950c3bf08714a7e0ac832902fd4a761db842c8ba3174494dc7cf102d4a6605080c6a52f13742a7529589ba151a949c155033206ba948d08108fd4a3e28e854103321ffc85081aea51b024c27085f324854a2e3f688010a814a261cd848108364a1e3ee87eea50b146434f9270a50712043f69281900214fa91ac51f073648d4240527f885619a439ac735105d1f4e1f187d3083549f60b48026a4f7) (ReplayFast.packedGroup 6 0x46f4252909f0da750d41c14561a86215848de86d7096a1c8436993150b361c2c28294370da6166c2b0859f287250eea1d8f9b04da39faa1dc25d04b239b2732c25d04b2399273bce7704da3e52a1cc70b0a0a093c8de86d7096a1c84878824d0c9a029421c93db8206396c1368f368da7093c2b091bd0da60d8c38687090d724fdc9ed9406a86f50bc3265431a37a1c84a1891a69cd339a412e826d1f3139a673d82591cd150d61b882a303a6053aa19c25f1ced50c6300860927ee1c32a17c0e101f610e2a16c00f003a0522a15c00d00320522a14c4c908a64dfaa13d1bb0e19509610086b905dd508e14e8380a4e312fc9384153897e054a0ebc1d72439392672682591c91427e29486b7213e458aa10cfa51cda09ac7dc5375a6ea1bb297ec5c125f94e8e38893712745507e2648540a81b14a4a06541d8a52188435b870688b317c422c541b8a3614fa94dd29b0ba550660f381e50469505e0268051091150562b685730c99504e2da94118bea503e2b0864ca6f3087436b85c10e45479e0af86c509920d648f3923ba6f21502200d23b08021a0aa06c70d08021c2aa05d00701f23a42303c7db0eb2181a92cc4c908aa49648c8540983be078c183517da2fa2002a03c3390676069c126540586a2492a96bd2d70ed5500e268817aa803134c292854a8c0f13443039066a7ff13e421546078c0e05ea9fcd16327f245a29fed06b0e194fee8b49163023e4fe60278146a7ef141c19e507386b241cc99c53f588ce17c41ff53f3881a009a9f8c513038d4fbe26a83fea7c3093430486050d054e66023804b091130362e7905488034c5492841c588c230320e1d3e1038a070c0b584008feb022c04180268e9f01249cc440789e6101420387f30fea016c3a753ed899615029f5c09302194a062e987f90efd1f9e1cd85190fce1ee494053e98be21a129f3c1a306754f960d181c2a6cf4d9c92553e3a0ce444c89b53b582aa22aa874c3c701ae10e2794c58520ba43a41084ee181264ed276ecee1059e3b72770cee105be3ca28e2c54110061f6c3ac91c4a7c3067c0b481c0a7bf146494553dd88ce043a9edc2c5003a09329ecc15516e14f5e2e980790e7a206a9eac15916e14f4e0ac8824a7a311149e7c405085d4aee26192baa79b18943865325a64a1db29e5c8570e314a2631a8718a2e745cc3aa527d82d649f283fc451080a0edc83f526188a210149309288a0f304b4262819920f14f2622f854ca353057c8d453c78986133450153c582b2055451453c38d8a1b0c5414ee788be3b9a8e5c62523954f0629691a8a77f136c232854ea77b04b4777520d8a42056490653bb833248a29dcc6250e11108628f839b08413b761668edca0f3057c83c924aa76f1de43a253b58be24ece23383faa76318941464e619cc2098c12c826d1ce139869d88e6104ba3e4a9d8c25304ce397a9d7c56b0d7d3f56747825d1fa94eb602693ab8b4608228e0c51923814e7e264939ea753189414353a782aa41e491453a5809e0eca9d1c6c913dd4e862768540a28f1c648a3853ea73f130c2688a108b73147c24145b78b7216dc25d539d8a32120a899c45122654e4e50a84cb193945f63dc841e8b2b16549c9501984b2098c7eb4fbd9f7a0b448be4fbda0323ef29cdc6c9109b213429f53998b3e0a0c104539782b205ea9c8c69f0a3e47529c6c39b09014e2e1ac8b96a6ff1ba49bad1130a7d4dc636186c513e14d9636186c518914d1e26887db0eb21bb424d817aa68b003c12652d184fe06028f3c4ef09da41d280cc2cd203143e614e828ca103092c2bd4b7787be3dea22cc3bf08b20ffa5bac09502ce420a0a7c14f16712dce2f691490dee12d435983ff26ea0fda5b8c12b10492d968de87210da64c548aa8b638d721c22569c12b26fd2b461ad82b92375053e59881d9029d2b361ac8b2e829f053c4d5484d909a1ffa409c5d70ded0d8684091de82a7454c9b5414fa68a28f4598836102a62b2c409414b829e00440a54acb855a4e52409cb3110262d4c5658b7125aa1d548509339039e2b42565c15915960c849868b46959704b4290912d0d2e1bdc2f68b5f24d22d8a409cb311696204a562c35d0701204e5988813055a4d1c455938d21f22b541948ac6915704b44124813839e04b429082ad268e4bfc34b86b121f244b456383211589054e0a98b3c86c328f49a2815316622b4c455881306c62b2c1b0937095972dcc56b8ac9855a26e2409c12d0a42204c46788cd16a62dc45b9815906521b1496a912d0eaa1a5c3d587090c424c548de871d06a2455418282af2491204e0e7812d0a420ab49a389b915ae2b54563853706524b5489687570eb21a5c3f68803090214fc565839b088a1c2c5648acd0a0a204a455cb31147a054c9a28ad31156233c46691e716e522ae59881cf166228f49a2815315a60ab44dc8ad7115622b48f34ad3825a14845b78b7706c62d549688b7525aa1d5c3ac87630fda200c240853f16ca10540d581cf03322b4a968c71f25a24d941be8ad30d2e43e2923c4e10bda0fda8e9c69725fd46962dd821ca1f30664096852109061fa485090b1a48e0e025a5c35d26e126e69b791f282a72cc40ec8152932b149c8e948a989824a222e5c1b12246120a0a9c153167105de095832f1049054e4d58b3b166228f44ca815317ee20043f6817723be))) (q (q (ReplayFast.packedGroup 6 0x1a523bfc35706b22e3a32cc50d22b10ba61be8d46853b14049e6403985d200e412782c703f20a746af945f0eee1e5c1b882931b290fc607f868487635174072823085d30ba401c80b503f20ec4142833307e236b42c7c37506e636121d8c3b11ac2143419e43b183f200e412785350a6e09e46a38103054a193c1d843f1807207e414f83f085d300e40fc829f05d20fc612782c71b2a357c87d945e85d314341f882e9067515f634586a0882f4edc05f43f1896212cc18b8d611a8e12c4259831928ce0fc41f9cda506f236521f8c1f90072093c13c8103076336e46af8dcf1ba2105c32c85f721550ba629b853906dd0a5628684b10a6e12cc29c833b06320dba10dc21b0631090602c947a80d30bfc1074055813e091201cc24f178e01a401c82c728ee00bc0f787770f2e0152109c0590425015614b94631ba100e60348bc7051e51dc0fc82c700720a1c142824f00aa35ec65d824f01ba34242a88d6d044e37042c281f10eea1e3486e4055a8f201546bc8cb5048203746824241a8f214d429b8551212235a202ac58503e21ddc3cb85350a6e518414b403980d251dc12782c7007209fc673947919c216140f887750f0a0154a338cd080ab14d429c85ad0422015402e8cc30156036a01cc069178e0a3ca3b81f9049e0b1c14680390eee1e5c127829728c632ec0788d3e812f14d429b864e80d3093ca3b8bc719da0b1c6be806904fe025c1208294807307740f981ef03e2438401c85850b160ec2120c0f504810a5665c865b052a0de4657409784fe0b1c6be824f012e090614b86610cb636da04bc2c7049e00bc0f7877d0e7a09fc6be8097079a038c14b80790cb6015c6834097849e163a034c2c728ee2f1c6768d7d051e07e4127828705d21dd43be87850f1a1cf412083f1007a0fcc2be877f07ba163c29a85391aee17fc3c782451a06025c003947b00d235923bfc58f052e01e433080071aee17fc122458f8a6a14cc2358655052d15f603884af09420f341fc80f901c601e402b8cf087e7093c6be857d079a1dfc1f9457d849e15f412782968afb14d429986550cc211ac6bb8cb30f1e037468143f3a1c632ac6bc83f30b1d0fc61f885ff1ae9090617482c7009616741d783cd0afa1dfc12042e9858e07bc17481f08483167402583af0f2217fc3ba878d048115f616383cd0efe1e442ff802f0afa43ac0f7477f8b0a197c2d4928103e115f61e682c7005e07bc3be877f0e7a1fe42be85850cbe16a42e9457d8afa1e466bc83ed0b1f35dc33082968afb0f341228553800e01e21f8c5350a7235d43c782451a02025c003947b00d2358a120c04b075e090465583f11af10ba62c785850b2215542a9857d058e00a40018005005e00e468a82450f221e946538d1d1b620ba415b8d96994f0ebc65386ff1b863e2465e4ca7994e0fc468f4d7d83ba093c3cc87950ef21e340f981ef03e2000c01780390afa154c2c2858f0b160ec413f82451a2b35d468a8d7d090a4e921d8c3b11b792f1e6ca8bc704ee33b25e3cd95178e36b41518d618a6e14e4a34836e9a471a3408a819b20e92f1ea3b81f9049e0b1c28685370a720d4419e833b0572362c66a827f1b1e162c0f8877b0f6a2f1c5cf8adb06ae0d325e3c5350a6e36bc1ac8bc71a62361417f8d6128ba519c67a8d91084a348a6d7c2c70a6e14e457683550699362e13c82770a6e14e46e58d8b15da0d546d74d8b86b20d4c6c54dcb8a6e14e45cf8adb21f20d5c5c74dafa1f22b726c5d0f9175d348e07c8d8a876332e46918dcb1b5e12141d8548380ba0842a40c5350a6e19d4327547f8ef207c2a3ec72b042151ee2d88210a8f314d429b86710c9d51de0fc8d5ea8eb01742d68210a8cf14d429b860928cd51ce0cc851d035551c60c881daa8df143419f546d85ce0cfaa34c50d28d14dae25f936aa8d70d4419e546985720cfaa33c5c10ca551963fc878aa8c714d429b94618caa193aa2fc03503dd517629a853928b702ac034c06901b5516626f854a8607139437e43018606126c18054578c0a09e487850ab8b1651548558616a2df18042e0867322dd515601a905ca17f42d41d7804504753e9e02e85ad052e42fc108403b805a0f7401d80790f921cfa784d4551e120b7c7d35455859e0b347794c93876e1124216431189721c748de85c106220872642c691058932066428c810892324a63ec45318f931fe223844b18fd31f6226845518f93216222844f19090b6e7778f3705b63dc2a29c4d70a521abc8b154518c820f1421b43b187e2165c02283b088431304210544f8b26166c37a544d898e151230ac57f0c29512e23082a50d0151260349378a88f123c24c853f22a606c2a22c4cd0b9e4c5aa21c85310aa1f948b0842b091e14faa20c63520fe1b24969543f89b202240a0818c9f1301142cb83f1075d3e16302859f04fa18a27afcf891ebe19947c2427b84f601240634561a87e50d42b0870d0ae60084a11824d27ed50fea1a85610ae6159439083810cea50fa4b6c92d10fe0ca44b6543fa84618a24b6c96d125a21fc90688a2a87b20ac40254398a520ecaa1bc3cd0be950d60f481eb06713e7e2ce85a10e111f9e22787e69cdb39b47d2826d1d2139b613182671cd915862b083809f2f3e7c12982631f2d3e7e7cf82591fa150c6a188e8904c6399aa18c26d04ce3e7a2b0d4310ac2) (ReplayFast.packedGroup 6 0x1b0c62553ad8992150440187db0eb24b0a9d2c4a523794e4e2ce93a4a7030efc20653278d8a4c9a9b4c44f25230e6c948853ea12b14dc84a833ca4db49b48b4531986b60ae41c08313043e0bb2936c4d524d94bce032821ca5db079417652d1824a421a956cacd0e294a8628d93eca53f0cb419889d4a50b173c99052818e1e3e14177527189b6115c89a524982aa1b0c9249247a1424514923526189da4c62924c33109a220e43aa86e905c633ea923c357246b489427e9228a45f42848a281b309fa489290ac4d106621bb2653c4d1194d475e7d082591fa5372636286c3185936ee6c68dbb0cbe37228dbc1f9046146b61ca84750975468e309866a95572aac2228a94a32314dc239852920bd460e06180c5004d45fe26c813b23ad211e423823a9557110c2278aaaa2fb409481684191d2d459e15e8122a267127c256818c9d1f3a3c23e8e40824705840914c0182ca01ba5fdcc010c6a2fea87dc1eb03ce0c626bcc1671af2064a818d0311e2611f481250f987fe0fe4875c5970765227626191ac8fd711b428f87cc8dcf227444f802680ff1fac1f1407d8e5a1572000c07d000201fa308c4510c220e7420d44918dce124437750e38d8618d438c91a3279d43860b392f2a1bb116c95050ab88ce4faa84cc52f228a1fcc27a9224a123117c2a484a3094e10e428981bea10f147c9c64f898a3a48ea569c15915a53d5626091329cef131c8c844358a0a10d2732c4c92509373e26092348dd713443754d078c0a341a640cc7d190131fe2268c7e9b9714649384dc3a73e4e4a6e0c36922b136f626892148e9b134494f411988e20462398c4710e610ef61c7874c86230e3c1de406b80d60c4213dc0a504f536de26893c69b6313748fc41f386ce4ab20eec1dd03e515ae34985710ad619343914daf897e146494141cb82c6072a66cc4d319b1075e26f81d69b5b0bac9d64da98a4e4a521d3c4d5074d369e15f92489b4b18d49ff8716878f10f421d83c727e533d615c81ff19e9072e0e591829b3711cc8434d9788920edc2154d918a2a10d605684349b1f1b648db46eb8d8a0ca43754d8b8392058c0c988232361361e2028c929b0b459c1b983751ea935f621f846a9af73f8c12990029af3129418c4d7789a614948b14d6d872e15cc1ca856d08be35b26bac393072a136c232809307f135ce05e84209adb192c21b4d698c9610fa6b2c9050c6a243a6b1c51b285135862338d3e9ab7399473b4d59893606c26a8c2a30711353600a8021018d07b60f6826f1cd1352619a85148b9714842e54d158a6e11d41ca89198db2345248ac3931232514c48a496387260494095848909b221ca4abc963088a113c4ab496392c611244aa4d478a361114202917d26d534fe1c983950122138c1fc4d3d88c234c61cb839526d134b61c98395248d347e272921a9a3b139423a83950da234560b384ba82a7054c0d845cb826606642e54d0982da0c6a683c2790c5134160a482f09a071ac427291f89a0324ec1cd894699ff25a44b0839b12e133ee198940299eb0c4c10a90db0675339e0fc82ee99cb1b0c9c0440d81a6103421c4ce1876e148c267839b025a120491a87e90fbe498266cc525091133462ef92ec9997137c1d24cbd82be06ba659cd2b035233b2566c4ed09fa45fa286c4fb22a10ba602582958b3a0eca01cc2e900720ec45988295196a14346a6825904de35cc66a8d8e8a1b0ba401c83b116620a5465a850d04a609a46a48cd51ab1143601c83b104c62cc214acacd052a32f4670429585ca51bc25882e505d61a5410081e500720ec4598850d0a6e14e419d8ccb1966181466880210af60a5410b836e99a300e40c04ccb807202946684acd80720ec459882e91a620fcc12982691a5a335469e465998e631b45878c2523ce31c21f9cd3104ce332a174c50d07e651ac1f98dad05d235821f9c03907e62b34a2b86052902501c12682bf0042029467286591aa233fc66c826d290236a429a8537166e2d0421286351b4e19ec59e4cab99ce09b46ad4659959a0fcc32c803929021814a0382bf049a008467280a5195633b2672c22b19c92b36280870c8cb300e429b853915862d0432c8acc99cb18140f484af0962087c2cf85c70af50fce6a3837d06660a546a3837d066614e429b836f00720ec459881e9043e0bbc07b83f30c0a0934010859b042e333e354857a996733b41398dce87e732cc667826f19c90ec66a383b107e533c60f581e9067d335605292d099a3011c06343b181ee0ec2430c88710c222b48f988ce995f077c84c4bc79b2a098c6af458f8026031a1d8cd470b1e2f1c1b88cd119aa039467083b11b0e0de46cd43b18a1a14dc29c83b105ca0cfca2e8caf06dd0ec61d88d6099ab33ec1bc8cf499a32f1c668458f978e351c2c78cd181d6343265accb519aa098c6674cb584da099c6a64cab84da357a5e3c3f31a8e0dc45e38cf1020632ac1b8803919a214d46768d5f1ba236e41368cb499e303f467082e5043e0a5265ec5330a7232f23f3c4cd0fcd338629984b30a721284a384cd18a1a0cfca338294996709b46594cc385720dba65ec08f03b52f1e5e38dac997701e465cc73d0ef932d62128b368ad315a43144cb384e63562584cb0f07362c22657c4b109660c6c18c8cab86663582653c155245d2f1e1b98da48f4b18d452a4791857e)) (q (ReplayFast.packedGroup 6 0x1aec9078bc8822b0454978d50d13912af635392f08c6718cc5ff935903322af208ad50d022a27764dd834512f911c64c7834513b90456a868471035a0b1ca4387ff2142542caa394d51eea0dbc15c8f67012637ec00087390f420ac408b81150361553e850922f036606644c952ab8d861c64376862b255555364be954b868e26aaa85cf71064e542aaa4c29f1b09551e83691e7132555164c08347135d550e1a989bcaa830a7c08654f1865a13241a9950105a253fa855c2ab2155521e264880f0a82146c4c352a1a44a13f40d8529f82aa2dc45c650d790064a82646c04b07673e7c1d94bffa0ca1db4319c33121ae53c2317c6bb239911c62388bb313822fdc401875902aa0cc48ce8a5088e311c494f862f140a2ffc86b9249186246e4646462f8c5e4a7c319834513a918ce40787ff214241b40aa950916e230148dc8bde8c5f4a7c532898521ae492453a91b9153511c68d08bb088df14a4a43439fa61210b423784710c220f8c319862f019603341cf553f824a02d4a39553980e254e2a9ec4d921c154760fc951caa77137c8705539824a062aa9bc12525ed54d68bf8026a4131c746d391548eb716742cd916282fb05f43ad9208aa670f4c3e55531808e0522a97c7db1b7947c6064952e9b830da46e082b923e10e7e1cf872ea95712d425285f1295554be14f8104aa5b041405e829f166154ae3628b8eaa53023c155810e908f024c2f88ee10556211aa93c1751ddd4e36228938c9eaf0dbc7ab5525835a0dbc7b45523902a51eaa90c69719cd4e869d09224a2cf06948b3551f86f23dc2691c2b11a460acaa8ec08f053e064c11d823102ca4692a8dc08d027e062aa8cc35302be44423fbc7f71061432e1b78f748d471a8c86585d2aa2f0c9c52650af833601742d682b7215e0842a78c15529e154560929346aa2754344be551184920cfaa87c1f912f507de2c881f6aa1b0cc47b8509586a6293241ec7ad0ed90ea61cd90952611014e1d4883d2732505c029508fa11e190c22e8505086e12d438e550ba37226f2984c4432611542626483570d8605549238acd29fb1ffca7e9074aa0f0cc49d3550586ea19b2a7fc6c502be0c143d791610ee253faa81c0a1021d5406a5b8839108642848b094ffa0ca53f62778540a6ff13249bf47358cda1cd421852c189264b02a7dc4f9083553e623386868ddf173c26687db0dde125c8c9525588a24952a7bca4b025a26eaa7ac35717194c9683686c5064e4c92a79c327065a0cc44e854f18d8a0d4c3d65275888a49d2a54cbf9064630b284ad4a92129528e1cd9094a4ab147c1cd85cf24a94256261851f08fd1fbe0fc823a8fbb425428a47158fd21fbc8a287dd29461c52922c6db248953be41e8190a9db16741d55255899a49528c5c7cb0fb6462aa75c16729d302548424ccf8d72333aa73c4cd0a3e0e6c23f86e307c5539622e8836a66b130c99a54e385b21b92a70c72b0e89468e14891a2a9bf172434b86e4a3ef11448fb54dda9a227e2a6dc6131661536609282f6a9af136c22b8546a99b42d4a6683aea4ab11fc3f787ed0fae20ec92a49b1a9a626c2a6ac357139d425684a860b867a103e305840ea9a70ae467354d18736530287bc4d321ed43961ca90e4a99f0f643e554cd8b3a0a1aa65c32f06522f729c6c51f0b9e4e346e787ed092e20ec8c954c99aee531e99e870ea98b05e40928cd8a98720e48c952d98e861cea377c7db0faa1bbc96c83e28f7b1ef41bd52b5866213443618357256953067bb88491ef9423e321845d211e151aa5fc6d90e3952f663385cf189d52ee10b8318a973189438754b78d8a0c9c37454918b2617d2a3cc1f9053e52423d6c3310fb61d643d68dbd20ce33ec883830506121a2c0899478a96b0d5c1a98c48995f32bc02c8780a9672f441488b3aa96307e49d85479856e42bc657537786ae2f523d1c7830f460ada661c33f19860cf286bc3530d8a055486b82e305a24ddca0150d78d8a055483390d728f152be1a98b98a46b42848a29234a0f7116c83d54ad8e1a1c2c353906aa957024c1ff54a98fca1fba903c491240e19a27d6c2df1f59529e2e082388dbb15b42bb86dd235952962b2856d0be9436611890d9047535a62b683950ae60e5c6b451d589864752a51c4f90839435e16790d6a7bb02449ee54a1a28a1c62973c05125cd527e1d683ab216a01142cb823aa93b3e7c1d5549b8b36341aa4cd35b06b20c1295ac6e9107242848a292b52451525e0269466a92b04942bac1f905ed159e2b385750c51524e26990f724ee33627dcc2631f715246041948f842a08c2a46c1e503d20a12a45c23b0bd65212a44d145244940561679014a90f1aec9364fef859e3fbaa42c23b046216ec837526387da498aa40d48113c20ca45f45481865e0c8c4f84317894a129c18b53eb894e129418c90fb27d551e60aa83149edb51e47b64c4b8d8a312aa3ccee902ea37e2a3bc23325e608ea817c6d90e4540ae7f9902f0cbe40aaa38c4a10a2951be2cd859d0919321e26184cd190d510ea218718a8d709249f55469888a506a974c09325d1519e2cf8208a603034c980546384920cf2a2ec217047150a6064810480fb0c1418482b70b6601f29acc76d26b1501e7eb82631f354fce29a83bf1b354fae10a8026a78f132428d869f26d1187630e857aa76f3f9412f904c9897) (ReplayFast.packedGroup 6 0x7d61ab8bd883e304d4865800503e23dc4193832d066253544e480758b9e3e1c0cc84cd0a3a203c22a87ff1006511c85087db0faa06c41f183e70936057401886e500ea163439c873b0f0a1ddc0fa8f370446083479f41f1826a06b40f8858b064e0cc499689ec8b1707c409a90cb03320014266858b0c224dc443489eb143221e443d8a1d02be41b49ad951905564d6483a8345068e1dcc18487db0e02276c4d9885704161bb431281f90e3217247d392ab0c2a08d40748eb890d3203c3ff90a10c6741b44de4611a3e6441c3198c488b170d4c8c841f18c220cc44e486110662277486581350c220cb419894d50332203c3ff90a10362056c17c82b9068e0de40f889b5053e3d820f8c2ab1ea60ac43d087752a9a18940fc8f5d1e4e162c0f84611826a432c002861126ee27240cc84cd220e4e9c092812b025a306c64f86bb231d18460cc880f0ffe200c85087db0c2247cc0d892c10d2e277415c8ce72a991846a6a835702aa22ac4128125253e463c35d8bce826b00141e686df0c2219542e781350a4e3e1c3a8d11f292241bc38341359b82001430885cf21960664266895f064e0cb419891bb10d221b428e880f08aa1ffc400880321421d8c3ed87d52a86511c0d881b307ce0f8c24d815d02b600c437280750e721cec3938751013204d4a39495f9b82001430890cb12be3cb48f589ea9e5b06645ff8b9892bf4964360895e9b83001430885cf0caa0f3436f86d91b82149c2a68f870e3a117c88f94109b83184486580051b820cc44e48331065a1b642e78199099a147440784550ffe200c40290a10fb61f54415915d288e06c41f383e302a2126c0ae80310dca01d42c6873b0eee07d41b48f730636088c796515d86a20ddc8ae87229b83001486586110db2257c4e480052196184436c895f0caa370453f495f8b9e0664266880f08aa20144af882b06a21c8c31595048c2318448cc91b9248e0c9c19889eca48f001426690cb0c2246e429393a506a250048cc819913961c2c91493a7025a1a5c3b6937d188146ee193833113d5184630892f09b830da419891bb1ed11846865880f0ffe428483686111736432c40787ff214241b41558f611b82472e19889bc9b83203c3ff90a120da200c3ed819906ea47cc0d8954523964b02308d0cb29120d145c494cf053e37021ddd51f1ec10ee61dd83b90c22548a865d513035a3dc4193832d248e539c95090caa9cf1b7ca448005079a539c2e795131ee20c9c19692471f0e52940d68a4b1af3023c15c93cb044a35e2a73d48914b5491e526910f1495441e0aa84cd0a621b0c1ab9247015a20e43aa84f709fa441c37654c38d86491ca61520b88aa482a6e0c6d91b81533e1b48d84a95711542a250ffa1fe464aa44cf7105564faa9fac4a308714fae1bc8f60a7bb1a5c994d16322d2013c994870ea797036ca8d808f21c20ae49f581a7198602ac0528104a7431ba4998c8392742210a996c2ab26570dbc6c2519b8472466c1185107a20e48941ec9330a5c3479c4c0520b8ffe51328f5c6c520bf41b499691929867122493b9168985f113ca734bfb876e51343ff87df25c12f7e1a28b8c92bf1ffc40190a10fb6482c0d8484f8d86045437684ed26550456361884e815b0cc40aa84cd0a621b0c923835720ea20e43aa922909ea1bb488394cf0ed9001608a80050a4e137c6659199211a152422f90e127ba02b48f586c306ae257c83683450ee62fec9e5495f868a2f7a056c115000a137c66591990a4e42342a4845f011e43849ee81990a66546c06d819302a212b40b280ad0d860d5c0d8877310ae1c64a928327186618d461740ad92c2257c61a90db004e0c9ca8c851520be0a3c05653dd800a149c8468a50a3d70d146025167812217c4a0c84e3012242ac15593dd27ea0284872511194fe29623dfc345183504e641c84ed2911036e09c9166800b036c08a80050f7e444453f406780ce1162888cb750332138c048848b08b246d40a894af2a3a52cc8888327068e2d4a53fc345170d02b605681048f7f296406dc005022a036c53f880f0ffe42845ba91eb101e1ffc85087bf033213242718091090e06cc0d8828f019205440868105031a110405a8125104147ae836919186ae2e7a53fc4c923222dd495094ab0d86479c3dd8a61065a0dec1478a770a3615043ff8803228a48bc3ed871901921bb48f5865f14fd52ae53894f115054a861a9835715051eee26487baa323138c048848b263e3dc419391b5150629ec0a8835717ee1ffc85091452541036e08a800501b61efc7b84bb3868a2dea3dfc80f0ffe42840cc91b502a2543206dd1b901b511662338ee10be20aac08782e90d0d036ea8b8f7080a7138c0a0805280cf119c239853709c6024485594ab08b254a4033919101b500165d98115011e00123ddc7bb0f7e4e868a2916127410016aa980052aa229d48f38a9a800b0014aa34555865a1b0c88a4005822a0be40b882c70572062c6fd8f6700021ce439d87a10eee0acc15885550d1600140fa8f8f05d63cdaaa9d1b914a2554640787ff214241b45c8554794a20d145bf442d820a043c06484410859454e8a9906caa1b0dcc0d8550ba0da454c4074115822a149c846950d138146662939198a90f1aec87b53a5a74a0e92940c19902564e9a8ddc33106a252bc52c82b9067246ec94081550d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x11660e280050ee62ea422c812909c602440cc848b000a132428e85410ffe200440290a10ec620ac436885702be492c0d7835101924bdca8d91b5024a12dc25c947321f21c8c05a84410c560414147829f0cd6536c5d1485782520244271931f10ad21b60028baa90d300145d44857800a2e3a22cc1290122122c22c47eba9c61bb23b7c12d090505f60098023028d04a600281290a4e4664846817d13ea27f44f984510b9e1dbc50087eb13ee117c85294dc8fd71b0c26685cf08a210141db863520fe49fc3f1860f0fb64af4372476f8a4e42344f9919913fa173c22883a52802153425289f908be1c7492a89f70c561a5c20283b70e0e183c93f417d800a2e8c00281c502524664293908d0ede05f45d084d102aa1b7c2988bab08a2173c3f586c30ed221a4436885710f2117ca60839b184a54bc9ac487989a2318c611832924d121b60a58bf117de04b4773485788a2149c8469199057250945d2845f0a923df425284a7297617d23f5c45118e60e6c67094c108be31aa0bec1c502521dbc293908d23320014269885702fa318462f86c310d21fac5f6486989a20cbc09590ff23d905f642b812909a607143b78527211a05f43f5c6bb1aee1c3c2ce912e82fb00148cc815509a2429422f81c50a4e42340be8bef297a31ac197812b0d8647b43f58ca682fb14c4002919902aa134485284d3038a149c22083b710da173c0be886917f105f6268815502f921b626881550a6231e45fa86c3065e04ac8f683150eaa1a5c3f993fb05a234ca0bec32f025647b40be87eb80e21faa434c6c30ed1215e0948527211a1dce0028ba08edf13440aa8527211a06640028531074a4e94a00854d1a8612941a8845f0e3a48a4315876b0eda1dbc3b987ed0eb21f9442b8c4d18b63164290812d233a0edc933848290af13445d0930918c604b484345b9a5fa08e2094c005137e0714002885702522ea42688155038a001428e913723e605dc400880306a21fb43ac8ba7025a120c96a90870d2e30848fa8bec825300145d481c510ae13440aa8199000a44dc3ff880121421d8c0d780c90b72024c85581291bf605d4a3980b5020a0a7c59880bd1745215e0028ba902aa00140bb91a116f9102609290c8825344dc401875910021ee428e88ab104a05fc62d8c6f12822514094812700ae114c03c87390e761c9c3e280b70812107420f8589074516e689b88030eb220043f691f306a205540bb84d1189a31445f5812d0b724b5434b91f5183d1fae29181990eaa1d5c8508763035e06ac06480b52a591efe0969302882310443f547878f96200a3b4c45120fe18d420283b70fc64b3427a87ca8c2345a424684d5216911c628c812f0d3e4eb20fac45508a631320e2c005149d04d67a8825f1f1501d60029199151d001600290cb03ea07141a2834703e201d45a1829f077501d600290cb026a07d40e281f1068e0d140b890e109be3dc41dd8373053e01d45a341f18d8a0c9c82f41c583ea04d48658199000a13342988345068e07c430881c50a4e137c8cc854917ca312c60e845f02be0d4c8368c0f20ea1dcc1db84f5093907160e28c1917ca479c60e41c58332133429882ab08e22f8c3df94b526ca2d1c0af832720da4d6431290750ee61f6c27a8857093a4aac1db81c488e30aac047880f0ffe42848368be906ae54dc238461183e20d1466594891832542c5f241f1868e0d1404790e125ee137c0f881250c220aac2388a7e8c2330645a4829f08e1089608f820d809a05320fac135011e432c00283cd0dbe06b410681f50c2219542e78347044a0a7c5978f87294a35e2112c3cd035a36141b792f7011e059c87084a5044918460fa8005219604d4047820d068e18443b482ab053e2d523b4c1ad26551846865834703ea04d497b8125091606b487084df0c220aac14f8b6b16de23447b8881d1af21b8c7c34611826a438426f84a502ce432c1a381f103ea4bdc092848b011e00140d68d8523360c2c9e5847112ea25ac46786c30a4207e4673823b0d2e172499a858b8736259a238c199101e1ffc40090a10ec606cc8b2947283eb00148658135011e083497b81250916332c1a3910f03ea0a7c5a98b5126062d3a0fac005219604d40fa910f1996023c10692f7024a36141a88b990332133440784550ffe208485080b5285206ca112cd852336085c18594250bea3dac1bc8f5a83eb04d466580052196023c10692f7024a122ca44910f03e90836266853102be1b14193906d1bee34d48c5876c83eb311c6209303187107c61a88d8505560a7c59e413583ea0cb419889bb000a04d40f881f5041a0c9c196833129aa06b4112837908e2551414f8f5688e31b0c2e79199079a1b7c15c942508e20a7caa644719eb63d4c2fa8d230b4e085c3968f3b0f0e083a112c13503ea0cc44e7420d866246644e541f5826a432c002834503ea26ec1a29107171907d68658005099a066409a81f103ea08342e78769051e08944e786c3022a464c41c883b108242848a2954f0f721f5c0d887190192126431a86610cb60f9c038810d020a117c05a9261141108960cc84cd220e4e9c092812d290e2f3a106c1f5233208342388199099a441c9d3812b183908360fa9199139606642669107274e04940969487194107d68cc81f50b9e08341a294f4841b0d5c1a98b9f06a23dac6c2822522e1) (ReplayFast.packedGroup 6 0x199c901906480bb1b140af87ff100642843d587db036a0c24376834f00ba16b4a3e87b287ab1324a80832706a653fc345815f0d8a14c4420854117ee151427784e920ca1db43ed87cb0dda0f542c085ab0d45210619383530d8a057c3ff880321421eac3ed9065036a0c2485786ec902b055467d47d78a3211fa38ac4c90b9e52ac22a88032a2a494a34ec7c5102d1246683833c85530aa49f444838a6a514422cd18d0af5100607c80f70d0d0ee6386870b0c421afa1cfc3c51021071609791c0836f1a7c8ef91b3092101d628e907d28e5014e9998482800b04a4002853108020e7c02984cd00ea317462d852709be332c8cc854908da318462f844108be1b0c62c83b70c6a4a1495c40758252071426f80531996149c2a4844108be01d42918199000a0ee46e484cd073e11642e7808f0d3a4cec6318c2325ee0e6c0af8359024a421c3f48715214202d405e81b723e22cc234ecc7318d61f5c97b4459838a149c09484df0a92117c00283b9199637248cc8053099a0e7c6378c791852319c1ac815f076e42643f492d125ed07161dc8401073e001422c8bf3151a309c63683230d8a07121dcc129077254ec34e47eba63e447403881251ea91f5e1db81251b9d1a76029839f0802001422c8bf318ea31b4216c69f24a90ee6200800523322ea2029c00500a6149c3f5439f880204a4002852909b210b44678815073e31746108ccb233242941918c6118be110422f83590dde31643f18851076e36921cfc815099a233c0028129080210b426c869d10d2332c8528dc90882117c03a852310f220e441d88410fb61eac8a287b90fae0e7c43d933b127a308c49f815f06460d6489d909906121c6427c87030e020ee243dd35918510e7e3ef8dc9099a25444a78c7918d621ec2e783b7080a0e7a43cd0a50882332c6e484d90916224443c919326760c8c6114879899a0f3461493270d2e35dc87b804f10f122466e494a9232631e243dc531185a46a46354869880221a234ec401102a13341e688cf000a04a421684d90a5246645468c270332057c362869d18ee0d6443d883927ba4c9a43dc4cd10f51a760028401233225244a58815079a04a4294869d262a1c3243cc529299101d6094800500ea2a4499d8a8890af0f1425d469d89b214a434e4815800a14a402987eba11a2e82216c4d90a52122c5f98bed1996466484690a517f22fd45f5844108be4cec5f74401880214ec02984590252001421687eb18b62a1c1b0c36117ed1fae00281290a7611640298401085a4f1c5d3442d97da215c5f844018a76014c1e68459099204a400288cf085a24ec49c8bed18421b141918a870a3a496462f82ab08023e24630442d919e14ec02983cd09920014227851b0a7e1ffc40190a10fb620542168dc910f21fac2e7889118f248ec6144891800a0664094808f09b213244488697264e30b40c981510efe06c2448c529265121e62648a91247629ca216c4c90a3614ec029844f0a7e205400288cf10061f6c2168bab0b9e54ac3f5442d800a04a429d8053119e132428d844f0a7e200c40a88790a52023c3ed88010ec61ffc3ef84d9079a0aac99f8f810d2e11849938c231242247c1db8405261e54fc21648798fb6136429483cd099229cc9938697267d2056002853b08b22df234ed251267d019e31a92d3249d014e0028ba900ce116400284c911a2250434e894100a6132422c80050a3621e440a85411002200c3f687db23be22447c48c2490f3146c094845900a6250443c80051b9202442648a8f08a614fc40187db16fa24d4191818b024a2512448cdc918e652a444e48798122119c271818b032612dc87c804f07f1014e26480051282014c34ec87918c1014e00289411b9204a4048917f0992116428d80530d3a150440187db102a43bc34b8c850dd20b247b3481597f23e245ee469d8a3637242648a8f08a614fc3ff88030f5645143ed8a9114e6298c449889102be0d64191913b264e426418487190e061c0434e806128f616c440a4053825214a4029809122fe0aac8b3494196ea04a2468c4c9000a315c4a088d1183e3e245424941811e04a2468c005189a233c628800517d61a7c28d84c90252062c092928a919f54f4094406780ce21a20e2c4c302664e42033c0050252019c0488ba080cf019c0028ba280cf132422c8129000a146c03388d1038a233c0cc85410ffe2004850876312820494a3980b5017a2cc414f810f020a11040648cbd1289233e22c8005151e114c4a08125119e2a2a4a2cbdd1cca309249ac89d15150716002812908b2019c468851b099224d44a08125038a06642a087ff100242843ef876328e602d405e8b31053e043c082845b019206bc24c815f184610142164941a5ee04a249ac4d90a522fac60f8c550d8a0c8c6b1869722c645a402794c691a32dd487092f717d6315426c812503ea399462848cf9cca298a033c51b099204a400281ad0556233c0338937126a2fac60f83230d8a1004628939102662a12200c52909b24cfc34b840108824dfa467cb75174121ee8509145213206dc38c83b5076e0324315881118c921e66108f89150d21b625292e488b321a422c81290916001497b8125174e4c0c5d14857aa6e4c0a22cc00508b22ea23b9c5c90cd1116600281c508b213243b98f89175d1dce00281290ee60244271931f171d)) (q (ReplayFast.packedGroup 6 0x4576290876ea287148409681aaa27717cc63350f38d9a43ca897c5290a2944a68509336a23b075489041c18346058c0e481c0a227058c0e4927a98af139462b408d811a0642885c5030975143620f92610a191ef63ac87bca16332f431450a3833242c2633c4e107fd0c4e0f581e70625155e2c18c6684871e143c690a30aae090a76cced91da60f7c6f64fdb8d861c62706cfdb07be38326f0c0311bc1441e1b5871ea1ff113c9b550e3a446150286ac69f065e4752865c12521ed43260cc9518967707ac0f483409233106c32b83e28f93058c0df40778f921cfc03b489d8a6e24620f8c6c31139019e59d81f100ce26aa848c5270a8d019e0ea806683e32cec51e9091166207c459f84dd068a2cb4864921b165d43268488b3100ce074456181f1167e13741a28b2d03320c941a9906520f21db459c8759106e149435a846522d22ccc09290bb899e3e9a857c367228542ae368910aa123076403341f180ce07640f8508d9bee2ffe1b581a3067907c603381d1147a07c4598833109a22b0c0cc846917fe20dc5978b39237204b45a08357274d07c65988b3d00ce28f40e88ac303e22ccc2938f7c83e30cc4a6181f123fa2d02033d1992242019c59f4c79819231e2843c6d1260d420e07b80e1037d3eb62628155033204cc9d382d90b95316e62d82e31f5915861af8560a0fb009c86d946296c718845b15075839248c234ec02d0b020f7c23e83a30d3a1752837c4530a8541a629391e0a0bf41940cc805ca0af1894910453d885e1ffa043c165010e420a09cc4c90d86173c29e81390dc93ea60ac832902f53dbe293870c9e1712b424f81908d671acc96e4ef1a1aa090a776d46f091a45a426a92ce8bf317e477182d91dd917e616b82e31edd01562fc80548827104c1ee83a09cd3093c3144e5f9cbe0b7c17082cd1e15397e72f82cf05c63ea272fcef105a23bd265cce6904e6097c72f46938d1e1a4c17a4793806232e403c474b819e1d2c3c942b585fa0ad27d3c325272d3df623284db0a8d3dae0ea94589eaf0d64a20436586ca15820cfc19f037d308622f8c209eab05940e480d5037d3d4e36494989def3d4c77b82cf1f553d4e16f82cd1e193cfe32f866520ad3cee22390e29e5b146428d851d153d3c460f281e7046132e665c81dc9e1313249ba4ef38a3a51cc3b188010a853b9e264928e9d73074c6a84e6583a242326fbc36b034646f439084b92546071a15ac7850f42084c2ac82b49b8308fc85d820e8a7b13242e7853d22261b926d2c47908e605326c5d00b0dc6404a6bcc529283a471c3834d5980ae350e0158078994f329ca1047dd86d6068c29b87dc9a6b36449b1416ba6f251240b581c682e7133c24c817307cd34ce1ad8bdc98832cec5978b3f18822b0a691c4c90a8910be3ef9145085d33d626883310dd1178e36786cb0af6446c2f14ce18c864bd265ec6050679329e131826f04da3a2a64fc5c5250d20be1b894f317cd123e36483088857209c41787df22c2150c2a284eb091e10aa643c11d028d31e60e6816324f510c61b88004885f10c42178497256d308606c8c2103a214142838439096e06fa63bc8030d8605641aa87ac98eb00ac2bf841918cf0f7c1d04c5f84fa519a62dcf1105c23bca033c527167a317c5a08b35211a2ccc22885cf18ce26ac0338b3708be316a033c4cd08a21b0c29783b70ed2019c0a8815506a241a45614c67a11a2ccc26f8be50a92117c59b4c5f967a2cd466583a50a4e50049df8db7094a153459c8b330e3a110422f85cf073618ac59b9309076e484a62dcb33166a4294a688b3898af476c0cf8d8a98ab1b349834c498c0a43c2620cc49147a479c5a0819909922cb42b08351188246844d58b390652314609693a69897114c20d4c49947a31244d58c41099215845a08f8906c22cbc59c84d903a64382624ca3d188f05540bb4c4183962b0c1ad835f165e479c5a04c3986b60e0a616c51d0a8112561ab84949853059c36890fa892b451485084949843074484844358a2610d260dc4bf2739048e0d281228faf12fc3eb4c198992321a278c4c1210d101e2788406981f13349904bf9899647125fac8792309181e194860697cb111c99d4bdd83ca33d25b9c4e116e52dbe26892c296d714a499f4b55899a4c5a5a8c4c524d12d3e262935c9693131492e4b43888e3382548c3211e112a3e2ee86f4951b135c357918895130d5c31a8716950b1704881493d82be24f2504c35306ae31124d9d2b3136527f61ab9128892b06cc0da84fd0929071619081c493eb04bc6e549f38bda1bda4f6c3b713d71b2483184f70fe527763ff8717a142451438b871909fa35624d9c7ff0a85257e668823a92a345dc0bc494f9b5a525c38747f78fee1a824a2c071229d25068b0877127da13bc914493f899605541ac86c924762b342779074927b1b2483a45e38bc61bda49cc155036924d6a6589d30646278a48fc4c926612346196833113c1233e566815509921b0c91a94fc8f631ec439d48938b3e07e43144891819618e439745e588b64e022ecc5e50bb10fa61cd83e880bb53c402e487b83f20bb21eac0c927a1017602e83d48bb317642bd487988ea4dca434c25d1fad2106a5087fe900f173c33441238582048a351c1eb25d913a634f932680bb0c9c264815f06a6201c1bd86c5052201742a0854509de) (ReplayFast.packedGroup 6 0x23c42228393072a10ac7c6904720a203fc07c846b1d66138420c877307f901ce45a88f1121a476c4ab92c117f60e1c97a8073121e24348ed8957073a2554491851b13650e768ed8957289a1ffc95988e080e74bd48ed865507164af426588e7121e18e431b8357159a15144a087ff1002200c42a849513fa1ee43ea92ad019a10a421384ef03361b1c476885911de0f942e8807307c60e7444852bda10e219a1c3d12723b623b426388ef28d21ffc85092bd055a243c445886726720e1c1ad88e0a57b0ab40aa888b26de4cda5fdd2bd17f623ba960c8ef23b6255c478862b17f64af68ed88ec9973131c98487df19714ae61cd88ec8ba317442c1857f0835494e0a492528e2718d43648712a56f0d4499b52aba3b62412929c6351dd6494c433437386e622aa1c3c1d3070d4aa60968fa6a5431354945c52907260054012928b09114a7e7e782631f2946d60e4816323694a2e94591628b17162c4b54919889a4dac40187d510021ee428c84c7076e10141cd891917f54a6e1c98015004a33646bb928b8d76051a78fc12d1e3d49a6934921ca50f243400288b4a50b0e4c41b90410736227a935c475072a136444e5269894a505438e526789be075490e526599b236b46bb52618a76076a680c393106e340474e525d89c24d2a929c12d11e9494625f9368a49f15b400d821ca48f505497a4cb98ffe51a20f6c1ed1971489e97c9336a0ef072483b41bb8d9a06ec8d652118a4e137490851db88ce34b21f2c3b70892476c1f285830ba12dde5bb8f86a4471a5c6d841bb8e3e06ec890521f8a72068c43c521b872600542bb80250aca1c2c0a38cd90d7d46b629984dd235943560e790d4a3e31b4429c816d235947b62208d3f12ad476e2639226a38f141c386461d8c4618728e0c0932a8146968e38e56a2ef0564194940322ee507a8c3cb5b22db0e4ca29513d8bde19fa419c6351f191cce4198bc883bf077c2d88732a21308c48d2823aa12f087484b437f854e0dfa83bc16320ed439e1928f70a1ab0d741c1453d889a18d429e502f855617bc3434f7986d64e9208ac5cf022926de1928327136d3db626e921a9ecb052c7894f4f876e112c31a93ff25513d2e095852121a90aee35482ba9e8f45748c487f78b1a1fda7a2c1590d8a36f4932874c9e87459c89e435f86be4e3a7a0c15f26b6123a79ec159099615143ff88030f561d6418282cf1f4d3ce626e93049e4b011c8b681489dd31a6c34c929a9dbf0cac09791ec9cb30db48174e4d8fe61fa4a514e4b894a1c7271dd417275537e629d80669be7079c0f282329baf0cc434e4c9f80da327a03fc4c10736110c1db807e990f0c949064c75854e0e221a0c01302fa524a0cac1950681314636785d70df912c634393510d09091e294847328a61abc8c086f722120e4c2cb804f02fa12c436786cb190e091c2bd4c0384560bba5adc52909ae1abc8c3481783a646ba3a5c3292419155e01885568e0f18ec306469d83321314628458789962b4a2bec1d9279110960cc93a6882711a441b425b84b6112490f425b96be11145ad4247a1861c1a109c6010cea18a20f0c04b21d9027e04f84250e96091a03bc057006216241ee80770825044e26c91628053097c7a281131e8e084c1e681e11e4a183c12782691e8208a410f8df31e7200c402c926b005236b417382c7102d044e0f08f25022637cc114825a82273d140f08f2500a2093c2d28209058e084c1e6857d1e9e36b41738edf1e8600b40ba826902263d0410f8f3900b21a722bec1e11e4a15f479c821f04b515f62c381e11e4a084c1e680590afa3b7c016817500f61cfc3fc82691e8208ac7a586e321cd0ad608982b48afb161c0f08f25049e01442d2820904260f341728f4304d20bf47a0822b1e961b8c2d691f12499084e0f08f25042642d47a3421384b60784792822b1e96087c79c85ad042637cc02c8f45049e00c41ef8c03058e15f47a78dad05ce205e76f8f4302ea044c34ec07b056a1ce22bec2c707be15fc371869d0baa3b7c40b82e50ffa15f47a14c038c1e0784792821304b608ac7a58df307be3d140148f4f05b21b8c37b8c0284c3016492642138426096e1348f40842707841148f2483c3096c7a84029849e36b42d193ab26ae00a402880431bae47046fc822b043e09847a68ee91ef2476c7c18f6d1e7a078404d838d0b5a016403d87390f0a1c9c109811305f242f47b2426184c23b7c7a38f4b1e8a3ce41ef8c7502ea016403b4dd79c76393472c8e531bae08ac10f85891cae392c72883df0b5a01640ba921380f61cec39f87c50ff20e8430985d2a40711f47bd4df99bf209846f951fd808a4cf28fac25d04da3c928f8d4650ba947ae12e8f50a3b73e0c1ef8f78a38f09747a551c59cb63d8412a8f50a383470413582611e8147067a682551eb939367278e5904ae393283bc08f20ed46ee0ea8004a36707244118f552353546c013519186562dc28c6c1d12271181e0ac8606a2cf0d5c38b43a38b220e8c9a181dca0f3459c278485386a60c9483c47e5854e023c082453d8a7a4daa276c4c9089213ac64987df0fca1ffc429853f09da4892275c4c90d8613e4275884c9b7f196c3328dbea3174d34a0f5189825a1202094c1db025146161ab91f29083210489b516980ae055c0bc51678fd21f7c984508b83b2422a8b2c2a31589))) (q (q (ReplayFast.packedGroup 6 0x2f41278d4d03320e4c3f382ad084214a460c8821101225ac2c587651ca604b40e9887c901302f4291840528d220043dc8809083d208605e895b12b2351c404c2691d21108605e8523080a1c2c38686970c1e107c3dc8801069210844ad84c928d11086266842128d225ac8d089168fcf06644a5893709921f9c41089470a5246844b189128fc7124c0eb88f10a4e118c2e88df91a9a445c2348895127624dc05e84431a011b9e32485d18a4e4f32249c49303ae149c47885d1279a19261a38df88ba3118c44c8897088611a4942449380e60e1c0eb849311fa174448791e70992192437382b906e206b400281db091635848f6854510021fb447787e31012227c1a388ca901313c48cf94a28fc7225c1a388c88dcf223c1a388c68c9301cc1c3890f2a120e2c03984c903ae195415c888b10ce23bc28e83e5091623d4a9093688ba323f42e8891d068a229a2e8c5d10c4a19241a28343110d19264468347118917461ab891f0d86132400a80250042006c2e8852911b20cb41a291150dcd1746361870f0d2e1ba419688d889270e1c0d691b906e201cc00281db11fa0e1c03984c923da15143ff90a110b5075e0eb856109261f8c1c341d7920a23c403983870926075c2b9856d0c92222c48788fd002a00942648c2d0ffe1f7c8a28f4f071623b45ba92a124a5075e249807311e215cc2b685d10c92202442a81d71066229a0ebc38700e623c442c81d70009216629386df002a009494d814910de216490d486f92a621cc4a38635025a3baa42cc015253600940a485270e164c6434b88331266220c4b883292385215629386df129a48740eb870b2802486c34b914112d920261c383710fc7001403945d1a4d2124e1c380730fc6216424991b911fa1744447892d0dbe00540128d7523765294491929b10de05242e78f1f124d1746039838710b2202447e85d1032e1b1483283270eda1f6c42a88a3232635d444b485580e60e1c404885911fa19ae1a986c502be17440cb90650eda149c1a287ad1ed6219a249c49310b225cc2e88197101201cc4bb8527070e19ac4ae80ad1ed621fa335cd7512e5124e2b9856d0c92202442c87e3070e01cc47884930c6a25d46ba838700e61b7c1c994a512c2173c82191bb253633fa249c49312ea35d436f94a5181a2582249c6c306ae2a249448839104e21543b888fd0a4e17440cb81b124521c2c38684930d2e183c37486e506f2173c3358441212235d426f8874901321643f1838700e623c42b9856d129a252c40489530c9218d44a686df1aea24dca528c0c9013225429691b912421b140af92671aea4a6c4398937128e36dc1db846d10124b5242cc859070e01cc3f18877129a25dc45191b9101e454c5cd487790b21f8c1c38073099223c422685450ffe428448791b911ce216e82f88e090b31f8c1c38073099223c442c844d0a8a1ffc54488e690b31c444a688a3101e1ffc6b291668fc70e1c03987e31116074c15384c9185a1ffc85090a310cd1f8e0ec88fc871723848f3890e870f0e1c1c54773a0b61dcc823476f89724b121c3c38711690e2e1c588fc8c2b1f8c4288f4e871722d486a838a8913458c175848889d311f4723442b825a4f7a1c5c8b50716109e294921e8717487c47384e90a2e10ac03988f1071623bc03986c3099223c400a80250042006ca3487ff0fbe109c47091bf0192361c30a88770dcd18560f9861510ce23d47a588d88c2b138c4764427911623c403984c928d20d1463b886709c6109c476438b89920e2c42d897112d2229c202844528d21ffc40088030fbe1ee43f687db0eb2477c48e81f312661b1419394b725aa1bb434c888309c633fc4b0841d08364c2405e861489d310ac03984c90a721b7c47884e912e225a4a34880110061fb43ac88a723be24740f986dd1266058c96a888289d310ac03988f10d86132429c86df002a0094010801b10b21dbc44c86e728d2200c3ed88770dba223c0b184e918ee217a43bc1f3111a0cb488a476f91ea203c40087ed23be200c3ac876f03e623623b7c5390dbe1b740a881630ede219a42cc4c90a721b7c49d8895128e51a440088030fda1d648ef891303e61b740a881630ede21ca3b9c47d1e451dbe09692d519f62482215d21f0a2e0dac0d18073099223c49628721097218ac0e380c90a821ffc3ef93d1243e145c03984c90a82200c3ac91b90a5222644b2892525aa41d443b407380e6149c3b7842b121a01cc26e88f10a8e1dcc4a38f6b08d21194439894d112a24dc5a1893a8ee745b4486476f921a422c03946c7898a14843b587ed24461dba2e8c533072e11d4293851489df06640d9442b80e62434445852723c20f8e1a288d8873b00a47ae43878a4e487a039c8fd121a01cc1c39107121d0e1e486807311de23c4222851b080a0e741c386c928861b241ce84450a3614b431a842b0996056429f884d0ffe13d43f983b707c510ae1f28427898e111428d853f0ffe1f7c6c380c92226219a1f2c867120a35844764387888a0e1c470439d888a0e1c1a883e511c20d541ce43e5888a146c9f2910d10ce0324265853f0ffe1f7c2178d870c6a0f8e95588ec873b073c47343878a720e4c00a8025227247c485791bf1a3a03b426b84e111b2051c433888b11ea23b40958f1680e723bc4868073248e24142b9856d0c92243c47886350a76) (ReplayFast.packedGroup 6 0x11dc23a80688f3711cc973474583d211dc23a86050b3e15ea034c60523dd00ce694823d1afe07a4034803325460a3c05a828d0e8a21dc11947458b82230c17b40338352099c03488d900660b1c67c90df0e8a1de4a2f8d4e8e575384a3a40698066346413381a903f228f2019c26711ce08f46bf860903d211dc23a80330b8201a2019c8e7047a35fc30481e908ee11d40198069840215ea019c8e7047a35fc16385b500d2344c6b388ef06f206a401987b70f6a1d1c3cd90df19e64a8c13e8d6b0cca0a6a034c5a711ce08f46bf82c708ea07e495188ed06f206a41a58b310f6634cc3958a3f00d2520c17e8cfd066633da476ccef06f2433ca4148e7847a35fc30481e9051e02d447682f7051a239c46185c1046523be689837903520d2a476c23d1afe18240f4828f05da0bdc15c880d0466239e23b847526c123860d48d2891b300d40198d10919711cc254849f052a53b402283fe847b08f40fc8d2904aa434a462cd9f08fa367211ec255047a0a3c05a8285118a434c68848c5858e095401a823f0eea07ba11fc255013608fa461c47708ea4d4211fc78d047d22d60a78ca8915306a40ba897e841b11cc23c820c913b011414a488b8b5a174a43bc5b510ed21f6281849f01f603dc2a448798206151a43bc47708ea164c9a7464d8c021932433c05700f11fbe68b8175195919b624f94708cd744a43ff45f58bea09cc12f8e708beb3a2c12e8fd2840f081c1774565898246aa23fc4e3012a44d2231c505086d115e77e8e1102ea3f621f2cc5b05ae0b5416c8ef487c70f3499e4393823e05221c5ce8f1d090dde32392f483770dd47f9419780e6051c230819711fa051c1bb81bb121a34b4476844f11dd06ee1bb81bb11ce051c43b890f072e01cc1ca8439032e23f432a88ef089e0f9406c950911690dde0a38877121e065c47e81bb11ce01cc1ca839708720324477851b06ee2434264853f0ffe125406c88b486ef051c477839328a634b447a92b9208106ee0dd819711fa051c1c988ef06ee2434a298d2d11ea23b41cd8f771b5e074c433812d11150dde0cb88fd028e23bc0398397072a10e406c88b503763e0406f838b1d52222c05e88c2837701cc1cb83950872036445a81470192065c47e865511de113c47683e51a5a05544868ee71115065e0a3819700e611746d441978cda01cc0a38397072a117421c853b0726539423188ef11ea23b41cd81970d2e4ee406f8067111602f4750419780e6051ca7288f5121a130c22e88ef08c623b41cd851f08fe1fb441d87e9228a149c2a384df10ce423c48786c3072a0e5c21b862b0e3233d41a8938711cd051e47783e306ee01cc29a83930a4e21e40cb81470d9a36a40dd94530e3e46b422b88b511ea0d440a888ed0a3e13040d8839b0ed61fb4911847e828f0ddc3f789050ada1594486814711ea19ac84884db0be919ae3f7890d028e23d41bb890500e615b42b284570beb23b42fa85cf073621f20a3c37707c60e4c00a802509a635dc66c86bb028e222c2b081cd1a2a239c45a866b11c121f61c990428fdf0ddc336c0730a4e4f221f1c87d06ef241403983970ae60e542b688fd118a239c1bb864b10fe243c21b80c901b2116c45a88ed092a482a1bbc8fd00e61fbc06480d9116a23c403987ef01b222d406488fd118a239c4828397072a222c0cc83e3121a4a1c4078ee701da1ffc4018805093610dc69f90a10fb620ac31588ed036611542e7919306ee19b21f1cd0307c51fbe44588a910ce241446288e711fa232c45a839700e60e5421c84410ada1594477843f0c56437447687e7100a20ac8d188c30ffe428429a847520da238468e889d0bea4a1c0c48103068a1fbc46c48a9918a239c47e88cb116a01cc1cb90dd11da131c1ca843908820554454888b0a521f8c1b988f4919723f4039839721ba23b4477888b20ea219c21387bf11e9231647e8073072e231445a88cb08b6437469f80c911e3219c2658155251e222a465c8c5116a15b42b988fd00e60e5c1ca88ed098e1584325887f121e10dc07780ed11de146c91d88e111930d6c1c248c783a60dfa462c07301b2073c1ae93e4915323f448288ef08a6146c445856111ce150c3ff90a1243e22d483691b911c10fa622883e8909f1324427442b897e10aa451c4d11f5122560d6926080ff147c03f43a3807a0e8a3f2c1d30fc922462629188911f0994a2a42578a36494202ac25700a922360388de0910713148ae487f9ad201ca43ecd6d00e510d62878434881f02c420748779a6201ca31bcd3d00e501f624c807c880f18dc44843918722101a43ac95f291521ce1978bf88ed314bc3b443e989860fa2437c4d12a0d014e261805290b7130c9c648598d86426242ac4d916d520ce0af8f52904314ec55548098a3e22a23f3c4c729551b5636a8abc8fc71474913476593c204b4538474980960ba49f7933c8aef4d04809452d9ebe14b432d865f1f0514b67ae86571eb509c6754904d04e23eda249c7490e8110868ca84b90e490e1e03a80370901075e261846d0a5a0edc72640738fc623f4039838703ae124c21088e711860e2e2b086df0aee159431293cd0e1214a435f8ad1071510863f1849303ae0e1c03988f1111610844b3893b0ac20ab44b491e7272a2492210c3931dc210822c5c12d1c82098c71e442188421114221895a8843)) (q (ReplayFast.packedGroup 6 0xbc434b87050d620f5c05e8695025a259458043d795fe0f5c58d4695998e33146a4458b817a162a349ccd502f90e1615f86a90d261a5214ecc0b088a301a0bec02503d22b2c1568371053a172c38687090a0a1a5c0eb83850d061a1c4b186092546165449d8ccf02fa15ec348824d220a003c3b343858e120dc422087e306a2509c1c290bd01f21ec6653814e8ecf4eac653814f1dba2d1214ec5cb05391bc600780af0c2e19b461945cb8a521c3214ec7090a3a132c56582ad0d2e0a7430486830cfe11042e4853f1002200c3f687db0eb2220c5a58b0115a61bac57a922116490a760f48acb053a14741568ac50de22c0214ec2ad0d2e04b46e584410d060094951851d15960f5c2b081e9055a0e240e7829c87af04b40ac8b4900e24dec084402583d22b2c1568371049e18943848697158a17442b0870d0496141428b852912da14ac1e784cb004a0a740ac85cb0de204b4441920d1b962d243f487f106420ca4220876707021a0c1a8862b07ae40bc59543d7a28a11b40ac86c90e361fcc27e805b07ae450c1a687b11a851bc634b82ad163622e48c58b250bae1a1c33f94f908c218ac58b8cb9163d172e26586250e121a5c15681d7179e462c99c83590eda1f8c3ac844115a61a1c4b185cb20ae24542eb45cb92de333c60a429d8e121a5c14e8c4503ae2c1a14ec7090d2e0a742158b00853b1c2434b81d72716249c3f188cf0882310c2eb868683af055444187e90702428495b40259596293456586250e120f3c9e28697055a009455c8a3b154e229c0e28a712442333c56089630d8a119c2308a9b03ae2ac2012cacb0c4a4f143848697053a462c0128a391466415c9c28a26804b1c2434b918b15964f1415685cb0d061a1c4b1865321d222041ca8025114a05bc37848818d2e175c6678a57169e29ba2e5c3590d2e462c36484cb0a560ab422084610a7e01cc3ff90a1228a418c49c84f709fa1fcc38d862b085219fc2eb8aae879f25f456589bd138e273c15689970d9212fc236852b0d2e479c0af933903320d642e5876b0eda054c3f687cb08821f5c3438963079e25c49108881199d25c64ef85ed13a925b65658bd513921a5c4b68b23160628d4906832106522bdc9108b2692db1a5c52c896d0ed61fb44418bc892db06648318b9892d3147c2b2496789a24a024b2d18b1649258e34185b50d0d258629486a70e15096e12d8b6716c2113c5ae409f8bfe027a416c93b08c220b421d493b872a24ec039495f923e4d52351c01300460524351458fa77606643b58763228606ac0958c10803f007c2c7495d9106448c9dd483f88c220fa409c6b11025256e7ea826704a639f24aac95b12aa3c024adc9551fdd256607f822d0d0d255e16b892c92ab0b5c1648efe8cef182433b94a70ca522a64a68fd51152254e12e8e9091533f2c7048ef91ce20b8c454494d84a6099c73f42cf929a09747e58fc91c123be416788a8929b3a0c7408e871bba390474282cb02ea0f744ea45f58bea094c13482671cf5252e01f80c6928f25fc5138a71119e29ba0bec14b02fa35e24a0c473225d24ee23084388bc71394628911b0bc647ea49bc4d9124924ce0148f4c925b53dc5c249258a52496c492448d8a521232492ce3b22c5175e2eb911a9247168c9ab4809880a2022490ce4b24391f8e0aa84cb0fc5062e0e9808903151cbe2c1872e923b138c92149178e3e2e7a489cbe515c5243e1a28b8a920b003415381ff221123f61948da11e8923be049914e8f8f455c477461986aa4e6a1f4d53907d10e862c483a10f8e18621c9c14b07260bba47ac24d26be069c28a48f1895634d2477c4e10d9a48fa476c69f1039239e6bb90ad21ed23662729218918b0dac9f343a18b1200dc1d048c3931a114c4c745698abe15a245ac4bb01d6351240fc6a50d291bce0158cae8de31c2438686f10de6442a3fdcdc3273e12fc2628a1a878700341e1431b842e0c6a3d3c133025627e230bc00f254917de7aa923c88eb171418e434b825e2a2a00cc01904390c0e37e830309ba076a11ec1d525ed07be16c82d7103900ce01982c708ea23642fb8617047a35fc255871d03de1df43a3877b0f6a1dd43d08d290352437c685834b06e20dd46a28dab037a0dbc19982f90f4e3662034c5db00d1185e23a8d5c8bef11d41328d5c88eb099c0fc80b508ea00cc11e8d7f051e11cc25484ab0bee1d142e38c490442207c7858379029e04122fbc47500660a3c2fb8dbf1b7517de0fc861708ea00cc3fd85f7051e19fc52347fb88ea37122fbc1a91a4a348445a85a90afe17dc3fd90cc916b11cc9738d1a8c2f185c43bc5030e19207e68c81a904ce28f230bc1f908ea00cc11e8d7f095212ac256849f0e8a171c96482210322368c147847304ce1b7c30b8b31029e0e2230bc331136e26ba23ac22d08ea1e6c133881f194a32c465b81a90832185a40fc4750f36207c6d984191b99207e13384750f3600cc30b81a91a4a348440f8d1b0b1217da40fc81f0f0a09041118d128c2f07e45214475847a35fc3a285bb045a09f425584ad04ce11d41738f0b1ade32fc6d18d291b320c640ba82fd135d11d611e8d7f0e8a16ec2d3822d04fa18140f4847708ea11cc1338cd10bd63c2c85986171a26346487888ec8c2f11cc0d48a451492543c4628175066222d22fbc65b0bee106430b406983d2) (q (ReplayFast.packedGroup 6 0x17c2948371235e053c31082ad19aa01fc0be82091cd905f603f805f0e0a186c2948025055a0e041268333003a341203fc61b004a4d1202fc70d19aa1c34012861b0016054c56582ad26be0934007801d004246840a4805f196623d202fc8e119d50086057866d00420074007870d0c36188438581e90c2e0824642805f196a162c22c847308ee31441dc405f9dee26b2005c153055a261c005861b0c1205f433f846708c217244c289890e121c3434b852900fe262a005d1af033618843078acb02a62604012856113261b244c3885f12f607a415681cf12f2057c1ac91e71322461c4c584bf00be002c35285d7088a20fc4c4419b82a600944c3885f12f60ab40be846708c226144c4937b19721c24653862b0cfe15c433b417d804a0ab434192a307d6042c08680a51295054e01281e91596132c0be91af039e4f1434a86210c3615840e28697149a066c44c840d154a45d49208449153a11840a9419b959600940be91af039e1a540e28a4d0d2e158430793c506e20f5c0a7839114be183c26582ad06b21b248f3819b156e002c2278445153213dc557419ba3ce132c02f88810ded017e36483590c36188430781e9055a002c220844f00be13dc44b917502a71c2c28280bb09461be205dc5d9086d017e039882122ea4902005c46d0a3614ac29f81530ffe200427d84fd0336067485091450fe61ee420f81b50e360ed41c7841b0176032402f862b0b5e10a41cd88111136002a1c8c6970ac20ab451d8a3307224bfc51c439188da1b24442851b099614ac34d8329283e1a6486387ff1002200c3f987b90fb61d646de8f45114616ac516839108fa13dc20d844514610f5e0e2869721dd07160128561235e073c0be84cb03d22b2c15681c514ee28a428d83d71502461c53d869310021fb42b28c1b14ea04bc2338b7314c11a4e87f946914ea13dc53c43d795064dbc46741c58ac246bc0be81cf038a0f5c20644f788ce17949f0440d945e479c55343d78a36462a0e2c6950ac2183c56591af02fa073c9e284cb0a5607142e483d7081a28e454c8aa51582146c22786c90a7e1ffc40090a10f72418c27b84fb0fe60f4420d440d8d2a07142e4861b0c4207a4156840d08c201cc2078766881b1a540e285c9081a1bda2ecd2a326be10e2206c025055a1a14565880d0c361ac4126800f275608ca1ebc61b0c4207a42338a5d230e34b427091752482446c1e08c67113a0fda0e2c0250d2a186c2b086210c1e46bc0e7817d03d20ab434983d7081a1bac52481c523422adc2ec86a90e1614143c38671263a2abc6a384450de11e1e3429049254611149658aae8bb32294524860f0bb220fc5578d47088a1e1a0e2ca3915820d644528a490c3607a44a381c5156e258426a85d9124a3354a1846eb8c3618840f48d2d22ea4972206caa5145e2a9c8c38b73153e2d3c53343d78d26009434a861b0ac2188430791af039e05f40f48acb055a0f5c2068899154a28bc5539175230e2a7c5a786eb14cd103601286950c3615843108acb235e05f40e793c503d210342278897153228b454d888722ea2d3c53286eb8d62204c3c887c2881b146c30d8561099607a4375853f0ffe20043f688a7230e10342b2889f11f91036265852b152e2a6c23686c90fe60ed4206824c91fb132c28d853f10021fb431082ad0aca220497f86a5107d229e29a8a990aca2adc239852911e90f5e9e284cb0a56108c03984490a362084a34840507ae1ffc40090a10f72107c37887870bae28e454c89ed15811e1e13390008de3099c80244498a562a945498aa7230e112437846938ac22b2c8d7817d039e4f14265852b03d2110423384610dd61a4c5528a93154e461c378c3b70d923cb454f853f08da1e1a349c1e9099605f48d786950882119c23086eb081e19e430d85611596073c9e2852b28d21ffc3788887076e1a4c8508a3313d62ae2443ca99230e2a5a378c9f500fe2a6490b8a648dd72abc54e8a95230e146c9488aa88d2b46bc0be84cb15960ab4384869707d61104233846101fe0fd433f85c90e1a145c294853f1002200c3f687db0d2a1bac44089f50fae221c1cd86f11529221e5339221154922062f78ab68de327d403f8a992442299234aca7714ea29e403f8a7a8cef1c242d181e90d2915c62b886a9268a4eaa1fac5610ced0fae01281e9055a0dc4341868712c618249518595220a04241168ca7029e221c4b0857a87af132c51f8a411486506c12b8803148a1f6c8c39352879708b430d81e907ae01a42ed87c3079625840a784e7196a12ea1ebc22d0bb20fd41f5847712c212ec65a814e82fb05f430d862103d20ab41eb84610cf201cc20786f10ecf45d41c086fd0dee0cd4382866c8de305f430d83d708ce1184207869309961474220853f10061d643ed88010fda1ffc86a802515960ab437890a1099614ac1c08351049a0ccc9dd800f003a0524178869711062c5c58088fd16491bc61b88389049a33540a7800f28ce39b2349c0250a524684378824c87af43540be802503d22b2c15683d70a52461c38586970d2626e456393e315a91a562ed857a8d27186c01282ad19aa14a48d084730b17093400788f528ce32d21ebd0d5004a05f430d8acb055a0dc4564869307020934007801d01560524085814f07ae519c1a48af50b162bca1ebc24d015602c419990d50a3a) (ReplayFast.packedGroup 6 0x11fe15188c888df193c7c6842f979e2f0c31a8bca817b295c4e390d501790e4691083810d66341a05ec00b179215841c88bc917762f2c229835b272a10bc61c80bd08b3040c07b8ea887230e445e744498a260cea217c6d3070110a6282870a883703243f2441581b201ca1fac20527610fc60e4913887d70d1457a43d7992e17cc23f43cf86aa2e5a1e5c34518250ed673683a999aa017a1cfc1d318e90e561ca8bce872f0d145c24395974e46145724385889a10ba120c6b123ba0e120bfd13f108205fc2478127060a1c043d1824087230e541c88b00872b24fc5724391a71647ca1c2c6d10d6244921a5c76f23290a6627a82988613068c29c836b258a23c439042f1812a08ea167c5ed0122247202ec35302be0174335880e855b149c2a642a9881e352214dd0b509110a6627992cc84872a0c61a8c3d187631145a18b9a844f137c0e6816303190876320839e838b298c4e98bed17e62fac3df8bf0836b1e9c1a58982833b113ca26419ba2361c220bec4cb21c501fe3628f0880d34a7c12c806880cb205c005401583a64bda005c015055a002c31282890e12471c9d4870d067e14a484d8d5101f240ba00bc2c905ae3c3200acacb055a005403f8065071203e4078801682df519c9d58708802f01241568685018e08e400b926e82a7003400b80c6829f01642d693d6823b0964704406595960054032407f802a2b2c03f806481571fd411a4065855a0e24119823b00ca49bc1f8407f80162b2c03f90bd0156471c19f40ab855a0e24156801500fe168c08e820900861c1488b925b001a2b2c85e8dad0d2e07940058655039e08e410e85a70156461c0a78955188226ec434816e829f253462040ab86e2053c055895502a505be7208ddd02ea3a0a0a9ca4b170a2b640eb89ba823b01fc2d18acb217a079400a800b055a0dc40ff86bb0d520e240a785f50c36047411c80e501060cfc289893b21b50476927857b0432436c19f407f855a0054565870900fe014499e846701260aa42dc810880ff1c24005807f292e0b9402691a10292047419f41219b163fca03fcee10e12079400a8acb055a12341c486f703b2073c2738153249e0484006821900fe519a090c00b15960ab4937821d0d0a170c230870b0a02140c2838c9f067e04840b74153855a0e2438481e5002a08e4072808b28ce0bc40a9817b872e24ea0a9c2ad0712039400582bd0fea1c2c2828507016502ee7e8825d1d1102c6742825d1f9902ae13382531cf2376c73a83df0b06174c40c829880ab25344a98fd6803b0f7c379401580aa002c00a801d1b5a0b9401dc70b0a0e0cfa00ec01500aa07940058acb003a01246a685db018e028c01d870900ff0bc415f87c2807742f419f401d802a0ab400e805500fe002c111894d0bea11bc9738671004a186c11681e50076256c2ed8cce80773a4412e8fcf1c123efc7e68ef900b2105401d4015855a007402a807f045a07942ca800b159608249ab925b0bb617c40088015009a17d43e1896111523214167825304ce39cc4ab8e3e80ff0ab402a8389039e07941b88df9029e14a44b0838106a221842ed807e80ab002c15680b11cc237e41b8865507120e040e7814f06a22184294896101560394113815300aa3e6c7d28ec301763e4202ac37100aa3f5c7668fc105aa154202ac65505361e643ca87790f1a05f40bd878f00aa090c7e386711f8905ee0bd8e7e82fb38e40bdc2d528bd054e7ec8ff31da23f0c05dc29b04861e52058c00b055a0dc41c48d4d01e2017c0a7852912c202ae2ed823103ce01fe3e1870c80d34a7c1298f9c80bf501c80c82531f4900961ca8397086e01ca00ec2ad003a03e41c440218042009412982691f3100967d0825f1f250086131826f23ad00761568389055a19e400585f506e2172c0a7400b801600748d781d9039e1c242b0870d0a5225b200ed1af055a0e040ec800b004a2b2c00e84730a524684010401d855a0e0419981cf0c360094126801d1596005c0b780ab001e33541a881d90c42017c00581e906e2053c0a4807f0cf219c42ed85ef00d204241e3857b045a0f2c1c2868f0042397c28b8af714d6276c60480bd0b1d01fe30d8025055a0e04126800f052a3b8400e814906e2053c19981cf1596005c05880ab06a207642b086210c1e002c0f4807f04120bc434b86b10d522f543fd882d02a608e403880ff0d0a18ac0cd817d017605ea0cdca111416286c50783a9140905ee364852f02b205fc3aa87372142451438d84fd09ea48a424e8b21076e2c620a9c7fb07020d44105880d0d0a11040a9817d0d9202ec0ac83090f5e1d743b8817b14b204b499c8b2282fb29f461f81d71605054e508898d141635cc50240bb8652327455d81d7164d01fe884823301fe2034342405f872a0e5c039846101750086386861b06663354126935f0b16003c010861716a62d1c62f8a9080170094156837100be14a403f87090016054c0be867f0b2a0e240a780f9194e15c42f786be82fb18240be4153804a0ab41b8868325464414084810b12b21ec2005c07f0e12017c282802503d20ab4005868312c61824951893b199d002e2b0853b00be14a403f92210ff61c2434b800b0a3a054c56582ad088211848d780ff0a7e200c1fa87db139e19fc9d192df139905f62b090d500fe1c2402f852902a607a41e7407f804a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e543df907b03521a2c5c847a3a27e13f43d1477f86e20d543bf8ada8ec30dc41b78aed20da245a20ac415222516ce0d18cf10b6614f220ac41518ad186629e858b0c3214843b047f78d9241ca3b0c5fd17aa051c47c8ae71a3e06645cc92b30ec20d1c3d180668c3314f447c85b3828e315a29ec5b30bae16cc29e8a7f06e616e61a28ad88b67186429e85b30b16273c35882c70a42265c4318865033253548a88f430b721c0c38086310572473c3df4619939216ce29e858b0b661fdc35885210c322fdc1b9880115b61fb44488ae1073643d456f46198d622e6415c834719ce019a2d9cbd506e62bb229ec5b30bae162c2d98bdf08f6052c09687f70c322ecc8df80c901b20d1429e8b828c332e645c391bf065603643278bc50c6a3c3a2d9c1f30b6626f42d98618902f1ac414f81f90aea0e4ca1588138116442230cc12d03e61ac42908b9917ee20045c987ed260622445c8839911dd16ce2c585210b661fdc1a389c90c32203622989c28c330d5436486b1058e218c43289c9135612fc30c91470e061c0431894950f7d1fde096832502b2209447d88f70b5d16ce4e7812d064a05644128bd4822f16cc08b471b868a2782345c39b083917f636582bf103d13fe0fc8ce7056f478c17641178d161314297852108da3d1c350870310621c6c3d085fd056e045c27f45af8a5e11b40ac84c50d921d743aa87f306aa0c943d5848f0b66321c182868b0eae1fb48a28521068a16bc89f47e5a2ea1bea3dec3550eba0c943de47bf97ee20043f684bf103a1fdc24047b188f6052c77781330ec91ebe1aa89bc8f0f1b24297933902be42723aec4c52551190e0ac832516a116be3818f468b170d142d7858b171516be3ae910f0b5d18de32191d88b5f1e1c3ae81d5199515c63c78637279a18945b185050b5e45542b8871c8f4f0a3414380b50666452c0d547a383f20a7c04791b722120864835828d050e02d412581ab0f2b333ca4a478f8d52369a3c3c58b0f0e1e3a3c8c347167d1e3e2908bd3097e15043ff90a10f1b2e748368aea8f0f41d43ae402396ca008c39045e78abe179ca3b477983924bda3b3c3b70886373a046c13f01191d768dc858b139a1d742c58b9d0b16214c575475d89ee1d72379d2c50de61b1a3aec7670eb916ae15085aa8ecf44042c5876713991dc65b18709247248223b7c16d1b1d1d9e096858b08f61fec2908bd30a82200c3ac8fa717391d762c58707939a2bac1b98bd28df314848ce912b11211bce36b90888de30d2c07586b28dd71b641b68d088cd719ac39246d38e3a187c8d346c786d61c82359d2c50cd70dac25c92a68b5f471c678431f88f619aa179c6cd1e71052623d814b06e2076c0a4899b133204cc18f8ee2829304b4771832b064a2bba011c64300e5004e0f58013004607940a482f28b17162c88e85ae8d3b0d145c445af8b1616bc36690752372340c25f85210a821ffc85084e50df21a5c40e813316f641b456c4695a3d22b0a2d7c5af22211a3e28381be8b5f340c2c5d1070b161c7c1a8868f0ba646e42d7834515e516be2d7834513ad1a3e8dc868f133e13140968b1d226e200c3ac8fa715fd1a3e8dc871f06a206642d7868e8d2704cc4e8468f94164d9c4f34677868a276a335c13312590dce0aa837323e5174e3588db08b17162c4cb85d320d2175e1a289ba8ba7066438f91b906a216e64de9367139116be1b8819924521a748f98853068e1b1c0ed8b53053e4faa2c5c12d0e3e46e41a8858b15b60564192882516a22b9c56f84651b51162e0cc922923e6214c3638b9887ab2f341ea89c68ae3469c125870687ab13cc1ea85710b1516ae31185e70d0d163e2e88df88ae315c48dc8b968b172f3c57292b524920d5c0cc886f0aca1a5c5c28125231e2e5a1eacbcd138e162c1b5842f09e61b9c5e48bbb101e1ffc3ef8721258a18ac32184b917860f54953458b885e13cc3738bcf17922eec40787ff0fbe162c5cb91bf03e603245c28177093249d406c8bc28b17200c3ac84d115a631da2bec2551df910be5e58395979a0e5400584f3085e15f426f81d50b16117c2a7458ba376162c5dd8bcf17862b941e78c791e75162e83a8ae48afb0e54217800b237648b4572442f89e60e542178bc9101e1ffc8508b970d8a0c9c836925915ca46d45d8442f885e0e541f88ae48aa30354037442f89e60e545e48199101e0d1c40187db0ffe13241a28b85011e42840b382b922322ce414f81f919ce537c11d4395938e2f342a884f3072a15c427b86c502b22f3c1aa83450f5a21447ed8c21085d15c6572856583321b140ac834520ca0d4c41e4551938e2f342798551172e07cc1cb4551972e13cc1ca91b9179e2b940cc8357256a49241a3886f0d2e2e14a4a8df8872b2f2c4e38bcd072a1b14279832502b20be45dd8523179244dc229817720c23c2402e880318ee1eb403885c906a20d1c57281a3179e2ce40b5829f04710e564e38395179914060cb864717850e565e48bbb072a2e5c8df80c901b2140431594bf085d140689b87ff0fbe4f445e1439580162f240ed839509e60d1c0058005159e2c041b4954889ef07441a544f3974e002e1cf800a893b074c24e44e788a6113c644449d89ca4864047886c88df540c086418b827e062a05ec445088e326a005c00b017a149c2b081d90afa11ba244c35b2845) (ReplayFast.packedGroup 6 0x444205ed1f3068a2762009c0bd2156004a1ebd185138d004e29e80bd1a3e004c35883d7068e12e48c289b08973534c5b643d78d620d1ca698ace80270aec35892f51a0647e431590ab0dee138400984b90bd20f5a25cc30317750f5e97a84230a0102f629e84bd017a0dc424581db07ae46040a294530a52147435884b923e6139c2be8b9b13661c3c1a38441267a26d48e0829f012607e486c457da3e646040a2848b09ae4a2ca2985290d620d1c2be886b135e1c3c30f875b258e1f922bec48b0a3a20344d944e78a3a28844f8906d21421ffc2a18453141912e61a8835306ae245a1ebc4b92302049424583d709ce2e6c11389a489cf4604a298399028a122c26b85290a3a1ac4273899b099644dc38792c715fe200430786fb08a61ee436094fb1099139e8c081250916089c4cb43d7960e089c4d440bd8a7a12f45dd851d15ca28248f9857d0b5e2e6c65089b3088202f41eb84e68b5f14745dd858b88a6150c3ff90a120da2e5a2beca17142627a422989b2897b46841b88d0303b614f45dd871f06a2340c28e86b121e647e427384bd0a7e1ffc850857d1602439c4d0457d8fc641b44f4453da3422f22286c443253912e656d835515d912c650b84b1182d063e5808af5031e2682258c155232110566d4918128a6013c35792630ded0cee8348396839b0734a004325888a12c49e842a986aa510208dc019082a046c154918128a6013c0d1842702c607247aa813b104633c401342a989f2175a0bfd13710061d643ff91450f56132c3648355064a05640bf8226823705c400c841509ae11cc29c81a3084e14a4357918128a612e467893f927f61c3c027811b06760cfc3ad90c3267a0aa48ba93f289f3109c25c4415872e0d1c0d18cf1082a07cc40b8b388973068c67885390a52068c239918128a6013c35784d70bfa1c3c99e90c30eb645d4547857a89634b8c2a1441d80a20fea181cbc319722ec2113c32527a5086e25381be82931a3c2a4411795f20cac4d3408982ce0ae406d81f9011a125466190db010a085498f8231063203ac25a8c008033086c0a49267058e045c181808906ae05243248019044e534c34b895d1399089e00c8b9c822f052400c811715d6036c88981a301aa33c411343038112006429e411782920b1c0448019022e2732113c1d502c6208c6108073044d045e08b8b9d231a2baa176c1d11dc5089e8d88027027e089a0a4c1490437006448741c78a0e1c2a0a4c1c702920ae4176808917ee20043f684bf0032162c29083710f22242448682bb03e618943838aeb02ce036c7a18207056e18ac10284951986144c86d860d043615ea0e3c0190b160dc40a482b905da02245fb88010fda1ee43ff84bf058e14843c88909120e242c4868bd7057607cc181870715d62efc0b380db03323d0c4fe8453040e0adc31686310e0208143df84950352330c286860f238d0626312816301b6068c67881f9054212c414393b1221a071c12490d9031200fc03186dd004d05262be84b905da2fdc3ff90a100322e743c68909121a058c0a4808905da2fdc3ff9145227e1c0438184f906aa1b2438c80191216241c40087b9058e14845eb8631177e1efc229812503521074a74839b176915f604482c700322e7429ec117139912e61a38019167d12c60fc82a10f4d0ade15b82ee892b092c124857b004e086e36d821a840f1ae410343f5854a51e40fc918327610c0e1ab8aea85db00645e9414981b60a940e481a302c6208c7aa918307ea009a044c0190b162f6a00cc0890292125400c414d811e48da00cd087260e12e42728c510bde11ec155808f047608e40c8804d0032053212dc13f040a0bb20a4c08904b6162c23d8371060648440ed930d029605243689149277a474c1a289db13aa095c4eb414988f6052c1b881db02924ef433b84bf09623e24349430386e217bc98692ff0d2e14f436883030f6114f629e871b068a214c5f4453d9352321c583425ba0ee096a247c197004d096e04486e704b5045e29784c508da321c0ac875d064a1b241aa86f90eaa1d5c3ac87f3071a16343d591450fda123ca0481170609096e044825b13924c3418f84b1a2621a5c9dc8345068e26b212dc0890a4211ec09684c5092a052c258913117ee3bbc34b880127721fb424083990a7a1b448df924101d603b406c80d101be15dc78e93e11c8e15f412d453d97ee200c3ac875d025a44c434b89f30a7a4c0c1a38b4c8a7b2fdc40187590eba2e4a258ca7f092b4c3404443c78bda138492083ff0d0a1a942df84b0831f0cac9ea40898112063c834869c831f02242c5911d1b52117c327906917be11ec0a5831f1e4618d41a28b82828f0364889408981122f4434e858b17b212fc290814715d20dcc91d89cb1a3e2e6a0a3c1471202063c62b89ca831f23fc481858b17b216bc0f98b9a811314f42d986190b162f7c888868b1852051c27283450b162f7c345816717ee1ffc29088d711a62b640cc94f522a23d0c24a8a890e061c04315863101922e0c3df81250246063c0c8808901fe0f1a345c4bf0a420d1456c923b16f5186683b853c8b6716cc2c5853d1a3e17f430c8bf70ffe42840a387610efe0dc42c5836f286a2fdc40087b90ec61ffc8a290a1058e14841a386950f462b6c46f88db172606648a88f43092a2a2422984f90e061c0431586310192)) (q (ReplayFast.packedGroup 6 0x702181c3f100320c0c00c84e710061f6c26493550d861bb40d1880b0f821ffc8a2871102c6072441181470382444c1ca8f55011e0d44064834506f63f6c912865f0e0633c41c28b830b5213b446b88d31dd22e12167c34705da0b3c0dd439580e603640bd887e859f0b3c0b1806b0346036c0cb81c910463d54047951b004e233414f8f10859f0fc400c86c302c601ac167819711f22e1c95d81c910461cca1c2d43f2a690d0699e828c8677527c81242ed837641d41764309854246da176c1a30376058c5ef80db19e207240a38f55104601cc8d442cf865a0c9c5f142a5868a01ac5c3424380d62f520ddd54b0376006416784e710021fb428e84c90026175c8d0824283bf18d41c241bb803206ec0ef82cf09ce1ffc8a287af137a3f6c19384870cbe213a0efc2cf09ce200c3ed88010fda147400c84c903be0bb400989cb054a18944dd862f04870ae412142ed83760b3c27387ff132e4acc4de41df8346006416784c909ce200c3ed81df06ce272c152915913750a9600c81bb0d86004c19681f10dd20f5434b86252399077e16784e710061f6c3ff91450f56006426481bb0d861ebc1a292251fb61c0c380862b139626f443188650c4a0a9419394b70dda17242d485810d02512c2ae87cf08ce27143968783138213b4a3a9196837706ec4e7801900d60dc40ef81db0862077c4cb424389fe0f520efc65517fe077c8df94bf01b2474437541df97fe09240d18cf1118a0dac00c816b0bae0af416784e710061f6c4de84c90d8a0c9c37681970b9207e4055c29f015506ee0dd81df09ce1ffc85089cf237218ca0efc06b143a28642b88676837701ac00c83710376076c4d489a5237215c412141bb939606ec88089ce8377068c67881bb03be273a0ddc01929e6273c1b586f103764082167c06b1391090ea798f7080d70064009837100d6090c8dd83d505da090c035801300320dc48dd83d50682018416783450c92149c7be837123761c2c34b833b13762704a69830913850d0600c82cf00d6004c1b882430a4e46ec1ea84c31efa457c34b8395067646e45e09255140d0b3e324806b002600641b8824323760f541678357068217444e5406188da0d5c00c8199064e1fdc419893d0bf61a3403043eb8a42148c5dd43d1896a43e21cad32500310d4e8dc8bde86773df419d42cf86a6006416783270dce2e6a167c2cf06a746e43738bd8859f090c035801900260e54373842f1736130c29086c520da0d4c167876b0c920abc3f684fe872b0d143738b8884870e5426f801907d6090c1e88527240a07542a4845f15be244c57042bf857e339a209c2b909fd073600c86c30eba05643aa86f90f560e34a0481cc872b19241f5841304860f4432a801300d60e541a28997116622bc10881cd0d2e534c56d441384860f442dc43eb8dce090c57483d1a16e149c73283eb07a201ac00983d5068a463447588e9039a2e421f5c3d10a4e39944e043d180d6004c1ea801907a20cc40968c210dce0d148c683eb0b9e216c92f861517710fae5cd88ff120607321e8cc210dce00648c689cb07d61b0c8c987db0b15090e2938f6b04850c2634b925484871b9c121801300d610bc4cb82ed932a0842121c1d11ef201ac00986e7085e0bb40f98c210a4e399403580130dce10bc5e089cf0486190c5db42ed868a01ac00c814b0eca234417642cb872615d2108c521061200620efc36b004501863fb82cb0b624d643ed86c309861ba43c3869b071e01840ef878b0421073600c812d066214840e684c30d860d543de92d502b212f43aa873710b21be44288845227e3f6c37687030cbe16a41e88ee88683375c00c433b93ca49544f34309825a0cc40e6d12d09364752035c01906e201ac8dd81cd00d6122c2dc41cd839a01ae8d085251efa0c2400c83450bae0cc4035833b15b101ae1a2834108264a6c269852500262e341d287510a8e040c07f806a861316bc1a28309184246345c18b7f17020aa45bd43098a4a0c245c645af88261a722c5c61513890b2e1ac8f40856b0b2c15a4487890e00622bec02f24e514f6365881e8a1b1484448450b8b0a223a280c00b151510d6285843489cf203c00c40138dbe004a263d2f50c7618fc6708073223501f624b807c897b05643d6440789a23d12066c0cd080d12e61958f3c89633c4443a4475864e472a1f5c32713790f5e196833113310f2e87283fe867700642688199256a0d5c34b90cb274d02f605e86db08e90c0e193832d16f50a76323872480330a7400c42cf82be45ec836406b89a6427c47386a70a4a11cc29990bf047608e4932806b0b8a4ff214ec0132342243a14dc13b024506560e481632635063e29a86db10ad0516202850c8033004c00c8bcc823741ac31740bd832a15ea009c013017a046c6d486af2302514c37b814124c5046e05e8247017a004c35a90f7028a35dc29284dd280220dc7be80f902060a6c99e828d0c9102f600c833b002748040098019023602f4843818f179202f498691b907ad063e98683ea817b4c341e580bd07d631541a2851d17c2305c7c489b3098e0a741678bfc817b063c1818a0901790c0e5dd92f519c218ac03988f30f8e0c0a1e5d30d2221004e08d801900260f2a1cbc3471659004e5468013072d0f5e1eb84b08797046c00c9201002612e41f58bbb0a3a162c1e544b98026) (ReplayFast.packedGroup 6 0x55e07582388237109c3c784730a5218bc08d86270dae0a743ee414d80a605c400993b923421a5c10883d4826302341278053003213441988171002604c428e84e71002200c3f687db02862e7c361950926aa485456d8697029a2e6c8d0870b24b20f542828b91115604b428681f902ae05f43c9829f22d63e94327865f1f75053600c80530662139c40187db173e2e4c36192150b9220043f6851d02e2004c312862f07aa04b4286930302fa0e645c880712765050e27388030eb2014c0b880130eba0332098c2c700a60064198817100d6004c5ea8b99039a03368d083d4819707e4165408d80a605c40358019068a023429b8197170e2dec46a851d09ce089c9f1856510020494496869715b21ee424684730a5250340d183990a2a1c3c5c48b810806183c625408d868a014c1528b8d02fe2dea03bc1fd0bcd018636283270dd9014e03081bb00a6139c3ff90a103120234887820700a6139c3ff90a100ee41b40dd8061011a443c46e878f032e20043b181f9011e0a7c11d82310b7641ac1468287016a092c3ca9472811b01840dd848b032e014c27387ff214201dc0cc88030faa20043f680190a3a1324009821502ce0ae488c808d085e050c15b8bdd06a206c4277849901920d1c8a28b3d16824a248b38b370c5641ec59985cf23ee2cd2046c34700ee08540cc805300c206ec0b384e70ffe428415c9119011a509415d848b10021fb43b180190a3a13245a088c1117a22fc59c835713fa459c91781b10e061c0406482ab02b60574047814d166e032c31c81310d2e1a6c8c7817b0199085602984e70ffe428403b906d03120dc41b78b9f06ae40841a38379165e0a7c7fb4207868e1a520a1c4ff10f6050c217417b824a0e1a098c4e710061f6c40087ed0032132489886e50fae04c4397414d82f608749578206811b01840dd805309ce200c3ed88010ec6006426481f9054252c405a9473024a15d434b86e50b92023c11d40898f520ac203bc07700c206240dd8089029a0d443bf81971162059c15c808d22e105361b880890e2201840dd805309ce20043f680190a3a13240c4834709162b0c57284ff05720dbc56d83272041022603081bb00a6139c40187db003213240c4808906a205345748adb0d8a0c9c1a386ed1cee2b0c2e48adf03f2025414f823a829b01840dd818902ce443c15c831322e222ec046c3170119022603081bb00a6139c40587c110061f6c3ff90a1003213240c48aed15d2443c1a3869515b607e436283270dda39dc1bd85c915be0a3c1784077811201da046c215011a436c8ac408980c2014c27388010fda006428e84c9031206ec0448139868e2b0a044c2b9284a0aec245816701b607e415084ff04b64ea445c88b7092901de03b806100a6139c40587c110061f6c3ff87ab003213240c4877f15b60c9ca5b884f06f60d1c34b85c9051e08cc561407780c206ec0c4807700c20624044835115da50d4011408980c2014c273880b0f82200c3ed87ff0f560064264818901121b1419394b70dda0dec34b85c9068e0a3c6f9823315ae22b43b8408983122b6a03bd10f15d9018603b91b9037602241a280610332014c27388030faa1ffc8508019099253d40d884ef093203245c68b8922ce2a243158b8320f62dfc5c085cf027247dc34b8855170902261a283970536018402984e70ffe42841a28077237253d427781bb10021d8c064814d22ce18ac155808f040e2e0c06588d311ae05ec0cc81b102ba056c24d8655049e022414b8b8506021e645c08b7f0e5204c4981429b80a6139c3ff90a100c20d1403b91b929ea13bc064817b0376023c1558019033206c424d849910161f0440187d510021fb41bd8347165a02245c28301170230bc5bf420788c22044084953f25dd022631281bb1e22014c27388030fb60064264829b0a520224a5c812502821a5c03a86e5016a1724144946b047105361a98076811313640a64077868a014c27387ff214201848368b7a80c30d140c48ad880a7081c1528061057206ec03b848b011e00643618711031201ac009837103f20a7ca69887b04763c4434b83eb024a1724044805312d5090e35482be840f0d1c033406180ee0b3c0dd82a5091601ac5cc806b00c22f22044c08f0572509406d82bb03f2534c1fa8089053e138ca424077848606ec18181bb059e090c03594af054a122c1a3801900261e3c19d842f011e01dc1938379125624a45a9829f03f246dc61b823b0b7641ac143824b0af617ac103859718620ccc7fa407780d60b3c19d8243037652bc152878f068e01dc5a994b3219101de047829f03f246dc788823b221243642dd801b20d60a1c146824b0af6081c2cb833320363da470e8ecf203e01dc07c901c867706ec167824300d60a942458531068e00642b88b5316d2023c15588470d8a0c9c0af906d08da130c710833b16be54cc3b64303a21e0a92180d2e929d50bb60358ae6859f01ac573818983760bb40c482ce846707e46738233055e082c18041898606036c0d1801903120c9c0b1819703e623748d94189870a121c14783030032139c40187db09924d5434b86c30dda16042e488010ec61ffc8a287ab0a3a1c440098fdb244a0d1c32f85a909fa1c0c3808189052e22f4460879e831307cc0fc8189041608ca0c4c53919ce062415783011735121e243838586a2))) (q (q (ReplayFast.packedGroup 6 0x10ac2c687ff228a11b400c852b0d920f4c3f9805b00f21ce439d87fd0d42156434483110e262ba20bbc01915b505ae1ad824082b70d441c14157828e03420a8c01915b103465fb88030eb220043f687630ffe42840cc84bf025a10ac0aa92932286143445180d0828f173c21581730dc2497a068c69902f245a404c80d11ab104fe31a92bf0cd21c0c13983a081a300dc39c87a10e4e0acc39840cf8926033a030c6f317fd006600c907500a7014c030801901a2004c21388e503290186068801311ca0182098c133260500962b685730c960092030c019027e055c0a38019236a034400c8013222607041f880c906a204c45d6815109da2fac0308c1e82af41dc00c413f8032051c039801901b6068c0ab813f02c607242fb41578ef20062098c0d10261014e068805282a3004c5f78061184503460e58018819b07bc78940ab8c8218f40cd401982ee056c06680ab0a3a004c06881df05e20064095913716e24f4c0be880302a230ac038919503460dac9a3816b254e17240ab41dfa20e02aa00cc15b003105de066806b02b70d9405540d1a20202ae05581de817b17b4a7c40ab82da43540ad80cd0a7214ec009855d226e1ffc3ef81a3237e0d9c89c83950192034407680d901ca03ac035812b16760b4c0558c6b18f605dc24c927518c102ae89b88030fb61ffc3ef84cb015607c41ea89410806324c29486d508e62cec095851d00262eb45d093ad074e135434b93fb017907c60098ce5175902ae009838718d24d540f886970156318a169c01316b61b440a583c7090e3c746f88f1905a60f74626415b82b6077e2ae913710061d6426590d5019a004c5be8ad3171d056e86a808d21aa157489b87ff0fbe004c8df80c901b204e40ad844d279e077c630434188aa173c78441f3a16a0d02066c4f921aa07cc2ae80cd226e200c3ac8013171e4b545d644f9a20e13e485790d50032004c5d7913710061d6440087ed0ffe132c358852b00262e3c5d381590d9204b428683d302f20e644a28ba08acb4bd48ff86f68abb435400c413d832e04f228fcead1d2e1b8c75a44efa26e132c36293e30d2e13ba27ec69729b113be40187db065236f42e493488273195409c42ed88f60bb2260c4c123ed0e16009909485e320bc1c2421184220bc21cbc00b072d0e3e245893680fb0e3c03e43c79a5a0f1a192c51b06490e8620c83a082e744dc40187590faa1f6c40087ed0ffe132c29584550b9e464c0b983d2808f081417b804705090f4e236812d0a1a1fcc1e9817889cf28ec0098b148987022c48244bd9622004c51a449b9186261a24acf051ffa11f48064129835a04a2030c6c500c112362af93ae890f2124a76868688ff36cc6e6841919d5106e267851f025e0e6c8498ede881313441fac12b065e10921f5ceef24063e3a1f4c6d102ce0c621ebc4c5025a05e21d8c01314950e5e587801314650e1e634832f17dd0e1649a8be6835f066427781af06a24db21b9c99d000a27fa1a9cb13065e2bc209cc139175d04562668114868f18d44c443458026294a19dc8290cdd0c9e0098a5e8637004c52e431786ae2892189c3d50a010c16009897c8607004c528409f80ae027a180c02f07c232ec2be42ff82aa132c94742d385a6113c2228c4e837706ec5f8419f833e2282178cc81191632542218c9885db24b418f812f12f9084663e8210833f004c4a4416982d2067a16ec60511e907160da81c485a7314c2218c64859f189c36942cba3724bf2126c24f049902360468a5a857f01646a142bb97520ac60098a58854b16d42de86fc853b0f341d742778c1209dc9bd429ba5ce468492d4299805e105c2be42978ce64b6a12dc59d259d08fe11f874084970bfc926411787ae045a119c4c51dbd089e2199088843b3174636839b18a508563d28a5e842331fc6418451192107360e68bd4815b13f4056420796122c2a0e6c635178906ee5f6839b17d506c61f484f0831302d420d417f83a611fa0bdc2d305ba0c120aec3591279056e0098ba48287278c8dd8c2a82732eac31a8ba4801b00340fd88128263004c5d3411b8d8618d408d83b70531046e361852f0b9e18541db8c0e811b004c5d5406b80262df2030c3232575014e0098bae803326fc009c37100260064035805302e20cc4030811b035a05540ed8345068e04c41b9882507aa04940d48529165a02343178eed1ca1046e08d80610271046e08d81430261053636d831a82870d1c0d184e710061d641d8806100a605c400981430ede2cbc3ae83d517fe4d7c4a04143858e01840298b4102fe07cc5974131868e0184033411b80c20d141cb40ab88e614a45fa4061823602ac04694d300c102ae029813100d605c41b880ab03b6001400c413181560bb208dc06b00a605c41b880ab03b6006400285b8815701840f980610a72014c0b8801306ce068c8df9139067a0364075840f12820f540a5812d1e0e0dd478a408d80a605c400986970d7610ac1ea406180a60064198817100260234098814d00c2147427388030eb2050c5cd80ab07aa22ac1b9812d24be054456d817d0b920dac038815a81572374198852902361c5456d8b9108122052030c197011a04c4029801909a205c40358013173223e42b28ae706d62ffc0d188c5023609240b582bd07aa4b5439b884503f201842e480aa82b7068c8ca92a702d6) (ReplayFast.packedGroup 6 0x145461983c9015e4722012c1670a520092066c25d1fb103061ce8253126502e605c826304de3d7205ccf2704d23cca05bc267013b09cc807402589b20092039c2732099016e8fa8e48804b0504a77401b80ca0a8c02d83811d72006c35891a103f2032c0ca84c280370a8c9ca802500b63ae4123800b05460e041a88d51039e077c00d8561139213140398b2915ee2c0c1908ad302b21b248b9920e80e7009429082a307020d442988fad004a04b423682a300b60e041a886df049e0dc40cc93bb03ae06243b5834d05661fb43d987b70056143441a87470b1a1a8434482d30f9a0274060405ba712077c00d8bd300b6468400d81df0546009402d91651d72002c00680cb0d2e01cc4d1874b160501ce0eb89c880b70a8c9ca81df00362f4c00d81df22ca2b9c00d81df1d722e1c00d856103be45940128b99064605fc4b389c8804b090400dc0cd027e0054900805b0036051c5c5401ba2ca04fc00a92011d72016c2b08025139a132c00d8aea804b2cac51184cb0049016e151939500b604fc00a86bb0a5249b409280cd02a2459475c837100e6265c89b88030eb2228c56d4073899214741278199185a3e2403a87ff100642844de8b9311be236c0aa9293010e02dc05c834d00ae1ecc67380730e51016e066813f02a24594264805b15b105462b08eb9027e005429480cd101e200c0a886bb24da049440788030eb2273c4518b9e82a352044f08be9183a1c5430384d5180904fe1519395027d051e15c86bb19cd04fe09f91651d7207c209fc56114bd033675c80cd002a14a4151920107021c2c9ca83510d2e04fc0a391f31399051e1519395019a203c4018759028e3ae400c81a702a2265a0d3d1e7188e26f20b9c1a72a21051e75c80cd002a0a8c9008561272a0064163814717b6311c4e74147965652040a340cd858e3ae417081732402052c6a881cf0a3212fc15180cd025e25e42b0899324764e544c042e189120b8475c830b1502264449f90d514710c2e8b282e106162e6c8f38a3686170b8436187111d720c2c005830d065e43bc34b8d63081a29da186d2e112f10c2e88a847106462602170c4890ac23ae44c98ac115060b84238800b0a521354553860721ad0b8655f8a8315822a6c9e183230682146c55342d38fda1d8c8a184110a190ace0cc92d7277509066a881d914b108964bc8993093626cc4c041f192fa28940f7c93f149906260c493ba83bf07646a841d38bbe51720e5c52929590706a0b9399051906ce36186c5173d06be4b484fd2605065617b82ef07260c3c186830b0082466a00bc017202a3c4a0c5c2f7023e0bba0c4c1550eda1d641eb417f97aa0d64573417d8a364dfa0bbc4cb09a22aea0b9d201001505ae263870882b710e421d83c52205055e8d391bc82a3161c56d414793522c1c9ea8afa827f006409f880f226e269a09fc0190a3a200c3ac8997099604ac56993ad160904669fd90d127f10346a1a907c80df01bc2474087899605544a893ec80e70abc08c402784560e2200ac065004e002c25f851d010e034400a8361069207bc9da856100e604fc91d8eb916f104fe75c8b5680e727bc91d8a22802b03440058027002a12fc2b0807281a3021c005802701a20d841a481ef276a27340bf8b3e81a30d6c46380870016005418f89bb1712009c0058bf710061d6425f815502f21ffc850929322d24ed428e88010fda12041c6881d00ea1584402882b228a0054236852b02a2051c37086e301a235643f9855b12361cfc1de844d027d054600a8b8a810f00540058087026620740f782e105a23d940e98f631e5608947714087a712449c0058027002a12fc039cb8d00b73e245bd4027802a009c0a8800b0266006440e869f15d5009e03280150032009c75c8ad906922b0a013d389224e1b7c00a800b0032016c0138afa80b700540a5800b02660332013c0191332016c577401580ca0052012cbdb00373e245ce4015802a05ac01281d30016006c5fb87ff21420664013817d0ac22e7a013c15b249500960b5817d054e00945cd8bd709de272a012c16b002a0a9c0be801b004a009c2778561139d009e00582c70ac22fdc40189f1125e24c40ab402582d600542b08bda8037006c0e9865106fd006e00d82a7004a006401384ef0ac226a2013c0190ac22caa012c0190ac22c1a00dc00b0032147415c84bf0a8220043f682b709fe34cc1af88ba802b05ac00584bf003606645fb87ff214200940e9801506fe04941a88075031206ca012c17d001612fc7c48b9b058e12fc7c48b9d11b6237c4de80d10d8605ca00dc16b02fa002c00c851d02ee036c56d8ae90d92006c04782a71e21006e0e9818b0e22023c00a82a706fe04941a8801b097e009456f8087004e17942378ae3088218d48a34025a6062b8200dc01b0ada01cc012845b212d05de00584bf0a3a05f42a088030eb20b1c00c899702ee4b5402d417d801612fc28e82b906b645c45fb88010fda0adc10f838082d701940b5800b093a147425f8bf702fa06648938195173e4d9c1a886b1038e0e4419e41958a3a12fc5fb817d0ffe42847c489bd0d62485c91081c723e616548518351092105f640087ed0ffe428489382b90da206bc15b80c910fe34ca0b5c49d02d6449c36f82c7001600644cb8adb15da016e89b88010fda14344018759025a12fc0ac81790062)) (q (ReplayFast.packedGroup 6 0x156e35882f68ab3309c00c8a728aa3004c196832b1321150624881088a7f004c14945319caa09b4797452f9f620f7c70244b386ba1c72250c3df07b6387a20bc41720b9063625084b303190d3e009899282af18240ab434d869e004c1a6452b8afe222a1c0c3810aa2123a28ccceb04ce364a27fc66f287a151227ec381037d13e62ed94a6880f1d3c02a43a3895a1252185c6cb0d9e0d6c387405394b602341d1805315d2023400d834917120e8c00a848b011a0e8c00a938917360c2c49f91e72402287a185c08d0746006c1a48b890a3a00549c48b9b0a5628849f6852924021aec38787ff1006328c3ed87590652181c45184d5024a06a46478eed19ae101a127c6c309924e820b9c24f0615019e0b9806683830704033400d801a019a0cbc19700cd04fe09f8066832b093c0ca407780ee019a184c30900cd034606880668037006c03341f383e6019a023c04700cd0b7612782dc89eb093c87e429b849e0a6a1c7c24f071d0a5e127829689df093c79240cb8196019a276d4b900cd104e20980668487090c03344e9a9a6019a167c2cf00cd0606127818089a316ac03344c3849e43b225dc24f253105be127816e803f093c00f4153849e054a258c24f0bb1127612785688937093c9324499849e248a24ac24f11e9124e2ba806687270e4c0334491849e3122244c24f2119121e12792da8427093c10941e1849e0782242c24f24b5120e1278df688af093c9af444d849e253a218d3cd00cd10ae1279466884f093ca4b4425849e159a1b6c36d00cd10469dc8066881f093c951440d849e36b2201d3b100cd0fc612790a887af093c88243d3849e42f21adc35b00cd0f2630f806685070a0c03342818502019a0fdc1fb00cd081610280668413093c104427f84fe019a13ec27d00cd09d613a806684f309e403341f983f2019a150c2a100cd031e12780c6851b0a3403343c78c4e019a0fec1fd00cd0f163118066850b0a14033429f853e019a061c0c300cd0316062806684930924033439d873a019a1decab5002631ba1d3c08d07470c845e843a19afe094c12c8d4a8717149c387435984d23aaa0e5c1cb04ce094c6ed41cb9bba097470441278396049c80441cb84a609a47f3415d82ba099c1348e9f1d5e11f4722415d892a09cc1c5412784be3f4203ec19902aa1344361852f06520d640ae92b326b24d6c21284f50e061c0441c81270f961ba4376858100f9065e0cb81ca873b065c9fe413f832e04fa0abc19702ad03460cb80d08157065c05542cf832e0b3a0cdc19703350e560cb85e286ef065c1bb4393832e18721c8c1970f850e360cb87f4870f065c9804383832e333a1c0c19724f90dfe0cb848286e3065c258436d832e460a1b2c19721b5070e0cb81c286bf065c88d435d832e469a1adc19720d50d060cb857a86430a9c0ecc1d907110c7e00d83b500cd0c7666a8e0e8623094c6ff430fa01209cc744430d803639b4033430ba14e0622170cb0b002628ba169d071237e3212159c4e50df509562bb82b304aa0af675a84e91d410ace7f68efd08fa3f7a151cd9304aa33aa145c01b00ce3cdc12c8f50851337941358e1a850f354c6aa8514805300a47bf42478c4a019a122c4c906ae257a120d3a900cd079e36c81e703d60db40b6831c838f071c112c0131111071e0e388e4841f07a40f2948d1cc2019a010c2870042019a0e3c8d503d207940f581c705aa0b247d541f18abe503a0f7c19703d22d62035c06b1495071e00d80671f5e09647ec403b893a1ac40f782f72442485c2c9801b0c52181401d82bd038e32f490080672a6239841be805a83df1ac491092170b26006c31486050076071c2b2938903e2480400580150c1e477411682e525d6296c1078aa7145e07bc4c3420f845a146425f85c908a614fc402882b2712006c033853b044a19bc129845683e3006c1ae90b083db415c03341df87b6389a0ebc26f1f49073e2fa828900cd05460a88fd704be403a0d3c27f24ad062614581ed00cf019c51e8013166206249008014832b1ac42b2418f86424f620c4ca3d031228f40c78df900263104598418f947a004c9c48b3083130064033417f8d8a39da0a8c25304d23faa0a0c6d902ce43ec0a0414d98ba004c5504147889a114c5dc41418db21c7493584d90006427c294870d12c24d3a09fc1e9210104ee15d809f8032292a001c0030db6059c26c8473053e085c0a6808f21c20e3c18c810301d608dc19985b70b6a36e46e88d0d1982027c6c04091802629742188a248007000c1c78217011e08c2001c5cb09b211cc0b385a70c4a000c7c28283042e02442db808f0471024612782f919da36046b8809b1b81000e04886250db615bc2b6802502ce13640b8852908e6000c92284bb18660f2409d9182800709fc12785a705f2357c6c080971ba217fc09f85bb1ae2083c77887830f1234343bb90b90e7a03740ee8245198236d40018007299a0f3403d413f895e4b22048c625004a14a4142813f012e14a4012828521de04fc2998625049e13642398167031e05c423d814108d602441e68d5f19da3654660800107461cec6da877724c6142c6e3414189b211cc0b3818f004a122c2949091027e12bc6ca8dd11b72357c67686610422050469581a905be29b20a0c4d9090a48ca09fc4d908e6059c0c7840f0db615bc2b692450976) (ReplayFast.packedGroup 6 0x29ea175c26704d23ac2104c3df0b5a08242ea42e787be412a172c0070f250b660f281e900410afe305851484c7159413482631f650656300835c816302c40ca42a38086107213acfb704da3aa2066c0cd0a3d088681682731d2d08363c587f90f061f141ef85570c2614aa104c3df10361cf415f4203814a031a0f5d0590dc6414a0eccf6f03d61374366944f1b620764352837683d7137436686fd05e64bd488f864c8317062c133826d1a9507662e981c682bb07ac77b40b382ce4bac15c922b04420fa2037c6090cfd009e01380f70556009c019850f0952140c24f806f0a9250bc1088d3a80df03ec013c473004e02cc5dd803308e642cc23f40278556057443e80270452079428484a9095612b424f821f03fe22d47c2806e804f0574140859f0412009c281849f10f1057614080b308e612ac25681d902ba368c213840d0456087c1728dd31b8a35bc18c8d990dc60bf462141d98956127c186415d84523c2c147860f016611cc01990b30ff634a465f8db302ba28545088a031396173c1ee84fe82bb368c0ba8cbe8167351443b82810b3e084c43b828103b2003c0248181016621dc140859f08e600cc859851108ee12ac24f8d7f067e0574173830d0d7d057612e8cdb02ba33120ecc8770452079425484ab0456087c2e3874501d603dc03740b3816621da037c5110a1e01ba059c281081a0832037c0b300dd057623e8ce880671e6c0ae81f902ba00cc17582e503b2300c254849f06c9076624f81d909520d8a0ecc1d9054635fc254849f045a0fe41a3820283b300cc02681e50952127c13a83890ad202940ec80e301ea01bc11183fc84eb12a424f827507fa03d41fb42758066057417285110be23e1419f403382ba144410682e705b209d424f84a9073a0fe41fe8033073e334c15182731afe0d1c6c6439f873a127c254839e84eb057410682e70a2209d416cc27b067d09d6256839d210a00cc16c827504fa360c68b8d891b1a334c3f784190352261a1cec15d041a0b9c288839d074e09f419f43a782ba0834173839d0b46144425484ab093e08b411083f7052e171c3a2833e873b00cc1ce82291b1a15a4139827b19a50e760fc815c8067057410682e70a220cfc1d3815d006608342d184a90956127c13d839d19c61d1413e822d07ee088414b85c6873b0e740ae43a782ba00cc254849f07fa0fe416c827b068e338c1cec26903f10d1e33c8f8485b314440ae946d041b140c385415d8126057400d849f09520ff42cc81e508ee11cc281839d041a0d1c23982d9076216c45f8434782ba006c1d3415d893e12a41fe8599041a0e241a3847708e612b415185f10be635fc84286bf1f0a05741ea8313068629a21d3c49f09520ff42cc81e508ee11cc28183a7073b1afc2ee839c85b30b6469382d71b3d0b6616c82e31a310e9e106849f09520fe42569085074e140c387827d0a2211dc23c833d067e0d9c16243a788ca076a1c4c4a9093e0e221cfc22b07f9005e00b806a871308ac1b2c22907f90d8e04983fc868f1d3c43b42039b9a09a46c941d98952127c1fc822d07ed002e00589f90026262a013c4730406014402681ff03b2002c2d8847308ee12ac24f86bf004e1bf20ecc1ff009a01240ec430d84561bf2145c3b113a507666648d371a1e06a416b857a839b099c0904015854e0052058c2670161065605882531ce901962bf8e78802b006c00a806500a9062e669826319990196302818b00360194734418b8b3e0054153830c82a70bdc0c5811f1f7a01aa01dd1eb1cb5005600a80f101e60e2200ac06500360a2c3a7859f093a121c00a401f868e264a00ac01b003e00ec15381d90092031c05180a7097609ec1cf81530712468407c84ef087600541b1871d212e12941e84015a342002c00d829b032a4e2400a821506ca0f4c3b9419580a60734a3687728077006c15381d90092031c05384bb04f60e7c900803b242e1ac40ca83890536002c27783a70be603e421d81cd0422413c1f2847d207d0a2e66a801b00be03dc145431187ae10ea08ec11d04c60c4217ac2f51cbe01aa188c3111c010f9678182531df50bde17b83e500d512861f084a1204516c669c8d0f08fa35022d7c22907f516ae7a482591e5d16a6798826d1cad169e797826f1efd01be25684a908f201ba2cbc59704be09bc7ca45979fc609647d9458d9d4a09747f1458b99c609b46ab45878c0610a42cd8e688aff094c744457b8762298a2bbc00b17e10936302824c86430c8402f45618302003c62f409d813a3a42203c67d0cf20a32190c40702a101ae0358b8707620c845be409f848e0a8489e406b80d6158404f8ad88ac315845c591270aee2e322b0c561171a479c9c48b7a8aef0e7c4dd9389127e2dea152d2f523f20a94322835e8aeb146c837438d904605a41c64573a37e039489c400d853e00322b8c317149d01de150807687e3110c40441e783ce0fc20fbc03d03ed15be35181c6849b093400d41eb83d61a441a04215842a014a142c055050915b61ba900687230e44386428d994e0a3227cc4f90ca5047608e8e008ad335fc129825f1b19021615081f9010a523a031c06303dd159e28293f4836f28ac5898397036e2bc218bc013062e297a2b2d00304de3e722afc43d0876128c9c1455d906e052a1b2c365067d0a261448e2e84d7396c7c5826b1ec1)))) (q (q (q (ReplayFast.packedGroup 6 0x117434286410c02010c938883729da00342938547094650d4034c393068212c42cf8068801b11dc00680dd27ed003622e86850c0215342a384a3094e00340ab93f10871055e2bc856308ba10d40dc837e801b11742a384df09464a542a684770af2010c938883729da0ad40ef8685211e14cc18b83130316144c0d28439070e037c0ab82850672426c02682c304aa00320c5cd91067a3354084416f802a0cfc19e82c306dd02ae0e583df0161010e055824708ba010c0b78675050a062c06e416f88ba157c34294572875010e11480430d0a180432081e5048e05bc293821c82af11dc06ec533048e149c16e40cd864e0ad2055c45d01ba03c42a785670a99027e0e6851e811b147c12e80cd03d61442037c015174900ae12381ed02ae01bc81780ff005501be12382a103da071c055808d0bde027c03784f882af07b40e382470bde0e54150806e8277005413081570569044643688d8811312fc941407587e241e432b876680573dc40158f3705aa01aa015c02b05ae01aa015c015038e3bbc0a583c30c2e0134a00848f0222047c7b381e3059204ec1d8857b05162fcc4888af10996147403a91f305fe021c01582fb00ae0264044406980d20d4e1fd82b48697141438643279f0e3e041ed8f7a812b025415a42e389e20b8c4b440038006065a06ac63701a90c6e18d831e86331aec6bb42bb85760b0622c940a85773d847c080fb1cb508761c1870a83df049491b4005802a00120f3c1f9047505fe00a84750ab20ca41b14157843a0e6c1b240d589ee005415d815720ea0dac19383190dbe0ad40bf80d522724f9421084750192036431594130062173c00992591ee6125c36283750e6a29e206ac0d502ff0c9c00982b5089e115455140d5a0ea0c9c18c88c517fe1b7c15a944d10061f6c1a5817f237e079c2b982c101b2035407581ef282647441bb417f802611d4018817f14990d2ea2688030fb61ffc3ef907506d613340098e590e4619ac23a86c10192036407680e524b21bb45568e2d07b249d4551432789ee04720abc1570d650c7e00a8bac840b0814146415786d650d41a5848902ae03b42684227a2de089a18cd10706350c0e34b838a856b0c0c15a42f98d620bf215ac015174102ae23082a1048e02ac341416b8ada40ea08ec015063101a60348f9707c20472046c08d0bde4bea046c08d00d6071c1a1816a811b441c27084e509ae07640e384c7293a02320b5c24702d50a9e00a8b8e82cf059c0b082c484c300545438019029901b60b2806c80b7040c02d41f5802a07d4229845508f9091600a82ba8443004c52f82210522014c1bc82448443005415d832704420802122c22104d2099c129902d1d2e33547ec422186f20ac412286970821080600a83270402225414f835700a606b4110826106f2213c333865f13ba348a130c01506de3fda110c08f123e1b0c3dd8053099208841bd832d076207e48f294df07ed08860478379109e17243328239205640b410b90c084030c9c1dd801506ae3dd4029891f0d861eec26481ad051e0dec19683b106de13a40fc86971e6e0d3437287b30b9a51fa0e2c015149d06ee0d48cc882af1b1c1b5815717fd023600a814b03b607142fc81bb1dc900c600a808c8037095c1719302802b0804018820104f6006c00a835d002a0882100c2a704010936662826d1a21080618f82010035092e1da82018402075e0eb8fb88403075c8074031802a092c12681ff040208a400a870d287200c2126c24d003608a42428030849b006c125842b001e0934190424b813a006a110c1510035075e13481d6841b3f9412e8ea883d71b8c7f6417583b6016a08bc343076101ee002811706a60dca018c01b0456087c00a822102ea08341398e2f208a414c7e281eb00620f7c02c840d00f63c8439c82b504c2405c17c83d2841b3a847588ead1bca39bc2c483df006201642d6921282eb006c0ba82731d423ab46f28e6f00b2083472d824b06fa3a6a0bace2f03d605d42068f208a233fa412e8eac8a131274281c4a507ba38441298e1a8957127425283db2016094c7f444a59ffe094c7ef449da00e094c7f242278b82038c113818888ff115c98e4391894e0e4223ec01315250e4685a92e70722366a223cbc5088e2ef2213c54701f2152a20ec2dd00a90ea620683a91cd9105e7ce82cd1fe10e8623b83a103d218141a043a9881a0ea212cc247009200543a780390c4200cc770943903c108267db82591fc902fe2c5826f04e6333204dc09b005602fa0f5ce2f208a414c7588fc503d608221fbc29f047504d6081813484a33d4479b82511ec10f5e33f805307ae4154829865b20150f9601a841687af3cfc80786570cca40421c8c4a526450bf67b783910c0a0bf48af86ad1cd10e466d4912102060c8217ec4dd038e457c29386a518a20e42037c06f039d0bce21782fd05e60e5c559805d0a010276175809c87a3099c75643a79ffe099c750439f8b1a09cca19439d84561bda0efc1df1c4a40cc1ef903683bf077c71183e12069077e1ee81de87131a9c35b83408177097c7e7406580ca099c05d414f9992099c697402d805a053a104c58304110dde0fd823486cb006428042ed85da295a130c03107be01643c0826086c7260c00c89fa86bb03dc09a431997520064527430d897a114c17042fd956e004c63842f3885e) (ReplayFast.packedGroup 6 0x2ee2cf80b700aa11042a040b788820aac1098031028e4c74039409d811a167c29492e70046149c282804904f612ec04e8259056a0aac2208503045a12aa04ec4410062121c21d8146811b092c01184410a4e141404682ab0062051c039931d21ba084c27a80e71f3e0fea046c0230a4e141422082ab0062051c039931d21ba1794070817280e70ad40fa84510299008e039809d0206008c139808d1f15027601180b7011b008c03980b5011a4f6c736408d804601cc05a808d068e08ac02a408d8046099c38280b5011a01547c2802b02420c6a046c59f00461c1403980b50cf6341c046403b820600ea039c023016a01cc1338275041a401c1558f8480e701cc011c5270a52141c011809d022209840a8816d01760aac079908303d600c425384b70c260fe409d903c82db008c04e811102a2149c29482e9208205bc09d8209093a08ac2d741518a4e14a428380f901f6038c3e481bf02a21c1466a82e902da0dfc1b184ef094a04ec477831b06260ca48184151817209ec0604111813a008c2948151056a4c440f680f901f603d421b811104f6092a088c7050a524c44252805f0642081c002831b022213bc0e78f712a4e37ea0f6d04102de082424e822b04520b9c716416f99aa41349db826f04f63eda014c0f7005102ee131827b017609a46bd4151813a05442948c8c82a302740f680230a4e14a4125804904f6031c0a8849d0bca183c38280f911de0c6c002816f072e0b846a382c283db14a415580fb01e607b417483fb0456164c683820883db03cc07d80f703d60fec11585a683d703ec973804b0406165a04ec2eb0139075e74282691d3d0276754809d00aa39b438283471f0a00ac28f831a811b0e74046831a81673a746f18ea307f60f4a011c0230166095205dc0bb1af502ce155824b016609ec382815081670aac294824b0e124b9c13d8259056a127407c80f5011319e423a402384aa075c0118e550556004c2948467056a0d1452b930304ae049434b82bc8047145c009825503ae008c059812501120e6477082b52606294a0ebc527056102ce293852900460494059852914ad02ce00981ed00323bcc1cb40238a4e14a418280230166004c00c81ec8167008c29483051776075c2938517156614042a188010f7207ac1bb802b05560c6c38482c100aa183c2418375083e13ac55c40238a520c140eb852703b60e5c01185010166095601881eb85220aea059c5290a4e2acc280802b0636017453d8343231e0df2011c529072e149c28b8013033207b42a187ff21420d242bb80b3085e463c29481eb072e149c1c38255280a008a059c5291a0602cc14592b304a90c160eb82bd05d70a3c15d42bd8a5239b497382bc83af1c14160828f03ae10d417541cfa3024b9c17c800b060a0d8c0ed83ea81bf037c0e7410580e204121dac171025102f67338e3128ea3972015c2ab08fa00ac1da92ff0d5e02f415a930b0bde40bc20080f508e911f61da92ff0d620aac125849901390ed697f86b1048e0ed4155824b0ac201521dac24708fa0aac1da447da61a1d3a23bc4e3056911d65bb8dfa88c73d847c086671f0d07360e6837d025a15da0abca290026055a186c031000a0c32230c4a9006635f212fc3e107b638a412f8e0a88bb3374136828688b337bc76a83df1db5111e7fc83df20010e06084849100a901be52a801300dd016e02d8d5a834306848728380842b0854009813887fb0ff415a4147828e111a21bc24b086b09ec0a84411881e11fa17cc2f922bd1036084840f0d090fc6a6b82b487b316b4794422f82ea113c122421188ce0ad200ac031056a03cc073810101fa0a7c11785a9002a14c42e7845704220c6c21c815b09460a921e9c3df05690f0e8a69278877b0efc15a43038dca183c18143b989b60ad21d8c1dd0b221ddc1f287970a7d0e56250902687170b0c0098a30805b0c1c2c0802c847f0d4438f831a832b3dbc8af859b237a0654390409b847e026a0bac34503950036293800c802b00540ba407b802a01ea186c01506190d8e00a836285e700541794387802a19621bfc0150ab10df600a857a836f00540db42e1802a0b821bdc01509790dde00a83bc833f00540cf414d802a05321b9c0150ae10dbe00a84e68253005409442f1802a0bc209cc0150271081e00a8206828700540a141b5802a06d21b2c0151b9100e600a803886bb0054471433d802a23920edc01503b50ce600a8870866b005463042fb802a316216ac01513ed0b0e00a8b0c851700546394255802a30920f6c01518d907ae00a894283c700544f141df802a28020e6c01513a5072e00a8ba2837b00545d441b9802a26fa0c5c015145505be00a8b1082af005457e40dd802a2b72034c01506dd010e00a8bae801b1c3400a845d001a19c4021855f00d206f441b908f01ba091c29390910922128c21b8513198605bc1dc40dd8bde0032034c527001a19c422e8547094610dc289849f01ba0cf2006c45d001a19d42af80eb0087153c2a684a308c500362938043283211743429271106e53b42a3849f094601a400680dd08ba151c251854d2832423c610816f0a26069421c838701be01540fd400d88ba010c938883729da1a142a384a3283201a424f854d001a14cc0ab8cd5066a36440844157a11e117414280df0872144c610816e80d319043008068801b)) (q (ReplayFast.packedGroup 6 0x1ffc40187ab0fb614a499386ed0d2e0b442e48113060e008c00b820b046d016e00980dd00060a9c24581b9127e47cc02d823f0085016e29d81288007016c5468013067a001418d91a100d6311c00181b880b7004c06e40559cca0ad2029c5f30569014623282b480931b0c1db85cf099a185493f87db060500fe4ca9254807307e4146403389ca0a92014c005032d005e00b90b525ce079400285e1032d005e02885a528721c2c85a85a525ce0794002819700a250e426a80330052005c01186bb0472085c2e185c105e21c7401c82472056014a01cc71d07ad00ce00286af06161bea014c0510b4a50e400282810e19009e10a8052802f008c02892e7216a1694a1c80270c221a9c24584d50322059c00b40278dfe01442d294390e15008e01381c7004601140028093053e020c93b81f302a60db2013c045076618bc04991fc8047024c85a4005800a008c04680290b26009c10780330c3619e42f885db007e0ad41a0870b00d6258434883a9265e01244aa826700720b2416b8e42809308b477b40399d2a3a4c1ee8dde8067009c002805500723e140464027811a00cc12d82b5004e03c407c800519aa142201fc61b0bb6087201cc005049500ce01485e1000a02340148593006600fc01c874f178d00ce01983a0807f0014024805a80530234013802901f203c401f804b0e92232c257805b8046130a01fc027005203c400280f90076094c1fd82b5011a00fc02d805f07ba33547f0405f99aa3f7202dc0f104a60c7201fc0f104a603e41fd82b5007e0f6c1f08cd51c1500fe07880f919aa383201dc3fb056a00ec01f84471c2900fe1ed83e11c2500ee1fd805b056900a60028e6d0052024c014808d000a015401d84671f0900ee0468005070100a600282b5005200ec01f8469081a42d402f8064807f00ec04680051f0a01cc032403b805214cc0468005004e008c07f8547093e1072014c029011a009c0ed8539007500a615a8005071e023c859803f074e0f7c0144073856a42d47c280aa80bf02741ed80b080b7400470b83dd1ff500fe1e8900a8053386c1338de4804f001401380c1004e00a4002827b0171009e014802701ea00fc0d3805b0b3e024c002822d217e033202dc00500bd009e014802700b50126024824a80b7016c0148005018e0124128405b800a017c014805b000a11bc05180a1014e008c3a7859f0072224c14b90c30cda109c230405b800a11bc014805b04b6022415a405b804600a40028cd504a200cc04b4029800a09ac0028023005247140a782dc807700140118519083900a600283f2804f02940c04015a0960f7c82040058556001400a8073004e00a41cf4027800a005409a4005812200ec215822b000a027c1514005812200ec011859f089a121411481170456009c04b8e69002a016c03982b5013a11ac081853309360bf4018823d21860c6c2e781a3000a01ec0db403b812207fc048859f004e008c04b8229007602a414d8091045608a423283fa81530be418d822b002a01cc15a83af013a00c408185cf234900ee048859f0456008c01380970452005402d807300760ad423583af013900ee048859f1cd2009c011803921860694048859f0456087c73480270046430c2128097045200540d080af015200ec1fd8107052a0e3c0ed40af884a0244114822b21ca027c1fd83910795027e0488023004e025c00a803a812f01243a780390985024600a8073287603ec1044015802a008c66a870c802b02347c28023011a005422b8181015e19b4007860528ae00c404b805b00e6027c08180b3092a2504256927b016e064ca1680bb0ab6024205dd42d049a156c18d81bb000a062a05bcda5022e44cc12681b5039902ce29b80391956045c09c409f830202bc22b8023050e11741368cdf05b9005622b8181015e19b4302945703d2040407e82290126023c2a480150a720e8c1c64097804609dc3048097092a009c05f805b03e2341a02dc0230a6a016c04f80b30c12125401380bf29361c2a059c0b301de016c22b8535004610fc25482dd0e1902ce02d809f00e6008c05b80eb01ce515c2088271216a08ac05982731efd02de22b853502b610e421d86450952125204fc45701c203ec188405b80b614d4011809f004e0124261409f80b603ec07b80730b55016e039809f0456016a04fd43b013e040422d82b5020642d423a409f80e6083204ec09d01660974706409d9d4609747f0407380e60aac15a803108a205d2046c0230e1901ce0118f7d055600c4011814700e603ac86e8587069501ce15580730062051c86e85130a1e0efc29a844101264a34083831b03c20c3410d83f880e70aac018814701b20c34946831a804714142938023088202341558031028e01cc86e916b077e03ac073830d22760c6a046c09d0a5202349738023013e037c05d82b502220f6c05b4111861e099c1ac40bb8046023429492e7013a027c05d85050a4e037c13580e5088243740a380f38d0e00c206fc09d0046023429492e7013e02ec13d80f1018102ee22083fb056a02ec13d825f024d027e0118527013e08bc15a40bb816e0f7414440b783ae099c1398ffc813f0234116809d0a524b9c01184410a4e1414770884b00620c6c0a3931d21ba45ac20780df06190276046859f0e0a008c2938505013a02dc02a8f8500560c6c05d822d013d) (ReplayFast.packedGroup 6 0x452f408b8002295a043c0011449010e2a28244802700040e2400da23e50da000c013039600340358001010e00340e384150636134c00980b501160744021819521220d4402881b901ba13341fa40438002021c006841506361494269801303720374021812b065e055420486c3062a0d4434b81188117022c00080870a4a134c85283a501fa110422f809e816b000404385251ed5021e006806b002613cc05a81a9011600040188013010e0c6c6d4805108be01bc03a81ca810f1a7c04391df0fda20ec3f887370d3e004c5b781b8810f000429380310026021a05ac001016a457a043c4df03aa152407e845f24aa021c17d40b5802613cc0008527000a003405d80b5016e02c41418f6b02960414246815c820b36a407c9120817704cc0008527001a3dac0a58e46811702e4000400d801a000403ec05100e30ee4848400d800a003200cc0c5040900360fc829f001a0edc000810503aa0064009807b01ba06e40e58155099e148c202844300fa13cc2698525017601c4045828d0042070406181070d7a1c3a083c07b03f2000414e8cd91aee04f43558231043204fa045c52509a607e414f860f0eb61f4c1cc8d770d561ad411881070b760e4ca1b40718a4a134c267807101e2022c1f3828d0fb21d6c39b829d298902ee000801300fa13cc0fc829f020a45e407f883680fb003400981cb0886000408281d5037200641db812d07361d9c03e85c900e2041a03ec01301ba06e40aa84cf0ebe05e2006c001020a075400981b9021a02ec08280190002004c06e806f09e6117c096800d01920394949876b0fda14341cc807d09e2072a03ec3b9022d0036000800d098a1484009801901ba010c1ae82c7000a36a418d807d054e04a42098351246a1fa2094c2b922b611240ad410d800201bc22f88368177000408281d50032004c8d080dd0002076429380bb085e457c34b88830fd242849dd83510ade0652082c001020a117c0378001002604340948ccb037104a60868001020a01441db8175080a11a401891210636173c26684410032004c08e836f03be137c245842f08da13043f587d102860d940af93c0823b18d4024410d80020414028817508d200c4890845f088205c45a183d509a60e9404f40878002448418d801309be332c04341058026072c0008527233203f401884511f01031e002829e8033006405acf6f0001027e0378405006200040098043004e4484024831a803300040e891210031021e03283348033000400c80510636133423480310b9e117c220860f0026072c0378523080a0edc3e9839907360c64279401980020744156400383a2152428280d9087212dc0a440018026072c00c8013037206f4000844108a6113c2228095006211dc03782ab077a029c00180f725ce012c0634001802606f40828013023a03740cc81bd0a3a150c4008763000a201441587ed003206e403d84bf0002027c03581f9056e06bc23b80951c5a021c09281ab090202d414f81070422028420c828d050a172404e8031066619a405f856b004d027e8ef8131063602540864001802606f428e8543100200143f68019037201c4000809f00d6043627284bf0a3a04cc098881d0902014c34b8399056612d41fe409f8026000403881bd0a3a150c40087ed03f206bc0298106800301c400981bd097e147408e854310021fb43b180dd033200640dc831f06c201ac00281f9035e11dc04381250356120408380010832172404f873d00621e7414984fe810f07e491b819102ca0a7c8844019848a05c400c81db0026001406e8087020b000c2794087833244dc4008763025a450c14f80b50a3a0bfc04380c90209026e04d80a881e7001413e403d800a03cc01e810d0062027c094811b8126043a01ec11b007a4a5c7c082ab0062091422981ca8237046c093d4890061046e14f810d81e600f4029846281e700f494b8f8101e600c422a824481e700f4155800509a217bc08d8326807b03cc0868031000a049c7b084d1013e04d479b811b1ef6164401e83bb2189046e14e80c5023504d67c0822d03f637ec1ee829d1ef503ce0868031024e03cc00283c50252043c08d8327012504a601880f3000a0f1414180c50252024c11d4129853a0c9a093c10d024300c400282a0821b0014086829f08c504360028f81021a3e34330829f1ec104367c082ad028e195418d830d0b2a00142da9437053e024c06c810c8237043c049808b053903ce23180f2822f0ef405080a68227448407f8da881fb0ee407e4111877a028421e4107853e079a080c211006103f6028854881ef02a487580a681df0ef421c40eb84ca0ec2073c39506a50386110831a81bf001412140cd800a124a001c0190005032e00284ec818f001420140c1800a090205fc00506b502ee0028430817300142c74067800a019a05bc005079102ce0028246816300141e340af879a0eaa055c3cd075902a61ff82b4814f0fe415a40a587da0ad2051c3ef0569028622d82b4813f17c415a409381260ad204ec5e10569026e1e082b4812f078c009898081230b540098988811b0cd40098aa681130d3c0ef40838672004c42e407b844a0cf2039c00501950196225811a80bf0014167870c802b0054716405b86f23a5c710809b1fb1000e0018013054e03740af805b00d6063c0dc92010636132440786c50646))) (q (q (ReplayFast.packedGroup 6 0x14bc020806301a2108c70383df111a398c75f812b0132015c06740638b9208d2020d16f046900de01180c1000a09fc0798279010a172401b401d80460304002827f01e609e404285c9003a00de084815d1f69007601180c1000a09fc07985c9001e0284020806301a200746f38e031bb237f401b872b025500762e4888d011a38c475e801d1d7d023643387390e761e143a1812b0179018e0608fb11c0a3b04735803710ce4b640954041800a03cc13c80ed046a04ec79a4023800a03cc13c8fa5000a09fc0118279010a3a1c0208ddd01fe393a020c00504f2008c13f80851d0e003c74283df0f26015c71a80ed1c9d008e00280f304f202142e480350046010401d8e15015616742be80070ef61df43da873d00f20a741a6804f02a1010600280ab000a09e4007809900823b1c0768f588083026400385c9000a09e4011800f00820f7c05280ed1be9010600280f304f202843c98deb01da08d4068945b1c3210840134023800a09e4011808502b202640468041004300840fb404181e6001413c82df059a057c0b28ec91e060104031416581d23b320afc15f01d23b1408f8eb682bf105c08f8f0282b30014055c585026d02367fc80e91d8d02160558159011a001413c808500463ffa042c08d000a09fc07982790156021422085c9021205747468fa31c3204b4003830082bb03cc0028279046a0b2c07d408d81560234063900e82b7026409b415987b611042e4839901260d4a0a9c553026d05467d282df1e0d0066834806a801b003400c40498092006201fc03f0031047608e8018804f009c00c4031806200620a3c147003104f609e801880eb01d400c413b8276006209cc1390031007e00f8018829f15d400c414d83620062030c061003103ee07d8018822b045400c406580ca00620a4c2a9003105167ab80188287185400c413f92320062093ca8900310486403801882371f9c00c41118ed20062080c42d003103d6377801881c7495400c40dfa40e006206ec0e30031036ea20801881ab41fc00c40d181ba0062065d4610031030632f8018817318d400c40b388a20062055c667003102363318018810b197400c408188a6006203bc6690031019e2e7801980260064093402d8a2643a2015c09500d900660098121005a072404680050166019c034802b01b60064068808103f2046c03b821901be04fc060406780ce00ae015806a80cf00b409080b305b2001406d82b90032019c042848e805700b40e4808d026602ac015831b01720cb42aa824f0d2e43bc04540ab813e023601681c9017200ac18d808700ba01fe8dc8118805b05d403f80b90a76076c016819d0ffe1f7c046814526120324315866b013d023605c853b00fe076c04f806f01b2035203fc0b90a76076c015831b00fe05fc01686c302ea113c0be819d10061d643ff87ab0d8602ec08c90bb02b20d540bd8c7680ff00b405c853b03b646fc06480d902ea06743ff87df028a01ba016c0b90a76076c09081010156032c016836723720234222816a805b05d405c802b0636032c05584c90a361114a3487ff10061eac3ed8759017214ec0ed817f0176027c08c88c50d8a05648bb807f20ce1d34157802c819702ac05c802b0636132436180cb02ea146ca3480bb023205644398c76819702ac08080b90a76076c090836702d611140ba40ab817214ec0ed814300de02e429d81db00560c6c0bf8101034603641de80d5022203d421c80ab0a0a33c404f80cb0d2e0e0c1c4824f00d61ebc23883ce828746fc06c806e817302e4122400d8caa0032013c655004d00c632a9436805700ac018413d8caa080206ac0d5006104ee32a8226827319541794085810a00c2065c0cb006102ce0598030817302e401840c1818200c203bc0770061046e184803080c3195403040fb8caa2a1207ad2b10061038e32a837081bb19548e840ab8c8200c2053d121063502966f58ec707be3b2a051c3df1bc901b60ed811a809711dc04a80a6808b0ee4053402581260422010c77b0f6a0d32008c385010d003e00780a3002e02941fb400f802e003c07c8103051a0f8c027859d015e0a1407681390a5200444b091a10e1601ac77b82c506660b4c01281da801f03ec00b800f0096011420382ab0475003e07d8021027a0c6c007813b0272005c14e85a105ea02ac239926307c607a4155828d01c603d411a83330386037426c818d262645fc036848e81bb0aac6c280dd076a06e207dc13d063600c42e7813b0272110400b839905ee1a5c5aa8803289a0912010c0170042012c0a1402187c6008407d818882870a7c142413d8276005c09e85a1015e1ad416d806a827b005c09d82f6801f005c00783e3018609240c4413b809e498c1f18017053e0a3407a823a8273005c2c780310276008c09e828d0042117c062926301f204e209ec0170276149c299859d053a02bc007804b009e11cc142948700d63bdc19b833308be0afa09dc58f006211041cc828f1ede183c2ce829d015e013c8c090f706361a5c2e79445067504e611a91d10a59026e04e809a807b076c01e405b88ee0ee40ed400d83b20032000c00100b504de00083e4826b0004176401f8002007a099c00106e504c60008176825b000414c412b8002437a094c001026d04660008a4c821b000453d410780022aa205dc00112f902d60008ab8813f) (ReplayFast.packedGroup 6 0x2c003800d002e01ac08c802b0d92016a003c011013d00060058005000e00940069029001e40947b8810301fe03b407c8ff31da23a5c0468099000203ac0044007801a002c18d802d2052002c002831b00d607e4098800f000e3cdc0108f7a800f001400581f9053e004400b81b301f2006c14280070082210c8b08042802f005c8df824500220364013801c802f005c0ed8011003e00c404a80868063002c18d802d00220034099809d0489007e002800d1f02003ca29801f0016005c0358025029604d4771401f800a1ac4274401da37e01bc0648076801b110400681468023001414f80110016005c00e831b005a44040ed8f708023007c1a880110e42018435984330019007e0058017003a0c6c016808520420dac0ed401d802e0014900871f003a1ac406381f905de01cc1998046803b005c900814b0e3e0dac0ed81351ddd006e002829f0071005e0b8800b8176002c04381c902c649ec91880d9004e032c7c6400b8016006c05d8245000a00c401b88010fda005c18d808f0992017404d806f02320504045806308ee48dc09288ed082601aa00bc017006e1ffc0d6809f0266009c38b401780fe4bd431584e5006e1ffc3ef90a1002e13ec0378d9700a64bea00dc00b01760014006800f003a007c18d9453048a022c00680a1007601140928697019a006c035401f800a026c122401d801a028400e84e509b20c6c122811b1002200c3f687d501160204022804d030e1a5c066806a803b007418d8d03038e00ca00ec00d01420914047801d0282022c0f7803a803b017408c400b803a137c009800a803b012c00e807d08be002c0ea80a700de019404f400b809600a400e8089003e024401a806d007a012404b87e106363db454687ed00d6024c005407d80520074293800d0a9236a40ea831b0112024401a811c8097149c07e81d50175007603e85271ed6020c7b780b7016212cc315860f03b20c6c8af86970052012c090800b1052134c35d801d00d5004e22f800c8023004400940018002004a04ec3c30025026e09e8012812b0384009401b803605d2049c2e302e901d603a8174811b45f40ba40858776004a040c14d02e901e6009841b02e901de192817480e305d40a4801280bb0174009406d828a05d2034c2330025018e09f817480b712e400940599f4e004a02bc1270025013e0888174809b04040ba404b81c605d2022c25702e9010690a8012807f036c0ba403d81aa05d201dd30302e900d620281748063146c0ba402d8662004a015c355002500a60598174804b0cac009402386ae004a00bd065002500360ba800d0166031c00b8012803b05d400980b3065a03d2006c023018e03bc282800d00aa009408580350039009601180ef018e0094078834b000a0a0c214840b00521a4406e4029804603bc06380250696001413f8513067d003600680868047003406c8086803b00341bd8005018a030c0018169033e123c01684fc801b031c011801d001a041418d8175007e20dc045402380e2007600681ad00460ef40498005018a00f423b801d0136122c0e38028801b0034011c175002602cc00bc041200d00360d68017001a00c41468005041e0ef4015806d0076016c011809d009600a49c9923721b100c60858109011e076a006c52707e205d40598f8103aa005c14680b1050a001c0098da9063606b405d83310062003418b809f015a0452018c1750166412a00bc01702ea06b401880588077015c087403182ea004c0188005007633646d481d506360114059806703fa07e403585510202002c92480b5001a409a022c3bd0126011201dc1ad03b600ec1de804a807700c40d681db011e06b40ed820f0212034c06b8175000a06b40fd81f9091e01ac0b0819125d6136418d8101024604e2018c1750026083c0d68535009a00140318077016601e40ed81850306061c716810901a6035c2478479023e07f401d82230b6e00c4019853d07d20c5c05f8069009d00ee009803b06f2039a03cc063000a07540fc855c80ef018c0d6805b0126045a031c175035a01660878f810166015e01583b90a9d013e0ba90332072106474c404186f240a201bc14f02e900d60ba80811f0100be1af819b0dea183c2e48076804711dc04a80a9001e0ff2001c0d90046144c22f93f50005008e22f80d90436000a00ec47701ed00567b7915f055a24843078697088218ac06f400981e63eba003c00504fe021401180c1003a1614003815b1d523acc0078ea103ba1dd43bb87850f2e51d40048e6f1d36034407d85c106d2028497980a280130dd41494007800e002407f80e91d75001e0028009001e172400a8459000a09fc01180c1003a00240078015006e161405080d1005e37546f48035026e001c1ec402f8b0a15f4017877d0e7a054c03c80591c6500de2e48ded1da63b6471b82e5025900560028023018203cc13c85c9008203b47c64009804600742c280c1000a09fc13c80850b9200dc08480570a1600d43be873d0012054c0ae8e2a801302142e4801500460074060800504fe09e408480570a161dec3a98585026e002401a80850b9216741f180af009e11ec0ae8f1b05be04a202bc00504fe02142e4815d1d4d00de04280371dad00760798085003a3eda01bc0e51f01007600e80ff01e63cda00ec0230182001413f80f304f2172400e8037001e)) (q (ReplayFast.packedGroup 3 0x4bc038806b1eda055a003c005001a002c000831b1b52003ca2980070022041a003c0050002001c00580090046055418d8da9001e514c0538103020a083c08984dd099e00a402b80b9007e013c834870d0eaa209c360806b016e00bc03481d302190026000800b00060014004831b1b520764007836f28a602d4008c0790031002603380290012027a006c013000100260058001000e00b48af8f6f0d2e183c06f807b0c56017a001c0070002002c02a81d1014e00b40338015013e001c00081d10006015489c811900e201ba003c52700030914002800b0002005c01b84cb10061d6400386b10926049402c8118800f) (q (ReplayFast.packedGroup 1 0xee40004003801a000c0058009000a019c361804110721f6c0a1838b004648d2002c005001a002c001800100120c6c6d4800f28a6001c1cb838b00ea) (ReplayFast.packedGroup 0 0x30002001484840038006014400040058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29763 : (runProg 6 (evenMask 217) (s29763,get4 s29763 0) p29763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h72 h78 h84 h87 h92 h93 h102 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7673,(R u1 Z3 1)⟩,⟨(R u84 Z924 84),Z5020,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1889,Z5621,Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z6781,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4112,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1134,(R Z5135 u78 78),Z1134,Z1134⟩,⟨Z2177,(R Z5792 u102 102),Z2177,Z2177⟩,⟨Z2889,Z6971,Z2889,Z2889⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z4406 u23 23) u87 87),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6144,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3117 45),(R Z7228 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4909 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z5513 u23 23) u87 87) u102 102),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),Z5053,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1969,(R Z5664 u102 102),Z1969,Z1969⟩,⟨(R u126 Z2771 126),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4170 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1240 84),(R (R Z5167 u78 78) u102 102),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u107 Z2227 107),Z5859,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2968 u62 62),(R (R Z7021 u64 64) u128 128),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,Z5293,Z1416,Z1416⟩,⟨(R u45 Z2336 45),Z6218,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4931,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,(R (R Z5542 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3553,Z7430,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R (R Z7822 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5093 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2049,Z5694,Z2049,Z2049⟩,⟨Z2819,Z6905,Z2819,Z2819⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4315 u23 23) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5191 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2244 43),(R (R Z6028 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,Z7079,Z2999,Z2999⟩⟩,⟨⟨Z500,Z4565,Z500,Z500⟩,⟨(R (R u93 Z1518 93) u125 125),(R (R Z5430 u23 23) u87 87),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6286 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3372,(R Z7320 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z773,(R (R Z4970 u23 23) u87 87),Z773,Z773⟩,⟨(R u107 Z1818 107),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3619,(R (R Z7511 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1105,(R Z5115 u78 78),Z1105,Z1105⟩,⟨(R u72 Z2085 72),(R Z5767 u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2850,Z6934,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4376 u23 23) u87 87),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u30 Z1325 30),(R (R (R Z5227 u23 23) u87 87) u102 102),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2276 107),Z6084,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3056,(R Z7177 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R u107 Z542 107),Z4620,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1604,(R Z5481 u102 102),Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4990,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z5592,Z1856,Z1856⟩,⟨(R u84 Z2664 84),Z6724,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3682,Z7618,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7678,(R u1 Z12 1)⟩,⟨Z934,(R Z5029 u102 102),Z934,Z934⟩,⟨(R u45 Z1899 45),(R Z5627 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),Z6806,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z178 72),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1145 u94 94),(R Z5150 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2203,Z5803,Z2203,Z2203⟩,⟨(R u49 Z2898 49),Z6977,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4410 u23 23) u87 87),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z6160,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R Z7238 u92 92),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z609,(R Z4914 u78 78),Z609,Z609⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z5517 u23 23) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2528 49),Z6466,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,(R Z7392 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R (R (R Z7758 u64 64) u92 92) u128 128),Z35⟩,⟨(R u84 Z1027 84),(R Z5061 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2015,Z5668,Z2015,Z2015⟩,⟨(R Z2783 u102 102),Z6865,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z231 65),Z4193,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1245 84),(R Z5172 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u107 Z2232 107),(R Z5966 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2979 126),(R (R Z7026 u64 64) u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z470,Z4494,Z470,Z470⟩,⟨Z1423,Z5306,Z1423,Z1423⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6230 u64 64) u128 128),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3321,(R Z7296 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u30 Z688 30),Z4936,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1772,(R (R Z5546 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3560,Z7442,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7835,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R Z5099 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2054,Z5701,Z2054,Z2054⟩,⟨Z2834,(R Z6917 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u30 Z1308 30),Z5213,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2248 43),(R Z6038 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),Z7112,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z507 u78 78),Z4570,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1536 30),Z5439,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨Z2483,Z6300,Z2483,Z2483⟩,⟨Z3382,(R Z7326 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z4974 u23 23) u87 87),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1830 107),(R (R Z5572 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,Z6690,Z2628,Z2628⟩,⟨Z3641,Z7567,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1110 30),(R Z5121 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u72 Z2095 72),Z5771,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2861 u64 64),Z6942,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4385 u23 23) u87 87),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1343,(R (R Z5231 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u45 Z2298 45),Z6094,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3075 u64 64),(R Z7184 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4648 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1611 93),Z5494,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R (R Z7354 u16 16) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z5597,Z1863,Z1863⟩,⟨(R u84 Z2669 84),Z6734,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3707,(R (R Z7626 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R (R Z7686 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5042,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1950,Z5638,Z1950,Z1950⟩,⟨Z2746,(R (R Z6817 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u72 Z185 72),(R Z4149 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1216,(R Z5156 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2213 43),(R Z5818 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4431,Z406,Z406⟩,⟨Z1403,Z5272,Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z7255 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z615 u92 92),(R Z4918 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5523 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2532 49),Z6484,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3521,(R (R Z7410 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u1 Z39 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5066 u78 78),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2021,Z5675,Z2021,Z2021⟩,⟨Z2792,Z6886,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4198 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1275 u29 29),(R Z5177 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2236 107),Z6002,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z2985 126),(R (R Z7033 u64 64) u128 128),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z477,Z4511,Z477,Z477⟩,⟨Z1432,(R (R Z5421 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3327,(R Z7302 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),Z4960,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R (R Z5553 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z6648,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3599,Z7471,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R (R Z7841 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1096,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1096,Z1096⟩,⟨Z2061,Z5755,Z2061,Z2061⟩,⟨(R Z2838 u87 87),(R (R Z6922 u16 16) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z328 72),Z4356,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u30 Z1314 30),Z5217,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2252 43),Z6048,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z512,Z4587,Z512,Z512⟩,⟨Z1572,Z5448,Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z6320,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u72 Z812 72),Z4979,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1840,(R (R Z5577 u23 23) u87 87),Z1840,Z1840⟩,⟨(R Z2650 u20 20),(R (R Z6708 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3652,Z7573,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨Z1114,(R Z5126 u78 78),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5776,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2867,Z6959,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4396 u23 23) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5237,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2303 45),(R Z6108 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,Z7191,Z3080,Z3080⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨Z1625,Z5500,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z905 u20 20),Z5001,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨(R u84 Z2673 84),(R (R Z6763 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3715,Z7637,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R (R Z7732 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u84 Z972 84),Z5047,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1962,Z5643,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z6826,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4160 u78 78) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),(R Z5162 u78 78),(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨(R u43 Z2223 43),Z5843,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2949,Z7010,Z2949,Z2949⟩⟩,⟨⟨Z429,Z4460,Z429,Z429⟩,⟨(R Z1410 u92 92),Z5280,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2330 45),(R Z6194 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),(R (R Z7277 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4924,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,(R (R Z5527 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,Z7419,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z7804,(R u1 Z43 1)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z5070 u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2044,(R Z5683 u102 102),Z2044,Z2044⟩,⟨Z2804,(R (R Z6900 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z265,Z4232,Z265,Z265⟩,⟨(R u93 Z1281 93),(R Z5182 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2240 107),Z6016,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2990 126),(R Z7064 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z488,(R Z4558 u102 102),Z488,Z488⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R Z5425 u23 23) u87 87),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6266 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R Z7307 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z752,Z4965,Z752,Z752⟩,⟨(R u43 Z1792 43),(R (R (R Z5559 u23 23) u87 87) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,(R (R Z7485 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3918 u23 23) u87 87),(R (R Z7851 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u30 Z1100 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2081,(R Z5761 u102 102),Z2081,Z2081⟩,⟨Z2843,(R Z6928 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4372 u23 23) u87 87),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u30 Z1320 30),(R (R Z5222 u23 23) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2272 107),Z6072,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),Z7164,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4600,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,Z5453,Z1591,Z1591⟩,⟨(R u49 Z2496 49),Z6336,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3434,(R Z7336 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u72 Z823 72),Z4985,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1847,(R (R Z5583 u23 23) u87 87),Z1847,Z1847⟩,⟨Z2660,Z6716,Z2660,Z2660⟩,⟨Z3660,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4101,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1125,(R Z5131 u78 78),Z1125,Z1125⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5785,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,Z6966,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4402 u23 23) u87 87),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1360,Z5244,Z1360,Z1360⟩,⟨(R u45 Z2309 45),(R Z6130 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7215,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4904 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1636 30),Z5507,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R Z7379 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z920 84),Z5015,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1885,Z5616,Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z6775 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3735,Z7667,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7674,(R u1 Z4 1)⟩,⟨(R u84 Z925 84),Z5023,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1890,Z5622,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6786,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4120,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1140,(R Z5137 u78 78),Z1140,Z1140⟩,⟨Z2178,Z5797,Z2178,Z2178⟩,⟨(R Z2890 u128 128),(R Z6972 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u72 Z399 72),(R (R Z4407 u23 23) u87 87),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1382,Z5253,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3119 45),Z7232,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z592,(R Z4911 u78 78),Z592,Z592⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5514 u23 23) u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2525 49),(R Z6454 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R Z7388 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z7748 u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),Z5055,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1996,Z5665,Z1996,Z1996⟩,⟨Z2773,Z6856,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),(R Z4176 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u72 Z1241 72),(R (R Z5168 u78 78) u102 102),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2228 107),Z5870,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2971 u62 62),Z7022,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z455,Z4480,Z455,Z455⟩,⟨Z1417,Z5298,Z1417,Z1417⟩,⟨(R u45 Z2338 45),Z6220,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3262 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4932,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1755,(R (R (R Z5543 u23 23) u87 87) u102 102),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3555,Z7431,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R (R Z7826 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),(R (R Z5094 u78 78) u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2050,Z5695,Z2050,Z2050⟩,⟨Z2821,Z6906,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4316 u23 23) u87 87),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1293 93),(R (R Z5208 u23 23) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2245 43),Z6032,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),(R (R Z7081 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z501,Z4566,Z501,Z501⟩,⟨(R u30 Z1530 30),Z5431,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3373,(R Z7321 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z774,(R (R (R Z4971 u23 23) u87 87) u102 102),Z774,Z774⟩,⟨(R u107 Z1819 107),(R (R Z5566 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3620,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4065 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1106 30),(R Z5117 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2092,Z5768,Z2092,Z2092⟩,⟨Z2852,Z6939,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4381 u23 23) u87 87),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u30 Z1326 30),(R (R Z5228 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2277 107),Z6086,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3067,(R (R Z7178 u16 16) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z545 107),(R Z4624 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1605,(R Z5483 u102 102),Z1605,Z1605⟩,⟨(R u113 Z2508 113),Z6376,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R (R Z7343 u16 16) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,Z5593,Z1858,Z1858⟩,⟨Z2665,Z6725,Z2665,Z2665⟩,⟨Z3683,Z7619,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R (R Z7681 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z936,(R Z5031 u102 102),Z936,Z936⟩,⟨(R u109 Z1930 109),Z5632,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z6811,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R Z1146 u94 94),(R Z5151 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2204,Z5807,Z2204,Z2204⟩,⟨(R u49 Z2902 49),Z6978,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z403 72),(R (R Z4411 u23 23) u87 87),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1397,(R Z5269 u102 102),Z1397,Z1397⟩,⟨(R u109 Z2319 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z7246,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4915 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1678,(R (R Z5518 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2529 49),Z6472,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u1 Z36 1)⟩,⟨(R u84 Z1028 84),(R Z5063 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2017,Z5669,Z2017,Z2017⟩,⟨Z2787,Z6871,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R Z5173 u78 78),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u107 Z2233 107),Z5980,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2982,Z7027,Z2982,Z2982⟩⟩,⟨⟨Z471,Z4496,Z471,Z471⟩,⟨Z1425,Z5311,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6232 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,(R (R Z7297 u16 16) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4952 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1778 u102 102),(R (R Z5547 u23 23) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2578 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3572,(R (R Z7443 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7836 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2055,Z5704,Z2055,Z2055⟩,⟨(R Z2835 u87 87),(R Z6918 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z315,Z4348,Z315,Z315⟩,⟨Z1310,(R Z5214 u102 102),Z1310,Z1310⟩,⟨(R u43 Z2249 43),(R Z6040 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),Z7113,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4572,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R Z1540 u29 29) 30),Z5440,(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R Z2484 u128 128),Z6302,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3388,(R Z7327 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z809,(R (R Z4975 u23 23) u87 87),Z809,Z809⟩,⟨Z1833,(R (R Z5573 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2633,Z6696,Z2633,Z2633⟩,⟨Z3642,(R Z7568 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R Z5122 u78 78),Z1111,Z1111⟩,⟨(R Z2096 u102 102),Z5773,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2864 u64 64),Z6943,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z4387 u23 23) u87 87),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1353,(R (R Z5232 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3076,(R Z7185 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z556 107),Z4676,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1614 93),Z5495,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R (R Z7357 u16 16) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,Z5608,Z1873,Z1873⟩,⟨(R u84 Z2670 84),Z6736,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3708,(R (R Z7629 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7687 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z960 u20 20),Z5043,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1955,Z5639,Z1955,Z1955⟩,⟨Z2750,Z6822,Z2750,Z2750⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z4151 u78 78),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R Z5157 u78 78) u102 102),(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨(R u43 Z2214 43),(R Z5819 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),(R Z6994 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4432,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),Z5274,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),Z6178,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4920 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5524 u23 23) u87 87) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3524,Z7411,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,Z7797,(R u1 Z40 1)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z5067 u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2032,Z5676,Z2032,Z2032⟩,⟨Z2793,Z6887,Z2793,Z2793⟩⟩,⟨⟨Z244,(R (R Z4199 u23 23) u87 87),Z244,Z244⟩,⟨(R Z1276 u29 29),(R Z5178 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2237 107),Z6008,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2987,(R (R Z7035 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z478,Z4512,Z478,Z478⟩,⟨(R u93 Z1503 93),(R (R Z5422 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6249 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,(R Z7303 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),Z4961,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1782 u102 102),(R (R Z5554 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3601,Z7475,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z87,Z3884,(R (R Z7845 u64 64) u128 128),Z87⟩,⟨(R u30 Z1097 30),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2063,Z5756,Z2063,Z2063⟩,⟨(R Z2839 u87 87),(R Z6925 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4369 u23 23) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1317,Z5218,Z1317,Z1317⟩,⟨(R u107 Z2269 107),Z6054,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3037 107),Z7155,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4588,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1578,Z5449,Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z6326,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3417,(R Z7332 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u72 Z820 72),Z4981,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1841,(R (R Z5578 u23 23) u87 87),Z1841,Z1841⟩,⟨(R Z2651 u20 20),(R (R Z6710 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3653,Z7574,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z156,Z4084,Z156,Z156⟩,⟨(R u30 Z1115 30),(R Z5128 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5778,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R Z6961 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4398 u23 23) u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1357 u92 92),(R Z5239 u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3092,(R Z7192 u92 92),Z3092,Z3092⟩⟩,⟨⟨Z573,Z4696,Z573,Z573⟩,⟨(R u30 Z1626 30),Z5502,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2516 113),Z6404,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,(R Z7372 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R Z906 u20 20),Z5012,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1882,Z5612,Z1882,Z1882⟩,⟨(R u84 Z2674 84),(R Z6766 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3716,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7741 u92 92),(R u65 Z27 65)⟩,⟨Z982,Z5048,Z982,Z982⟩,⟨Z1964,Z5646,Z1964,Z1964⟩,⟨(R u126 Z2762 126),(R (R Z6828 u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4161 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5164 u78 78),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u43 Z2224 43),Z5853,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2960,(R (R Z7015 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z434 65),Z4465,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),(R Z5286 u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2331 45),Z6206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,Z7280,Z3237,Z3237⟩⟩,⟨⟨(R u45 Z631 45),Z4925,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,(R (R Z5528 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R Z6540 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3548,(R (R Z7422 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R (R Z7807 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z5072 u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2046,(R Z5686 u102 102),Z2046,Z2046⟩,⟨Z2815,(R Z6901 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z266,Z4252,Z266,Z266⟩,⟨Z1284,(R Z5184 u78 78),Z1284,Z1284⟩,⟨(R u107 Z2241 107),Z6020,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z2991 126),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z489,(R Z4560 u102 102),Z489,Z489⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R Z5426 u23 23) u87 87),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨Z2435,(R Z6270 u16 16),Z2435,Z2435⟩,⟨Z3352,(R Z7308 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z756,(R (R Z4966 u23 23) u87 87),Z756,Z756⟩,⟨(R u43 Z1793 43),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2605 113),Z6674,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R (R Z7487 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3970,(R (R Z7852 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1102,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1102,Z1102⟩,⟨(R u72 Z2082 72),(R Z5762 u102 102),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2844,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4373 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1321,(R (R Z5223 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u107 Z2273 107),Z6074,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3045 107),(R (R Z7166 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4604,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1599 93),(R Z5473 u102 102),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2498 49),Z6340,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3436,(R Z7338 u16 16),Z3436,Z3436⟩⟩,⟨⟨(R Z826 u78 78),Z4986,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1849,(R (R Z5585 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u84 Z2661 84),Z6718,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3672,Z7612,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4103,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,(R Z5132 u78 78),Z1127,Z1127⟩,⟨Z2155,Z5787,Z2155,Z2155⟩,⟨Z2882,Z6967,Z2882,Z2882⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4403 u23 23) u87 87),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1361,Z5246,Z1361,Z1361⟩,⟨(R u45 Z2310 45),(R Z6132 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3102 u92 92),Z7221,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4906 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5509 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u84 Z921 84),Z5016,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1886,Z5618,Z1886,Z1886⟩,⟨(R u49 Z2692 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3737,Z7668,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7676,(R u1 Z5 1)⟩,⟨Z926,Z5024,Z926,Z926⟩,⟨(R u45 Z1892 45),Z5624,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6790,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4121 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1142 u94 94),(R Z5148 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2201,Z5798,Z2201,Z2201⟩,⟨(R Z2891 u128 128),Z6975,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z4408 u23 23) u87 87),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1383,Z5255,Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6152,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 Z3201 126),Z7234,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R Z4912 u78 78),Z602,Z602⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5515 u23 23) u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2526 49),(R Z6456 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,(R Z7389 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2006,Z5666,Z2006,Z2006⟩,⟨(R u126 Z2775 126),Z6857,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4180 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1243 72),(R (R Z5169 u78 78) u102 102),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2229 107),Z5962,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2973 126),Z7023,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z459,(R Z4484 u102 102),Z459,Z459⟩,⟨Z1419,Z5300,Z1419,Z1419⟩,⟨(R u109 Z2356 109),Z6222,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3263 u125 125),(R Z7294 u16 16),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4933,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,(R (R Z5544 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3557,(R (R Z7433 u64 64) u128 128),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R (R Z7829 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1067 u29 29),(R Z5096 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2051,Z5697,Z2051,Z2051⟩,⟨Z2827,Z6913,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z285 72),Z4320,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1304,Z5209,Z1304,Z1304⟩,⟨(R u43 Z2246 43),Z6034,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),Z7107,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z505,Z4567,Z505,Z505⟩,⟨(R u30 Z1531 30),Z5437,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3375,(R (R Z7322 u16 16) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z775,(R (R Z4972 u23 23) u87 87),Z775,Z775⟩,⟨(R u107 Z1827 107),(R (R Z5567 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,(R (R Z7563 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4067 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R Z5118 u78 78),Z1107,Z1107⟩,⟨(R u72 Z2093 72),Z5769,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2853,Z6940,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4382 u23 23) u87 87),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1341,(R (R Z5229 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u107 Z2278 107),Z6088,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3073 u64 64),(R Z7181 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4628 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,(R Z5484 u102 102),Z1608,Z1608⟩,⟨(R u113 Z2509 113),Z6380,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R Z7349 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4993,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z5594,Z1859,Z1859⟩,⟨Z2666,(R (R Z6730 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3684,(R (R Z7622 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,Z7683,(R u65 Z19 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z5035 u102 102),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1931 109),Z5633,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2731 u125 125),Z6812,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4140 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1147 u94 94),(R Z5152 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2206,Z5810,Z2206,Z2206⟩,⟨(R u49 Z2911 49),Z6979,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u72 Z404 72),(R (R Z4412 u23 23) u87 87),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1398,Z5270,Z1398,Z1398⟩,⟨(R u109 Z2321 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R Z7247 u64 64) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z613,(R Z4916 u78 78),Z613,Z613⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5520 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3517,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u1 Z37 1)⟩,⟨(R u84 Z1031 84),(R Z5064 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2018,Z5671,Z2018,Z2018⟩,⟨Z2789,(R (R Z6873 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z233 65),Z4196,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u72 Z1247 72),(R Z5174 u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2234 107),Z5982,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2983 126),(R (R Z7030 u64 64) u128 128),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z472,Z4500,Z472,Z472⟩,⟨Z1426,(R (R Z5418 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3324,(R Z7299 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z724,Z4953,Z724,Z724⟩,⟨(R Z1779 u102 102),(R (R Z5548 u23 23) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,(R Z7451 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R (R Z7839 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2057,(R Z5753 u102 102),Z2057,Z2057⟩,⟨(R Z2836 u87 87),(R Z6919 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z318,Z4350,Z318,Z318⟩,⟨(R u30 Z1312 30),Z5215,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2250 43),Z6042,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R (R Z7117 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4576,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),Z5445,(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,⟨(R Z2485 u128 128),Z6304,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3403,(R Z7328 u16 16),Z3403,Z3403⟩⟩,⟨⟨Z810,(R (R Z4976 u23 23) u87 87),Z810,Z810⟩,⟨Z1837,(R (R Z5574 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2639,(R (R Z6698 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3649,Z7571,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1112 30),(R Z5123 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5774,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4388 u23 23) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5234 u23 23) u87 87),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2300 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R Z7186 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4680,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,Z5498,Z1617,Z1617⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R Z7358 u16 16) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z883,Z4998,Z883,Z883⟩,⟨Z1875,(R Z5609 u102 102),Z1875,Z1875⟩,⟨Z2671,Z6745,Z2671,Z2671⟩,⟨Z3710,(R (R Z7632 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5044,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1956,Z5640,Z1956,Z1956⟩,⟨(R Z2756 u62 62),Z6823,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4152 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z5158 u78 78),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u43 Z2221 43),(R Z5828 u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2942 u125 125),(R Z6995 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u1 Z420 1),Z4448,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1408 u92 92),Z5276,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6184,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3234 u64 64),(R (R Z7271 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4922,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5525 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,Z7798,(R u1 Z41 1)⟩,⟨(R u84 Z1038 84),(R Z5068 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,⟨Z2795,Z6889,Z2795,Z2795⟩⟩,⟨⟨Z247,(R (R Z4200 u23 23) u87 87),Z247,Z247⟩,⟨Z1278,(R Z5179 u78 78),Z1278,Z1278⟩,⟨(R u107 Z2238 107),Z6012,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2988,(R (R Z7036 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z483,Z4554,Z483,Z483⟩,⟨(R u93 Z1506 93),(R (R (R Z5423 u23 23) u87 87) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6253 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3337,(R Z7304 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z749 u16 16),Z4962,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,(R (R Z5556 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3602,Z7476,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R Z7847 u64 64) u128 128),Z88⟩,⟨Z1098,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1098,Z1098⟩,⟨Z2066,Z5757,Z2066,Z2066⟩,⟨Z2840,(R Z6926 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4370 u23 23) u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u30 Z1318 30),Z5219,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2270 107),Z6056,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3041 107),(R (R Z7157 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4592 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1579,Z5450,Z1579,Z1579⟩,⟨(R u49 Z2492 49),Z6328,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3432,(R (R Z7333 u16 16) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u72 Z821 72),Z4982,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1843,(R (R Z5580 u23 23) u87 87),Z1843,Z1843⟩,⟨(R Z2652 u20 20),Z6713,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3654,Z7576,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4088,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1122,(R Z5129 u78 78),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5779,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,Z6964,Z2870,Z2870⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4400 u23 23) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1358 u94 94),Z5241,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2307 45),Z6124,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3099 u128 128),Z7200,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z579,Z4708,Z579,Z579⟩,⟨(R u30 Z1627 30),Z5503,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2517 113),Z6424,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R Z907 u20 20),(R Z5013 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1883,Z5613,Z1883,Z1883⟩,⟨Z2675,(R Z6767 u16 16),Z2675,Z2675⟩,⟨Z3719,Z7660,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7742 u92 92),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),Z5050,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1965,Z5649,Z1965,Z1965⟩,⟨Z2764,(R Z6840 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),(R Z4166 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1238 84),(R (R Z5165 u78 78) u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2225 43),Z5854,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2961,Z7016,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R Z5287 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2333 45),Z6208,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4927,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1743,(R (R Z5529 u23 23) u87 87),Z1743,Z1743⟩,⟨(R u113 Z2554 113),(R Z6542 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3550,Z7428,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7819,(R u1 Z45 1)⟩,⟨Z1042,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨Z2047,Z5692,Z2047,Z2047⟩,⟨Z2816,Z6902,Z2816,Z2816⟩⟩,⟨⟨Z267,(R (R Z4313 u23 23) u87 87),Z267,Z267⟩,⟨(R u93 Z1286 93),(R Z5186 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨Z2992,Z7068,Z2992,Z2992⟩⟩,⟨⟨Z495,Z4561,Z495,Z495⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R Z5427 u23 23) u87 87),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R Z2456 u64 64),(R Z6280 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R Z7316 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z758,(R (R Z4967 u23 23) u87 87),Z758,Z758⟩,⟨Z1807,(R (R (R Z5561 u23 23) u87 87) u102 102),Z1807,Z1807⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3616,(R (R Z7488 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4050 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1103 30),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2083,(R Z5763 u102 102),Z2083,Z2083⟩,⟨Z2846,Z6932,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4374 u23 23) u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1323,(R (R Z5225 u23 23) u87 87),Z1323,Z1323⟩,⟨(R u107 Z2274 107),Z6078,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3047,(R Z7173 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z530 43),Z4608,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1601 93),Z5474,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,(R Z7339 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4987,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5588,Z1850,Z1850⟩,⟨Z2662,Z6719,Z2662,Z2662⟩,⟨Z3675,Z7613,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4104,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1128,(R Z5133 u78 78),Z1128,Z1128⟩,⟨Z2175,(R Z5789 u102 102),Z2175,Z2175⟩,⟨Z2885,Z6969,Z2885,Z2885⟩⟩,⟨⟨(R u72 Z396 72),(R (R Z4404 u23 23) u87 87),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨(R u45 Z2311 45),Z6138,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z589,(R (R (R Z4907 u23 23) u78 78) u87 87),Z589,Z589⟩,⟨Z1659,(R (R Z5511 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3495,(R Z7383 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z922 84),Z5017,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1887,Z5619,Z1887,Z1887⟩,⟨(R u49 Z2693 49),Z6779,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3756,Z7669,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R (R Z7677 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z927,Z5028,Z927,Z927⟩,⟨(R u45 Z1898 45),(R Z5626 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z176,(R Z4132 u78 78),Z176,Z176⟩,⟨(R Z1143 u94 94),(R (R Z5149 u78 78) u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2202,Z5802,Z2202,Z2202⟩,⟨(R Z2892 u128 128),Z6976,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4409 u23 23) u87 87),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6156,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7237 u64 64) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z604,(R (R Z4913 u78 78) u102 102),Z604,Z604⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5516 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2527 49),Z6464,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3503,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R Z7754 u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z1025 84),(R Z5060 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2012,Z5667,Z2012,Z2012⟩,⟨(R u126 Z2778 126),Z6858,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4188 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z5171 u78 78) u102 102),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u107 Z2230 107),Z5964,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2978 126),Z7024,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z460,Z4492,Z460,Z460⟩,⟨Z1420,Z5304,Z1420,Z1420⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6226,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3317,(R Z7295 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4934,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1771,(R (R Z5545 u23 23) u87 87),Z1771,Z1771⟩,⟨Z2575,Z6608,Z2575,Z2575⟩,⟨Z3559,(R Z7434 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R (R Z7831 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5098 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2052,Z5698,Z2052,Z2052⟩,⟨Z2830,(R (R Z6916 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4324,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u43 Z2247 43),Z6036,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),Z7111,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z506 u78 78),Z4568,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1533 30),Z5438,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R Z2482 u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3378,(R Z7325 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z776,(R (R Z4973 u23 23) u87 87),Z776,Z776⟩,⟨(R u107 Z1828 107),(R (R Z5571 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R (R Z6688 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3635,(R (R Z7565 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4068 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1109 30),(R (R Z5119 u78 78) u102 102),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u72 Z2094 72),Z5770,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2859,Z6941,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4384 u23 23) u87 87),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1342,(R (R Z5230 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2294,Z6092,Z2294,Z2294⟩,⟨(R Z3074 u64 64),(R Z7182 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4632 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1610 93),Z5489,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4994 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,Z5595,Z1862,Z1862⟩,⟨(R u84 Z2667 84),Z6733,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3686,Z7623,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R (R Z7684 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z5037,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1939 u102 102),Z5634,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z4144 u78 78),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1201,(R Z5153 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2212 43),Z5813,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),Z6980,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z405 72),(R (R Z4420 u23 23) u87 87),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1399,Z5271,Z1399,Z1399⟩,⟨(R u109 Z2322 109),(R Z6170 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7254 u92 92),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4917 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5522 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),Z6480,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3519,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u1 Z38 1)⟩,⟨(R u84 Z1034 84),(R (R Z5065 u78 78) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2020,Z5673,Z2020,Z2020⟩,⟨Z2790,(R (R Z6880 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4197 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z5175 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2235 107),(R Z5992 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2984 126),Z7032,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z475,Z4509,Z475,Z475⟩,⟨Z1429,(R (R Z5419 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R Z7301 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),Z4954,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1780 u102 102),(R (R Z5550 u23 23) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2587 49),Z6640,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3578,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7840,(R u65 Z70 65)⟩,⟨Z1095,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨Z2060,Z5754,Z2060,Z2060⟩,⟨(R Z2837 u87 87),(R Z6920 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4352,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u30 Z1313 30),Z5216,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2251 43),Z6044,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),(R Z7129 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4585,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u30 (R Z1544 u29 29) 30) u62 62),(R Z5446 u102 102),(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R u30 (R Z1544 u29 29) 30) u62 62)⟩,⟨(R Z2486 u128 128),(R Z6310 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3405,(R Z7330 u16 16),Z3405,Z3405⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4978 u23 23) u87 87),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1838,(R (R Z5576 u23 23) u87 87),Z1838,Z1838⟩,⟨Z2645,(R (R Z6700 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3651,Z7572,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z4076,Z139,Z139⟩,⟨(R u30 Z1113 30),(R Z5124 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5775,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2866 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z389 72),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5235,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2301 45),Z6102,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z559,Z4684,Z559,Z559⟩,⟨(R Z1623 u87 87),Z5499,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2514 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R (R Z7360 u16 16) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R Z904 u20 20),Z4999,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1876,Z5610,Z1876,Z1876⟩,⟨(R u84 Z2672 84),(R (R Z6747 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3712,(R Z7633 u92 92),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7729 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u84 Z971 84),Z5046,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1959,Z5642,Z1959,Z1959⟩,⟨Z2757,Z6824,Z2757,Z2757⟩⟩,⟨⟨Z194,(R Z4156 u78 78),Z194,Z194⟩,⟨(R (R (R Z1224 u8 8) u20 20) u23 23),(R Z5159 u78 78),(R (R (R Z1224 u8 8) u20 20) u23 23),(R (R (R Z1224 u8 8) u20 20) u23 23)⟩,⟨(R u43 Z2222 43),Z5839,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z423 1),Z4452,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1409 u92 92),Z5279,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2329,Z6186,Z2329,Z2329⟩,⟨(R Z3235 u64 64),Z7272,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z618,(R (R Z4923 u23 23) u87 87),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5526 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z6508,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3546,Z7418,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7803,(R u1 Z42 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z5069 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2043,(R Z5682 u102 102),Z2043,Z2043⟩,⟨Z2801,Z6898,Z2801,Z2801⟩⟩,⟨⟨Z256,Z4230,Z256,Z256⟩,⟨(R Z1279 u29 29),(R Z5180 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2239 107),Z6014,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2989 126),Z7041,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z484,Z4556,Z484,Z484⟩,⟨(R u93 Z1509 93),(R (R Z5424 u23 23) u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6254 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3339,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z750,Z4963,Z750,Z750⟩,⟨(R u43 Z1789 43),(R (R Z5558 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3603,(R (R Z7478 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R (R Z7850 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1099,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨Z2080,Z5760,Z2080,Z2080⟩,⟨Z2841,(R Z6927 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4371 u23 23) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u30 Z1319 30),Z5221,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2271 107),(R Z6061 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),(R (R Z7162 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4596,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,Z5451,Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z6334,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3433,(R Z7335 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z822,(R Z4983 u102 102),Z822,Z822⟩,⟨Z1844,(R (R Z5581 u23 23) u87 87),Z1844,Z1844⟩,⟨Z2659,(R Z6715 u16 16),Z2659,Z2659⟩,⟨Z3656,(R (R Z7577 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4092 u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1124,(R (R Z5130 u78 78) u102 102),Z1124,Z1124⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5782,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,Z6965,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z393 72),(R (R Z4401 u23 23) u87 87),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5242,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2308 45),Z6126,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4720,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,Z5505,Z1630,Z1630⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,(R Z7377 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z908,Z5014,Z908,Z908⟩,⟨Z1884,Z5614,Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3724,(R (R Z7666 u64 64) u128 128),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R Z7744 u92 92),(R u65 Z29 65)⟩,⟨(R u84 Z1016 84),Z5051,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1967,Z5663,Z1967,Z1967⟩,⟨(R u126 Z2769 126),(R Z6842 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4168 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),(R (R Z5166 u78 78) u102 102),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u107 Z2226 107),Z5856,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2962,Z7018,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z440 65),Z4474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5292,Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4929 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1744,(R (R Z5531 u23 23) u87 87),Z1744,Z1744⟩,⟨(R u113 Z2555 113),(R Z6562 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3551,Z7429,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7820,(R u65 Z62 65)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5090 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2048,Z5693,Z2048,Z2048⟩,⟨Z2818,Z6904,Z2818,Z2818⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4314 u23 23) u87 87),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5189 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2243 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2996,Z7075,Z2996,Z2996⟩⟩,⟨⟨Z499,Z4563,Z499,Z499⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R Z5428 u23 23) u87 87),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R Z2457 u16 16),(R Z6284 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z772,(R (R Z4969 u23 23) u87 87),Z772,Z772⟩,⟨(R u107 Z1815 107),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6678,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3618,Z7489,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4052 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1104 30),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u72 Z2084 72),(R Z5764 u102 102),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2847,Z6933,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4375 u23 23) u87 87),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u30 Z1324 30),(R (R Z5226 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2275 107),Z6080,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3052,(R Z7175 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z531 43),Z4618,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1602 93),Z5476,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,(R Z7340 u16 16),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4988,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z5589,Z1853,Z1853⟩,⟨(R u84 Z2663 84),(R Z6721 u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3680,(R (R Z7617 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4108,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1131,(R Z5134 u78 78),Z1131,Z1131⟩,⟨Z2176,(R Z5791 u102 102),Z2176,Z2176⟩,⟨(R Z2888 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z397 72),(R (R Z4405 u23 23) u87 87),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1365,(R Z5250 u102 102),Z1365,Z1365⟩,⟨(R u45 Z2312 45),Z6140,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7227,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4908 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5512 u23 23) u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,(R Z7384 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z923 84),Z5018,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1888,Z5620,Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z6780,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3758,(R (R Z7672 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29763 ok29763)
