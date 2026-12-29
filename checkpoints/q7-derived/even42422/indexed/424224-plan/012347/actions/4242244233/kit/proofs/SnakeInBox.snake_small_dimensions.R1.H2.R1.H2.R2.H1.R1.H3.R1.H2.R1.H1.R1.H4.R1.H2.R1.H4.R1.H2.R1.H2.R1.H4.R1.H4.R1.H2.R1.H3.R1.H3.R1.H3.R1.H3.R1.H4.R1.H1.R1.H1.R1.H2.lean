import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28606 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202023) (lf 9023586199198828) (lf 3589)) (node (lf 12392634598532) (lf 6767788291024912) (lf 12392634598532) (lf 12392634598532)) (node (lf 17062723131) (lf 7473266470984750) (lf 17062723131) (lf 17062723131)) (node (lf 28625477) (lf 17611010111500) (lf 28625477) (lf 28625477))) (node (node (lf 27015844487) (lf 207763) (lf 27015844487) (lf 27015844487)) (node (lf 14645746213) (lf 14179318126616) (lf 14645746213) (lf 14645746213)) (node (lf 30791801541) (lf 14595961956428) (lf 30791801541) (lf 30791801541)) (node (lf 34019330733) (lf 13076581087252) (lf 34019330733) (lf 34019330733))) (node (node (lf 7258857692533894) (lf 26213891096) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 90673) (lf 14177439076382) (lf 90673) (lf 90673)) (node (lf 6020685853485732934) (lf 16795923703876) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34021427893) (lf 6204154091426854) (lf 34021427893) (lf 34021427893))) (node (node (lf 8139287) (lf 34143831678) (lf 8139287) (lf 8139287)) (node (lf 32930876053) (lf 14593515615272) (lf 32930876053) (lf 32930876053)) (node (lf 16934037458070) (lf 8390116636153864) (lf 16934037458070) (lf 16934037458070)) (node (lf 6886012573489609790) (lf 15966568216624) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 99975) (lf 202035) (lf 99975) (lf 99975)) (node (lf 15829951136902) (lf 8879262948946960) (lf 15829951136902) (lf 15829951136902)) (node (lf 5730834862954798110) (lf 8950048842350644) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 118375) (lf 9023985631160332) (lf 118375) (lf 118375))) (node (node (lf 44906123) (lf 211321) (lf 44906123) (lf 44906123)) (node (lf 8315629705185420) (lf 13218315528216) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 27030030985) (lf 16795907975176) (lf 27030030985) (lf 27030030985)) (node (lf 34288291535) (lf 9023986704902164) (lf 34288291535) (lf 34288291535))) (node (node (lf 4463113) (lf 13425303909406) (lf 4463113) (lf 4463113)) (node (lf 12866065) (lf 7471477617092638) (lf 12866065) (lf 12866065)) (node (lf 10892384785) (lf 8313288260590600) (lf 10892384785) (lf 10892384785)) (node (lf 66973367) (lf 8386959566732326) (lf 66973367) (lf 66973367))) (node (node (lf 49102491) (lf 13213483675664) (lf 49102491) (lf 49102491)) (node (lf 64843431) (lf 17482160576552) (lf 64843431) (lf 64843431)) (node (lf 128723) (lf 6906326220285964) (lf 128723) (lf 128723)) (node (lf 66175) (lf 16379155085362) (lf 66175) (lf 66175)))) (node (node (node (lf 18106885) (lf 203071) (lf 18106885) (lf 18106885)) (node (lf 5372023466279846922) (lf 8881049655355408) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34275686063) (lf 14183103503414) (lf 34275686063) (lf 34275686063)) (node (lf 53801) (lf 14312731080718) (lf 53801) (lf 53801))) (node (node (lf 14038137640068) (lf 210303) (lf 14038137640068) (lf 14038137640068)) (node (lf 8468059663) (lf 26892334104) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701663880) (lf 15971277393940) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33873489) (lf 12116655366180) (lf 33873489) (lf 33873489))) (node (node (lf 28089588361) (lf 12805219316782) (lf 28089588361) (lf 28089588361)) (node (lf 5516420955041973266) (lf 14595414075422) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 124627) (lf 8174200038640648) (lf 124627) (lf 124627)) (node (lf 66451179) (lf 8315629286219818) (lf 66451179) (lf 66451179))) (node (node (lf 25543128214) (lf 7469963909544976) (lf 25543128214) (lf 25543128214)) (node (lf 5660817756472759322) (lf 17481635789868) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 110800) (lf 9018488072980492) (lf 110800) (lf 110800)) (node (lf 206083) (lf 16383181627452) (lf 206083) (lf 206083)))) (node (node (node (lf 39654023) (lf 210255) (lf 39654023) (lf 39654023)) (node (lf 8200149547) (lf 23097004056) (lf 8200149547) (lf 8200149547)) (node (lf 67470015) (lf 8950874281383994) (lf 67470015) (lf 67470015)) (node (lf 62772939) (lf 9018489146722324) (lf 62772939) (lf 62772939))) (node (node (lf 4866635143709728262) (lf 12528860032016) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 25681548967) (lf 14595931543576) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283113484) (lf 16246161070122) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 30729779) (lf 16239836559396) (lf 30729779) (lf 30729779))) (node (node (lf 7400970914441363) (lf 17343529416762) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15717393957) (lf 14591904996392) (lf 15717393957) (lf 15717393957)) (node (lf 45591) (lf 14311925774344) (lf 45591) (lf 45591)) (node (lf 6849983639568037948) (lf 8386960103603242) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 84643) (lf 6767238535206928) (lf 84643) (lf 84643)) (node (lf 16793237045) (lf 8949360842271790) (lf 16793237045) (lf 16793237045)) (node (lf 120551) (lf 6697144131543052) (lf 120551) (lf 120551)) (node (lf 218393) (lf 9023992342046782) (lf 218393) (lf 218393))))) (node (node (node (node (lf 9735) (lf 197931) (lf 9735) (lf 9735)) (node (lf 8034429470852228) (lf 7471475738044432) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17062723119) (lf 8954171205679150) (lf 17062723119) (lf 17062723119)) (node (lf 26511909) (lf 8316999649232908) (lf 26511909) (lf 26511909))) (node (node (lf 26879528068) (lf 209251) (lf 26879528068) (lf 26879528068)) (node (lf 23801976485) (lf 12392873352216) (lf 23801976485) (lf 23801976485)) (node (lf 8036082504795268) (lf 17345009481806) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 17349179197612) (lf 16787446986772) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 7259959083209862) (lf 25812566040) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8737021481) (lf 13767022237726) (lf 8737021481) (lf 8737021481)) (node (lf 28105873039) (lf 17624163474515) (lf 28105873039) (lf 28105873039)) (node (lf 17350255036596) (lf 8174478943081510) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 48049811) (lf 17345008171086) (lf 48049811) (lf 48049811)) (node (lf 10911423350197270) (lf 14044563013672) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 45593) (lf 5780013988191244) (lf 45593) (lf 45593)) (node (lf 34560929471) (lf 17615841949744) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 83603) (lf 210231) (lf 83603) (lf 83603)) (node (lf 14103629349) (lf 7261194137665552) (lf 14103629349) (lf 14103629349)) (node (lf 25954186911) (lf 7262023603230772) (lf 25954186911) (lf 25954186911)) (node (lf 62771943) (lf 11289068849166) (lf 62771943) (lf 62771943))) (node (node (lf 20193805) (lf 217465) (lf 20193805) (lf 20193805)) (node (lf 89647) (lf 14592710305816) (lf 89647) (lf 89647)) (node (lf 31327621829) (lf 14523468636172) (lf 31327621829) (lf 31327621829)) (node (lf 17486886587598) (lf 8174203796737060) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 21242381) (lf 14044987168798) (lf 21242381) (lf 21242381)) (node (lf 23802501777) (lf 7471615056047134) (lf 23802501777) (lf 23802501777)) (node (lf 28105874065) (lf 5851894024521736) (lf 28105874065) (lf 28105874065)) (node (lf 13238135866576984) (lf 8388196517322790) (lf 13238135866576984) (lf 13238135866576984))) (node (node (lf 13845) (lf 14587878453264) (lf 13845) (lf 13845)) (node (lf 50425012) (lf 17483234322472) (lf 50425012) (lf 50425012)) (node (lf 128667) (lf 8595176093132812) (lf 128667) (lf 128667)) (node (lf 33880641) (lf 8601228507404338) (lf 33880641) (lf 33880641)))) (node (node (node (lf 51712645) (lf 215361) (lf 51712645) (lf 51712645)) (node (lf 31587130027) (lf 11840967949336) (lf 31587130027) (lf 31587130027)) (node (lf 34275683999) (lf 8950873744513078) (lf 34275683999) (lf 34275683999)) (node (lf 31333140680) (lf 8317824551395342) (lf 31333140680) (lf 31333140680))) (node (node (lf 14041896524420) (lf 217471) (lf 14041896524420) (lf 14041896524420)) (node (lf 14910508559) (lf 17479744648216) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 14523474927652) (lf 54368971) (lf 54368971)) (node (lf 28627537) (lf 8174890991509540) (lf 28627537) (lf 28627537))) (node (node (lf 14313150027912) (lf 17480965225518) (lf 14313150027912) (lf 14313150027912)) (node (lf 25146779283) (lf 8950870523287582) (lf 25146779283) (lf 25146779283)) (node (lf 15725791765) (lf 11700580406280) (lf 15725791765) (lf 15725791765)) (node (lf 66975419) (lf 8175029235770410) (lf 66975419) (lf 66975419))) (node (node (lf 15897) (lf 11976528384016) (lf 15897) (lf 15897)) (node (lf 25145726619) (lf 8950872402335788) (lf 25145726619) (lf 25145726619)) (node (lf 52837) (lf 6204150601765900) (lf 52837) (lf 52837)) (node (lf 198921) (lf 16798721298492) (lf 198921) (lf 198921)))) (node (node (node (lf 43851399) (lf 211285) (lf 43851399) (lf 43851399)) (node (lf 6051088909) (lf 24979722264) (lf 6051088909) (lf 6051088909)) (node (lf 35395) (lf 8954172816291898) (lf 35395) (lf 35395)) (node (lf 8812479994762410) (lf 11702191019028) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23526186631) (lf 13213484482576) (lf 23526186631) (lf 23526186631)) (node (lf 32128196267) (lf 17344989535256) (lf 32128196267) (lf 32128196267)) (node (lf 31863445133) (lf 14526162438192) (lf 31863445133) (lf 31863445133)) (node (lf 65922739) (lf 8316590553594916) (lf 65922739) (lf 65922739))) (node (node (lf 22295061) (lf 26894762048) (lf 22295061) (lf 22295061)) (node (lf 15719492117) (lf 13218315528232) (lf 15719492117) (lf 15719492117)) (node (lf 36375) (lf 17610473240584) (lf 36375) (lf 36375)) (node (lf 34560407277) (lf 8389846321647658) (lf 34560407277) (lf 34560407277))) (node (node (lf 84517) (lf 8878300876265488) (lf 84517) (lf 84517)) (node (lf 17070645) (lf 13769710796846) (lf 17070645) (lf 17070645)) (node (lf 124651) (lf 8315625259687948) (lf 124651) (lf 124651)) (node (lf 220445) (lf 8319482677219408) (lf 220445) (lf 220445))))) (node (node (node (node (lf 69253) (lf 207147) (lf 69253) (lf 69253)) (node (lf 5299825684777029154) (lf 6767925729979408) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062196791) (lf 7190417907938356) (lf 17062196791) (lf 17062196791)) (node (lf 61196965) (lf 8388193027661836) (lf 61196965) (lf 61196965))) (node (node (lf 11278859) (lf 205711) (lf 11278859) (lf 11278859)) (node (lf 31855040165) (lf 26889182232) (lf 31855040165) (lf 31855040165)) (node (lf 11477125175215110) (lf 17488622451836) (lf 11477125175215110) (lf 11477125175215110)) (node (lf 17349177612460) (lf 8388194101403668) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 6581132813) (lf 27700010008) (lf 6581132813) (lf 6581132813)) (node (lf 17064495) (lf 6345165384997918) (lf 17064495) (lf 17064495)) (node (lf 32132402831) (lf 6202088480577544) (lf 32132402831) (lf 32132402831)) (node (lf 17350251358388) (lf 13078997006374) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 6564361) (lf 17488621141116) (lf 6564361) (lf 6564361)) (node (lf 10915272581729302) (lf 17480549957672) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 47691) (lf 8172551308057612) (lf 47691) (lf 47691)) (node (lf 17626477227198) (lf 8317004481071152) (lf 17626477227198) (lf 17626477227198)))) (node (node (node (lf 3412485) (lf 220471) (lf 3412485) (lf 3412485)) (node (lf 6587435529) (lf 14045654587408) (lf 6587435529) (lf 6587435529)) (node (lf 34276212407) (lf 8881054487193652) (lf 34276212407) (lf 34276212407)) (node (lf 62770887) (lf 8314938333350926) (lf 62770887) (lf 62770887))) (node (node (lf 23257750155) (lf 201607) (lf 23257750155) (lf 23257750155)) (node (lf 8468586023) (lf 13218583964696) (lf 8468586023) (lf 8468586023)) (node (lf 31329723081) (lf 14519711049742) (lf 31329723081) (lf 31329723081)) (node (lf 17486885526702) (lf 6274522567693348) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 21258769) (lf 17343522076702) (lf 21258769) (lf 21258769)) (node (lf 23802239120) (lf 13768901293086) (lf 23802239120) (lf 23802239120)) (node (lf 54893257) (lf 7329637663262728) (lf 54893257) (lf 54893257)) (node (lf 25855734108248) (lf 9023164487094310) (lf 25855734108248) (lf 25855734108248))) (node (node (lf 31253) (lf 6062589015505936) (lf 31253) (lf 31253)) (node (lf 98484) (lf 8878854390179884) (lf 98484) (lf 98484)) (node (lf 32815693) (lf 6274107029604364) (lf 32815693) (lf 32815693)) (node (lf 34560932545) (lf 16380765699132) (lf 34560932545) (lf 34560932545)))) (node (node (node (lf 43330181) (lf 200005) (lf 43330181) (lf 43330181)) (node (lf 31590276779) (lf 12803044293656) (lf 31590276779) (lf 31590276779)) (node (lf 98881) (lf 13769713942586) (lf 98881) (lf 98881)) (node (lf 29153899) (lf 8389842563551246) (lf 29153899) (lf 29153899))) (node (node (lf 10615529999) (lf 19344928784) (lf 10615529999) (lf 10615529999)) (node (lf 23802500751) (lf 14594320924696) (lf 23802500751) (lf 23802500751)) (node (lf 8247326714725514) (lf 16795915839526) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33870417) (lf 9019315927932964) (lf 33870417) (lf 33870417))) (node (node (lf 14317311563912) (lf 17341510121524) (lf 14317311563912) (lf 14317311563912)) (node (lf 8527149196461202) (lf 26888656936) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32939281045) (lf 9018899852973064) (lf 32939281045) (lf 32939281045)) (node (lf 129661) (lf 14316489177130) (lf 129661) (lf 129661))) (node (node (lf 17055257) (lf 13213483683856) (lf 17055257) (lf 17055257)) (node (lf 17205419664538) (lf 6767792317556782) (lf 17205419664538) (lf 17205419664538)) (node (lf 54887) (lf 6907838048785420) (lf 54887) (lf 54887)) (node (lf 208137) (lf 17623895038012) (lf 208137) (lf 208137)))) (node (node (node (lf 70153) (lf 221525) (lf 70153) (lf 70153)) (node (lf 14641550861) (lf 28476198936) (lf 14641550861) (lf 14641550861)) (node (lf 104131) (lf 17344202078272) (lf 104131) (lf 104131)) (node (lf 32823853) (lf 6697145205284884) (lf 32823853) (lf 32823853))) (node (node (lf 27829019279) (lf 14044983498768) (lf 27829019279) (lf 27829019279)) (node (lf 32123997839) (lf 17488603052056) (lf 32123997839) (lf 32123997839)) (node (lf 31863442061) (lf 28369779772) (lf 31863442061) (lf 31863442061)) (node (lf 32827989) (lf 9021514951204900) (lf 32827989) (lf 32827989))) (node (node (lf 28635900563) (lf 14594751899712) (lf 28635900563) (lf 28635900563)) (node (lf 47539877) (lf 17478939338792) (lf 47539877) (lf 47539877)) (node (lf 111303) (lf 8177086256685064) (lf 111303) (lf 111303)) (node (lf 34426189036) (lf 8601227433662506) (lf 34426189036) (lf 34426189036))) (node (node (lf 5262036981152760836) (lf 6556269740055568) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16793233965) (lf 14045662451758) (lf 16793233965) (lf 16793233965)) (node (lf 124579) (lf 12250873095180) (lf 124579) (lf 124579)) (node (lf 198949) (lf 9023445002147920) (lf 198949) (lf 198949))))) (node (node (node (node (lf 99973) (lf 201009) (lf 99973) (lf 99973)) (node (lf 31050256007) (lf 6768200607888400) (lf 31050256007) (lf 31050256007)) (node (lf 8470158879) (lf 7190830224801844) (lf 8470158879) (lf 8470158879)) (node (lf 64342725) (lf 9023160997433356) (lf 64342725) (lf 64342725))) (node (node (lf 44898955) (lf 218023) (lf 44898955) (lf 44898955)) (node (lf 31856089741) (lf 17340694551576) (lf 31856089741) (lf 31856089741)) (node (lf 60661447) (lf 8954176305952852) (lf 60661447) (lf 60661447)) (node (lf 29138479) (lf 8390118246766612) (lf 29138479) (lf 29138479))) (node (node (lf 10876100105) (lf 34134096920) (lf 10876100105) (lf 10876100105)) (node (lf 8737020433) (lf 8948808938970142) (lf 8737020433) (lf 8737020433)) (node (lf 16383207115918) (lf 9016838268655624) (lf 16383207115918) (lf 16383207115918)) (node (lf 33353271) (lf 16240104994854) (lf 33353271) (lf 33353271))) (node (node (lf 30235) (lf 11976528375824) (lf 30235) (lf 30235)) (node (lf 64843443) (lf 33875359784) (lf 64843443) (lf 64843443)) (node (lf 38427) (lf 5850795049756684) (lf 38427) (lf 38427)) (node (lf 131713) (lf 8601228238968880) (lf 131713) (lf 131713)))) (node (node (node (lf 9705989) (lf 220475) (lf 9705989) (lf 9705989)) (node (lf 87595) (lf 8880499899537424) (lf 87595) (lf 87595)) (node (lf 25684700847) (lf 8949636793922614) (lf 25684700847) (lf 25684700847)) (node (lf 8671741968485542) (lf 12113702576142) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27552717445) (lf 215421) (lf 27552717445) (lf 27552717445)) (node (lf 14911036943) (lf 14592978742296) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701663940) (lf 14522665423892) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29153841) (lf 8174478674646052) (lf 29153841) (lf 29153841))) (node (node (lf 23794622089) (lf 52528680) (lf 23794622089) (lf 23794622089)) (node (lf 91699) (lf 7190827272011806) (lf 91699) (lf 91699)) (node (lf 43603) (lf 9018487536109576) (lf 43603) (lf 43603)) (node (lf 32831035) (lf 6697148158074922) (lf 32831035) (lf 32831035))) (node (node (lf 16530959) (lf 6555170228419600) (lf 16530959) (lf 16530959)) (node (lf 8202774059) (lf 14045661927468) (lf 8202774059) (lf 8202774059)) (node (lf 65119) (lf 8174063136557068) (lf 65119) (lf 65119)) (node (lf 199555) (lf 16244131530812) (lf 199555) (lf 199555)))) (node (node (node (lf 3936775) (lf 209223) (lf 3936775) (lf 3936775)) (node (lf 8245948021818506) (lf 14177439071256) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 17070641) (lf 14595421415482) (lf 17070641) (lf 17070641)) (node (lf 65919723) (lf 6203739358644244) (lf 65919723) (lf 65919723))) (node (node (lf 4865508142411944966) (lf 21915258896) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32124526247) (lf 27701320728) (lf 32124526247) (lf 32124526247)) (node (lf 14651005453) (lf 14525355555882) (lf 14651005453) (lf 14651005453)) (node (lf 12955422593949744) (lf 13078728570916) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 40708755) (lf 17480967322678) (lf 40708755) (lf 40708755)) (node (lf 8201201189) (lf 13217510218792) (lf 8201201189) (lf 8201201189)) (node (lf 8599858840176788) (lf 8315624722817032) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16807942717) (lf 16790399776810) (lf 16807942717) (lf 16807942717))) (node (node (lf 18979) (lf 17336668016656) (lf 18979) (lf 18979)) (node (lf 17070651) (lf 13768368614446) (lf 17070651) (lf 17070651)) (node (lf 120549) (lf 8385581687526412) (lf 120549) (lf 120549)) (node (lf 197903) (lf 8388199738548286) (lf 197903) (lf 197903)))) (node (node (node (lf 9290325648739332) (lf 221527) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 8200149517) (lf 12530044393496) (lf 8200149517) (lf 8200149517)) (node (lf 5840189336935760900) (lf 8951012525644864) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 34019333837) (lf 9019313780449300) (lf 34019333837) (lf 34019333837))) (node (node (lf 23529856647) (lf 17343518406672) (lf 23529856647) (lf 23529856647)) (node (lf 8385998717799566) (lf 12803044298782) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 16245364197516) (lf 32804497468) (lf 16245364197516) (lf 16245364197516)) (node (lf 6705727163172169780) (lf 8390120394250276) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 28501420690) (lf 17480969944128) (lf 28501420690) (lf 28501420690)) (node (lf 32930883237) (lf 17479207775272) (lf 32930883237) (lf 32930883237)) (node (lf 126675) (lf 9021511193108488) (lf 126675) (lf 126675)) (node (lf 17347436095) (lf 12255704933424) (lf 17347436095) (lf 17347436095))) (node (node (lf 5263726381305709572) (lf 7471063421180944) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 97855) (lf 7262022797924398) (lf 97855) (lf 97855)) (node (lf 30724709) (lf 15961736378380) (lf 30724709) (lf 30724709)) (node (lf 207141) (lf 9023448223373416) (lf 207141) (lf 207141)))))) (node (node (node (node (node (lf 9733) (lf 204071) (lf 9023998516062316) (lf 9733)) (node (lf 15692245060258) (lf 13768092313616) (lf 15692245060258) (lf 15692245060258)) (node (lf 8740695599) (lf 8880641365023790) (lf 8740695599) (lf 8740695599)) (node (lf 28625445) (lf 8175849842965516) (lf 28625445) (lf 28625445))) (node (node (lf 19363335300) (lf 220075) (lf 19363335300) (lf 19363335300)) (node (lf 14641547789) (lf 14591636559896) (lf 14641547789) (lf 14641547789)) (node (lf 28642216581) (lf 17344741046348) (lf 28642216581) (lf 28642216581)) (node (lf 31869737645) (lf 15962810120212) (lf 31869737645) (lf 31869737645))) (node (node (lf 7259957204161670) (lf 24201947160) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 6589012521) (lf 14589757509662) (lf 6589012521) (lf 6589012521)) (node (lf 6020121941324106766) (lf 16248990390376) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34021419701) (lf 6274522836128806) (lf 34021419701) (lf 34021419701))) (node (node (lf 14430743) (lf 14595960645708) (lf 14430743) (lf 14430743)) (node (lf 16791892478100) (lf 17342305170472) (lf 16791892478100) (lf 16791892478100)) (node (lf 111193) (lf 8601222870259720) (lf 111193) (lf 111193)) (node (lf 34560931575) (lf 16241447172144) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 75403) (lf 205107) (lf 75403) (lf 75403)) (node (lf 8104935922943110) (lf 8949631693648912) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 5733016363415919646) (lf 14045664024628) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 29151847) (lf 6202639041701902) (lf 29151847) (lf 29151847))) (node (node (lf 53302923) (lf 213369) (lf 53302923) (lf 53302923)) (node (lf 16241464267916) (lf 26890758168) (lf 16241464267916) (lf 16241464267916)) (node (lf 31327621831) (lf 14519710525452) (lf 31327621831) (lf 31327621831)) (node (lf 34288291503) (lf 6203878945082404) (lf 34288291503) (lf 34288291503))) (node (node (lf 6581131785) (lf 13216058474526) (lf 6581131785) (lf 6581131785)) (node (lf 17064465) (lf 8878852511131678) (lf 17064465) (lf 17064465)) (node (lf 21274129) (lf 10188751906824) (lf 21274129) (lf 21274129)) (node (lf 64868023) (lf 9020278269049894) (lf 64868023) (lf 64868023))) (node (node (lf 49100435) (lf 26881306640) (lf 49100435) (lf 49100435)) (node (lf 8668436843023510) (lf 14596199980072) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108187) (lf 8172963624921100) (lf 108187) (lf 108187)) (node (lf 33881665) (lf 16791473518642) (lf 33881665) (lf 33881665)))) (node (node (node (lf 37032581) (lf 209815) (lf 37032581) (lf 37032581)) (node (lf 5372024290913567754) (lf 8951418400057360) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34275686047) (lf 17344199456822) (lf 34275686047) (lf 34275686047)) (node (lf 31333140680) (lf 16236883769358) (lf 31333140680) (lf 31333140680))) (node (node (lf 7189451020506244) (lf 211867) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 14914706987) (lf 14181197181976) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701662856) (lf 16246155302932) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33873457) (lf 6697147352768548) (lf 33873457) (lf 33873457))) (node (node (lf 28097979021) (lf 12805194150958) (lf 28097979021) (lf 28097979021)) (node (lf 25146780339) (lf 17344193165342) (lf 25146780339) (lf 25146780339)) (node (lf 108179) (lf 8314937528044552) (lf 108179) (lf 108179)) (node (lf 66451131) (lf 8597104265027626) (lf 66451131) (lf 66451131))) (node (node (lf 25543128206) (lf 8877338803584016) (lf 25543128206) (lf 25543128206)) (node (lf 25684698779) (lf 7262022529488940) (lf 25684698779) (lf 25684698779)) (node (lf 131288) (lf 6203875723856908) (lf 131288) (lf 131288)) (node (lf 208131) (lf 17620136927292) (lf 208131) (lf 208131)))) (node (node (node (lf 43848327) (lf 213327) (lf 43848327) (lf 43848327)) (node (lf 6588487181) (lf 23365963800) (lf 6588487181) (lf 6588487181)) (node (lf 34544647857) (lf 7473268081597498) (lf 34544647857) (lf 34544647857)) (node (lf 62772907) (lf 6203876797598740) (lf 62772907) (lf 62772907))) (node (node (lf 21378702987) (lf 12526289710096) (lf 21378702987) (lf 21378702987)) (node (lf 23533014671) (lf 17344721098776) (lf 23533014671) (lf 23533014671)) (node (lf 5984586550283110412) (lf 16383600024618) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 64875251) (lf 16377276037156) (lf 64875251) (lf 64875251))) (node (node (lf 76309) (lf 17479754382394) (lf 76309) (lf 76309)) (node (lf 15717393941) (lf 17340694551592) (lf 15717393941) (lf 15717393941)) (node (lf 42567) (lf 15961199507464) (lf 42567) (lf 42567)) (node (lf 6849877879488034876) (lf 9020691122784298) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 85667) (lf 13767018567696) (lf 85667) (lf 85667)) (node (lf 16021037) (lf 13768905487406) (lf 16021037) (lf 16021037)) (node (lf 124647) (lf 6908250365648908) (lf 124647) (lf 124647)) (node (lf 212253) (lf 8319481066606660) (lf 212253) (lf 212253))))) (node (node (node (node (lf 9739) (lf 199979) (lf 9739) (lf 9739)) (node (lf 85543) (lf 8878850632083472) (lf 85543) (lf 85543)) (node (lf 17062723103) (lf 6767930561817652) (lf 17062723103) (lf 17062723103)) (node (lf 62247653) (lf 9020687096252428) (lf 62247653) (lf 62247653))) (node (node (lf 26881364614) (lf 199021) (lf 26881364614) (lf 26881364614)) (node (lf 23801976461) (lf 12530312829976) (lf 23801976461) (lf 23801976461)) (node (lf 8036632260609156) (lf 17482448436302) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16317982808236) (lf 17612083853332) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 74257) (lf 26222821400) (lf 74257) (lf 74257)) (node (lf 6589010449) (lf 7470927861274654) (lf 6589010449) (lf 6589010449)) (node (lf 32132931271) (lf 5005819820644360) (lf 32132931271) (lf 32132931271)) (node (lf 17350255028404) (lf 12116923801638) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 41758343) (lf 17482447125582) (lf 41758343) (lf 41758343)) (node (lf 10915272581735462) (lf 14182002491432) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 111317) (lf 5991120222297100) (lf 111317) (lf 111317)) (node (lf 34560925375) (lf 8175854674803760) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 99987) (lf 213303) (lf 99987) (lf 99987)) (node (lf 6587436553) (lf 7472300371771408) (lf 6587436553) (lf 6587436553)) (node (lf 34276212411) (lf 8880504731375668) (lf 34276212411) (lf 34276212411)) (node (lf 64869095) (lf 8314800894396430) (lf 64869095) (lf 64869095))) (node (node (lf 10346570253) (lf 219513) (lf 10346570253) (lf 10346570253)) (node (lf 6589011495) (lf 17341499861016) (lf 6589011495) (lf 6589011495)) (node (lf 28104297097) (lf 28356671500) (lf 28104297097) (lf 28104297097)) (node (lf 17486886587566) (lf 8385310030842916) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 12853769) (lf 14182426123294) (lf 12853769) (lf 12853769)) (node (lf 25950510737) (lf 8878989950086174) (lf 25950510737) (lf 25950510737)) (node (lf 54894281) (lf 5992631513925640) (lf 54894281) (lf 54894281)) (node (lf 25855734114408) (lf 9021515219640358) (lf 25855734114408) (lf 25855734114408))) (node (node (lf 13837) (lf 17336668008464) (lf 13837) (lf 13837)) (node (lf 50425012) (lf 17488603052072) (lf 50425012) (lf 50425012)) (node (lf 33609585818) (lf 9017388561344524) (lf 33609585818) (lf 33609585818)) (node (lf 33880641) (lf 13494536666172) (lf 33880641) (lf 33880641)))) (node (node (node (lf 39131781) (lf 220481) (lf 39131781) (lf 39131781)) (node (lf 25144153739) (lf 11978407427096) (lf 25144153739) (lf 25144153739)) (node (lf 34275679903) (lf 7473267544726582) (lf 34275679903) (lf 34275679903)) (node (lf 61197512) (lf 8388193296097294) (lf 61197512) (lf 61197512))) (node (node (lf 73231) (lf 219519) (lf 73231) (lf 73231)) (node (lf 14914706959) (lf 26893910040) (lf 14914706959) (lf 14914706959)) (node (lf 61709003) (lf 28362962980) (lf 61709003) (lf 61709003)) (node (lf 28627505) (lf 8315628480913444) (lf 28627505) (lf 28627505))) (node (node (lf 7330463521249416) (lf 12806024623156) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32664022707) (lf 8881051534403614) (lf 32664022707) (lf 32664022707)) (node (lf 6128983214411523140) (lf 7330049980126216) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65922747) (lf 8315766725174314) (lf 65922747) (lf 65922747))) (node (node (lf 15889) (lf 12388846817296) (lf 15889) (lf 15889)) (node (lf 33737762475) (lf 8951422158153772) (lf 33737762475) (lf 33737762475)) (node (lf 54885) (lf 6274519346467852) (lf 54885) (lf 54885)) (node (lf 200969) (lf 17623358165052) (lf 200969) (lf 200969)))) (node (node (node (lf 52240007) (lf 212309) (lf 52240007) (lf 52240007)) (node (lf 14641550885) (lf 25786601496) (lf 14641550885) (lf 14641550885)) (node (lf 36419) (lf 14045667170368) (lf 36419) (lf 36419)) (node (lf 121453) (lf 8315214016566292) (lf 121453) (lf 121453))) (node (node (lf 27821153927) (lf 13426105548816) (lf 27821153927) (lf 27821153927)) (node (lf 32123999887) (lf 17482429013016) (lf 32123999887) (lf 32123999887)) (node (lf 31864494789) (lf 16246162642992) (lf 31864494789) (lf 31864494789)) (node (lf 8813030826419378) (lf 8177090014781476) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 11422413333) (lf 14044996081728) (lf 11422413333) (lf 11422413333)) (node (lf 15717386773) (lf 26890758184) (lf 15717386773) (lf 15717386773)) (node (lf 60951) (lf 7331424369671176) (lf 60951) (lf 60951)) (node (lf 34023009005) (lf 8600952555753514) (lf 34023009005) (lf 34023009005))) (node (node (lf 7125357093) (lf 8948669620967440) (lf 7125357093) (lf 7125357093)) (node (lf 16794286645) (lf 7190829419495470) (lf 16794286645) (lf 16794286645)) (node (lf 120515) (lf 8385994004389900) (lf 120515) (lf 120515)) (node (lf 210207) (lf 8389851421921360) (lf 210207) (lf 210207))))) (node (node (node (node (lf 71301) (lf 208171) (lf 71301) (lf 71301)) (node (lf 5299825134215644166) (lf 7471613176998928) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471207455) (lf 8879267780785204) (lf 8471207455) (lf 8471207455)) (node (lf 64346853) (lf 9021511729979404) (lf 64346853) (lf 64346853))) (node (node (lf 11279883) (lf 211313) (lf 11279883) (lf 11279883)) (node (lf 31855040141) (lf 14042147085336) (lf 31855040141) (lf 31855040141)) (node (lf 54366919) (lf 8954175232211020) (lf 54366919) (lf 54366919)) (node (lf 122479) (lf 8389843368857620) (lf 122479) (lf 122479))) (node (node (lf 10876100109) (lf 28505319448) (lf 10876100109) (lf 10876100109)) (node (lf 12869137) (lf 6767377853209630) (lf 12869137) (lf 12869137)) (node (lf 16383207118022) (lf 9638996088840) (lf 16383207118022) (lf 16383207118022)) (node (lf 126583) (lf 13491315439654) (lf 126583) (lf 126583))) (node (node (lf 9857674860046344) (lf 10877012553744) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163379) (lf 27432884264) (lf 50163379) (lf 50163379)) (node (lf 63069) (lf 8313288797461516) (lf 63069) (lf 63069)) (node (lf 17626477223102) (lf 8319478382252080) (lf 17626477223102) (lf 17626477223102)))) (node (node (node (lf 5509637) (lf 210235) (lf 5509637) (lf 5509637)) (node (lf 14105727525) (lf 14595410405392) (lf 14105727525) (lf 14105727525)) (node (lf 25954180767) (lf 8954172010985524) (lf 25954180767) (lf 25954180767)) (node (lf 62770855) (lf 6204150870201358) (lf 62770855) (lf 62770855))) (node (node (lf 27552717451) (lf 211325) (lf 27552717451) (lf 27552717451)) (node (lf 6589009423) (lf 26891283480) (lf 6589009423) (lf 6589009423)) (node (lf 29180138121) (lf 14522663851022) (lf 29180138121) (lf 29180138121)) (node (lf 29153897) (lf 11704338502692) (lf 29153897) (lf 29153897))) (node (node (lf 19499129481) (lf 17480961031198) (lf 19499129481) (lf 19499129481)) (node (lf 13217941772432) (lf 7471889933956126) (lf 13217941772432) (lf 13217941772432)) (node (lf 54893201) (lf 8174062599686152) (lf 54893201) (lf 54893201)) (node (lf 25855733583960) (lf 8390120662685734) (lf 25855733583960) (lf 25855733583960))) (node (node (lf 31245) (lf 6132957760207888) (lf 31245) (lf 31245)) (node (lf 95803) (lf 13768368090156) (lf 95803) (lf 95803)) (node (lf 47693) (lf 11288800413708) (lf 47693) (lf 47693)) (node (lf 67501761) (lf 16793084132412) (lf 67501761) (lf 67501761)))) (node (node (node (lf 51718789) (lf 202053) (lf 51718789) (lf 51718789)) (node (lf 6556273527833738) (lf 13215362726936) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17071677) (lf 7261199774810170) (lf 17071677) (lf 17071677)) (node (lf 28628523) (lf 8390117441460238) (lf 28628523) (lf 28628523))) (node (node (lf 6316367371) (lf 26210218000) (lf 6316367371) (lf 6316367371)) (node (lf 32124526251) (lf 17343110479896) (lf 32124526251) (lf 32124526251)) (node (lf 105037) (lf 14523476500522) (lf 105037) (lf 105037)) (node (lf 33870385) (lf 12254094320676) (lf 33870385) (lf 33870385))) (node (node (lf 75283) (lf 17478949076020) (lf 75283) (lf 75283)) (node (lf 8527424074368146) (lf 12392873352232) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 16796599297220) (lf 12112897269768) (lf 16796599297220) (lf 16796599297220)) (node (lf 17346914925) (lf 15965762910250) (lf 17346914925) (lf 17346914925))) (node (node (lf 12817) (lf 26881314832) (lf 12817) (lf 12817)) (node (lf 17205419660442) (lf 7471479764576302) (lf 17205419660442) (lf 17205419660442)) (node (lf 58987) (lf 7330050516997132) (lf 58987) (lf 58987)) (node (lf 199949) (lf 17624163474492) (lf 199949) (lf 199949)))) (node (node (node (lf 5507387911) (lf 210263) (lf 5507387911) (lf 5507387911)) (node (lf 8200149541) (lf 33855393816) (lf 8200149541) (lf 8200149541)) (node (lf 100933) (lf 17481641032768) (lf 100933) (lf 100933)) (node (lf 28613165) (lf 8174888844025876) (lf 28613165) (lf 28613165))) (node (node (lf 23529856651) (lf 14175560042000) (lf 23529856651) (lf 23529856651)) (node (lf 32128196239) (lf 11978407432222) (lf 32128196239) (lf 32128196239)) (node (lf 16245767640260) (lf 28371355708) (lf 16245767640260) (lf 16245767640260)) (node (lf 32827957) (lf 8319476771639332) (lf 32827957) (lf 32827957))) (node (node (lf 28635900549) (lf 17343120734272) (lf 28635900549) (lf 28635900549)) (node (lf 47539861) (lf 12806265531432) (lf 47539861) (lf 47539861)) (node (lf 126681) (lf 8317823746088968) (lf 126681) (lf 126681)) (node (lf 34022746348) (lf 9023439901874218) (lf 34022746348) (lf 34022746348))) (node (node (lf 5263726381306497570) (lf 6767375974161424) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 32799285) (lf 14595418269742) (lf 32799285) (lf 32799285)) (node (lf 100003) (lf 13075507345420) (lf 100003) (lf 100003)) (node (lf 199973) (lf 9023582441102416) (lf 199973) (lf 199973))))) (node (node (node (node (lf 71303) (lf 203057) (lf 71303) (lf 71303)) (node (lf 12530342511750) (lf 13768897623056) (lf 12530342511750) (lf 12530342511750)) (node (lf 17062194735) (lf 7261198969503796) (lf 17062194735) (lf 17062194735)) (node (lf 64342693) (lf 8390117173024780) (lf 64342693) (lf 64342693))) (node (node (lf 53287563) (lf 219505) (lf 53287563) (lf 53287563)) (node (lf 31855037069) (lf 17478134029336) (lf 31855037069) (lf 31855037069)) (node (lf 54365831) (lf 14519709476872) (lf 54365831) (lf 54365831)) (node (lf 17074789935) (lf 8601224480872468) (lf 17074789935) (lf 17074789935))) (node (node (lf 12853775) (lf 34124367384) (lf 12853775) (lf 12853775)) (node (lf 17064493) (lf 6556683935967262) (lf 17064493) (lf 17064493)) (node (lf 16383071587470) (lf 6202225919532040) (lf 16383071587470) (lf 16383071587470)) (node (lf 66973427) (lf 16377544472614) (lf 66973427) (lf 66973427))) (node (node (lf 15482395) (lf 12388846809104) (lf 15482395) (lf 15482395)) (node (lf 50163367) (lf 34143796264) (lf 50163367) (lf 50163367)) (node (lf 63003) (lf 5991532539160588) (lf 63003) (lf 63003)) (node (lf 33881725) (lf 9023440707180592) (lf 33881725) (lf 33881725)))) (node (node (node (lf 18094597) (lf 198973) (lf 18094597) (lf 18094597)) (node (lf 7931189803) (lf 8950868644239376) (lf 7931189803) (lf 7931189803)) (node (lf 25684700831) (lf 13769712894006) (lf 25684700831) (lf 25684700831)) (node (lf 119401) (lf 6697144399978510) (lf 119401) (lf 119401))) (node (node (lf 27560059533) (lf 217469) (lf 27560059533) (lf 27560059533)) (node (lf 8468059687) (lf 17341768297496) (lf 8468059687) (lf 8468059687)) (node (lf 7614145052117128) (lf 14523470733332) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33873513) (lf 8315216164049956) (lf 33873513) (lf 33873513))) (node (node (lf 28089589385) (lf 34142485544) (lf 28089589385) (lf 28089589385)) (node (lf 7933291059) (lf 7261196016713758) (lf 7933291059) (lf 7933291059)) (node (lf 42563) (lf 6203875186985992) (lf 42563) (lf 42563)) (node (lf 33355323) (lf 6908254392180778) (lf 33355323) (lf 33355323))) (node (node (lf 5155429569463331854) (lf 6766276462525456) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471209515) (lf 14183100881964) (lf 8471209515) (lf 8471209515)) (node (lf 48671) (lf 8314800625960972) (lf 48671) (lf 48671)) (node (lf 199939) (lf 17618526308412) (lf 199939) (lf 199939)))) (node (node (node (lf 10228231) (lf 211277) (lf 10228231) (lf 10228231)) (node (lf 8245948290253962) (lf 14589757504536) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 33849905) (lf 17344200505402) (lf 33849905) (lf 33849905)) (node (lf 62248651) (lf 6274108103346196) (lf 62248651) (lf 62248651))) (node (node (lf 4866634042318787590) (lf 26210226192) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 25682075279) (lf 28506630168) (lf 25682075279) (lf 25682075279)) (node (lf 14649952781) (lf 14526160865322) (lf 14649952781) (lf 14649952781)) (node (lf 12956659814015024) (lf 13491047004196) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 47000211) (lf 13219146793018) (lf 47000211) (lf 47000211)) (node (lf 8201201173) (lf 26889182248) (lf 8201201173) (lf 8201201173)) (node (lf 16796195850388) (lf 8385993467518984) (lf 16796195850388) (lf 16796195850388)) (node (lf 6849983639570143324) (lf 17615036643370) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 20003) (lf 17474107494416) (lf 20003) (lf 20003)) (node (lf 16794286651) (lf 7260510969424942) (lf 16794286651) (lf 16794286651)) (node (lf 124645) (lf 8596687921632268) (lf 124645) (lf 124645)) (node (lf 200975) (lf 8319480261300286) (lf 200975) (lf 200975)))) (node (node (node (lf 9291425160367108) (lf 210267) (lf 9291425160367108) (lf 9291425160367108)) (node (lf 14645748269) (lf 13217241782296) (lf 14645748269) (lf 14645748269)) (node (lf 28642218693) (lf 8881056097806400) (lf 28642218693) (lf 28642218693)) (node (lf 34019333805) (lf 12251946837012) (lf 34019333805) (lf 34019333805))) (node (node (lf 27824823943) (lf 17476662393872) (lf 27824823943) (lf 27824823943)) (node (lf 8386960926004366) (lf 13215362732062) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 16245767637132) (lf 34393335356) (lf 16245767637132) (lf 16245767637132)) (node (lf 34021435093) (lf 8601226628356132) (lf 34021435093) (lf 34021435093))) (node (node (lf 14592727393412) (lf 27701380686) (lf 14592727393412) (lf 14592727393412)) (node (lf 47532693) (lf 13219120837672) (lf 47532693) (lf 47532693)) (node (lf 108183) (lf 8319473013542920) (lf 108183) (lf 108183)) (node (lf 6886012574028586078) (lf 13080339183664) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 24338844293) (lf 8878438315219984) (lf 24338844293) (lf 24338844293)) (node (lf 8740697655) (lf 7473129032030254) (lf 8740697655) (lf 8740697655)) (node (lf 27576901) (lf 16236615333900) (lf 27576901) (lf 27576901)) (node (lf 208165) (lf 8601373194116200) (lf 208165) (lf 208165)))))) (node (node (node (node (node (lf 34309) (lf 207143) (lf 9023998784497774) (lf 34309)) (node (lf 15691169481860) (lf 7190000759236624) (lf 15691169481860) (lf 15691169481860)) (node (lf 17062723127) (lf 8881053681887278) (lf 17062723127) (lf 17062723127)) (node (lf 30722629) (lf 8316587332369420) (lf 30722629) (lf 30722629))) (node (node (lf 13763258682500) (lf 202083) (lf 13763258682500) (lf 13763258682500)) (node (lf 14645746189) (lf 17340426115096) (lf 14645746189) (lf 14645746189)) (node (lf 30791797381) (lf 17482180000844) (lf 30791797381) (lf 30791797381)) (node (lf 34019318445) (lf 16237689075732) (lf 34019318445) (lf 34019318445))) (node (node (lf 7259959083474570) (lf 25007256600) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 6589012497) (lf 17338547064862) (lf 6589012497) (lf 6589012497)) (node (lf 6020685853485732878) (lf 16798746208360) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32943483573) (lf 11704606938150) (lf 32943483573) (lf 32943483573))) (node (node (lf 14433815) (lf 17482178690124) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 17479744648232) (lf 93751) (lf 93751)) (node (lf 45653) (lf 9023435338471432) (lf 45653) (lf 45653)) (node (lf 34560931567) (lf 16378886649904) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 83595) (lf 219445) (lf 83595) (lf 83595)) (node (lf 6587436581) (lf 13769702932496) (lf 6587436581) (lf 6587436581)) (node (lf 25954186935) (lf 17344198932532) (lf 25954186935) (lf 25954186935)) (node (lf 27577895) (lf 8595176361568270) (lf 27577895) (lf 27577895))) (node (node (lf 72205) (lf 214393) (lf 72205) (lf 72205)) (node (lf 16241060825228) (lf 14042952394776) (lf 16241060825228) (lf 16241060825228)) (node (lf 28104298121) (lf 14521858017292) (lf 28104298121) (lf 28104298121)) (node (lf 32138698415) (lf 11429460593700) (lf 32138698415) (lf 32138698415))) (node (node (lf 10876099081) (lf 13426109218846) (lf 10876099081) (lf 10876099081)) (node (lf 5478632320136138768) (lf 8949221255833630) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 21273105) (lf 7328538151626760) (lf 21273105) (lf 21273105)) (node (lf 17487962426550) (lf 8177090283216934) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 49100427) (lf 14038120542224) (lf 49100427) (lf 49100427)) (node (lf 50687669) (lf 17344989535272) (lf 50687669) (lf 50687669)) (node (lf 128715) (lf 8313701114325004) (lf 128715) (lf 128715)) (node (lf 33881665) (lf 17616110385202) (lf 33881665) (lf 33881665)))) (node (node (node (lf 39129733) (lf 211265) (lf 39129733) (lf 39129733)) (node (lf 5372024291182003210) (lf 8954167179147280) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25683648159) (lf 17481638411318) (lf 25683648159) (lf 25683648159)) (node (lf 61197540) (lf 16374323247118) (lf 61197540) (lf 61197540))) (node (node (lf 14041896524426) (lf 213375) (lf 14041896524426) (lf 14041896524426)) (node (lf 14910510607) (lf 14593515615256) (lf 14910510607) (lf 14910510607)) (node (lf 104011) (lf 16795911120916) (lf 104011) (lf 104011)) (node (lf 29139505) (lf 6908253586874404) (lf 29139505) (lf 29139505))) (node (node (lf 28097979017) (lf 13426113413166) (lf 28097979017) (lf 28097979017)) (node (lf 24609384083) (lf 17481632119838) (lf 24609384083) (lf 24609384083)) (node (lf 109141) (lf 8385306272746504) (lf 109141) (lf 109141)) (node (lf 66975475) (lf 9019316733239338) (lf 66975475) (lf 66975475))) (node (node (lf 25543126158) (lf 8947707548285968) (lf 25543126158) (lf 25543126158)) (node (lf 25684694683) (lf 7473128763594796) (lf 25684694683) (lf 25684694683)) (node (lf 131280) (lf 11426239368204) (lf 131280) (lf 131280)) (node (lf 209815) (lf 16248963387452) (lf 209815) (lf 209815)))) (node (node (node (lf 52236935) (lf 216399) (lf 52236935) (lf 52236935)) (node (lf 14642600491) (lf 24172843032) (lf 14642600491) (lf 14642600491)) (node (lf 67470001) (lf 8881055292500026) (lf 67470001) (lf 67470001)) (node (lf 65918635) (lf 11427313110036) (lf 65918635) (lf 65918635))) (node (node (lf 23526186635) (lf 12803737941008) (lf 23526186635) (lf 23526186635)) (node (lf 32123999911) (lf 17482160576536) (lf 32123999911) (lf 32123999911)) (node (lf 31864494795) (lf 16795916888106) (lf 31864494795) (lf 31864494795)) (node (lf 65923827) (lf 16789594470436) (lf 65923827) (lf 65923827))) (node (node (lf 22293011) (lf 17480968371258) (lf 22293011) (lf 22293011)) (node (lf 8201194005) (lf 17478134029352) (lf 8201194005) (lf 8201194005)) (node (lf 61011) (lf 16236078462984) (lf 61011) (lf 61011)) (node (lf 6849983638762731580) (lf 8317828309491754) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 87715) (lf 7189451003418640) (lf 87715) (lf 87715)) (node (lf 16793237037) (lf 8879266975478830) (lf 16793237037) (lf 16793237037)) (node (lf 118467) (lf 7330462833860620) (lf 118467) (lf 118467)) (node (lf 215325) (lf 9023443391535172) (lf 215325) (lf 215325))))) (node (node (node (node (lf 34323) (lf 203051) (lf 34323) (lf 34323)) (node (lf 7394316839) (lf 8949219376785424) (lf 7394316839) (lf 7394316839)) (node (lf 8471211567) (lf 8949361647578164) (lf 8471211567) (lf 8471211567)) (node (lf 64344805) (lf 8177086793555980) (lf 64344805) (lf 64344805))) (node (node (lf 26881364612) (lf 203117) (lf 26881364612) (lf 26881364612)) (node (lf 31856089771) (lf 12805191785496) (lf 31856089771) (lf 31856089771)) (node (lf 8036632797480068) (lf 17345814788180) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 17349179185324) (lf 8598063384919060) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 2285640201) (lf 52528664) (lf 2285640201) (lf 2285640201)) (node (lf 12869161) (lf 8878302755313694) (lf 12869161) (lf 12869161)) (node (lf 32132931215) (lf 5216926054750216) (lf 32132931215) (lf 32132931215)) (node (lf 16868812368052) (lf 6697147621204006) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 48053911) (lf 17345813477460) (lf 48053911) (lf 48053911)) (node (lf 10915272581735446) (lf 14594320924712) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 56994505) (lf 6202226456402956) (lf 56994505) (lf 56994505)) (node (lf 34291441343) (lf 8386960908909616) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 6836920372497540) (lf 214327) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14105727527) (lf 8879675265810448) (lf 14105727527) (lf 14105727527)) (node (lf 25954184879) (lf 8950873476077620) (lf 25954184879) (lf 25954184879)) (node (lf 61198023) (lf 8385169639098382) (lf 61198023) (lf 61198023))) (node (node (lf 20208141) (lf 221561) (lf 20208141) (lf 20208141)) (node (lf 6589011471) (lf 17478939338776) (lf 6589011471) (lf 6589011471)) (node (lf 31329718981) (lf 14526153000972) (lf 31329718981) (lf 31329718981)) (node (lf 16455422287022) (lf 9018628733160484) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 21242377) (lf 14594742986782) (lf 21242377) (lf 21242377)) (node (lf 25950509713) (lf 8949358694788126) (lf 25950509713) (lf 25950509713)) (node (lf 28105872017) (lf 6203737748031496) (lf 28105872017) (lf 28105872017)) (node (lf 25855734114392) (lf 8319477040074790) (lf 25855734114392) (lf 25855734114392))) (node (node (lf 31259) (lf 17474107486224) (lf 31259) (lf 31259)) (node (lf 93364) (lf 13767294344236) (lf 93364) (lf 93364)) (node (lf 32815701) (lf 5992632050796556) (lf 32815701) (lf 32815701)) (node (lf 66113) (lf 15968447265852) (lf 66113) (lf 66113)))) (node (node (node (lf 43326085) (lf 222127) (lf 43326085) (lf 43326085)) (node (lf 31590275755) (lf 12390725860376) (lf 31590275755) (lf 31590275755)) (node (lf 8950050334534830) (lf 8881054755629110) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 61196488) (lf 9021511998414862) (lf 61196488) (lf 61196488))) (node (node (lf 6316368399) (lf 221567) (lf 6316368399) (lf 6316368399)) (node (lf 23802500775) (lf 14044563013656) (lf 23802500775) (lf 23802500775)) (node (lf 53843595) (lf 16246159497252) (lf 53843595) (lf 53843595)) (node (lf 33872465) (lf 8385997225615396) (lf 33872465) (lf 33872465))) (node (node (lf 14317311564940) (lf 13218341486644) (lf 14317311564940) (lf 14317311564940)) (node (lf 6556824359486610) (lf 8951420279105566) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6128138514200037396) (lf 8174474916549640) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65918651) (lf 13079533877290) (lf 65918651) (lf 65918651))) (node (node (lf 33311) (lf 12526286295056) (lf 33311) (lf 33311)) (node (lf 13081846043802) (lf 8954170937243692) (lf 13081846043802) (lf 13081846043802)) (node (lf 58981) (lf 11701117277196) (lf 58981) (lf 58981)) (node (lf 201993) (lf 16386939738172) (lf 201993) (lf 201993)))) (node (node (node (lf 43855495) (lf 214357) (lf 43855495) (lf 43855495)) (node (lf 8199099917) (lf 52449304) (lf 8199099917) (lf 8199099917)) (node (lf 101059) (lf 14183106124864) (lf 101059) (lf 101059)) (node (lf 28625453) (lf 9018901463585812) (lf 28625453) (lf 28625453))) (node (node (lf 23529857679) (lf 26881328656) (lf 23529857679) (lf 23529857679)) (node (lf 25681546895) (lf 17345794844696) (lf 25681546895) (lf 25681546895)) (node (lf 28105345677) (lf 16795918460976) (lf 28105345677) (lf 28105345677)) (node (lf 125557) (lf 8317827504185380) (lf 125557) (lf 125557))) (node (node (lf 22292997) (lf 14182024780864) (lf 22292997) (lf 22292997)) (node (lf 10844766129644564) (lf 14592710305832) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 6165082517612825622) (lf 8316586795498504) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34560404205) (lf 9023165023965226) (lf 34560404205) (lf 34560404205))) (node (node (lf 13569905189) (lf 6345163505949712) (lf 13569905189) (lf 13569905189)) (node (lf 32801341) (lf 7261198164197422) (lf 32801341) (lf 32801341)) (node (lf 120483) (lf 8597100238495756) (lf 120483) (lf 120483)) (node (lf 217375) (lf 9023170124238928) (lf 217375) (lf 217375))))) (node (node (node (node (lf 75397) (lf 216365) (lf 75397) (lf 75397)) (node (lf 5299825683971458054) (lf 8878988071037968) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062196783) (lf 8949636525487156) (lf 17062196783) (lf 17062196783)) (node (lf 62245573) (lf 8319473550413836) (lf 62245573) (lf 62245573))) (node (node (lf 37558923) (lf 213361) (lf 37558923) (lf 37558923)) (node (lf 23801973389) (lf 14179586563096) (lf 23801973389) (lf 23801973389)) (node (lf 60658375) (lf 8951426721556558) (lf 60658375) (lf 60658375)) (node (lf 33349199) (lf 8600949602963476) (lf 33349199) (lf 33349199))) (node (node (lf 4464137) (lf 33874049048) (lf 4464137) (lf 4464137)) (node (lf 6588486161) (lf 13767290674206) (lf 6588486161) (lf 6588486161)) (node (lf 14321487285390) (lf 7327988395808776) (lf 14321487285390) (lf 14321487285390)) (node (lf 65143) (lf 14315952306214) (lf 65143) (lf 65143))) (node (node (lf 79387) (lf 19337850896) (lf 79387) (lf 79387)) (node (lf 48064167) (lf 27701320744) (lf 48064167) (lf 48064167)) (node (lf 47643) (lf 9016976244481036) (lf 47643) (lf 47643)) (node (lf 17626476174526) (lf 8600953361059888) (lf 17626476174526) (lf 17626476174526)))) (node (node (node (lf 9703941) (lf 212283) (lf 9703941) (lf 9703941)) (node (lf 14103628297) (lf 17481628449808) (lf 14103628297) (lf 14103628297)) (node (lf 34276212399) (lf 6768205708162102) (lf 34276212399) (lf 34276212399)) (node (lf 64868007) (lf 11701385712654) (lf 64868007) (lf 64868007))) (node (node (lf 27560057483) (lf 212349) (lf 27560057483) (lf 27560057483)) (node (lf 14911036967) (lf 14043220831256) (lf 14911036967) (lf 14911036967)) (node (lf 31327621769) (lf 16795909548046) (lf 31327621769) (lf 31327621769)) (node (lf 33873517) (lf 6696735035905060) (lf 33873517) (lf 33873517))) (node (node (lf 23794622093) (lf 24172843043) (lf 23794622093) (lf 23794622093)) (node (lf 25816292496) (lf 8879264827995166) (lf 25816292496) (lf 25816292496)) (node (lf 54891153) (lf 8314800089090056) (lf 54891153) (lf 54891153)) (node (lf 128635) (lf 8601226896791590) (lf 128635) (lf 128635))) (node (node (lf 16001549) (lf 6344063994313744) (lf 16001549) (lf 16001549)) (node (lf 8471737907) (lf 13768904963116) (lf 8471737907) (lf 8471737907)) (node (lf 64093) (lf 6696319497816076) (lf 64093) (lf 64093)) (node (lf 67500737) (lf 17617720998972) (lf 67500737) (lf 67500737)))) (node (node (node (lf 51726981) (lf 206149) (lf 51726981) (lf 51726981)) (node (lf 8245948290520738) (lf 26884979736) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17331158589) (lf 8879680902955066) (lf 17331158589) (lf 17331158589)) (node (lf 29152811) (lf 9023985899595790) (lf 29152811) (lf 29152811))) (node (node (lf 6316367367) (lf 10877022256144) (lf 6316367367) (lf 6316367367)) (node (lf 25682075303) (lf 17480549957656) (lf 25682075303) (lf 25682075303)) (node (lf 14651005509) (lf 14523744937002) (lf 14651005509) (lf 14651005509)) (node (lf 27566641) (lf 8597240898675748) (lf 27566641) (lf 27566641))) (node (node (lf 13380115) (lf 14182432414774) (lf 13380115) (lf 13380115)) (node (lf 8527424342803602) (lf 12530312829992) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14872050501780) (lf 7330462296989704) (lf 14872050501780) (lf 14872050501780)) (node (lf 17346914877) (lf 16240641865770) (lf 17346914877) (lf 17346914877))) (node (node (lf 33305) (lf 14038120550416) (lf 33305) (lf 33305)) (node (lf 17205014647962) (lf 8878854658615342) (lf 17205014647962) (lf 17205014647962)) (node (lf 6381115388755739682) (lf 8174475453420556) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203021) (lf 17624968783932) (lf 203021) (lf 203021)))) (node (node (node (lf 5509489161) (lf 213335) (lf 5509489161) (lf 5509489161)) (node (lf 6588484109) (lf 34124353560) (lf 6588484109) (lf 6588484109)) (node (lf 11406618723124228) (lf 7262025213843520) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 16805829165) (lf 8315626333429780) (lf 16805829165) (lf 16805829165))) (node (node (lf 27824823947) (lf 14182422453264) (lf 27824823947) (lf 27824823947)) (node (lf 6697148857535630) (lf 12390725865502) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14321218848908) (lf 31193878588) (lf 14321218848908) (lf 14321218848908)) (node (lf 30714421) (lf 8389845516341284) (lf 30714421) (lf 30714421))) (node (node (lf 24198325380) (lf 17343530989632) (lf 24198325380) (lf 24198325380)) (node (lf 64318131) (lf 14180660309032) (lf 64318131) (lf 64318131)) (node (lf 111255) (lf 8388192490790920) (lf 111255) (lf 111255)) (node (lf 34426185964) (lf 9023577340828714) (lf 34426185964) (lf 34426185964))) (node (node (lf 5263725831013024772) (lf 13767287004176) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 32799277) (lf 17344197359662) (lf 32799277) (lf 32799277)) (node (lf 8530729332999330) (lf 13487825778700) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 202021) (lf 8390129521055848) (lf 202021) (lf 202021))))) (node (node (node (node (lf 75399) (lf 197939) (lf 75399) (lf 75399)) (node (lf 15829952974498) (lf 7260781820802064) (lf 15829952974498) (lf 15829952974498)) (node (lf 17062194719) (lf 7472305203609652) (lf 17062194719) (lf 17062194719)) (node (lf 60132005) (lf 8601223407130636) (lf 60132005) (lf 60132005))) (node (node (lf 44899979) (lf 199029) (lf 44899979) (lf 44899979)) (node (lf 12117892221068) (lf 12531118139416) (lf 12117892221068) (lf 12117892221068)) (node (lf 8106588688450694) (lf 14522662278152) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 34288293583) (lf 9023436949084180) (lf 34288293583) (lf 34288293583))) (node (node (lf 21242383) (lf 34142485528) (lf 21242383) (lf 21242383)) (node (lf 12868113) (lf 6767790170073118) (lf 12868113) (lf 12868113)) (node (lf 107089) (lf 9776435043336) (lf 107089) (lf 107089)) (node (lf 64874167) (lf 16789862905894) (lf 64874167) (lf 64874167))) (node (node (lf 41760403) (lf 12526286286864) (lf 41760403) (lf 41760403)) (node (lf 64847543) (lf 14595931543592) (lf 64847543) (lf 64847543)) (node (lf 6237280849675981850) (lf 6202638773266444) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33881725) (lf 13080607619122) (lf 33881725) (lf 33881725)))) (node (node (node (lf 9710085) (lf 197951) (lf 9710085) (lf 9710085)) (node (lf 5370334616419582986) (lf 7473262444452880) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34275686071) (lf 8950049110786102) (lf 34275686071) (lf 34275686071)) (node (lf 53863) (lf 8315625528123406) (lf 53863) (lf 53863))) (node (node (lf 27560057477) (lf 219517) (lf 27560057477) (lf 27560057477)) (node (lf 6319525391) (lf 17479207775256) (lf 6319525391) (lf 6319525391)) (node (lf 8177095005538440) (lf 28358768660) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29151825) (lf 8385584908751908) (lf 29151825) (lf 29151825))) (node (node (lf 28097979023) (lf 14044990838828) (lf 28097979023) (lf 28097979023)) (node (lf 5514450355327091730) (lf 8879677144858654) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 109267) (lf 11425702497288) (lf 109267) (lf 109267)) (node (lf 66976507) (lf 7330466860392490) (lf 66976507) (lf 66976507))) (node (node (lf 25677346447) (lf 13765139512336) (lf 25677346447) (lf 25677346447)) (node (lf 5660817894048293914) (lf 14595417745452) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 67482321) (lf 8385169370662924) (lf 67482321) (lf 67482321)) (node (lf 201987) (lf 15970863194172) (lf 201987) (lf 201987)))) (node (node (node (lf 10231303) (lf 212301) (lf 10231303) (lf 10231303)) (node (lf 88621) (lf 17338547059736) (lf 88621) (lf 88621)) (node (lf 11267803901884464) (lf 17481639459898) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 62248619) (lf 11289874155540) (lf 62248619) (lf 62248619))) (node (node (lf 4866635141830415366) (lf 13423689620496) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32128197295) (lf 33875359768) (lf 32128197295) (lf 32128197295)) (node (lf 5984586550283113540) (lf 14527771484202) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12956659812966448) (lf 14315683870756) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 47001235) (lf 13426116558906) (lf 47001235) (lf 47001235)) (node (lf 15719492147) (lf 14042147085352) (lf 15719492147) (lf 15719492147)) (node (lf 45651) (lf 7330599735944200) (lf 45651) (lf 45651)) (node (lf 6849983639570143292) (lf 8175853869497386) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 22051) (lf 6133919832889360) (lf 22051) (lf 22051)) (node (lf 8202775085) (lf 7471617203530798) (lf 8202775085) (lf 8202775085)) (node (lf 117443) (lf 9018900389843980) (lf 117443) (lf 117443)) (node (lf 203023) (lf 8601230118017086) (lf 203023) (lf 203023)))) (node (node (node (lf 9291426235945478) (lf 212315) (lf 9291426235945478) (lf 9291426235945478)) (node (lf 14642600461) (lf 26888656920) (lf 14642600461) (lf 14642600461)) (node (lf 30791799493) (lf 8954173621598272) (lf 30791799493) (lf 30791799493)) (node (lf 31871310509) (lf 8597238751192084) (lf 31871310509) (lf 31871310509))) (node (node (lf 27829026447) (lf 17474107508240) (lf 27829026447) (lf 27829026447)) (node (lf 8386960926002318) (lf 26884984862) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 106063) (lf 15971289976900) (lf 106063) (lf 106063)) (node (lf 34021435061) (lf 9023439096567844) (lf 34021435061) (lf 34021435061))) (node (node (lf 14592727393412) (lf 28506687060) (lf 14592727393412) (lf 14592727393412)) (node (lf 64318117) (lf 26892334120) (lf 64318117) (lf 64318117)) (node (lf 102039) (lf 8389841758244872) (lf 102039) (lf 102039)) (node (lf 6886012574028577854) (lf 13492657616944) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 30783396517) (lf 8948807059921936) (lf 30783396517) (lf 30783396517)) (node (lf 8740697647) (lf 8880503926069294) (lf 8740697647) (lf 8740697647)) (node (lf 27576869) (lf 16374054811660) (lf 27576869) (lf 27576869)) (node (lf 197927) (lf 9023997979191400) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 5639) (lf 208167) (lf 5639) (lf 5639)) (node (lf 15692243223684) (lf 7260369503938576) (lf 15692243223684) (lf 15692243223684)) (node (lf 8740691487) (lf 8951422426589230) (lf 8740691487) (lf 8740691487)) (node (lf 30722597) (lf 9020274779388940) (lf 30722597) (lf 30722597))) (node (node (lf 13763258682500) (lf 207203) (lf 13763258682500) (lf 13763258682500)) (node (lf 5408123594653059084) (lf 17477865592856) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 8036632798268098) (lf 14596230391886) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 17349179197644) (lf 16375128553492) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 7259959083474566) (lf 26221245464) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 12869165) (lf 17475986542622) (lf 12869165) (lf 12869165)) (node (lf 6020685853485730830) (lf 16799283079276) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17350255036628) (lf 6696735304340518) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 41758355) (lf 14596229081166) (lf 41758355) (lf 41758355)) (node (lf 8470160935) (lf 26893910056) (lf 8470160935) (lf 8470160935)) (node (lf 23374361) (lf 9023985094289416) (lf 23374361) (lf 23374361)) (node (lf 34560931519) (lf 16791205083184) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 99979) (lf 220469) (lf 99979) (lf 99979)) (node (lf 5513169417) (lf 7190825392963600) (lf 5513169417) (lf 5513169417)) (node (lf 25954186927) (lf 17481637887028) (lf 25954186927) (lf 25954186927)) (node (lf 29150759) (lf 5992632319232014) (lf 29150759) (lf 29150759))) (node (node (lf 11805197) (lf 215971) (lf 11805197) (lf 11805197)) (node (lf 16241464264844) (lf 14180391872536) (lf 16241464264844) (lf 16241464264844)) (node (lf 31325523593) (lf 14522663326732) (lf 31325523593) (lf 31325523593)) (node (lf 34288279215) (lf 7329778860313636) (lf 34288279215) (lf 34288279215))) (node (node (lf 12853773) (lf 26894744606) (lf 12853773) (lf 12853773)) (node (lf 25950510765) (lf 6556821374921758) (lf 25950510765) (lf 25950510765)) (node (lf 54894285) (lf 9017388024473608) (lf 54894285) (lf 54894285)) (node (lf 33876585) (lf 8317827772620838) (lf 33876585) (lf 33876585))) (node (node (lf 12803069781130) (lf 14175560019984) (lf 12803069781130) (lf 12803069781130)) (node (lf 50425012) (lf 17345794844712) (lf 50425012) (lf 50425012)) (node (lf 104091) (lf 8384069859026956) (lf 104091) (lf 104091)) (node (lf 66173) (lf 8316592432643122) (lf 66173) (lf 66173)))) (node (node (node (lf 43324037) (lf 213313) (lf 43324037) (lf 43324037)) (node (lf 25144679083) (lf 21216902168) (lf 25144679083) (lf 25144679083)) (node (lf 34275684015) (lf 8880504999811126) (lf 34275684015) (lf 34275684015)) (node (lf 31333140680) (lf 8177087061991438) (lf 31333140680) (lf 31333140680))) (node (node (lf 14041895736452) (lf 215423) (lf 14041895736452) (lf 14041895736452)) (node (lf 8468057615) (lf 17342305170456) (lf 8468057615) (lf 8468057615)) (node (lf 20748875) (lf 14522669618212) (lf 20748875) (lf 20748875)) (node (lf 33872489) (lf 7330466055086116) (lf 33872489) (lf 33872489))) (node (node (lf 12114126772360) (lf 26894752814) (lf 12114126772360) (lf 12114126772360)) (node (lf 25146254995) (lf 8880501778585630) (lf 25146254995) (lf 25146254995)) (node (lf 15726848581) (lf 6204150064894984) (lf 15726848581) (lf 15726848581)) (node (lf 66975467) (lf 12254899627050) (lf 66975467) (lf 66975467))) (node (node (lf 13078081645710) (lf 11839088906256) (lf 13078081645710) (lf 13078081645710)) (node (lf 33738815147) (lf 8880503657633836) (lf 33738815147) (lf 33738815147)) (node (lf 67219664) (lf 9018625511934988) (lf 67219664) (lf 67219664)) (node (lf 220075) (lf 16386402865212) (lf 220075) (lf 220075)))) (node (node (node (lf 39657095) (lf 218447) (lf 39657095) (lf 39657095)) (node (lf 8199099941) (lf 24441802776) (lf 8199099941) (lf 8199099941)) (node (lf 34410429616) (lf 8951424037201978) (lf 34410429616) (lf 34410429616)) (node (lf 61707947) (lf 6204151675507732) (lf 61707947) (lf 61707947))) (node (node (lf 21378702983) (lf 13216054804496) (lf 21378702983) (lf 21378702983)) (node (lf 25681548943) (lf 14596199980056) (lf 25681548943) (lf 25681548943)) (node (lf 31863445189) (lf 28366108720) (lf 31863445189) (lf 31863445189)) (node (lf 64349875) (lf 17614231336996) (lf 64349875) (lf 64349875))) (node (node (lf 13906453) (lf 26893960768) (lf 13906453) (lf 13906453)) (node (lf 15719492133) (lf 12805997094952) (lf 15719492133) (lf 15719492133)) (node (lf 60999) (lf 16785836374024) (lf 60999) (lf 60999)) (node (lf 34560407285) (lf 8319477576945706) (lf 34560407285) (lf 34560407285))) (node (node (lf 91811) (lf 7259819748120592) (lf 91811) (lf 91811)) (node (lf 32799291) (lf 8949635720180782) (lf 32799291) (lf 32799291)) (node (lf 118435) (lf 8174887770284044) (lf 118435) (lf 118435)) (node (lf 218397) (lf 9023580830489668) (lf 218397) (lf 218397))))) (node (node (node (node (lf 4650039322884967428) (lf 204075) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5298136284355380230) (lf 6556819495873552) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8471211551) (lf 6768205439726644) (lf 8471211551) (lf 8471211551)) (node (lf 61196997) (lf 8317824282959884) (lf 61196997) (lf 61196997))) (node (node (lf 3938827) (lf 209261) (lf 3938827) (lf 3938827)) (node (lf 23264578189) (lf 13217510218776) (lf 23264578189) (lf 23264578189)) (node (lf 101959) (lf 17483253742676) (lf 101959) (lf 101959)) (node (lf 8882779749193900) (lf 9020275853130772) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 4464141) (lf 27431573528) (lf 4464141) (lf 4464141)) (node (lf 8737021457) (lf 8948671500015646) (lf 8737021457) (lf 8737021457)) (node (lf 32132404879) (lf 5990982246471688) (lf 32132404879) (lf 32132404879)) (node (lf 8883330578753716) (lf 8174891259944998) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 48049799) (lf 17483252431956) (lf 48049799) (lf 48049799)) (node (lf 10915271640894486) (lf 17343110479912) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 111305) (lf 9776971914252) (lf 111305) (lf 111305)) (node (lf 17626477227246) (lf 8598067143015472) (lf 17626477227246) (lf 17626477227246)))) (node (node (node (lf 68101) (lf 219447) (lf 68101) (lf 68101)) (node (lf 14103629321) (lf 8950044010512400) (lf 14103629321) (lf 14103629321)) (node (lf 25954184863) (lf 8880642170330164) (lf 25954184863) (lf 25954184863)) (node (lf 61197991) (lf 11426507803662) (lf 61197991) (lf 61197991))) (node (node (lf 4830535838627795972) (lf 199555) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14911036971) (lf 12806265531416) (lf 14911036971) (lf 14911036971)) (node (lf 31325522569) (lf 16795909023756) (lf 31325522569) (lf 31325522569)) (node (lf 17486886575278) (lf 6204153822991396) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 10884489737) (lf 17339227109406) (lf 10884489737) (lf 10884489737)) (node (lf 25816292524) (lf 6768202486936606) (lf 25816292524) (lf 25816292524)) (node (lf 54894225) (lf 11288263542792) (lf 54894225) (lf 54894225)) (node (lf 25854391406680) (lf 8389845784776742) (lf 25854391406680) (lf 25854391406680))) (node (node (lf 10765) (lf 10877015178256) (lf 10765) (lf 10765)) (node (lf 98486) (lf 7190004517333036) (lf 98486) (lf 98486)) (node (lf 47701) (lf 6203738284902412) (lf 47701) (lf 47701)) (node (lf 67501821) (lf 16243326221372) (lf 67501821) (lf 67501821)))) (node (node (node (lf 51714693) (lf 198981) (lf 51714693) (lf 51714693)) (node (lf 25144678027) (lf 12528165338136) (lf 25144678027) (lf 25144678027)) (node (lf 8949980942916766) (lf 8954172279420982) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 120427) (lf 8319473818849294) (lf 120427) (lf 120427))) (node (node (lf 10611335695) (lf 21915250704) (lf 10611335695) (lf 10611335695)) (node (lf 25682075307) (lf 14182002491416) (lf 25682075307) (lf 25682075307)) (node (lf 54367883) (lf 14522670142502) (lf 54367883) (lf 54367883)) (node (lf 28615217) (lf 8597103459721252) (lf 28615217) (lf 28615217))) (node (node (lf 14317311564936) (lf 14182431890484) (lf 14317311564936) (lf 14317311564936)) (node (lf 8527424343074466) (lf 8954169058195486) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 6128983214411523092) (lf 8315212405953544) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8954181570909370) (lf 13491852310570) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 8139281) (lf 12801165250576) (lf 8139281) (lf 8139281)) (node (lf 17205419664554) (lf 6556686083450926) (lf 17205419664554) (lf 17205419664554)) (node (lf 51779) (lf 6696731814679564) (lf 51779) (lf 51779)) (node (lf 206089) (lf 16799258171452) (lf 206089) (lf 206089)))) (node (node (node (lf 52252295) (lf 218453) (lf 52252295) (lf 52252295)) (node (lf 14645746219) (lf 27400359960) (lf 14645746219) (lf 14645746219)) (node (lf 102083) (lf 14595422988352) (lf 102083) (lf 102083)) (node (lf 32823885) (lf 12114507882516) (lf 32823885) (lf 32823885))) (node (node (lf 27824824975) (lf 14038120564240) (lf 27824824975) (lf 27824824975)) (node (lf 32128196263) (lf 17483234322456) (lf 32128196263) (lf 32128196263)) (node (lf 31864494733) (lf 16795918985266) (lf 31864494733) (lf 31864494733)) (node (lf 30729813) (lf 8388196248887332) (lf 30729813) (lf 30729813))) (node (node (lf 22309397) (lf 14182435036224) (lf 22309397) (lf 22309397)) (node (lf 10844766129637396) (lf 17341499861032) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 111315) (lf 7331836686534664) (lf 111315) (lf 111315)) (node (lf 34426189044) (lf 8390121199556650) (lf 34426189044) (lf 34426189044))) (node (node (lf 13566757381) (lf 6415532250651664) (lf 13566757381) (lf 13566757381)) (node (lf 16017965) (lf 8950048037044270) (lf 16017965) (lf 16017965)) (node (lf 124611) (lf 9019312706707468) (lf 124611) (lf 124611)) (node (lf 218399) (lf 8390126299830352) (lf 218399) (lf 218399))))) (node (node (node (node (lf 83589) (lf 198961) (lf 83589) (lf 83589)) (node (lf 5299825684776764422) (lf 8949356815739920) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17062196767) (lf 13769712369716) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 8389842295115788) (lf 62245541) (lf 62245541))) (node (node (lf 40704651) (lf 216433) (lf 40704651) (lf 40704651)) (node (lf 31856089765) (lf 14591904996376) (lf 31856089765) (lf 31856089765)) (node (lf 52792967) (lf 8954175500646478) (lf 52792967) (lf 52792967)) (node (lf 33349167) (lf 9023162071175188) (lf 33349167) (lf 33349167))) (node (node (lf 6581132809) (lf 34124351000) (lf 6581132809) (lf 6581132809)) (node (lf 12868137) (lf 8878440194268190) (lf 12868137) (lf 12868137)) (node (lf 16383207117966) (lf 8313150821636104) (lf 16383207117966) (lf 16383207117966)) (node (lf 60983) (lf 15965226039334) (lf 60983) (lf 60983))) (node (node (lf 15899) (lf 11839088898064) (lf 15899) (lf 15899)) (node (lf 48064151) (lf 28506630184) (lf 48064151) (lf 48064151)) (node (lf 63051) (lf 5780426305054732) (lf 63051) (lf 63051)) (node (lf 17557085609150) (lf 9023165829271600) (lf 17557085609150) (lf 17557085609150)))) (node (node (node (lf 18092549) (lf 215355) (lf 18092549) (lf 18092549)) (node (lf 14105727497) (lf 7262018771392528) (lf 14105727497) (lf 14105727497)) (node (lf 34276212383) (lf 8879268049220662) (lf 34276212383) (lf 34276212383)) (node (lf 60657319) (lf 8315213211259918) (lf 60657319) (lf 60657319))) (node (node (lf 23257750149) (lf 213919) (lf 23257750149) (lf 23257750149)) (node (lf 8468585999) (lf 14180660309016) (lf 8468585999) (lf 8468585999)) (node (lf 31329718921) (lf 14522128550932) (lf 31329718921) (lf 31329718921)) (node (lf 29153873) (lf 7330053738222628) (lf 29153873) (lf 29153873))) (node (node (lf 28089589389) (lf 25007256616) (lf 28089589389) (lf 28089589389)) (node (lf 25816291472) (lf 13769706602526) (lf 25816291472) (lf 25816291472)) (node (lf 14390073069712) (lf 8385168833792008) (lf 14390073069712) (lf 14390073069712)) (node (lf 33356411) (lf 12117460672554) (lf 33356411) (lf 33356411))) (node (node (lf 9998691924977676) (lf 6414432739015696) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 8471737899) (lf 13769710272556) (lf 8471737899) (lf 8471737899)) (node (lf 48719) (lf 7329638200133644) (lf 48719) (lf 48719)) (node (lf 34560669888) (lf 15969252575292) (lf 34560669888) (lf 34560669888)))) (node (node (node (lf 6907426824589445) (lf 209221) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8245123388097674) (lf 14039999593496) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17071665) (lf 8950049647657018) (lf 17071665) (lf 17071665)) (node (lf 62773995) (lf 5992633124538388) (lf 62773995) (lf 62773995))) (node (node (lf 10615537167) (lf 13421542128656) (lf 10615537167) (lf 10615537167)) (node (lf 23802498703) (lf 27432884248) (lf 23802498703) (lf 23802498703)) (node (lf 10891856397) (lf 28364535850) (lf 10891856397) (lf 10891856397)) (node (lf 33858097) (lf 9019453366887460) (lf 33858097) (lf 33858097))) (node (node (lf 39660179) (lf 14594749278262) (lf 39660179) (lf 39660179)) (node (lf 92725) (lf 12805191785512) (lf 92725) (lf 92725)) (node (lf 16796599297172) (lf 8174887233413128) (lf 16796599297172) (lf 16796599297172)) (node (lf 17346910781) (lf 16378081343530) (lf 17346910781) (lf 17346910781))) (node (node (lf 33297) (lf 14587878461456) (lf 33297) (lf 33297)) (node (lf 8809174868251802) (lf 6556823522405422) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 118501) (lf 8315212942824460) (lf 118501) (lf 118501)) (node (lf 206093) (lf 8317830993846334) (lf 206093) (lf 206093)))) (node (node (node (lf 4757210232804084740) (lf 214359) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14642600485) (lf 11980286482456) (lf 14642600485) (lf 14642600485)) (node (lf 11406619796866052) (lf 8880506341988416) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 6561611424266754092) (lf 8597101312237588) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 27829018251) (lf 17336668030480) (lf 27829018251) (lf 27829018251)) (node (lf 8386960926004390) (lf 12528165343262) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 16245767640204) (lf 31730751548) (lf 16245767640204) (lf 16245767640204)) (node (lf 16807930421) (lf 9023164218658852) (lf 16807930421) (lf 16807930421))) (node (node (lf 28493292676) (lf 17480559688768) (lf 28493292676) (lf 28493292676)) (node (lf 24340417173) (lf 17341768297512) (lf 24340417173) (lf 24340417173)) (node (lf 108231) (lf 8599298724896776) (lf 108231) (lf 108231)) (node (lf 130687) (lf 9023989657692202) (lf 130687) (lf 130687))) (node (node (lf 5263726380768838660) (lf 7259957187075088) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5696917197384345644) (lf 17481636314158) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 117349) (lf 14312462645260) (lf 117349) (lf 117349)) (node (lf 204069) (lf 8601235755161704) (lf 204069) (lf 204069))))) (node (node (node (node (lf 83591) (lf 199987) (lf 83591) (lf 83591)) (node (lf 15828877395078) (lf 7471888054907920) (lf 15828877395078) (lf 15828877395078)) (node (lf 17062190623) (lf 8879680097648692) (lf 17062190623) (lf 17062190623)) (node (lf 8601235784829092) (lf 9023435875342348) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 53288587) (lf 203659) (lf 53288587) (lf 53288587)) (node (lf 16241464267940) (lf 12805997094936) (lf 16241464267940) (lf 16241464267940)) (node (lf 31325523653) (lf 14527762571272) (lf 31325523653) (lf 31325523653)) (node (lf 34288293551) (lf 9023574388038676) (lf 34288293551) (lf 34288293551))) (node (node (lf 10884489743) (lf 12391424747550) (lf 10884489743) (lf 10884489743)) (node (lf 17064489) (lf 13768095983646) (lf 17064489) (lf 17064489)) (node (lf 21274189) (lf 7328125834763272) (lf 21274189) (lf 21274189)) (node (lf 66973415) (lf 8316590822030374) (lf 66973415) (lf 66973415))) (node (node (lf 41760395) (lf 12801165242384) (lf 41760395) (lf 41760395)) (node (lf 48058007) (lf 17344721098792) (lf 48058007) (lf 48058007)) (node (lf 108235) (lf 10189288777740) (lf 108235) (lf 108235)) (node (lf 17347443265) (lf 16241715607602) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 18098693) (lf 201023) (lf 18098693) (lf 18098693)) (node (lf 5372024291182269986) (lf 8951006083193872) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25684696735) (lf 14045664548918) (lf 25684696735) (lf 25684696735)) (node (lf 27577897) (lf 12251141530638) (lf 27577897) (lf 27577897))) (node (node (lf 11839114384516) (lf 221565) (lf 11839114384516) (lf 11839114384516)) (node (lf 14910510631) (lf 13219120837656) (lf 14910510631) (lf 14910510631)) (node (lf 8177644761352328) (lf 14527765717012) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29151793) (lf 9018903611069476) (lf 29151793) (lf 29151793))) (node (node (lf 23794621065) (lf 12392902453294) (lf 23794621065) (lf 23794621065)) (node (lf 5516420955310679586) (lf 8950045889560606) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108227) (lf 7329775102217224) (lf 108227) (lf 108227)) (node (lf 66451187) (lf 8174891796815914) (lf 66451187) (lf 66451187))) (node (node (lf 21381065870) (lf 7258857675439120) (lf 21381065870) (lf 21381065870)) (node (lf 5660817894048289818) (lf 17344196835372) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 67219664) (lf 8596275604768780) (lf 67219664) (lf 67219664)) (node (lf 203659) (lf 16245742149692) (lf 203659) (lf 203659)))) (node (node (node (lf 37556871) (lf 218445) (lf 37556871) (lf 37556871)) (node (lf 6588487205) (lf 17475986537496) (lf 6588487205) (lf 6588487205)) (node (lf 50691761) (lf 8880505536682042) (lf 50691761) (lf 50691761)) (node (lf 65920747) (lf 8596276678510612) (lf 65920747) (lf 65920747))) (node (node (lf 4866635143709728266) (lf 12391421077520) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 32124526223) (lf 34143796248) (lf 32124526223) (lf 32124526223)) (node (lf 5984585725245949964) (lf 15971283161130) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 124531) (lf 15964957603876) (lf 124531) (lf 124531))) (node (node (lf 47003283) (lf 14594750326842) (lf 47003283) (lf 47003283)) (node (lf 7126927893) (lf 14179586563112) (lf 7126927893) (lf 7126927893)) (node (lf 61017) (lf 13074970474504) (lf 61017) (lf 61017)) (node (lf 6849983639570135100) (lf 8316591358901290) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 26147) (lf 6345026066995216) (lf 26147) (lf 26147)) (node (lf 16021045) (lf 8878992097569838) (lf 16021045) (lf 16021045)) (node (lf 117411) (lf 12113434140684) (lf 117411) (lf 117411)) (node (lf 206095) (lf 9023580025183294) (lf 206095) (lf 206095)))) (node (node (node (lf 9291426235945476) (lf 218459) (lf 9291426235945476) (lf 9291426235945476)) (node (lf 8199096845) (lf 14041878648856) (lf 8199096845) (lf 8199096845)) (node (lf 28641168005) (lf 14183645092940) (lf 28641168005) (lf 28641168005)) (node (lf 34019330765) (lf 9019451219403796) (lf 34019330765) (lf 34019330765))) (node (node (lf 6132957785691270) (lf 17480957361168) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8386960790473870) (lf 14039999598622) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14919441935) (lf 16246167885892) (lf 14919441935) (lf 14919441935)) (node (lf 34021427925) (lf 9023576535522340) (lf 34021427925) (lf 34021427925))) (node (node (lf 28501420676) (lf 33875396220) (lf 28501420676) (lf 28501420676)) (node (lf 64318101) (lf 14181197181992) (lf 64318101) (lf 64318101)) (node (lf 126615) (lf 9023160460562440) (lf 126615) (lf 126615)) (node (lf 6886012574026480702) (lf 14317294483504) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 30781295237) (lf 6556682056919056) (lf 30781295237) (lf 30781295237)) (node (lf 8740697631) (lf 8950872670771246) (lf 8740697631) (lf 8740697631)) (node (lf 30726757) (lf 16786373244940) (lf 30726757) (lf 30726757)) (node (lf 200999) (lf 8601373730987116) (lf 200999) (lf 200999)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84fdac284f83620d99a4a68aa1730ada16f02582e985ac4ce6b0613f1b9a13d859c0ba10b61633298ced857c8be16d8669856c8be19a615724b805923bc8d22a488ed854dae2853cc16840614b049a139806ccaa80660a7172a0a5851caa238643bf3098076698805e020807a01c9ade6929a2a2368aa20ef61431399ac184fda4a0d89ac184ec3b212f847984dcb1a2c061333058c8984bc93e323612b3068c89849dffa0fc612303784417fec6ae0f180766989ac27fe86b21b39aba6bb872a373a015847ccae34443470d28346016611b0ee8ffa404842600384813e9d1623e961174068f7e3f5611332a9ae9843c5c603484ae2f08445842c3461e860ef314a0ed836cffa457902e1924f773dd801d823cc2e344511f2288755427c3b61548422109870e02e9ad61739a3d273ccca2d5491b08d9a3d121c8da0efc9e224642972738b5501ddac201d809a823407701d911e6929ac24279aee0a583c230b840a10385221b89a961219aba0ee877237082aa1a083be410913e406407701d9aaa6b9a0da01d8c223228c52807511f0f086f6447840d841c5da68f61033178c8983fc0d62c060f7236891983cc0de2c060ef3c58d55835c0d210f60cf10d843a00d8bc212d608f8339a295aecc360f096b9427cc360f0909e5aec6fa101509f83b86fa42744876a580766aaa08e15684860349a3d427c53668a9ac230d83c2833840d121da9601d9aaa0f08552823855e10f8c666ba42970f086ae12182961d9909e447840e00a96ba6bba0ee44e85226ae8f8a6a556bb1ab83c2447840e028a0d6692511f30ba0f1427c6ae0f0840630ba0f53e2c7726b04df33e2911d2ffd15e3fe44870ee9a961ab83c21218c2e1488405121e0ee83d96ba6bb42971ab80766aa83c20a584ba101840230b809a6b984fa68a42971ab83c20a58c2e101840e14d8df10a5c6ae83e9ade23483c26b9a0ee6bb8bfe0a5a0f65ae9a9683c840e017809a0289a2a692812226d909e445848583cdae601da0f26aa60fb0f080aa30e840d83ddae61ab80766aa83c2101a0f3308a0d90a5e0ee6bb9ae61ab80766aa83c23278ca23299aea6a596ba83084026b7802602684ae68a89f617589b60a556bb6b986ae01d9aaa0f0851e6b09a2a1ae86d26ae9a4a02882b61038bb63088c3a80586a66b89ade27d872a1c9848e26d9a7e5ae9ad583bc07630da0ed5aec45a15896b983bdae66aa8d968079ae283acc523224f7f3df9001288c8de0358a223188939839cca611f60e33438cb732c8cb62d543bf12e80760ef9aa9837cffa457902d836cd966b860d71b49ac10efc3be11f9a2a32985366b943bf04884c611e407701d83bd834cffe832d16240546ef0f0859a832840a2eb8bb21bb60cb008802610f8bc212b60ab23680aa30e8911446c8da02a8c3a245511745790113dccffe458903d1bbc43e00d84ad01dc3c214a9ac268aa0ce01d9ade30e840e6b0852a68a86f6832407714a9a2a1449a96048852e6b98ca60ee9ac212e8c0226d80761bb9aba1dc84864048f724458cee0da8eb269287026bb46ef1bba0c9429d13e429407714a9a2a01d852e6b989b630088d26b085126a5a0ce0488ca60ee84ba0f0840e2ed8c366bb8eb233b91164468f723df9012429848623c87661dc8a926aea0aa69260cf028a0cb0da9a4944ecdce1a943bf44e83bd37cc0a268a8df269260c716784a544ec0a2692809a68a8df30da9ac10efe0c26b783c2100840a1ab86f61b886fa2ec8bee30b9a4a6ae9aee6b09ae60aa8a920ef8dc23ac8df244e8f7240e86821d987721da9a966b5859e12a60c30f080aa30e840982fc09a05f60bb446a0b744f8fe982ccc0601e83f182bccce05184b182ac2b61a9509f42782de23c60a735f9ae9828c13a7ffccc612b429768a860268f829608893c9348cb162e04d1b3468bb23484fd70ee80ba15e8425083d1863f5420b08280360835ffb6989ac21b29a497fddff67ff9fee35a9ff97fddffe7fd609f02d8c4a1095fff7ff8d8e359a0097ffdffe35da005826c13a32e84b5825d14a4539091824cc8257e608f69f9aaa1559a95326cb1e29a8b81325cc9a2eb8c95822ca7a2c58b01699c45a1129a65821ca4e2648a29820c132145817d256c5ca81f493f256893e2c0607f3318d5981eccca12b60773308d5181cce9a3a58be981bc33e0164987312842925ec9862b8897981ac8da2a88c322464cc33308cbe2d5606745b90d53f2d0da4538fc9433c99e28d4f8f3e390cd818cb1e295a0563c58b7d817ce86816c48e1e96057295a0532498a31813c9262958a29812ce923c960472988b7d810ce863b95633213885658c4d633908e923cb85d61e94d5f3588bc2357479f0cc87be1de479b1e78b521e6603f0c3833a0e3603b3068c8580dccf233f8be980cccf63408be980bc3420e0602b19d8719809cb12396602335e8d6e7e2601f6ba9ae635c9aa904dc12e04d8b55806c3ba161876e11f60170ad86a1804c3b20fa600f0258181) (ReplayFast.packedGroup 6 0x3fb83f1001c01a0029aaa0649ad6154a13e6ae807669883b20019a3e0f69a7e17885c66ba9a9632a847e405916240c864a11983dd0f6c70e112864a40d913e0f6a119001c00a6aa81926b5855284f9aba01d9a620ec800669f870e11280ba192a0de107400711e913e7fe800511ec01a0029aaa1548076698901a40da14a1929a9611985ca0f7dae2853a01d001c01a0029aaa84f9aba01d9a620ec8fea410a1d21199ae2317a12a6bb8c0e37083f200186810efcc1e84b401b0649ad684f8b9e6ae400b0649ad684f9aba2e7a13e6ae800a6bb8dc201d9a6230386c215483b211e9a960f79a7e16c85ae0ef9aea68f8126122901a44f8fea410910a1a0800600683f22ea84d6311a1526b943df11e9a9684f9aba0029aee370807669886c20649ad615483b21c3867e4119122401901e1fb9a3e16f9aea32a8c4e0f747ef04980ba86a848911ee13e6ae800a6bb8dc201d9a621b081926b585520ec85a216685a668f9a7e6ba870e02e8c4e19f8f7210b400b0649ad6154a13e6ae807669883b2261800a2fb8b923048c066b79ae611e85a2166851a32e9a3e69f8d16344870e02e89e23a88eda10b9a2a6b09af23fe84fe1da86b222a915e41d87ed11ec98600281926b5855284f9aba01d9a626a587762e59a3e16b9a7e11e870e406913e0f6447b0649ad684f9aba1dd855211e43db2e68b920ec900241084220f6867d2e5c1922e5807669889860028bfa6b88c066b9819685385fd2e5c9860028b920649ad6154a13e6ae807669883b216985b216f9a9669f9a3e1dd870e02e812610ba0d212249870649ad6154a13e6ae807669883b22e883be69f870e2619aea16985be6a59a3e1dd80ba10b8ffe458901611ec47a6b0498784f9aba0649ad62e7855201d9a620ec83be69f8ba284f9aba0649ad61c38caa6a585a268f80ba10b8ffe458903e2e9a1d619f43bf16685b28449a95002c00a31089866ba85b269f8c4a0ef49873108c460efe12a6b8400b0649ad6154a13e6ae807669883b20ef9ae60029112421900e40989866a585a21669a3e69f80ba1c3842d002c3be6b981926b5855284f9aba01d9a6200291623f9901640f89866a58b962e7c76a6b04b9701d9a62867a13e6ae81926b5859a69f870e01d9a6287583b219e80060fc49870ec8776135a0e5002cffe0029ae230683be6b981926b5855284f9aba01d9a620ec8c8a3179a7e1c3842e00080ba68f85a26a584d62e59ac1002c07669883b26b08986002808201e8baa6b79a4a36f8c321bfa145261c1926b5a13e6ae807669883b21ac8b961339a96168859a68f9a7e02e870e114898686283ed0efc3be0649ad6154a13e6ae807669883b26b0876a2e584ce13f9a9668a85a21669a3e69f80ba1c3842e400913e42084ba869a1a219b4b9784f9aba01d9a621ac81926b5876a15483b20fc8fe24578ffa404847e8709a9669f85a21c3a16668f43df10b800e122419301d9a620f79a9685a81910f7d09e01d9a6216785c26aa844a69f4193427807669883b20f7913e40681926aa844a69f85de176a1b90f7c55284f9aba01d9a620ec8fea400910a0f78b9616a85b616e9a7e68f9aea02e8caa313842e22f870a3e29aee2e787526b986ae0ef83f13e2c3b21b08dc287783f12e7c07669883b22e74b970f790423fa909e01d9a626aa844a69f85de2e5a01d2e7c7521ab86fe82c9a492e5e13e6ae807669883b22e79aee1b08dc20fc80062e54b9f01d9a620ec83be84943df4108f7a427a13e6ae807669883b22e683da0f79a4a0aa8b973e286810f7c0766988c0e6bb8c066b98c126b7909e0f78b9e2e585520ec80a62a8a06a26989e268a812212090224408fae057a1066aa85aa16d9a7e68f80ba00786fe0a982f9841d09e01d9a6211282228419a7d427e13e6ae807669883b24279a7e16a85c217785da6aa9a966ba9a3e12fa1b6406913e3faa1d9846c3b23fa90020fa8002107509f6b0909e6a5a13e6ae807669886b2133909e6a58076698a1d28668fe268f915e179a11a6ba61df0028ba9427e13e6ae8076698859e1749aaa6ba8c4e4278ffa4578fe2850a13e6ae8076698a1db874a1d71ac9ac1874c07669883b20f883e6017808201e80723018c0e6b79a4a68a9ae66bb89e281a61cf0258059872ccba04c852612c61c70508b55831c132831419316ea11201d9a620ec855216d84820499a3d062c18a0098191868c8a286861c3154859a11e9a9586fcc32384611b32aa11986edaea68fa1b732a858a049848186cc5ae317a0d5866c0ba15e83b286c84262e48ba20f9a19a86b61b30ec8ffa3ff915e4588fe240583e62e5a1af049857a120611b15f8c4e846619300882e9806c13a864447b01d9a6213383b2806847a6ba812616f9a3d86acba210b61a709a9a3e229a1a30dc8841867c5026b0619b4458fe1865c3ce1ba8dce1a850ab44090a9864c5a212b618f305a0e9862cbfe3f861873058d16860cbc2322617f22f85aa197617b063a1772748b55)) (q (ReplayFast.packedGroup 6 0x4538f8543ad14e45250b345b90b142ed16e42e508746190e9419d1864194923421892142bd08642b4fbf4408fbd3e7d1023e7507b45790793ecd15e3ec4bab4438ba92ced0fe2ce50eb43d8b3942cd0fa2ce4adb43c8ad93e1d0ee2b64f7b43a8ad9248d0b2248401f3e1801d1cbcf7a007442b0ed84290aec6ea37382ba1cb86a1410cb1a4104f032dc8f01809ce2e80961b70eea1b5806c3ca80660d70f1a0d51a0c3ca1a0609b0f2a09944ec3ce44e495b319895981ec3ca81e44130f08411103c3c2103490f236890d245c8da2454dd72a08dd50b0ca860b044070f08405102c3c210244030f08401110c3c611044470f18445129c3ca129443f0f1843d10ec3c610e44370f184352adca7a2ad4aab29e8aa92acca7a2ac49a323889a1244c8da244493b237893912dc3ca12d44ab0f284a912cc3ca12c44af0f284ad1a9c3ce1a946ab0f386a91a8c3ce1a8469b0f386991a7c3ce1a760170f3a01587ccb1e87c614321da141846c86284661cb0f2a1c986cc3c686c60af0f2a0ad1bbc5121bb60472c7a04588dcb1e2e1623324a8b0188bc99227b622b076a2270d0887e0e162237ff8e59887c086041621b3b689f5885c3061c8616b29e8dfe85a621339ea1a5883c94e2c0620b2a499d93dccdee3dc62072958b81880d17a42fd10642f4f7329c8b6a1f98f7187fd0de45e4f733af82de3dc61fb2c48de283994c35308e5d87dc1c60738059839cb122daa0e587cca622e061ef38b8e5987ae0a23af61e7264a1e329389e56a5ce2a3cd8e6e2da87e6379a1263af516b4518e51435ce2a3cd8e6e2c28de2396914645b90d645a9a95825e09622e593f0f0993d877c88a0e261db18f88b9875cb7238a8ef9874ce8239f8be93f4d09a3f461c30eb83aa4cb518339891424618b724608ef941ace762dc882238c8ef931bcc6e41a61bb39d88221e761ab38b8e61869c89200561a305c8059454c1fa8144a9b29c8a992a9caa641088fa3454f8300791023e0512f3988d2a44b9151437d1064375a8b6be9a6e1149a89430d186430619f0228105403ce86403576f021817d3f1c3ca3f154f720da1514f0d4f60e993c2326976d866ca722c282de37a8b5e2a7504329e90411fbca7a1fb512f36e913244b616b23e8aa5358ce423589061859c836106861678661531068721849ce5a828e12645a4d633a4887a0d0a1421e98d62828614b2c48b6a29c82d23788a9e851d4c239660e729c82d283961430c6a13f0d0838d84ec9922d5612f37d8be9829cb5a82943db0f68e59006c84a3d98019849d16e4514fcf3f3910645e60a739b8e2a29c8b0a378a0a5848ce7237987c23af611b390a1133d89ae9841ca72839cde22a74aaf29e8e062ab60df21e8019834ca1a08260a72a790d6437916e4419146462917a3948ef63598eb5530e066451538f53083a64e3606b1de905680ad16e41a4faf39b8fad414d186414601f34f9ff97ffcfc245050e746190e62b65ffb38d8e3e2fa5af319c8719425d09a4255aef46490cb44c90c96bace7a3c85ae319c83061c65adf3798e596b5ce2e80a5abb2c29a972da8a723788ebe0d88a9d5a8cf6a2e1479f19d879d4e3d6a24e35a7f7df9a633629f05692c88680b5a3f3d78b855a8cc9a5a850072dc883e4015a2b2a08b5564fcc221015157217915602f8389455c85e400891a0ce8059448c85280b51132998b81442cb523b7505b4539059436ce863b74b9b2e69181427c86e3c88b520e0508b02582ea420c0460634c8f3058c8d41dc58a7c250633a488863cb504729e8aad410c8f62a9503f294899227a503b3058d11046ca7a2a941170458022046501f34f8d462fa50171a18799404ce721ed8ebd403c6861e8500734b8efd400c85e3fec31a0e04fef0cf81c60df4feb42690613f7cc6e4354fc732e84ad3f0d1864604b971f68b953ebcb7238c883a3be498324989813e2d16e45a4f7345c8a9e370d14e4364dbf21d831a80b4c6f45b91892e9d1063f74b9f45b8fc52e6d1864224b973cf898739b8ebd246c33e0e043eb02083e91fbc8f62aa468304c85ca7ff447b03d83df3fe915e3e443bf31b8c6a2c040773318d55006ce92005ce423c840130f18c6e848400b2f48bda0af86a5001c076698800a6aaa142006800a6aa855284f9aba01d9a620ec80060f7801269f83be6b884668748fe2457901240e87ee1a0801684e84791fbc3de0029aaa01d9a620ef9ae2119a1d23f8915e404801269f801a15483b22e9847e8299a9519fc6fe384447b6a585c624643db45591063f043bf84f9aba11e9aee37080766988c0e0f7801269f8c5e0f18006006800a6aa87ee317a13e6ae807669883b264f870a1cf874219f83be4119ade44880820f6447b0f7801211e9a7d1fbc442034891919ec13205f447b317a1290f7e13e6ae80768759a61064c09604d817d001c00a6aa81926b588ae00140130029aaa01d9a62112a13e6ae81926b5870e00685520eca1d23f8915e3fe903a107801219e43db) (ReplayFast.packedGroup 6 0x3e289ba8ad8eb5923c98e34a89c24658ef5805cb169228dce805a48d926cdce925cc2638464932c5a487046a486411648f3848c322aa648b411811a0ada48702982e9920c48e14f647f3cd8e6e396ce5a91edffe3bd64770088181267c99e016647328c8a2e2be8b4e0e347ef2c687ed91bc0960278aa987de44287d646b6a3832273361f787da06f910838a0e1831681b64677fe8f29072c1ca07480598dfc09a8df646304a8205807cf228078f25917cb4a279645b21483421e864570d08385914caea2be897d075c9360758a29913e18a109644b00a86a1911cbd238664430ce830e0e0643f3cc88cd350cd4223a610f0cea10d7bcc4be7bc643b0cd87c239c9ad590dc8520e164330c3912190bce5a8288ec986ecd0a3b846db37aa19a0b787be19d86d931be1ba31b906990ac08606064272638a09908c2de744641f12387997f0cf4e7f062470c5a24581ac1da0e15ad719d881e81a9ad58f9e3e674b641b2978b89712c2de712837274664172c295b5904c3964d264033d9a401903d92a34c980d902c8660768389901cd2e34a9801900cb86427cae62ba909d8ffe23664763fb5a6a25a5a563f73d08f4e52263f338ba1f9750cf4e75063ef3d3a1498facb1e29a8b8d530cb0a5308a9d8f9c3627e563e32158e923c8a3df2b98b858f6ca662e263d70e496418f4ce723378ec18f3c1fa0e15ad70c29ad58f2c9a22d55ad72079ad58f1cb3a45e42130848a5e07f634f38ba34d8f0ce8e3cb504b2a786db41286d93eae0b63ea63bf2ba8b858cfcde68cf63bb7a19e8a3939e7d8ebe3ae8efa3ba79b84fe6e463bf12f84ea1399b998eec4ce1349bbd8ebe3ae7609b5e1369d5d8ebe3ae6d684f275963b712f84ee1399ea98ecc4ce1359f058ebc4c61309b658eae32a321a3a72f18e198e8df0e6f684da7a1639f028841330d84118e6cf4234b9fbd8e5ce7e3b860f7029a0f58e4c1e20a7638f3c0a38b7ff8e61251c9622518b01316cc5a3158b018cacc1a8ca63873d098298e0c4ce1399e898dfcc2e14d84118dece2a38b942d8ddd5568d7e35e591637387f89858dbc39e51c636b37a9415888ce6e8888ef98d9ce2a38b95798d8c7a281e87998d7c39e505635b37091723b145271498fc58d5c84e81663533fa91998d3cb0a3788b5a8aa504b43790498d2cdea37995d98d1dffe41a63433f090698cfe126848633b3cd95dd8c6cf3656442ff8c689710bcc2fe00a82f18cdcde2396633300981098cbcd2e3c0510304e91018cacc163ba4f7339b8f71823ccba823632739d882a3be632343aa0258c7c13212b631b024a0f58c5c8e22d5631323989e98c3cafe0e3627f20aa27d403c342403630b0268411248ce2a396401f248801d2eacbaa42a88e98c1c4a21e9630331780221104d4342b8ff534ecd4234e8be98bfcc2a24462fb0cf81ea0df62f724e8b018bcce167ea62ef0b79d15465d0be46562eb3858dee0b787e6744603b306a03a45fcbc6384477b1de907341c917d8b9cdca38462e304a817d8b7ce923cb62db3208e658b5cb2e27062d3175a07d8b3c98e42162cb0278c3224562c70e381f307981f201662c31a58dd588fce3288f62bf30ea0f58aeccae34562b72398dda04662133d7a2118acc8920e062a38a88f018abd0ca4648f018aae1462a762a702789118a8c1961fc8385280ca026bb8ef58a7c12a061629b2d289f18a5ce422248f2d8a4c0be042628f3d38e6e89ece2a89e628b221a2818a1c03a0ba62833a48f213f6d0ca3f6627f34b8efd89ecd2a3bd6277024808627d6273279809e245626f025817d89ac99627962672cb8ef5898cb162df625f4628f8a829625b2c49a95895ce9a806625339b8e2a3bd431301182e90b0c3120b0624f00d8109287ccc228789a1453cc26344431f0c7914d886d04223da219892cb3a46551372c59a3d3e3cf8e44d62470c38059890ce2a88fce6e3be468b3378db50b0c68a0b0623b30c8911388c9922894e173888bb638561af2fea011843c30e0b060df39e8f252abcb162ab60cf39d8ef9831cf5e83760b33078911829cb6a39c87ce3af609f33184b1699c0aa30e841158cce7a3c754f72638a01461c0a6244516f34b88363c051632728b55401ce6e401515f02280922aa51570c780ca2c0514f0c48059452c9ba28090c242d4aa729e8aa544fc31a455513338c94f5443cf4282943eb30483e92e5cb6a2e551070f2a0cd440c3ca84350ff145a0c543ec3b686b50f71159a6543cc45e82750ef0eca0b1426c85258c441f0ed841d109c3b6109442f0ed842d108c3b610844830ee848111fc3ba11f448b0ee848923ac8d223a48f323488f10f9c3b20f943f30ec83f1281cb6e2814a9f29c8a9d2a5ca722a54efb2dc8ef90ddcb760dd4eff2dc8efd3bdcb723bd4a0f2db8a0d280cb6e2804a0b2db8a090fbc3b20fb43e30ec83e141cd09a41c504f426904d2ced1062ce472f44f872d3e6d13e3e64f774588f75428d1624284fe74588fe540ad13240a4f87))) (q (q (ReplayFast.packedGroup 6 0x42e8efa2c9a2d59a3cde63378eb96bacf5e6ba4e53394a0a23ad668b2e08ae228c5fef765a3b27a0587b38b8e2a61e5f577d58de637898397d5d83e37a98f57d3dc8671584ce71b5e977a59ebe7d387727d75e977d59eaa1da9e957d5c7761db9f3d7b5c8de29f8b01058c16205b8059762c5b216a8f2d6f6df2a7fb84ca7b5512f6f68a926ce4e677be9d8a1409f21395defa7c38a927374dbb7409f562a49f6503fe4263e38db903ece2a44b400303e800203f4abf3958abe399668738aa68334aa67f3c09aee90941ef07b90cd497d25e498805999ccb862b9a67199ec87e80b66778ef838999cce7a2258f2199bce2a39d8d2a28062072c7a20599ac38a2ba8b81877c31a877666787f8a95998cae22e0665f2978b822b88aea28a8b4e0df665b2f383c60f28bda35485ed91fcc8253663d338aa47d6b5cb628f443370cd9ad58b6cb128b6660b32ea60910cc3c610c665738c916d953c30e0df43e72fe83e58ecc4be8ec50073ce9005905cb1286a499f3d1899d8e7c13295362b3023840185acb12905500f0c6a2b121dc87640343eb0ec83e943fc3ca43f510f2dc910d851cb162aa61371c0a39d849cb1a85a499f39d8802875493728c8a2e24d899d287ca7a84d4943378a1462a5413f2d5813e287493b38aa12626140cb032894224e514b2639149994c3420df47b71eda3d1993cf6a934664b2f28bba322527b3378ce249e648f28fa48d94ae52a75466474628f8a26161e323688e28785273320927194adafa94a66432c5811998bc8e22f588de2f28a5e98b8a2998fdafa4bf663b23688e229989e5755c39248a5afb23688de2f28bba2c78a6a32289716a2dafa6a2845e11a9d5598de1fe3ae663329989e998bc1e23558a2598acd5628d660f2d48ee194ac392486529334c8d2a4a45afb6be9e5e1139de9754c3920e591a56a0c39248850f7694a60e43d9d521189a816e9e52a6e966270f4a4fe140a521988c78a2d5661f3f4836d986c85a23366173a18ee17bcdef276966133a18b55983da526ab9d921139e1d982c51a345660721388cd1a2ca4a1a24ecb12383fa14e4cbf3148cbe2fa4ebb3ae8b263b250af04e8cc642b63472c4a34686a660300d817d121c09e30a848597fd446207942d149c1321494cd33348be943cc3b643c65fb031810597dc3ca12c8bd6016650b026a50997cc13212965ef308a5eb0268409979c736978cc5e10e65df308a5db0238409975c0f63e78ff1974cbc234565cf0e49261972cc6611065c725a810d10ccbca10c8059970cc5e11065bf03180be17c65bb0e5945d96dcc5e0318441329cca6120580734a980596ccc6610e65af0348435067d7da06793e596ac0c610f65a70318435968cc5e10f56bf34b8d2a5af659f08680b203b55ef57b960e20c96f157bc83e20d95ed966e18a960572320b9721965c80258365930dc81b1963c0b695e658b319843d10ac0b610a65870858181960c0ba164a5795abd6ae5b2882e579657f205970995ecc4e1094cfb33e8be995dd3420e493752b5c3925314717319a0d51c4c7162b5871195cccba146a01995bc07280450af17584ad3e8d0ae3e8606b219a06995acd363bf656738a8f423bd64c30218266930656332b8d0d957c0c26e562433cda24189fce7689f655b6ef9d821419f05955c092307895e244655332e8c2e1488d15953c51e026818d396ce2a396654b19388cd951cc82186841a7875d471aa870569dcc2a30c8ee9694da76119845a11b9a5169ddd4611a845269d5d477519a59950dda213f9bdd94fdd9e13f9bd994ecc361be8e1994de5367a99dbe12f9f0194de53613084e675c653776484ce79f6533331a31d94be52e76f9bf213a9f0194be52e6f384e66dc652f13f84f27645d6333f8ee16f8cc824e35b9702281116d8db626f89e8e13f9b956f8c4ce1349be16d8dd6276984da6d8652b94a9dba1349bed94ac4da1339b6d6e9dea26e984fe75b65270dca09193fe52693f9b9a1359b6593fc4e293f65276fd9dc21349ea9948e52213684fe75d65236eb84ce6dd43e711483e5947cc2e3ba651b00980460bb6517008803a0bb651301380320635c0b944a5167af84da7026517137850a6e765137d79e9a1389be5943c03e0109ff9761de7276184ce7bd650b30b8409941cc3610164ef37aa4ed940ddba6fb84ea7bf64ff1419d6593ec09a10064f71dd9be593cc02e05f61138448ae65a864ef86682de438904e1b764eb1698cc612a5d471179d45939c13691b817d938cc8253064df37a94c1936cc2e10164d72d9815a0db64d32c58b85933ceee8d964cb379958d895c3421e8879a8958385833ce2a83364c7027a4c304a818192fc13206064bb0288ab592dc0a202a8aa992ccbca2f58d5992bcbbe00b8be20ba8e1241164ab3148c865d8cbb2356575f5d88ce2337975d5d8d8563399761929c3ce0f2879a4a562b72d8a2b5928c38a2d38afa28d649f326984d8adce6e3378b162e18f323488a3a263a28e46290ba) (ReplayFast.packedGroup 6 0xbe690f05c82a19d8c7029d8690b02c806208680f56ddcbf643c88ea4288ffd042c0be04280260815b5f6dd9b5d8c3c13e8c369073788e5da02cb1aa0269032089181a3fccca12c4a0b4308fc228268fb3d9a4d1a30c6fa9b7655b02e85661095b776dda55a13984ea6fd655b6dd9bd213fa5596ddc50214184ee6ef5b5f6dda8c26d7850a95668c313da8c16dddd966dd84f277043bf0efa2f5a3dce7a3d78edda3cce321c868ef33284a9a3ac2b20ba626738ba151283ce423cb4a0b2838a0a2b3a265997c1de9975e4320d841a79068e73a48f1d11fccaa161847d176c73617684354eec3a64ee575b3269759333ccce12b58af34a98ada38c03e01281fd99ccf5e99c669328fa6911edcf561ed62c338ea2c1953c33a9534a1f3338a1d939ca7a93964af014a4ad8eae3aa80e47b72d887b5a0fe83e27a68df03a96f98b7c8828b768db151a71e14e41ef24c81eda30c4fa6d94aa32a8a8c1a35c48e1948545a34c8e223689f1a33ce6e3b068cb2a18a821a868c73388ec1a30d14e27c68bf2ba87458c5ca7e8c568bb1369e89a2dcc6235668b37e79eb21329f0da2bcbba2f78e1928bc99228b683739c8ce2a0d49072418aa9a2ac11632590f581cc8828075a2b2faa07268a68a739088623ca6883a209189920c65292068a31f7a4d5a27cc9a60b62af34aa2ae53d689b1c28751a25ce7646061ab320a1a9a24c2d22a7688f00b80520ba688b0e49595a21d0462ad8b1a82a688380a877d95fcae228a47ff1ffa57d460ce2a460687f0288401a1ec65212385e9a0bc652a0b68770f383c61d1681b1a1a819a1cda3e2b99ae9a1bc3f614e686b115a58da19c3ce0f28799a18ce063b9685f87c95956aed18a8198f8a6ae685b32698dda15cc1e322668f9f991463e2a68da14c3920e6a84f3269595a12c5f60348441854c30a20ca151a11cc2a3098119a10c0960bb683f30a8d11394ce6e38a8e51a0ec83e5f468172f08d11999ccd6239a6653f7e2423f7a105828cce282847e31f8a815a0dc7ca3b0683302f80590c0c3020c29575a0bc48e14e682b01a83eda09ca6634850133789011a08cbba016681f220a41d8cdcb0a8cd681b21ca41da05cce23ae681391b8181a03c9ba9ee8eb5a02c8fe457a46e92d80ada01c6461889331841cb5a841680305d89f5828e0a23ae67ff2d690119fecc825c967f718888b9998ca4e9988e219fcca4e2e067ef29a8d21240c90299061bf2aaa1be4114b2f2d88ec22cb89b99facc825c3623332096f9391ce4688c67c7390887a8b7642f38ba42d30cc9262958b1e0bf897230ca7c63b94b7f2c78a562df67e73208abd9f8c7a6268ccce26866679998eb99f7cbae35667db2c590459f5cb1e2498a5625d67d30fe853d9f3c20217a6157237a1559f2ca4a1898f8d9e6cb1691ba239260e1d29e642ff29589262c782fe26067c730a8c1625c488f390888e3cb67c333989c19efcac642c41d729781d59eec8e6376a6419edc4be77367b33dba4d111ec0b611e67af3788ebd9eace0237e901d9e9cdfe41167a3296a0519e7ca3e06ba6913f6ca3e06b83763f6a6919e6cee23b78df680c679726390c2421a7932b194f59e3cbbe2f88e119e2c2a2286828d9e1c09a9b7517f2eb917d9e0cbba2f78e119dfc3be11067172eba7157b5cbca2f78e4a7b54c872ee8bca321662b2f288de2f588e298a677b2ef8bce32262ab2c2a2a99ddc12a9dcc0be07f676f0e7a6998afc0aa8af676b38a8e7620b9181860cbb286067671bda763028840d9d7cc26982675b25a8c959d5ce2a8cb675304a81fd9d3cbb22ed8e9d9d2c2b61a943db38a83da875638b2ef8bda34543db320a3890c9cb120f683259d1e0aa990674310d843a03683bd9cfdf9e7cc84e677d623b2c5904688ea145055cce618e81566f443272c483020c94a1f05184b524bc92e287673b32e84b12c8c3c20f28539271cf623b849bf26f8b2227167373d8a6d18f8cf668f86733320972d5b5cc825b560b3254a0b19cbcc82538672b0ad87a1841cb0a8416727305a71684c67234ed839e53a671f30b840d9c6ccba34367172f08d0d9c4cbb22f48e119bae6ea925670f3728e9e2eca2e597fe5fe20b883a507670b02f81059c1cf66005c86200556f338b8e2a5bc67032ec8bd238366db9baa6d99bfcc967fc66fb3908f299bde0ae04c8b563a384b19bccdce9ad66ef3098c2a2ad66eb2ed8bd234366e732e84a99b8c4961e966df30d840d8c8e32245c66db3098e0d9b5deb67a284e675f66d339e8ee19b3c48e17b66cb215a0496bcd05a6bc66c720ba0cd9b0c8568a060f730aa0f59afc0c604366bb86390f59adcc3638466b31e6872a17b63c3958a3c234366af8b98e121a587a1911cbb291166ab21aa1119a9c4761df4aa72c68aa59a8c63e19193b19a7e0a22af669b32093a51f5c7d63798ebd3e3cd329a48f8e36d66972928d329a48f8e1a2669334ca425260cb1e295898118cc63e18c938d8b5c63e18d938d3bed12644a8fc2)) (q (ReplayFast.packedGroup 6 0x3cc8b862e2896288d938e53f8f428f6950e045932ea1ca73619088be2779aad4f2c3a64f269c70e5820d937c2de93757973d09795a70e4da9418ee9a6fcf3288da9b25e6a11aa6ecf425e064df2d7a4dda6dc3964cb579b3d3a9b63d09799a6dcf5a4f0a9be3d3a402a6ea9b5a6fcf4e54269bb3cca3ea3d3977da6dd3d20e79619a6ccf5a4f04fd715e80ba3f581b23ef900982cc9da82c695f049858a27fa95e122658b16ca5899dfcb021d0a77da6bc28619b48ef01f88ed030c0c204148eb01889ae23a546326b824a51869ab053815a4d269a735f88b99fde9a63269909456e1ee45690969fd69a70eb947592ec0aa92e62974038b528a54f87076a1dd247ce324168f86a3c891e1058c71888cde238aa221a68d9ce3ac99d9a67cd0a985699b0b48a99a65c1da87da46e457828da5cda4a2218e922bfa9720e162038808ec1a64c1960e1698f0d08b55a24cb5ea24680b0b9a809a62c036060698729389e99ffcf6a2e24fcf3f3836d9a9c82a462a02a9a94b3b39c8a723788b3a45ea7fda60cd4e3c964c7276a4c5a5fca1a357696fa5b882620a960da5bd5f220f97099d8cc369d84bf73d093b523acbf623a695b0d08e9222187a543ecc4e32a857ea564ba32ff91163f58ba243e638f2048d363d18e2a8e34f2f22581fa3cb8b4a2d48a362be838da5acdea8aa68c782b8cba87184b1a2dca4603e5bd7a059bd5a0ac3ce0f287ad9d5ca821a962d78b593c218b863a4e85bd79d596456addbd60909ab5a05cde637a96956f3c22a0879a216abdbce0909aad9d5cde259066e33908b018efcbaea0563b39c0914d53bd4ee083636b303a82968dda360909b195d6c77615d870e5eb4cc32c08cc2a2d54ef378a3694eed4ee5d693b987fcc2a2758d1a8bf890e029a4d23b6a7d9521d486808e0227de8d667df54877e09f8e3649f99520d4828eda3b279b54837609dc21329d65515cde2829a1fe841543f95c88ca3ba5427215a111504c05a0d1a6e14fcce2e8fb53af02282729c2468b34a8a4639b868a44993834308fc24d4d4f62b38ef5083d412a5a94568ef88565218f424e094824d4a96a51594128ef884a5098856521884e4fc87f250f820e450a02637690d94e0d412a5a94568ef8856521935221294260c188524e0884e4fc9006463905a44c93ad8efd43e504a96e4e083428ef838151ecb6a1faa8c550fd3529d5948250f94799d5e96a3da945551ee96a5158f665218e6e9d594262c48e2e3cc94123989182450883a20d8fc24e093f28a383428f394799d5d352504839236f9381504d412a5fa755504d43e504918e43aa97e5218e2a3988b124d4543f32093ad504e97e521943ea5a9456a609411a5fe96a515a402a5f49c739ea8f658c89c6380a2b9a60d06a1d29425504d412a5fd382a5bc3924d45413a5a9456a5ba4025219412a5a94564d482f289682ce5208f6a88d94660459a4da5be96a515a4029d5cf4252166a70cc87c69a95ae339c87ca9a9420f3f0a756414a96a5158e2a875a3263c08b3639a943ea5b9426083938221483424d49ae21e8696fa5a9456212874aa5b420f414820e0c2a8f216483759d5e96a5158f629d59485817c342817697b8698b5240369772c79a3d817c87e817697304f8f2da5bd35250482f20b39d1da5ac3aa4d4689711c85411dece721de8ebd9bbcb9a41a659b7e89dce1359eb5948dffa58c4f833e0902193fd15e88e633339b8f3a3bd617720aa895283ca0e39087161d14bab2348ba9845c4ae21384b176ae11643e5cfb9bb8ab641189e22c6a2a55cbc5c6317a0d5334ca7e2a08b3e2d08cd1519d5b65cb80ea5195cf7307891572fc79285d5cb712e8d156e2c9463255b5b2ba873e6cc50ef14090ed6ccc01211080da2c05b2f213a41d4fbe59a0fb423f08f89fe4fb46cf00da3311b1c6c672d835e0d89b8a1129bbd1b1c6c66cb836672e46c71b18366737844a73246c76ce844a6cc46b31b19b5a73d86ce1ac9cf972dc35e0d89b651b1dcb672f9dca1b19da572fc6b61b49da972ddcb672e86ba72f5cf76d69cf61b09d116d6c6d61b286be7d14f1300d80260414c5793fa52214284de6d6473b1ce8c562b98c9625aa96a2ed8e4a3c48b8da5acc56322696725b8115258c962325696330386d601e83eda57c1ba3ef9021a56c426003848195ae4c693089753cfcf3ea3363cf219a3cd6bbdaee95a695721ba111a54d18a3e29ad5a53ccde1888f8da52c0be918668328fa68176bc4d68585cffa529cfe73086b676b5cff1b286b273f694b7739d161af9f49a51c04e00c8185a50c03a0118205a4fcd7e365a001a4dc026a4d62af28fa2ad9a1ca3e9a1573f5b796e244396d95ced73e5ce910e5d0693b9c9854d9a3cf4e9a3642337ba421a4dc13aa36693334b9e41a4bc40e308897d9a3cde69a3692b04e84b5111c0c61114fa33e888e9606ce2a38b9819791c41a7916927829a92345c90ea8cd68230f0a822103691f023a91b308840da45c13a12969132a18a7a) (ReplayFast.packedGroup 6 0x3d08f4e48a9322900a5cd49dc40e4c397ae00c8bd60158bca49da0ce354980e4c682ee4c78f6a34a9d3e0d89fa5603c8da00c805660360cf49d840e4c397ae833876690093169735277103930e5eba0ce49da402a3e839249652771f38e720cca0ce236a1c29908dda829916645c8fc243aa27a8b69275870cb6a2db931e8a38a0246293063e28ec233583a698e820d833c8da489a6426028dda48aa0a639c91663f0a27aa3e92395ebd30e1038a722d797ae39c8de283383321f3a0a64f391664878fc289e923a3d9a04648660cf5d997af5eb922a98f91f30e991f15ebc0322a280560bb930e1d9840e2f58bca3da931635497ae827e09e0b49219827dd3e34a930179ec1763445317a559315780c47610686067805c0f7a89e7a1399d6d6a0e92240458f337891694c3d7f66be929f4a7930d5fdd7f64c3580f851a6421bf82e9602c8da00c8056851a64238182e94f3ce722db898e4f357ff0ea92394a7c3aa4a757f70ea92195f9deb67c484ca7e857df378a9254c3d30e4bdd2f647557cb37892e15d9c2d2515531739e97654c4e14684da6414c3dafa4b452f70e9921545acebe3e29169315e62631552df7999e4e27f9c614a7c3ae46952573d28f564c84eff39d8d2a3bf51eb3a19221103c40e4b783ae4bd9afa47a52230d0a315103c40e49593123a192228c583424c3525710392224a7839249592ab36f87594a7d222103929e4aa8dbe4c3c392495529f23697e24888e2e8fb930d103c40e6a09255103d7de4c4840e3cd9315103d2225f793125f292aa38b840e4a788da852930e5f8e1461bfa6415f7cf6a88d92f54c5e4024c557cb103874a4a7440f2f78bba1ab840e4c397ca9938e115f2c8da990440f0158bde1ab86a61ab8a8aa2b80320158bba10382f61ac57c321982055efd8f234c97dd5ede46e8b85793056814e51d578716ba0d55dec9da060561b028840921bc85e219886e1fc97925de8b1e5a8961a60497be3d0a0ce46390ea5e1980a2c2a1aa5b1561b5e1979239c961a217886621b8f4e5ed97c260397fe38b8b5a3788cde5f1e9223ad57b75e4961a21987f2890918a3e297763d397b25fd577b5869792219886e1fc97ee5f88f42833918a3e2977a5fa97b31f39ad55dec7f25e4886e21997ee3d0a0ce46390ea21797b25a88b065de561b219a1f258693ea0e995215ebcb1e5a857835e093f55e4c852219961a4f883a6546578b5e293915e3c12a91da4615e2c3a6531577f5df96b55e0c3a654c577f03a95215ddcf368908de2897561b99797825dd8852217886621b87f258697ae5f097b639d8f3a34a977e3bf561b5e0977621996195e1c8c2934561b38b8f4e85296195e0c86621b978260496a22c797ed5e0cf4221488665e097ca5a88b1e5f1578339d977621788661fca1d65dfd18e43a88c28fa8b125ec977b86a96b55ddc8665dd95325a88b1e548577721b886654d8852546885e5458f3641a918a3e28f361f3a0a66b58de2549a82654b57731bea51e102576b3cda221586c8c2934a3ea5f95617416a8f117ec1da88aa06a902865617e8b460cf8aea2bf9b322f08c6612c85f517ec1da88aa06a19585ea17e833e827550b0d983626d155077da836670355035a88aea44854ff221a87153ec2ce2d7a9694f5c2de2d78e2aa5a53d32d389e5280ce6e38a8a3e263a28e34a93ba280468b39b8b623378a4a2638d2a1a2938209390b627053cf8f19ad54eee7be462515345493ba53e53cb07ea225454d1524f08c9a87053c72c28de290b53bb45483aa4f0508302590820bb515345493c54d8c98e38a8e6e2dca252280918a4648ac64d851532c796a2454950a3268b1e5a893d14d8d0b2432832aa64a425454d1522d98b1e5a8a1f2346936290089c633793ba5438e6e38a93ca062932e0548a4a9239c1e29595014f2ce2a39b8cde2d989c69fba65e5419502443835e92353bb9008c9a0e993d6584820e8ada2064f351534d8a1f253fa40287c97922c796a25e389c64f2a28e89497863498d2e29591524ee53cb2c796a287c978e462a066839978a9fb93c94d8d3625248c9aa6d53630e983924d896168fa8f6658756172c796a24d8961a9fb9616584c2d244353c753e93c60e49612900a65e5e097765da977e8a3918a819a0e65dea2b6a0997715dae4025e08b72997977627196a23da8aea2c5a3da38a9122902977a5dc976a4ee8a722d7898e0cc8e76892a3254f1c3a64f166fb224a6f99f7ccae9f7a2b9104e4b610460f33cc8b890efe0f20ef69bf168a915a6cc30644c5be37859c7215e9e6d50fc73696c53d30e993d10aece8621483421e987a2448a45623382ba50f579b10ea5b238f96315e5c43a96b84362f2802281b576701380560d3a315271dbe2a6fa9b25e6875a3cc8b862b9a4d25d9a9ce2719795a73cf329349506a6ee3da6abc3a608357673cc979aa6fa9b21d6a2365d98f322e18ae688d9aae26989c6a6e5aaf38b8b5e3cca2366ab82d2530a9baa72cddaa3d5aaf)))) (q (q (q (ReplayFast.packedGroup 6 0x65c490f669825e87883d22a399c62438a5629a853a01a84624a38fe22ff8a8e67185aa6678c5e3fc8f9e870996603484421cd8b462bd812a0e08201243c90e6694a8f118806a4a38ff23e7a1c2659871666780b609580f5243c06a118928e3f88bfe16a999e3178c8e35c99c116ac56aa1a425f66e8daa66f825e01a84624a38ff23e7a1c203d996602d999e317871684c99c635b99c103ee27a180993a2d18b422cf8a7a2bb8af22bd890e19aa2c228ea08e11a844e66f999e0f18c5e86c9d8a16c85aa325a14e33499660df8a3666c8952306822a0dc99b6672820e4e2937e2a380f9823c06a2d18af64a38fe23fc8bfe3e7a316659837e02c822a4d7a08e4e8528f87884ba4a362c364e806a87884ba8b0a3c64a3e0120f88c0e2fe86ae672928e66f63c766e8fe23fc8bfe3e7a31665980b208c80f58c5c55216f85ae671a58e667490f085993a2d18af68c5827a29a8a660df996602c890e11a8c9666f490f01aa1e212e8a7a8f18ff280483ea2fb890e66d63c73e780ee0e483aa57d63172b78b818b0d93a2bb8ade11a844e66f999e3258c5ea158975878e2c287891528c5994e19b8ade0a18b818c5c4fe66b62db11393ed8b0e1e289ecade897c8ca2e162533b6a3b1888ca8229e8e194a3ca8229e928d878d9a666b84e645461c302c822e03d60cf025a91147ac56647a4a7f0218a7e2a1812aa0c609f2b78b55823c3a203b607327fa582802d00a3ef81b97f3c4c26fd5e837a09fce6e484de6ef5fcf14284e279b5e836f49e821369f057f2e0aa9d881197b5cbae2ec8d5579ec04201381fd6f1cc26152528f3068e1933bcdf233b478f1e3a62144bd12e6f1528b103a2064a351bb46e928a18991d546ec62219191b96d6cafe6d65daf3a4a07108fc57208f5b7701b9b7574ec12aa4d5d272c2a9054acc6264ac49432d68941350c0823505227018a59d179c5e648951f309691f13cfcb6a3cf53033d093016d3cf4289e531750993156b7cb0ea665abb2c5a4fd603cc0676b57ff369a93d23ccc1223c4ca71328ca553dc522823543f177943d4d8c26e9315323099a77543bcb0ea244c0b1b290ed23bcc0a23b531f3cda2514c1e62a10352ff98b840d4bec08ea3052f714aa5ed4bcc53694249a305189a1333c14633352e3878840d187c61e18293c103ecf4203e52cb2dba7954b0c8729ac4f8f28f8f8d4afcf4299b52b3068a69503fca3e03f49432c289414abcb126b75293068a7c949dcf429a147d73d487d549ccf5a9f948f302088f1499c0868b852630b49559495ce968b04d433048d420fa5253031a58948ac0a21bd8401226c89a21b889d1c5c5e21c54ca7156812632949b301c89b2089815d489cf16a5f521f20da681486c3a653951f309582426f251eb1128236192903682d8f7e8048b9295651a7028a4420ba4f2f3538f2d439ca6699a506321386562334c872f58bba53d4bcb2b9963119fe0067f28a9274e440f94a927610380322f580562f2867e32190e64b291a660292be0bb906288d980d418d276321920e4698f6a41851a7321927619f90e64b2920e4b091a658492bd469d276321840e19f90e64b2920e2c488da9908dda34aa3d1439d20e90090630ea92b9321c67e36f840e19f92262ba83428978c86418a40221490e647a91a687c921a4c896124be51eb47c9229469cf4e47a923a469921e34a8a462da936147ad1ea4ac96124ab524b378a3d147ace2e3d38b6a8fb931e4c1820e34a8a424d850e72369261418cc8643992f5321d0e6103867e4898afe6bea22a92c90624a492d200c805647a82ee321927274983627e350e719f8342897926649588a210388da00c8bd62f780562f28bba1d597e23838d523db82ee49490e634aa00a4929fcd499c67e0d0a0cd489c67e692867e0d0a25e7b58b062c59226448a02e4ba92e24bc87f25da522719f9ed62c58b1e2c18342897a02e4bf87f222892523d4a222439c3aa4894aab38b8306439470304687022aa51eb4488aea23691ea498d25a49888da04652631bf8aa9496c8da00c80560baa7822ac52535ff92f1492ca9274f52034809061490e28a480cafe692467f19f91af49283ae46b8c9a4934b973788f5238aa9222e5467f480925a19f980a498467f480925a236a6428518bde2ee8ea219f5203480925249852034808a8a49d924210380322f580562f28f6a50982ee8119266603cd523d0a09d494d276490840e3d3a3e24998e6e6aea28d480ca8a00c8bd62f7804e2ee92524939afa46b818205492024988d0e8708e0e3789c39480d2521039276490980e4939afa46b815200c804e0608a8a2f580562f2942648082ee3549b4d603cd266038d2a499580f3d9a6c953de63a79e980d2b3cd2a53d8ace8cc625f2388a7e984624b34a8f4a3c0468b3ce86896d3c2d26d361c34948cde49860cf3a4a3153cfc7da3cf580f23688e298c57af2a49d094c6c34290d530339da27949dd30e49d8f423cc87664c6931688d93014c8c3a647f531b) (ReplayFast.packedGroup 6 0xd2c4ae33384aa0d28b555fbe6aa50984a958dcaf28c3461318488b9461e642461a7d93aeccde3d58eb958ac5d602f8a1a09d881704e8205203c80e204881658a480f5fb880e5a243df03b83de963504b2fe846a8044fcf13484da6654e8b2eba5d1322c26a9184b333088c89218cb322cda202270469f19582a1178c5c60a343371a799be178869e3d98fce0cd96363a28e7a3798f1a38588620b39d41218cb6a3d3986a45c90ea9f994e1178c69e3f388620cd96361f38a8a0bc85e23908759178ce7a2a28e160b78dee9008f6621a8b6a3ca8b8688d8aea2c1875a412999e19c99b21788745384ce8a3a3901e919486367182f23f3869e58d83366b388620e48e1290e9571218c3922188e7a3d98e1671282de54b88263799fc1712dc4a54b88263799d19712cdee7505acf6718fce1a796360cd9ace90094b6384c2de3845acf1a799c60bc8fce0cd8e7a0b38f66900a8163859d413f3cfce0cd8f4e579869e58d83363d99ace32695456b3c392934976659055e766a8f0e5264ad72b595e53a9dace6b48ea66b25bc73208f0564edf6a64e9f49672c3c60f285ed671e8fa1a759c3052a89566fe8fa0bc59bb008a28566ccdee71259ab0e483964cd593b1dd9eb53c3c3a64da4f079a7a0a5384cf4e51548fb64e9a791a7c69e2d488fa550839258e900e1d648fb39e833658d87ce1a78e8a2d48f0ea268e1266c8dda7d58c9a66aa6429348d222c5a82602989123c18a5e23e4f0f0cd96361f3869e3a28e7a3a4a74a66a4e1339e833658d87ce1a78e8aa268e1266a8f0e66de4d20bc4e130cd96361f3869e3a28e7a2d499b266a82f2384a4d166acf1a65982de0b395a1384c3120bc82c639e8e920cd96361f3869e3a28e8e3cc879e05299aa2c5911232699a638484b6a3f8652153a8463434313009831166cd9ae40395620e9942166be5760e983965294e137ac9d663848c2666b59ab11c99aa1dd9f66384a6b63099db266bc54a98993c166adf46384a6b66d89bc64f059a79ada745663c3be1d1586b3d3a12158dc3362da869e3a48e6a58d981e3798f4e1f98ebe45c90ea663965e3a48b52403986a809957d663c39255f56376638e9290096360e4953d663c3361f98b6a3a48e6a3798f4e3af917a437a19a663a402a3e9665663ce920e4a8fa562509f0e594593c2cc1e30681190cdc3363c28f66a2987590cdcfce0cd869e39e839259e4fcf9008b5240387550cdcf0a3f3869e39e95a60cda40252e433739e8e9256387be39a8f66a29833655d4f0b39e8f0a427a23656e509f1a78e7a3a4909e62aa4020e49669427cf0a934909d23ecbae2d0a486046803a0ab88fa8bd509f3c2998e8fa82f23f387be0b3869e39e8b8638599664278392667cc96a05a09274a598f0bc8fce1ef82ce3c2869e39e8b86659909e661c3a665cc3924e159673859f567444fcf1a78e7a60f8fce90096453f3ce7a3f3594f00a810d3f3c392555469f4478b52403869e0e683aa52649c70bc86b11f5c53a8eb89c51a7c69e2d4900e447469f1a78e6a2da839a1f5917a437a19a0ea83ae3f394b564ed93a78b506f0ea83ae3f3cd224c98a6a52a4f1b2c5a1bd1e7cb6a0cc8fce829469f1a7839a39e83aa52e4713a0f8d191a7ce9239e869e0ea958d1a7ce923a28b52403869e39e87d21c486760ea95751c4cb524038e7a0ea95763a38e7a3a48e6a1fd879e7ce906e3c688964169f421c49532164857e71fa92a7a3593b11a9d49608ca869d5537f293899289ca22d4a3ca5e8e450ab0bca2ed3fcd6ca20e95e5334cd024544a8f87c8c95108c56a1084a831c2875d26dd9866838a9267f447b11e85a9243ceb268246bb1168cd11adc54e454452f1519151091c36609144233138421091c35e65e40fb03e998e09186f6243425f16a856a115a0d9091c25e65380fa663809aa46824666980fa663a37e6708d9666f42f72a49861097c14a09180fa663825e028a8da48a425f0bd99ad091c0fa6638b462d08a822a182461b886a61a887261e9424703e998e09199ae14a994e09786f60bdc36a65c425f03e998e09199ae66a825e2d08b461ea852e670852a6538b3e83e99b627c89b660887b21da983222f99b1097c0fa66386b61ae99729d899c9091c0fa66396ba672824603e922a663424703e998e65c824666fa5ee2a3424765c80fa663a0c266d8a922bb8ade0918c7625f993a29e832256d424703e998e0238b462d08a7aa3099ca0919972097a5da8aca0c230b86e266d99c23b999ae1ea8a923ac98ca1f19151097c0fa663824665c852a2a342470238a7a2a186f60bd40fb097997209180f9334cc4a9564a8f0d7994d243c25e65c48ef0fc8ff242a88ed097c36266b424729e8a8602282ed03ed93a03e99a6097806a118928e3fc8f9e87883d28709966091853a09b82564e9424703e99a664e846201a928e3fc8f9e8709966243825e2bb8ade29a8a6225f936201a99a6118928e3fc8f9e87883d229e994e150824683d800208382d2)) (q (ReplayFast.packedGroup 6 0x4443273488a5ea3e8bae0328e0a9fb8c960c98b1629e83be1f040cb389874a032414b217a1f5032e7da2c580caa3ea8269fb91862eb8bbe2ed811a0298c9629e8e4a6cc90f69fba8fa5cda8fa9fb92fe3488a5e28ea4d23cca8269939732230a1f639a93820524e6b537839257f414b05296e9389c75a0328b16a09a7ee461a8462ed8bb22eb811a9f680a632583263488a5ea3ea64e29e82eaa3a96c200e90023a78e26920843e43d87c1389d08a45440cb3488a5ea3ea8269fb91862eb8b162ed811a9f680a69578112032a08a00e8e4a1d2a485371e0aa1c04abf8b996c10efd0f66d683be1d08dc50c9e7eea0986ae2af8e6a0c9a64e3c2a14e3488a5e28ea4d23cc8e269fe87e67e24e273798e6e2d893823ad917243aa7e65ca4abf9fba8269348f323488a5e0c98e6a337a7fa3378de639b8abe4508fc26d398fd0c9ce6aa09a7eea3e93ba9fb8b169348d22a09a8fa99386ae853a10a2328e6a379a17a4bf8a7a7f297ea6ae8282457913e0b180e23cc9b961539b5e455950e5878e260c957eb9fb8b16a0986ae7f2a4d2a3ea64e8538f0a23297363209f266bd846277953bb33799093c2cb1680e8f0a461538334a8e6e2d88cde263938242d9166a034eff20b8efd39ae826993a7ee641a7ee993a826a3e8d2229793ba62d86ae8538a7a669a1ce196a4824aa853e153849a05ba79a5b08e6a64ba1e2959919243299125a1a79e5fa61e35a78392578592f601992e34c9811601cd2e60161cf454a64ea0986ae669a7ee853a4d2232a1ce422d08a6d761cf9e69b5d669cd222978b169fb8a7a82aa4b6669a1469908bd237296c17f2e4b67f2a6dea2153bb1d98c9a993a826a3e8d2228e8a5e4ee98b585ecbbe9e391854eec33264899066448b7239d8b664afd30226393ba4af614f2c5a6eaa119185024d0022d3885e0c6a65e10391128f68a662b9a87687d817227a809223282a1842c6ae1d660f70f283ce2138799835e146276a261607dfee607469b1a8869aa328dd2a63608f026a9197fbc7da1ec9825607d81e1f3983d7f3dad2773846a7e544e37009fa21389eb57b0c0960228291768c29e02182996dfdb7e76884e613a9bfd768e53e7c35b7f7729d9e13c9b7d703dc0e7b084ce7685ec37b09db9371cdc63925fc396ba5a60a35fbf00880360635fab6a984ce6a35f6773784be7345f4b2b88ae631c5f477ab857271a5f433a187a97cedf3a7ad84f26ee5f3b13184c27005ec370384c27635da37a884be7bf5d779b59d769ed9f1175de3821309da1757c8de2388a2610354835209ec275784c213d9d75757dd961379d5d7b0d4828ed85027fb5e831a3a109782c13212c5d8b04ca115750e6e6a3b8ee174accaaa575d1f747a54213984f26e05d1f7009dce13a9f116ede3a26ed9bfe1319eb16edc4f21309bb56ebde827479bae1319fcd6ebdd1e7aa84f26eb5d1f13d84fa1329b99746c5667825c7f29e8b553f2c2de8668fcaa285c4b34b9ec16b3c1f281b59c705097a782796a15e2c3a650657535e982d254457170cc8e7611d882aa20a3255c0cf6a8f64413699841204642bf00a82be85e56ff011802a05f56cb30da3095b0c312a3aa3c95afc63a50556af3518e3e8b756ab0e496092f2cbca2e156a78a587160e2560702f8f1208155ef3ce99bd57ad60e582910e5814fdb0c28fd9541e4d20be53ab2d4a1b94e3ce6e991a1d54d7d3aa33793b1486d21a4ec4ff35d08cde5d547c357a8392532477b0cc877907ac8ca9348ff207a864e196875a46d935e385938e54196e25d4975637b8f4e7ea87c246c8dbe5c2550720a883e57b95065818dbe5c055073788b0a54155ef5828dbe5c1550734ba3d14e3d4c65a996ca5b196c20b5910d4d7d35e23288be07a865a1938ff2934875a46d96a22b98aea3b78ee21468d023868bc637387461e6a0d699da96e5e2535f23281ea1938ff2934875a46d8b5288d90024d78e86a5b96ad4d7d35e4e394e25b69752896974d4e3d38e583839253a538f20f8e2a523960a824a1f94d7d4c65b296c658496c146dc3369c14ff3196864e23288be3fc8acd46ce7225834ff3900a6762e2a97e5e2a39a4e341eb19681ea2b3cace4d7948d2b3c3964d79329249d5ee3fc96a907ad6be196864e23288be1d28ace07a94c653394ea34b88367ef8d5e536892699da1f22c78a5695a950507ac74a5af865a19388ca22f8ace5e283a691091b246d93b64e68d2e20d95067ef9f6a357836299d81ea07da1ce74756bf900865a5af935f0e483a64d756bf4caa4020e5948d2b3c65a22f8f423d38ace4e3d4ea3cfc3a64ed4acf84494e64ec839e900960926fcf6e2e2414b39b8e329348f323488a5e28e99be05290c64628ace3eb8ef65bf960288a96bd052ccde39b8b669348f323488a5e28ea7ee2c5911242e8f8a3cf947a3ad938e376a6429f688e6029a0aa8bf89be26e814a263854e196971566fd06a1f3a951218ca4a33788612c9cb2639659b32938b89667cde287aa335) (ReplayFast.packedGroup 6 0x11cc47217b535334e82094afe0ba60351b70a289f5464d4ba0e59355431c3ae431513f0ea83ae4d550cb1ec87da51050c70e693252cbcf8a42e8cde3ae8a922cb41f78be81f601650b32b7a139389c98e28f8b6634b8b720cca27e39d8e25418ca3a3bf50073718b81392ca3e5ec8d323924f0b3c290060eb95b6326820d401c3aa3c24fdb2ff90f13c2c09256883a6a16820d3bfce762dc92bd3beda4a2ba911104fc8860d08e929159a4a4808aea2bd911204f4e4b4b29165371c8920c68e42298900e8a5838a2d18b52288a1a62de8b012d2e4be14f4ac721aa981281cb4a2d3a3550a6c022a6240930248e6a2b1820e054829a2818dbe54083429008b662928dc6576913e57795723378e6e38ca48e573a3ce54b862634b88363be8db5371daae2b1c0920a68a060d0a06a900a65e3578dc6214a02e2ba931a0658dbe5408e6a3268b826478a3a96b8ac6600974679098952b1e42643291924c79919281ca062b18f6a0248e6a0a694b61d98f0aa71a41a41895ce54b81ae20f9275281ca062b14dc7901a40d2b1c29a0248ac652da9c644f94b6371952e39a95da3378b6639295de39b9006462918e3e2905a3b087e6554874a55ca2665384e4b39a95da3378f660d5a3ea196a47e346a6fd371d5da19583568ce95da19583565778e6e52d8c9a5388c8285a9a96460955220e874a55c43573d983552b1daae0e48c9a5a0435721588cd0a6ce4a0d5a4020a68f6a88d8dc50d5cac60a68f6a0d58efe52d4dc73d0991d2b1d912392829a0248e6a0d594b62b18dc50d5daae0d58299392c29a3da8e4a88d98b23daa2363f695b5422c86607ea6753f6c3320248e6a2d99aae5a88aea3daa236900a65e9028d5e643a7fe28e8f6a2db898e3f68e7634a9a1242c90c646293513f6cf6a8ff4e4b0a699124228f6a0248e6a2d98a0652d8e4a3bfd5ce906a9c5392cb762638a3e2b195de39d8d2a3bf8e27462919242c90ca9e44ac7846a1129aa95721fc8fda54b4a076ab83573daa3ea640429b0a691b60d5429b0a68f4e0d5d642900809239a8b660d5958a57695de0cc87ce66f8b726b59572459831a2178fc20e2a27e54b81fa28095cd0d5d64290096520d598ca62699328d18c825d343570248e6a2819aae39b8b720248e6a2d9a65e2b198c638a8cde28083569234ac70248e6a0cc8b722d999be2809895281e4022d998ce3928cde0cc87ce39c8e263b0992a647916628f93ce43092ca0e98ac634c820e281886e29a819699a5653590a4020248e6a400832a0e9820e9978f8632696522d9991e2dc966628098c5599cb661f38b726b591663f0a27e2809801594cc9a646564359095da56287ce52d809239a9ad64598fc29b195de3d98396083a3ea56d56430248e6a0e496665a599a65a6964266f9651669c3920e9820e3d9a3ea5a059130cb833259956430e486ca59058ff1fa9bf55facb4a2d387a1005c33600556c3056a7c1024c0923cca3da08396c2371913ea5598fd5b0c0923cca9b946de4023d38f4264c4dc73d095dd024d1b687c80925b091222ba911237156c387c968146de1f20e495b5024c09287c98b1371d1b6083429b5a58392576409387c80920a6820e8f68f66647429b64483a690095dd024c0920a6915287c8e7646d820e44497022ba8dc65b0906a902990255c4dc74628f8a51e9919024d7ea0249912083a3da3d98dc657758ff0e594b5024e4020249aae57757eb87c8eee46d820e44497022c1809259083925fa564363f874a59059130e583a652d51b70e995b52afe6a689f429b0a6a4023d9a046325a3da08381165199afe0e5a0911b2c74a46d429b0a6a1f2647429b2af86ca1d9a1f264483a6083865a29992fe8f688c264081760a682a22c881da87d95fe826a275644ce7655ca47e85aa901640c3925a04abf1d286cb1d686ca8f68f6a1b28abe02491122c198fe0e497ea57758ff8fe94b52afd552024a3d51b2c2f208398fe87c8abe3428f6a3ba8ee239f81165198e1a6939ad230d86ca69c4abf1efa1f232581165198abe6b158ff0e995515fae72e9da57bb33599c15bae44207c83895b0d06a89f97b958dc8662335073a0d90726b84b9b2e6a65528dca36103561f2fa8d069f455ff05ea86d283c6863a48a0d570cd364c753bb059a1a1461c9da1535157123a95944fcf4e576508b59983925624f0b57794265624eb73a48eb539ace6a0e995c13adc342221a28a58da04939ac20e3269901392c98e64a8e270e98392083a65e5a64dc70e496992afcc8291fa7325cc96125cd40cb9fb8b16a0980ca3719fc9032e4d223280c90efc3be2af9dbe1429b712afc5021419bf10efdc2a77984fe7e240cba09a64e2c580ca91b814a3469b5e454414b153853aa11a719032c0ca9fba826993a23a05286fe9e3414b052a7eea09a23a03286fe1d64327268878d052e7eea09a23a032a8fa4bf8d22297a64e29e814a0c983be9c48abd0efe7eea09a23a1bf80c90c9e7eea09a23a0328e0a0c9a286))) (q (q (ReplayFast.packedGroup 6 0x4c9413f1f683aa3d48de22c28b2e04f949652788064564b2f4ce9332201a8062ab430f0c382ae0ea8de20eb8b5e2c28a724d687d254d9592997833239c8fd61fe95d6459917a2db90665a590864379ae29fd898a2a5950e228ca6605da3110c3c8a23db87da0ab83aa0eb935a8f6830d2abe09687b4aa75468a1738b9011204c3aa8d9901256447d30ea94bd0b8c39a04683ae0b88f5a3c2829638b87d20ea881252fa97652a48132048c9a559a21256f4813842a2124d647d31ab811a3858f0a37a82de1f482f274442e30468f4638a82963c242af0468f090a5cb5e0b7a969046c3aa0b882ae3818812046839a0eb8d2228e829628590c652894ae29783322d98efe52c4a170b882ae38188120eb82963488a3a0468a16326a2064d2933e5de934d285c2e20ab8e0634888120eb829628e811a4d1a65e56b95825de95b10a5cb1641091124d1411b0ab82e22ab82e62c58e06046a0420a590c64448c9a8bf42970b882ae381a0423358e862048e2a2c5811a2398aae0b98a7a0d088760a58cb68bf8aa632692622cb83ae881934a4d38b6646548130b891360eb935a32695bd0a5c3420a542af0ea8a16326966628582ae32690c50abc3aa2858c9a0ab88125dc96520eb8d22881934a4cf934e28e977b2d997955dcd1360b848133d68a1632687d20ab82e25dc965238a83ae8818dbe4d2934e4ce880a204a6824cc81968894a170ea8a155dccf5e3ad4a17285839a52a4a1755182ae1f48a169978d2228e977256b95b22d9977a56097970cc8efd5dee22a36f952220495655dcc2e22c59a3e56f4a170eb93450abc2e26028b1629e97728118a6284987ee41088f6886831266ea88e37d8eda279a46e01689960ab8a155dcc3aea0983aa4d14a172fa892a31689710b8c39a0b88a16371cc9a3824a1743182e393482e22c58a7a228831a2858f6e288a6e1285c2e20c6a4d23488b1629e88a23db900e2248e428a58dc60cf833aa1d8b022858a6e855a80a1d84f5728f8f555dad77210056430279779404cb5a40449377578935576cbae8e954df1f49fed26cc50626c45fb21985f93f5cb5a3f553c72c297694b2caf66d64bcb3d78bc9412c06a41252670999265469c6f29bc511f2d79add176c0d217650cb027a0b1424c5be09ea0d1247cb72247508f1bd91a5280cf36280506f3d0a8b53d5cf56a5350133d49a813fecb5a4f14aab2c48aa926cc11e26c45fb3e185f93f5cf524044abb0f197951fdc1263f542d70b5a9690b8c2e222887f6a14a7ee38247f70b890c51edcc5645442e30ea82e241ba7ee56e42e341ba7ee0b883aa55983aa1f68b6a3488a5e9fba8269348f3228e8e2e560833239c87f61ed90ea56b95b22639ad64f38ffa4598aba42392caa698e611edc7f6424917287687b6537506f0eb964244782e20eb90ca9348f323488a3a2288b6a3db83aa4cf933a46787f64d1a1f2881a80a4d2934e55c898ea018ffa5764e0b0ea94a91ebdd060d79bf10b8c2e20e6906d0b8e4d229e88a20b898c63db42e39348d222c5a7f22998f6e38282e10e1cc825cc42e33a4834236f82e269288860e1a0160c588161eb58b32c5854e14f8132a0442e329e98c636f82e1603e41e123868e5a085f55eec312603a192081431f2c58a7a9f68f1a2418e3a373831e663540f0e694a1488d40e50293825064ff76999311382ca0e22183423a48a7a382a13a0b8980d384c8963844cef33b8ff50a5ce8629e8e06a1882969904e0b29e83423a48b56265899a221a82a4888b163b0a246016a13e035a08a9438e0a24042e321f83423a49222a0a887e0d08b1629e8e925ee8b563b0899a891a2c60b898b1631c342a5c58b31a3a10d5eee0165ee57470769746a65519728f898e892919626e57bb3a488821e84ec30b98905288c8920c68c9a8a58a220e2454391ba4b6150477f1df97ba3b04a3723788e228d589b2759fa1384ce128074ffb33790ba3e289ba9ee8eb93d2c80a3d28ff9625ca4e617477b2da8779573c48e573580fa50a03d2acc8fe2ac580329ea846838574f28a840d5d1c3c60f285e95a6ccb634450c70ea90c53fec7b23fe56972dba2cd5a0c1d207281620fda82d599c3ae4cd558b12383f614f48bb2a29589204c8123d2862222e4b9b0ea933d22ecb9a22e4e232938e21594c3ae4d656430ea935558cc3a652255df0eb83aa4d652630d0887e816512b0b792613fee6ee8764db7299a801341c88a3fe4b2f204880a545430f2a294be5728f56997a22a33795d6357953628f8d32188a94e36d819644a95be9948b2e29a830e7489ec20bb4a9f8dc8a9d33ecd0633e55db42388b933cce7a7588ee23b78cf29eaa521573e84a9b34d63385a421283c892390831aa1d8686283a81e3584a0f0c68a0e85055b712b8026102558b0b7975155cc8963cba4421039acd3cbc8963cb81fa2bf8389554df3a7c4552f58c8cf67fe507771c907679b54e37119cce15e9cc5151c53e8238545407c53e9e1854517bcd4e103901d) (ReplayFast.packedGroup 6 0x1d68dbe400832a326a206511947651f8b128cf8aca4f347fb0e9a25a1ec80ca51a47b302482f2358469b28f9381150c1f6046a7b23c282f27d58e160b49d1111cc3a650041f711c81f5124cd3629081a299f447311c915111fd44a87c944d11cc47211f8f6a1939636124a61a22444933da864e981447f11c811a55095aa5298e2a81787fa11f82970a595a111fc11a222831a484921629e8b162e196ea910a46e92da4865658eda37f8df63918bea124854911cc11a11c94a63da94be5258d2e7e98d5e2df94a911cc4723da96a22c58b1e02482f274582de5514473046951e55095aa38a847255f8e7620aa326462a06686695a2565a2069fba1f2567934256681a21ec447336f875507dd15207d847211f85421a694a252e949a0ea8de645e917243790ea8668092032a7e62b3469b1938f868778d0607e832a1a6874602482f238588122d795564d582de8d2a19a73b90e2093a61d204cb6a39b8812553a7ae4598fc28a348132c28f711d1e1de07e840e216a4420c6864e2c5a4ae92496ea45f913a91ba4b614e814a15385c633e8e3a1d1469b2629559150c11a569811a55f95420ea833b45e90de866833911fc472150864e36f94ba52f949a38a8e6e21c848e1e686961d9870a154811a2028de6210869a41f91668328fc23bd847e7aca49640745430468dbe58e967a59f8de61a6917243aa7e657d44731508802193889211c87822da8e6e19d80922c2a7ae3dc916654ea34254f4783563957631b955519dc866910a492376a4ce39b869a4598fc23bd8d261c7878241a867654f47838a3956d1c7c8668f381fa928467731ba28e560a2065614473219a442578957a564955a2da833239c86768d982960eaa33e02491662b0a49241490661c795be45fa7121e084168818d5211c4803046a7b27d58f6e8bc469b2da8985150c48e1508a06213879a1a6949e52f8e32526a0160a580911a6e4321a6454304695aa5588e3255082960cee7b256841f71d6894204681f6550949a544953e5569556400882a0ce880215087d107dc94220488a2400831a217833e0ce838a26281f6563953239d882a875918a463a06643aa19a02480ca348a4924d58ddaa5fa7e634b862607a9f19150cdda924809107dcb6a3798986459917a45c8fc243790ea4c7a19a0248b164968d22924a4ae9c484b634b951a9f9930207a952a29381f6881a14e150498b578959237983aa45c90ea9f994e9204c11a55f95a6547881256a49432508dbe526494336f88a352e94be5258b6a37989864598fc234b931d224d49e52f949a31b94a1201c806557951654e9576204c82a202cde61f44807201953e55599be552a1f2551480731ba4ca563951a20d87d1200d53e5dd95551fec11a55f95425588c6e56a47db42a80911f4cb6a4e347b36bba6911dec1525c4462338aa32e7ffa1a9184c40e07793050ebc04a93c43ab2daa1210e6ce6e51e411b0e681190c3cb5e2d98e6904fded64df411b04f830e0468dc504fc30e431811b3d1811a3c28b5e0eb83aa04f862232695821ec899e200919a425877a5598f865488612536477b3d294d9188d3464cf8b1e881a1f20cc8b824d390624d2413f0ea83ae0468f0a2c2813e1888c9a997a22a56c952291fa38d188cdbe0d08e8638a8f464d1933a881a1f2202934e4d2a24a9a0a2ae46381962b4905a915a6521c68af619c83261ea430f0c3813e18887da3d7a3ea38246230468f0a2c2830e04f8c9a1fe87b21de8f5e39ea1a6a1ca6721fc8f5a0ea956654886221f447fb0c3813e32687da53f83aa56047db0c3877b32683aa56f430f0c395de0eb87da1de83aa04fa6724c947db04fa212431477b1de87b20eb811a3c2813e0ea8b0a4cca8064ce87fa3d687d3a728aad1dec3ae2e6430f0ea83ae04f90c653f93590b8cb0a3788a9d04fc13e0c3913e04fc13e0468b963c2413f0b8813e0c3c3aa32695b90b8c13e44f42af194980d04fc39a0c3813e1f682ae0ea8de20eb82e21de87d23e1949a2628f52a06948e524a0a249c47d33d48a0e4cf9bc64ca477b3d4877a1f4949e38b8ffa2508cd62398cde33894ae36d94911f4c89688a81da99a8a6a22895651decf524c9933a2cb91563fe8ce24cb430f04f82ae0ea83ae4d687d288a8f86204413f0ab83ae0c3813e20183aa378877a224898b52891363f5489339087da0ea8f523788b5e2c2831a224a65ea1d840e403a97a0e2a1f62d18b4e3268a220658b022de898a54895ae3d595b1262c17227aa66627b477b39087da0ea8f5237893264cc933e0c688921fe877a19c96a61d148070ea8b2e201940e285949d201c3aa2628622201498b2a99515228ce2e4049581201e65e1f683aa3d48de22d78b0a29c8806557951655b83323f587fa41c8b6e45e94f22ce90de4f3898a2a588a255a48073d48de22c28e2e2ab901220195192cbd33a285933d04fc30e1f682ae0ea83ae04f8de236f8b2e52b8eba44dd17243a92725234b2f36fa1f252a4a0f4cd8a0e)) (q (ReplayFast.packedGroup 6 0x2d782d20e986011b7c60a3db87820b183921d186de1d6478312e8ff62c5a7da86fa712372914e9398781182c2ce18282f21e7809238587b337a9d111e7c7e2182c4ba3fd8f6e032879e0b3875a3db86de03284ba3fda1f2348860a0c4a26e1fb84ba3fd87b11fbc4ba0c4a26e9c4a03a45383be0e4a0911b7c0ca12e8ff6217831a36fa44224686de9248d1a062a71212c8c551f8c2f20b3811a65947b399089d61e0479f346818a1e0c8ca6d746df34880ca12e8ff62c5a7f218288120c4a26e9c484b24538c55182cb1685189d672e9d0a24184ee14184d67379b3e8209cd1180d4ee5068a9e50545430e49bd50c7e25a4e142970f586dd081c20607d84ba0a5831e1808f6a150860a552815a700818a8fa9545182c5425c099a9150cf6a0cb854299380920bc82de182a3ea3f295ad150cf6a81197021504603180831d1a6cce219dc15a6fd460321086761a680920bc8e16180469b19d84ba032818a346850e0cf93464d29356881869a4d3467720e80ca87c85430e593450c7c31e3da85425268e2a54096a2993a7fe88d953e2ba82f25c59d16544886e0d7a40a42283827008a6e277a60d150c5420c7460b12ea9aa0629b550cfc14e6fd431f0c780922d782f2385833e180955639b8e2a3788b0a45a8c82532460312e8d1a0b7a34a74d850f3388ce6571433f87c883a551431f03284ba0c7818aa6a8d1a143833e5d79bf5143c4ba0628ff61809b5d0cfc0ca0c784ba346a9aa062833e52e94ae9a3948d0cfc4ba3fd850e3159bbe2178dbe0c6a9be0e2431f032831e87c93450c7c4ba2c5925a92b80ca053863a87ca7f252a88129c4850e2178dbe400a70e2d3833e9398aa20c7450f805850e1e08676201450f0328b16214a2564c697b66ef43ab3388ce663b4297081829607d433b046814e056944d0b8ddc66fe84d27ab4297046954238a82960b8811aa13811a2c58b8612e841255093420ce814e18e9b666efa85e5668ce66fd8edaa11a60a9229bfe1b09b610cecb165bfa4e63b3a4910b8c11a55095a62da8e6e379833a3af420707d82e25568206150955a08195e21fb87e10b8d55a07d860a0b883aa02482de2d79592866833251590e23f295e23f495ca0db970205393590eac2e20328b1618284ba564935a5a8814e5788de60ea879e45d82c640a8ce218ea7da86f850e9c48dce1af914e7cf460b0b887b2578860a1f8c09237b82de8418dc245c87e1182c2e21ec95e218280ca2c587b257884ba52f923a48c935a4c6a43205381f2924a46e9c4914e3389bf51ecd50252f460b0b88ea203284ba52f935a54da432182a4d2924a7124538ce22329f050b8c11a56a41f707d839207d82e245487b23da875a26789ee99382f21f69d1654f882e7da885a5d483964cd9702906954a389954d27bcf6a55687ee1f6499f1d68f6a212a6164369f6a340a64e1f68e1a5568dce20fa41e54445433da8541262e1f251248f75138b66261945288194491ecc11aa1483964d042e307d82e21ec480b43580910b8c2e220288435558b6a39b8e2a210999e024484303299a9202c2e24548396202883b0248e160bc82de8d29d11202cb16032935620287f220b883e20e933e4cc933a193848e1e6869692291a6925853d1ecc1f61eca49e0e594191ecc1f60b895e20e5935a03287b11fbc0ca11cc3964d642e30b8811aa14839650042e304682063db84722daa4d23c282de0b84473a14909d081c11aa14a5b907dc1f608184723daa64e0ca454399387d911cc1f60468542a27811a11c454308181f61fb85420468c9a59b47ef210811a1d58dbe1fba65e326a826639811a6358b66628833226198d91fbc11a4f0875636f8b1629e831a046898a39187ee0e9944e51794322d98332261a20651447ef849980a34287ee41088f6a23a12d23dc8f6298a269262c11a0e99449224d44a03a970d210cf0a2248c9a210811a63948932108891261ca3e3bf494334b8d2a5f6492f62b98a5224c11a0e9945d150c11a0e99375081c1f608185411fed18e41691310cac0920bc82d27454207081832a591964a2da892e1d1c0ca3c3432b081832a5a7884202480ca0e993850cac7b208180ca89683a64e242071fe874645498661d68dbe40098260ca82060248b5e6128b1e87ca2062e09856418985d081c20661247471fe8b6a1d191522508dbe08180923268b0e0b488922a783a653b49432508092606a149250e1f20328d228818a3a0e99221204c0ca9f6a4920c499ba95397c291047472da87fa2048dbe0e9874602482d20b8889351598291d1c85e9108dbe032a4924ef941a4ff8dda1f4874620a93d9204c7fa2048b6a0e9889224bc0920b482e1224c0ca5014813606a14a02480ca5e247fb1fe9152204875a32696322248207217a206326831a246838a36f874608197ba24b8e3a3c648a31238815204c3a61d699222048893024884338a94f9204c85e9108dbe032874692494424fd8dda2c48e7634b8e591fecb6a1fea1f20e9a25a) (ReplayFast.packedGroup 3 0xcc8b6a41a88224628b9e80a8f8a1df836d081c60a66d82ce182820674582d2934811a0ca98390b3c60a0b38205182c60a07d47470baa8ea9ca466f265a0ae84597e9182cf6a1d8460312e866d07dc60a2008206180832a07d80ca1d14783021a24e05f474712ea2623fd9dce1e0831289b9c0214184d21d19fa27ada64232e914d1e0c4ba3fd9dce898a1461d19c0283581891d1c14e056850662694091b7c85e233460b08186020b3c2ce66d9d15180c1f60818f6e18080ca0bc809238582d274483926f5a65e1828f861d6460b3579d0e378992d180cf6e18286de0248b0e))))) (ReplayFast.packedGroup 0 0xdbc11a2d98b6a63b432b2d7a1064388dc23f491720db8b369eb42cf))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18147316867081),(1,14317174956040),(2,16174088808091),(4,52260007),(5,17626462252724),(6,34276210359),(7,482402085618380096146436),(29,17486885510315),(36,55673428),(48,20304695940),(50,55935633),(62,55399466),(63,2309720447592456206),(66,7261747937353353),(69,52502665),(70,65),(77,33609554571),(79,2347050256713058193582),(82,2328188371679147542668),(85,8315625251559953),(88,3500891359399975558),(98,27425579149),(100,8810547236905101),(103,1903479536090854473231),(114,3500961728144154244),(117,27836097159),(122,25950509608),(123,16386294111883),(124,3500961729889246852),(125,17488617209916),(129,34138554428),(130,14179607584911),(131,28491950096),(132,7365512199476358),(143,3717098084220822031),(145,55388173),(151,2001853407536357385),(165,5552520258376716820),(166,27418237575),(171,1125715986425781528380561),(174,17626193819295),(175,2310119822702490229386),(176,12599998097555),(179,218296510898800636464980586004),(181,4511720895965721),(184,4293419477325346861),(188,55666837),(189,2328115147495326378005),(191,8178470873831625),(192,17341768285719),(195,55679069),(196,47262347),(199,2327141103535977411088),(201,7402901781444267),(202,4512200986208268),(205,66975412),(206,14044580829709),(207,8313147050973713),(209,6838640511356036),(210,8812201611188395),(213,34276210352),(219,33876443229),(221,10066995192540174),(225,33875359849),(230,26130614385197),(234,8880506338050093),(235,23128252557),(239,8319476780027949),(246,4512343398579241),(247,524607676662008246438916),(248,10277415978813956),(249,10281059185872421),(250,20075359784997),(251,10280715587439108),(252,10280715588487684),(256,24204364420),(257,30648916133),(258,30646815364),(259,105667),(260,14872042625189),(263,10347922430381574),(264,10351840516657191),(265,10351220965264902),(266,10351222039006729),(267,10351222040579590),(268,8139638313653380),(269,24473325190),(270,30917876903),(271,30915776134),(272,30917873286),(273,15829952974473),(284,17474107489816),(286,2001325022802612740),(287,13213486841872),(288,10492233332577802),(289,31865277069),(290,10492234943714826),(292,1182883606523211701777),(297,12805221734026),(298,16105367754923),(299,16103756617354),(300,16105367230090),(301,16105367754378),(312,4620001231375464493),(323,17344717150744),(329,31855302285),(331,16241463466028),(336,8881054496123417),(337,8319547656460970),(362,20218437193225),(374,50155151),(376,3176703176267339912),(377,17693038444175),(379,8988677133917858),(382,13286392282769),(384,25816277037),(388,17480965242513),(391,13217237851665),(392,2310317480118869545),(396,23102513681),(411,3700107408772781706),(413,8313147055437869),(414,11842739051140),(415,2365587071671864449109),(416,16447085301389),(418,8744171510289),(422,8313149337139245),(423,7331635779672200),(424,16654588274322),(425,16655125145234),(426,16655125669522),(428,16791486146613),(429,16241461893164),(430,20217631886863),(433,6203878971349033),(434,66945719),(435,26881365641),(438,11424001589),(439,17618138128543),(443,23801450149),(448,14872046824101),(452,4547983228902398092),(453,62738063),(455,16383069216415),(459,7154040715702963204),(462,33212956297),(465,8809174868765316),(478,7190814646084109),(480,13767018617481),(483,14458252261035),(486,25550480554),(491,15962819579964),(492,8595168696494612),(493,16240926607500),(496,24200636456),(500,4512343808572476),(501,12117487982721),(502,4619158392362006581),(509,1838984329988415503),(510,13484349277884950),(511,8949621073924127),(514,28504817277),(515,8950597801247295),(517,7259960828305030),(536,1182846662792788582924),(539,25954172462),(541,17411174394527),(547,17557083483823),(548,7050087901442569),(550,8949980942916654),(552,3717557481992429190),(558,12392882002965),(570,11406962991569417),(571,1080938399463959177732),(572,22276404709925),(573,1885031735317754557456),(574,4185192348230111782),(576,32809265869),(579,4403690527253647421),(580,15695473642116),(581,15696547383940),(583,521768674109606529341637291542),(584,25855736473688),(585,8949360850665000),(587,4582918421191884858),(589,4294759441364491396),(590,2310320029996986428),(591,8671395410446998),(592,7261198177066560),(593,8671395412546198),(598,32132126375),(600,61190865),(606,15970888681608),(608,2365748992359981996706),(609,4474748070557210),(610,14113300316176),(616,27702433451),(620,9436913024114189),(621,4403831274281687125),(623,34157469888),(625,8599579524679733),(627,16177315796634),(640,2292233129214908954),(641,13976006909613),(642,7444458926201937422),(647,27295046827),(651,16383207119502),(653,62490254),(671,14521590422153),(672,98359),(675,119501),(678,11969020535539732),(682,14537616327732761),(684,8599858837792901),(685,32805062804),(686,13081173905055),(687,4512343390969389),(689,9024756330103471),(691,41492520),(693,23395327016),(694,7786378383466204182),(712,23667754636),(713,4512342599055960),(716,61197477),(722,2180396942353668053636),(735,67215049),(744,13689750181400079),(745,219935),(746,1053377534131568919556),(754,66976494),(765,17474108280848),(767,199463),(770,20080732949013),(780,4566454887348279497),(790,16042699105430),(801,33876706961),(802,7260167389125254),(803,31870799048),(805,119496),(806,103057),(809,20493046666767),(813,31871313050),(815,4530145099213014178),(816,2273262576593196889238),(819,27291900075),(820,34019330604),(827,5282589130093533228),(828,2365785828814457495202),(838,33885100204),(840,109264),(846,4602202692574348450),(848,5231952810021),(855,34154060974),(877,16245362612881),(878,4402422449830132796),(879,49114783),(880,215893),(885,17212950832818),(892,208749),(900,4620673727434933407),(901,33887201460),(904,31998188230),(905,4512337624331823),(914,605618032310941012221466),(916,1182883855360608745560),(917,4402421487757457456),(921,4258306301824622637),(922,28507678796),(930,31870261420),(937,4620287241299982344),(941,17626465138335),(944,14872049183365),(946,4131889198145559180),(958,17551030304401),(960,13449243307596862),(961,8812900700219),(962,108628),(964,37820041),(966,17349844756628),(971,34279874207),(975,17474107494425),(989,7081983121665035268),(990,7498148007314492438),(991,203559),(992,5388629661773728772),(993,24607800977),(995,2309648360585321998),(998,203529),(999,207625),(1000,18224103066116),(1001,201485),(1002,150285),(1003,13449243309403679),(1004,199439),(1007,207631),(1008,211839),(1009,16309915047562),(1011,14521833117197),(1012,221981),(1014,26745981390345),(1015,8744173075476),(1017,201509),(1018,222007),(1019,21380014731),(1020,8954175232203304),(1021,28635650213),(1022,4512204079790135),(1025,17552511430303),(1029,13081847360170),(1038,17349179200172),(1039,14252497773196),(1041,32805857940),(1042,20080191621641),(1043,222005),(1044,211767),(1046,215863),(1050,26268053304887),(1051,4475573912756241),(1053,4293630996130062383),(1054,199487),(1056,14595954649741),(1057,7444245549811274778),(1058,17620019797663),(1059,25544703637),(1060,16452052925583),(1062,6803734364970014),(1064,201541),(1065,203589),(1067,32123213455),(1068,17209048799898),(1070,213837),(1071,219981),(1072,211791),(1074,31327619725),(1075,16383070510219),(1077,33356373),(1078,34426185915),(1081,14113035854478),(1082,215929),(1083,45664479769),(1084,20217631100425),(1085,8174891275718697),(1086,5378642594998538279),(1087,13150431041165),(1088,12530075127439),(1089,12806296000167),(1090,34426185883),(1091,17078462996),(1092,56728209),(1093,199467),(1094,28506688165),(1095,45656344601),(1096,25953123990),(1098,17478939355669),(1099,2254039801739206746124),(1100,10915890115400214),(1106,1016519721563463126084),(1107,17350253728940),(1108,88108),(1109,17548611246751),(1111,29046936197),(1112,8812407778810522),(1115,13449243307568687),(1120,4512343402786878),(1121,4258765695984163492),(1124,17338552350744),(1131,26222869534),(1132,17475991305256),(1133,4258624337328019593),(1134,13426113454129),(1146,1154648567740374532),(1148,14317310190089),(1152,34288006815),(1158,33860679720),(1159,1182883606523209866766),(1161,9291426235685385),(1162,45173397),(1168,34426680991),(1170,8744179642453),(1172,32124522121),(1173,32812922551),(1175,2327141174671534258206),(1177,23123008137),(1181,8737996962830),(1182,14044990863981),(1186,51207214),(1187,14248599954056),(1188,4511031954267665),(1191,51216528),(1194,49113247),(1195,13238136806599193),(1196,4512200185372177),(1199,10317556886820389),(1200,8386755707362986),(1202,60378775),(1207,2199421272595589275174),(1208,61971139),(1212,62212749),(1213,31319214733),(1214,64309897),(1215,66684561),(1217,34142510222),(1219,100032),(1220,28639844517),(1221,34291943105),(1222,25953123982),(1223,51304528494),(1224,11978432912009),(1236,617697189192352748854124687),(1239,8880499895586832),(1240,28103220877),(1247,8319208362187464),(1258,17626196957851),(1259,23795670665),(1262,3699788614818142854),(1265,17078463038),(1266,27832180383),(1267,605617491527142007141914),(1268,16245767637147),(1269,17213205045),(1275,1025597568283200200196),(1276,16799526425),(1284,1182384384219665763208324),(1289,34291942075),(1295,62750375),(1304,3681984076846471689),(1305,14595410405385),(1312,16241463478317),(1313,16386971770940),(1328,4159741348588052),(1335,17342319854141),(1336,1626381777028373306900),(1341,33885083301),(1343,34291938975),(1344,34007774879),(1345,17616384369796),(1346,15962819579965),(1355,1211282345517047767194274),(1364,4617890169050134573),(1372,17546997218948),(1378,4257989987711933061),(1389,8248834508543653),(1392,26267918573103),(1395,2199312554334330379949),(1398,32944007348),(1401,24200683572),(1402,4584538272920779796),(1403,8744170976823),(1407,7225258171257989),(1409,14179603914377),(1412,17078463001),(1413,14821356358880278),(1414,30646815381),(1415,586227255525830418658317474),(1418,16452051345033),(1421,17618136293023),(1424,14388849351306),(1440,917867135022908597412495),(1446,8882778939152538),(1448,66433217),(1450,17338547064857),(1451,34286171823),(1454,64313509),(1455,4545971523626754605),(1456,11687544482993197),(1458,16860476164749),(1461,26890785332),(1468,34139074088),(1471,23124058253),(1472,34010923665),(1480,4582417027367194655),(1483,31317642895),(1486,4584538279104237588),(1487,4584538275876720660),(1489,1996092265691705327249),(1491,14320815146638),(1494,3357093644141876775),(1495,8880504743975476),(1496,16454885153966),(1497,8812892550681),(1498,17626188302980),(1499,11839114384521),(1501,8744173075515),(1503,13767261299209),(1504,17340699834414),(1505,30916562575),(1507,7262022815260301),(1508,8950868644223501),(1510,9024756726193319),(1513,17419635098266),(1515,4256613390003505724),(1516,26130613836347),(1519,4582918419585228352),(1521,1182847721148987258965),(1522,7472512983427648),(1527,8812901214779),(1528,55937205),(1529,4620001647718856749),(1530,27296102066),(1531,8989432367896747),(1533,52528832),(1535,17624191783473),(1536,8882777329342618),(1537,8880641365833839),(1538,66431683),(1543,8879680917633588),(1544,28368791731),(1562,26130202523189),(1566,17480564665920),(1573,4546996069840493620),(1580,4258906361933678736),(1585,17551705863839),(1596,605618033227454694337084),(1599,8313149345257996),(1611,8954175513229423),(1614,4618383304041723963),(1615,31320004773),(1619,13763663172230),(1628,8877338803581456),(1633,17338552350745),(1643,25811296320),(1644,67215053),(1646,47262343),(1649,8918853170321035),(1650,16380783058595),(1674,2162420404225456293018),(1677,3175539957498389006),(1679,66976472),(1682,34274623126),(1684,6203878968185385),(1688,8315621367390780),(1689,26488166565),(1693,34426178245),(1695,8317829115598908),(1698,4295601049061874729),(1709,4293628933753561105),(1715,3501490389229839492),(1722,34291969214),(1724,14824937289707030),(1726,52790929),(1739,13288004476589),(1747,51304526927),(1751,16241461893165),(1752,6274522591290413),(1757,3699591022661129),(1759,8597103466047533),(1762,16936319165078),(1765,26882675334),(1769,7330053753970733),(1771,16241463466029),(1773,8597104271353901),(1779,6202088480580111),(1781,8881054496123422),(1782,2254762349932603035693),(1784,3176526907431739439),(1794,8316591367289901),(1795,7330466882428973),(1810,4294123575326563882),(1823,33610372250),(1837,16317982808109),(1839,2310119824491218294413),(1853,16040144767620),(1854,16799417837709),(1855,9019453372170293),(1862,3068292482136298511),(1863,9019315931119661),(1865,25855331455061),(1866,2002452160196910598),(1870,12393173556875),(1872,9024610292553899),(1873,2254868818256349702290),(1876,51191839),(1877,33874049055),(1879,62496963),(1885,9019316742717485),(1889,3428939870628241453),(1890,8246431608559245),(1896,14317311564933),(1898,1913118077396995599),(1899,4620673727438085794),(1920,1626381770900662671913),(1922,16105367230093),(1937,2364611826561819893289),(1950,13423693340815),(1952,17205419666067),(1957,8316592448919611),(1973,34154072750),(1980,3212766662235806251),(1998,9018900389847597),(2000,17411173078170),(2001,4293417954743442986),(2002,16386434642598),(2003,4257390680574286350),(2005,8881056112503360),(2009,3176525659471366676),(2026,3176524833227033096),(2031,27425577607),(2032,6415673745810060),(2035,4619860081033377833),(2045,9023998812868724),(2046,8989020060222626),(2050,5316995104567464966),(2051,14038809516682),(2052,10280714513697284),(2053,17345944316083),(2054,16104159270543),(2056,16248989605436),(2057,25855733558809),(2060,4566173758381447842),(2061,4566173758384342178),(2064,34021169339),(2065,67214025),(2066,17626474052795),(2067,27836125838),(2068,16383207117454),(2069,31998186126),(2071,17411172293279),(2072,17551302426254),(2073,213845),(2075,6838846670838916),(2076,524930602805904386298886),(2077,8953285390736538),(2078,17271987721866),(2079,16454879108267),(2081,27836910734),(2082,33073499286),(2083,31320001165),(2084,26885018142),(2087,33611420826),(2089,26130613856315),(2090,27432946341),(2091,27295045803),(2093,203557),(2095,11841933744778),(2096,51730597),(2097,34291938999),(2099,28367202957),(2101,17620828235917),(2102,5316502733550800912),(2103,17626478009534),(2105,45666839065),(2106,62771940),(2107,9058839049895598),(2108,106625),(2109,25953132195),(2110,51734693),(2111,8670227165945479),(2112,61196455),(2113,45666839060),(2115,23932512403),(2116,34291942078),(2117,8246431608559242),(2118,34291942071),(2119,17349448419500),(2121,34017225417),(2122,64344806),(2124,62247654),(2125,32928516757),(2126,17208109275802),(2127,13081841052814),(2129,55937172),(2130,8812901214745),(2132,10915271640109599),(2134,25682074768),(2135,25682059407),(2136,6561611423455139883),(2137,1755617070480610841105),(2139,24198325389),(2140,24206191245),(2141,4512340982658607),(2143,25682073767),(2144,120553),(2145,31870785708),(2146,151333),(2147,62773993),(2149,32931145362),(2150,89172533),(2151,20036260486),(2153,17626477194911),(2154,25855726218793),(2155,10281058111080964),(2156,31319215759),(2157,20493313791503),(2158,17626208770733),(2160,9292046858457604),(2161,17208107947659),(2162,31858448013),(2164,8918925657080994),(2167,24607800974),(2169,31729752772),(2172,105161),(2173,6838846670840452),(2175,16314620021420),(2177,106185),(2178,4402949244878872597),(2179,4439754863674731657),(2180,34291936927),(2181,10915272581729305),(2183,19364385414),(2184,32943220404),(2185,25144671886),(2186,25144671889),(2188,26892358202),(2189,131273),(2191,13449243309407287),(2192,51304528446),(2193,6836922120737924),(2196,17693851101356),(2198,17078446617),(2199,56722097),(2200,67218128),(2201,21310432104991),(2203,11839786261130),(2205,16245767606917),(2208,17626476149947),(2211,51304528463),(2212,13763260256900),(2214,17280317884556),(2215,7189451021032068),(2216,3526197834648003337231),(2217,15695473642125),(2218,4511724119042580),(2220,24204364425),(2221,14654327004749),(2222,16455824414892),(2223,28507736741),(2226,16864778488461),(2228,16454879106703),(2229,25814966321),(2230,1025597568214206517764),(2232,11839114910340),(2234,4547099900675140149),(2240,31320526469),(2241,8812267649719962),(2242,15692245060237),(2246,8949629680120856),(2247,16103756617357),(2248,26199330942489),(2249,13449243307570735),(2250,34426180325),(2252,26267918593134),(2257,4512340975054361),(2258,17345792993816),(2259,8812892548628),(2260,196407),(2262,6147316337618237500),(2263,4545972488402659353),(2264,3429327449848099978),(2265,34139074072),(2266,10281883818543625),(2267,4546815948563168793),(2269,8878852516411444),(2270,17479212527120),(2271,31856872077),(2273,8949636526273588),(2274,31863167139),(2277,34426185452),(2279,27425327757),(2282,9024066854949044),(2283,12117487982637),(2284,17350253717676),(2286,4620286971802574890),(2287,33885114028),(2288,4602555018545043646),(2291,14250881662618),(2294,67213969),(2295,131319),(2296,66945723),(2297,17623363420264),(2298,67211921),(2299,16808192537),(2300,8603915546137),(2301,17488607773200),(2304,66945695),(2308,14038120545816),(2309,25855730413081),(2310,67214993),(2311,13081846046381),(2314,14038137640073),(2316,25953123987),(2319,25953919105),(2320,49888915),(2321,32945055924),(2322,16654588274309),(2323,10316036593176070),(2324,15969947823752),(2325,25550470798),(2326,17205822317727),(2327,17280318675652),(2328,7259957204163206),(2330,3176525669672703001),(2331,29046938245),(2332,8388202041261710),(2334,13273321448205422),(2335,52482584),(2338,16796599281843),(2340,32805054610),(2342,17350253701299),(2345,13080902530100),(2346,16455281774766),(2349,29046950533),(2350,32805046917),(2352,27417975433),(2355,24460979736),(2356,131285),(2357,9997661137810452),(2358,31856875685),(2359,15864998453),(2360,4159739736117780),(2361,8810965062721677),(2362,16448965925035),(2363,11424262692),(2365,3427665659994854924),(2366,24204364429),(2368,3753198628265556013),(2369,32930617509),(2372,27431622797),(2373,55650951),(2374,55650955),(2377,13765129305615),(2379,8174891000975405),(2380,16447354001037),(2381,8174891812573229),(2382,32946890917),(2385,8174891247099433),(2386,17618139963053),(2387,41756302),(2388,31863166629),(2389,31326309001),(2392,17349448419532),(2395,10280714513697293),(2396,31856088719),(2398,10351839440555526),(2399,14940098106510),(2400,20218434833935),(2401,14037734197265),(2403,10351839440555529),(2404,4866107376249082886),(2405,4581220827435651102),(2406,4620001234596689965),(2408,31318429318),(2409,24473325193),(2410,30915776137),(2411,24473325199),(2412,32125836455),(2413,31320526473),(2415,8385998717784711),(2416,31320526470),(2417,8212340430670980),(2418,32125832838),(2421,10311771950943236),(2422,30646815369),(2423,31317904009),(2424,31320530087),(2425,31322889383),(2426,30646815373),(2427,31317904013),(2428,12805221734029),(2429,3356741605425482884),(2430,22452179588),(2431,4582214040905596432),(2432,11839114382980),(2434,16317171196587),(2437,34426181819),(2438,17618138128559),(2445,12006683782993980),(2448,64072388),(2450,119491),(2451,66431681),(2452,25140472974),(2453,26268053302831),(2454,8951012270366371),(2455,54345361),(2456,62496461),(2460,34291932831),(2461,34409627278),(2462,25144671894),(2466,31998451342),(2468,22962928639502),(2470,26881348112),(2471,51170568296),(2472,17336668029489),(2474,34291942063),(2475,2328711316040910203034),(2478,4313792056902357033),(2479,13766347526788),(2480,17626476151483),(2482,17626474054331),(2483,4294124750164023974),(2484,34426714860),(2486,17350253717708),(2489,16311526185131),(2490,17350253713588),(2493,4601073143009588365),(2494,17626474049183),(2496,33887213268),(2497,34291155639),(2498,19364909700),(2501,33885114060),(2503,31856872068),(2505,33885115084),(2509,34291964097),(2510,16311525660298),(2511,4403828864796645421),(2512,14871640497319),(2515,17488635873978),(2516,6132957785692806),(2518,61186697),(2519,16868134970027),(2520,64309909),(2521,59853461),(2523,13763250241049),(2524,6132957785691273),(2526,119459),(2527,7614282080267398),(2529,32930613901),(2530,8423313521318024),(2536,16383071298190),(2537,17416820206228),(2539,6849983639563840060),(2540,34157472448),(2545,34288006839),(2547,498976313784963450101896326),(2549,27835861128),(2550,64072340),(2551,8425379147635884),(2552,2309561166894157608074),(2553,50499479593),(2554,26893931072),(2556,56729293),(2558,27432899148),(2559,66429121),(2564,7614489037970058),(2568,6344545321684100),(2569,55941777),(2571,6591526751773324),(2574,3609647075588865567),(2576,28493292685),(2580,50405919),(2584,17419644021429),(2585,49903267),(2590,3429327243553874574),(2591,24204364437),(2593,16796194261652),(2594,26893910047),(2598,50423863),(2602,7048991368880169),(2604,4403828865601927213),(2606,2364359765720039447053),(2607,8670293209736358),(2609,8812407772764331),(2611,6849983777409644604),(2612,31729223308),(2613,8316385888641676),(2615,7049664031629833),(2616,11979107934351),(2617,17626476174523),(2618,24199899780),(2619,17273598859435),(2621,66976500),(2623,17273598334602),(2626,18147314506249),(2627,7332460547608709),(2628,28367202948),(2629,12805221734031),(2630,31320001156),(2631,31320001161),(2635,1995876234059930996868),(2636,4294123300446821929),(2638,4547840425527167116),(2641,14044990873741),(2642,7259957204163209),(2645,34291942047),(2646,34274628767),(2648,20081801185813),(2649,31329689737),(2654,34426678943),(2655,17486880005263),(2657,14252499372172),(2663,17626196965037),(2664,8599510254410288),(2666,14038112415757),(2667,14388186929293),(2668,10915890115400217),(2671,12805624387215),(2672,17626190403749)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28606,get4 s28606 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28606 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fec7fa20d93c652d4b5b193848e27b86e2024853e2d69697335967f38a8e6e3cd8de25f1567ba6c88363ebe35288f47fb0c287fa3eb549752788365255677a6c8836416918e89056671f981f5411c6f61be9045504c04e00d80260119411594c29a972a7cd0ffc1d207281620ffa82d58cc41a1869e622329e1d27bc64e27b561b18686424f7548f525a54652353073d38f425a7414ba048149242d306242809e58653070608b4a30a96192c6de7a4c149ef1239b2e1ba86e61b890462ad853e14e8b1a27b5413a199411586c53a153849a3435607279852627a42cf0b186f60b355df0458e59575c03a65355a3527a656525418b12e8189561cdbe5084b4b2d2854d55bd41a4359415551c86644d553b50a977650b552f023a82154ae37e9e18ee9548cb52941a4da3b955170d883666d5508752c9085543c7be62a54fb54f87ce55554ef57887e6556520320d881a564513f20d9f19423c11a55f87ce569507f04698a21f398e13d5c88641f45573d58555421d532539935685995753dcd1063dc462718994ed41fd20244fa959266cb6a421466f266866d285c2222854f3b2a2a349280cb6e2804c8b08c907d035c5160354c5b1758c59187c4ba187439b3ce8399205c5c6205499716b8c89099c26626549ef27889ed0afc0460af4b2b230908d218cb2a2184a032d88a0107cc1fa10381f13a6ce9a8c154f34ce932a188c83618854ef19094c552ce5ae10d831684f5043a4584a697c904152bc83655754ab208882a545549304698f951fcc828d1547b73a9f222a49f3151dc60e18b96b1392c33239c8b6a39254738c8a0a53b1ccea2d88ec52acc2e62c68ab14f3cb624f340d704c80d5515c3a6550540f88d9449502cf4e4a454070e4a411421ce720cc90854fdd19a4fac3a656553c304699ad4efc392469538f3d0945d24ecf3624e53830e992714cbcf426395303811934549ccf4e3d095e11f4cf361f452633d39765496e4d202450c72d690c548cc0724fb4b272c48e2a0b58dea2c9513b3789139488c39659b52170469431469c11a59b519b0469449465c3925a151930e995e145fd98646451770e4969d427c39652f4843210909d45ad16a6f39a3545ac25608d824e685494325097bd456d5f65c896f50f6ce7620883d944fd0ae915513b98da0e544de4426b34abf39d8abd43fca66a4350fb38ba215437d1f26aa825268850c72d88e6942ac3a6569509f2d6a7ad425c39657d493b2d68de22c28939182cb0a182507f02c9d2941de5d6412500330b9619109e0da109404b0129001252c73e25244d371a84d2714507304693a1419c266a5250637a79cd22a49eb1410c1120a34dd78748dd680c502b7a984d276f501f7418a927e4501323788e25d3434b32e834a9b944ab212885a12a44eb66599ce13a99550d2ce860d2500f6cf9bea2a49bfd400c0520d34fcf03e8fce6554fd776f9bf21349ea53f2ddb27a684d26f94f8b340952d141c5067004f7396b8f5796c8ba13d4cc6617280752e8cba241d4b9b2e69d826a9846a7c04f4b008a6013d1c132147a0bd3c3ce7a86e4c5b3148a1a81f40c3a5980c231645571559be13bfc4ba05f4d6302d8d613bdc6f61d84e5b3969b1e08a9a2528accce357807642b8a29035caae9b290fe9b280d5318cd763639f9928acc6228a481703488153b3ddc61359ead3afd77e4fa4c8b0348c89382ce0a7e24ebb6979aca1359a9137dcdf67df4e9f7a69db21359f5d396c21e0909a3923ec43a10d8bae008840907fc1fe23e4e477219b1e1419c5138ecf1ea39a8ed382ddbe1359ea507fc1fe114845e6974a2771484d671a41ff76f9ac61139e2d035e8fe3c940cf333a9be04e81fe03380d628991220824afb7df9dba1419bed07fc81607f8a262be912137ddea21359db932fce7e8ca8cbd37bc2aa1cb485f3148075044c036009811118cc9a20c9885d18acc2283a461f18c861e18a96b1372c51e94c45573729c6a1559c5d372c55a7464dc7023a5f931bc20231ba0fd358c06203d4d373788091341de3a7898a927324cfb308a10131bc0ce0804c5767c99e62a499792f4d11643e4ba37d1855e1569c892e7c4ee7e2410f03180860a0810d2e6cb9a697846e76f4b9b11984626b14b970989f7d2dec56a95e4b3b170a5e52cbc08609f80c12c0c51216986612b4c28a16f8a1a5814aaf1698cc62a84aa702c823206e4aa3145a31d2a7cc5e166a5a9283c0be2834a970318a41259c4ba102494b1d08b01043c0c2043894a259a77d290c0860a0a5c5288c452287cba23f883e9285c11e1ae80ba8024a0f09d810d27bcc2a8a949cf59ba83a639499f286a2d1265c0869c2419f52a80ea57e419b265819e06681ae51449974dd96760689625246c4d2700490732e8a1e217e1c612d400b0028b55210cde29a7483b59c8cde59e481328789cd201dee27d49fba5d69e69200c14e05694711f8c7e299047ef0e594b91f8c9d6348479f2ed8bd2344477f3328e9d182ce2a39b98f1) (ReplayFast.packedGroup 6 0x213848e1e6864e281a0f609981cb0d592fe072868e1b896820ab853a14fa87a0588cae31981d635441cb007864e0d5884e12392fe1e6a0f61d692c21a4872a17a9d3a07483fe0728162a35a82e958952e43f4267007884e123879a193801a036874a1a386e214e853e042812a099830a1c5a6b90c2c48e573a6ce9c595fe10c40db036801a007884e123879a193875a36f92c21cc872a34985ea74e830a024831e233430349c83010c7cf320c091762c9a35d0c0d5e24f59555036c01a007864e123a0f621380da36f83424c6875a3a6a4328f381f256295fe9c58d5257342db5239559036c01a007884e123879a19388ce3cc80da1d292c21cc872a34985ea74e830a0b680920c7948e0c042db02482da0c7cb0a492430b29e8b163488a1a31b42db53b81f5036c01e006875a03689ee024884e19388ce3cc82d9042c5f617a8c6632b80129728d528218299036c75a213848e1e68b5a11c94bd006c01e213848e193a0f69008e923d996ae2b1801a8a08f26504875a1038e3634f85ee58796523b2401f00791220c58aea4c6819690c8852a19a40236f80da07a88ce3cc875a04280ca9978612058911287d80920fd854e2d78cd60c282d25ce831e5b197565bb974a5bc921d0c7d6f2852430b539967e53a410b007885203681ea4c6a40236f810a48681ea0c7809243583090c7cdbe1d691222ba834234897e241187fa0c7430b9008f3d042d4e64ca94ea53194ce1898d2e20d93c67c68092a5f8d21036c01e4488aea897801e44883162baa432214a86636f94b2900875a0c280da0078dbe21488ce1d68f3244883162ba94b24c6a4020d0810a0c780920cb90865e08b0e0e9862250a432f4649489036c01e36f88521d691220c58aea90ca86652ca402036830b1848162444a1f60fd854e9c990f602286c5036c0da00788524c68dbe52c91222ba8316233875a0428f3290083420c780920b6c3a68dea149036c01e36f88521d691220c58aea90ca86690080da0b680ca1848162444a1f602490c60fd969615342db00788524c68dbe52c91222ba83161d6810a036a4020d08b82a5f831e02490c659f82da33795250b6c30a0b6431f411980262c430b2d88cde59f42dba4c9569042e7f287c88a2042879a1b983f9036c01e21488ce3cc91220c5a432a198dbe52ca40248e953655e841a1868c8278596320d883663259cc66e1a1f22ca8162125401f036865a0d5801e03282da5aa80920e490d658342db53980ca0b6874a52394c90b6c0ca0248926280401f00780da196835603280920b6884a1d288ce3cc830a45d82d22d78e2a150a2a90c2c09252396120c0c39259242db03680ca024801e19683560c091760e4965658b82daa6c430358483925968e2e8528f328fa96890b6d05a46381ab3d0a655007c0da032809219683562d7801e212874a2338f3207d94ee4d981a65558f3a0b78e2a8aa41a7024948e0c79511007c0da1968356032809246180da19683560cb801e54c95e255d830220ca266933905e4168ba6463837606581ae5748a5e9a28d2683c8f01007c0da19683560328092435832e2dd8a7254d923648b957a8d98b0a20ca1520c2905641790523fa8ada8198ba6450a1060dd9d260b682ca06b81aa0698c7e007431f20f93c5036d3860e99386036801a1d283924e2831e4da5387036801a1d2933649c938607d548f02482f28ba53374d693564cd94073cd82054e1c3964d9d49a1f994b94cdd3361f99355461d4be52585212d2d4b64d54a0353a93c653947fb2759185036c0da1fc8856230a4d202482120e988c293480921fc8396148d4be4f194b9125d3669c980262d242131fe935a4f19355036c75a03688ca07aa4d2024940628086e6945879a88da3e22e28496145811632582124e19fce0d99a326ca822a14854071b885121e64a0303688ca934809207aa3e228093874c1839249c4a03934a236325a3e68248396148490b88d8c95036c75a24286e61bd879a1258a024d980da31ad0f62b340db10e84360048c6a94580da8225367325a1f2803a939280c6f6045808a87c8b1e041814a945490b2b38a022338f663cc890a10e84360048c6a036a08a024843a10d80da0048c6a822a5ae148916a0a6a1f24e1490b280875a0fe93662c5a7da85190461ba890a12587994d9c75a2338a020fe8f663cc80924d986e28af879a147852245a820a9f593870e5968a82493854d9da5214883964d9938738a8b0a39891423f083a6568536752f969e8fc9659148c5221fec2d20e4938a4439385148d35a4d5933a1fe93310fee1f232590f61be86e20fd83fa9f697ea1e68916148851e27c4a031d688ce3d981162b38f1287c8b1e9dca5a63cc97121b897ea8138b829d68a020e98396523949d280ca024e293664db938659e9325280c32e50183924d69356280934d5c4cf1287ca42a96986c55bac3626d456a72ed86a144cc43a10d8bc600e86a13ebd33a4d6933220d8fae44c54b74ce935a4cc820e20d93c5)) (q (ReplayFast.packedGroup 6 0x320839285d851a21ba54a4f743771d281d60c2cf4251f42af00680da042874a05281d62c48f6a5078f420e486224dc82ae4f841d73da933e4ce8f42075414b036810a0c283a6036810a0528f6a88d95bd0c2c14a3daa23651a42af1939635075c82239d81a732091822c18b85052cf6a1d2a1129aa979aa3d88be88d86faa2a410b04280da006814a232864e5a8a7fe993a2362c1896202482f204581d60c282ae5b58f4206942af0b782ad0c2d12a61382af1efa4ee691846a74141d70758e2a88ca4de8e1a3e5075c2ae51141a774ba17622e414b1d680da3da86de042801a05295e61d687be3daa64e233a236024873693b83d2a2a414b3da875a5a8a7fe99388ce88d896202482f21cd8116a2a83d254a81d6081a4ee8e1410b0368f6200540db00680da22f88ca19381a60c2874a45fa4022ae814a04283a6578957654c927252a9e450c2e4d200580920b683020e994168fd87be1f642db2d798266348dea0b78e2a93841a703688ca9348092193801a069874a0b6a4020c283760e992728d997dd0dde37a0cbcf4e5f7430b0fe83a6564843252b95190b6c30a1f38e720dd41a703681a600688ca0b687ce081a4d2024948e49c83a655b42db934809208482bb52382d24439829069c8ca005414b0529441036c01a0cb80da069874a0ae83a60b6431f0e496464c187be07d42db0b686de1fb42db1d28f3207d814a1ef83a653e42bb4d5941651087be0818f321b79971069c0da0cb801a042814a06991924e083a639d95762088c824608b0a49641a7006832e036875a042814a23091920e9957620886423209ef67c583623259ce287c86f6125414b0e9958d042d48a50a9356510a3f651f40db0cb801a036810a1d2885a05281a61f3a43e08141a721681a623342138c6966654f41a71d28f3207d87e60e9953d052d33606987ce0818f321b78471042c0da0cb8212052810a58d83a642787ce934893a024410b0cb80da1d682120528f320e988c204287ce427839652786422089ef5052c21200680da05296360c7414b08483a6006832e036875a084831e0ab88c2482920e44d880a0fd80262c581490abc3a656442130cb80da0ab963693488ce02487f208442af006832e036875a0b68e721f38f3223083fe0ab851a1f3893a0248b165f888da14882ba470913600983f6052cec205242bb208906a0c1a3460ae9ef5148d33a467913657b8ec24d2451b4db947e4c942af230a5fe0dd809234897e232082ae7d643ff50b91f647f935a38ba14a51c8092376a7da0b9839244d93890b6d33e2c494463cd8e6e5078e32320a1aa460914297f8fc24dca3326d38d261c79439069d3fe51187e650140db0cb801a036874a0ff87ce0818f321b7851a0e987ce0818f3215087f293480920b681a614845433cd94be54d88261859ef5146d33611ccf360e493890ffc3fe93488ce024948e1fc93c660a43ff3cc81f61f9953e5e7982a39b8e2a3208d2e2c4a47a39840db0cb801a03683fe11c87ce23387f2226a4d21858f720249e160e9841a5dd957911cc8ce1fca4d202483a610cd3c656443ff036875a0fe87ce23387f2226a4d23dc80922d282d254e841a7859cca1bda51675284628679a79036c75a3cc88c203687ce0ff84325869ef60e994aa55e44330e986267bd94aa48095350ffc7ce10c83fe11c93de20a942d0ffdef60ff861a02496124fe4473208881a4fe44334d693323eb8ac253c40db23083fa03683a655740db0fe83a65469592189883603643fb4cf941e51196764f8432f0cba40245f432f00683fa0cb43ff6788b1634897e29d09e221159abe25581150fece721f38f6693480920ddcf4e32088410cbe4020c2c30a0c7c3a60e594a10c2d3720e4933d005c0161d642bb463845a58542af2548c950a6cc827c0410b39c87ce1908c827c08f06210a77a325a64a376810a02442673ab9b05042cab255140db1069e1a441a5b296b9e727c6858a71d401b006810a19680da21281f1072ceda23340db0368266376801a042865a3a194261d68e061ba86fa0249b2e9168f6a5c08c9a906a61623396a22e28d5e33d8ade18c853a09b830e2b58ba20a681ca0e495f90a6c3625bca2a9036c266006810a1968e86509875a1bf86ea1be9b2e036a99e0ae8c9a906a61623396a22e28c9633d8ade18c853a0a08b9a0d8829a3d0968a0e495bd0a6e3e6730846673c4267006826623090d9099c01a042865a07ccf6a233410b0068e86042874a07c88be2329e82a6790da8658e021e6a60a98541f3042874a0068f6a540a99e43686fe1ba86fa6cb96a22e2a23625881162b3a8aa2e684360a681d70d983625429b3a11b9a19074c6f6a21410b006875a212810a23290da993a616340851a38686961e641cb3d094e9042c75a21288ce036cf6a006401f24a893229b401b007884e83d8a06123864e1e681ca007864e123884e1e680da1b8853a83d801a1d2853e042812a1a3830a32b81d207c81fa57fa71635441d32b3801e) (ReplayFast.packedGroup 6 0xc801a2f58bba347a51201088da4c482ad00cc01a01080320138186032817d061cbd62ee8611015d80a010c11a06181ea1038032015804e01081fa9979d5649741fb07a81864ba801a00c8bd62ee8d124b885d507ac1ea34d97ca07ac2fe2ee818600c8bd607a92fe07e92d6343801a17541fb061840e2f58bba4b88a4e344801a26f41eb2f78bba0618e0e1038bd6237861632181ea4b885f6388a08617b81fa9008d121498f161538532a569f0e7c79e861db92b9185cf4e0bf8bde2ee81863838bd64b58d0e0068f6649ea00517bc18632181ea811a4024b442ff3d389a62f78bba0618e0e00c8bd634382fe4b4801a49ea0063d992fe175e94610282ad0bfcbba103a64a0bf418717b840e1758a4e19392fe18991e23da818517bc39610385d6295861649345d719392fe1858b1a18c901275785d616f85ee46b864e4bf9d5117bc032013801a4548f6a05f85ed185d30e006915218c840e00c805601380423daa41a540908a05fa5f619885ef185955107ac40e2f78be62378bba388a08617b81e9193d3164c3463318c8f321038f4219699b2193465b1038032013801a906931605f85f64c2464f3d692d518cc40e3cc8b7e5fd818710389a600c8bd62f7804e2ee801a9068d160618eea94e82ad189c11a47546177cea8ba6f74613344a8d10abd1522f5804e1509b5e0ab84ad14bdbae14b45f710388da238a985146c51a5f99e8a1379f35153d28a46e801a1839151152c3721fd454315287b5148cf668f6451b5f984c213d9ee5125e59a1259dfa1379d7d125c4ce1409ee5124d2ee34a92d911cc0de252446735e8d6e7798433796844e6bd43ff3598d6e7f643fb04696b10fdd48245443db1379c4d0ddc3766c4850a715437714084fe6c9432f1309b362a49ba10c7c4f21369cce2a49e750c2c5a219843031369e710b6db5e97c94810b3db5e19e94810aee0c21c042af16985a228d42139ff81f788d8a6d07ae8e279e9351075c83612441a73cc8f6607d414b20484b5042dcba76d8a9277240db3649f01006c10a03680ca024801a0528b5e0cc81a63da9702326a41a0e495fa90097265cd89865ca41a7036810a006814a032809206983920328092075a3ea07a97325848ff208441eb900926258241d70b483322d780ca3cc8f665d997565ce839226195ea9979749069e3da87c8f325d99731052cc9a536401b04280da0068c9a5be410b03680ca024810a05283322d7874a07a8f6a5c081a6326a41a0ab83920ae8f6a9068c9a075988a2619881075c30a0c18e2e5a8a7fe2588aea3daa41a326865a07c8b0a006968a320963607542bb326970261f830a64242af0cc8b5e56b95be26195b1084cb5e8398de239c87ce8d641eb07a874a0848c9a49898860c29921084e4023d9a3ea0e492625a141eb1d28b0a07a92728d997de55d83da57841eb3d9a3ea56e956638b832d075c7f2227889a3578fee106872241491423978dda3ba910a33d837e12da5ae7849e5e1579e1d069d6a29ff89622b78f6a1d2865a006a6aa39ea8f65e6a7361be890643d828214e414b04280da196814a1d686ca03282f202481d63da96a29ff8c9a1b789620e481a658f41d703280920b48b0a0bc8e1607581ea6198c820c78f4285d8f865ea41eb4988091075c7be1ec414b0cc80ca0248b5e1d686ca0bc814a3da97025a8a7fe9068962069954e556898655241a71ef82de93b9cde1199d05052d2720c087ce081410b03680ca024810a1d2865a00681a607c96a29ff8c9a258a23207595820b4839207a86fe0529ce6186886d07acf6a906840e5a8a7fe2588aea2b98ae21968c9a0068eea4428ede39f966258d837e357a5ae09b8c722c8a031075e95605241a71d2801a0698c9a88c81ea075a3f262d41eb56490d656341d761c961261b41a71d2801a9008f668faa232560839259aa3f2593410b036865a006875a1b2810a3da8c9a1b7814b5608392598410b032809207a82da0ae8091036c1a6036810a1d2939a0e994cd042c10a3da80da0528759042c1a6036801a08481d60ab810a1d282cd042c0da069801a08481d60dd82063cca4d207580da00681a608483760818f320ab80920bc82d20e481090b3c3a64e6410b385875a744810a6f542af0ab874a53342af0dd82063cca4d2532948e53942135c196e6534874a1b296ce896970907ac21256341a70698f6a03681ea88d83a64e941eb3daa23653641a703681a607582ae0fd80920b383fe0b381ea3cf42cf53994ea07ace721f388221f48f36376a7da07a82cd0fdc3f60fe83ff0e993b10fec3a658493b50fdd4ea2088a010abc3760818f320ab92590ddc7ce1ef96dd0abc6da0ab88225b842af1b696de5dd96e1075e4020368acd069c0da006939e0e994d1052cace042c1ea1b740db036810a05281d60e98f6a1d2801a0ab955e39d81a652a882e193963652742af0ab8e7620881a73da8f4206942af3da801a88d9581075c01a036810a1d2814a0758f6a2c482ae0dd8f42))) (q (q (ReplayFast.packedGroup 6 0x106c01a4549d0640090290a6c01a45481c604486560568d5e346829733887ea32594867e2828619da7f9072dd327e690820d99c35056cc9a297a7fe044865603280920069152072829656f990a64882d205687ea3d383290a5c01a297a7fe032a65e02491520a5973258494d90a5cf4232082960a695b90a5cb5e0a5429b38aa3ee46542971fa860907ccc825ad41cb9989ed6847937d071c112232a3e905fc8ca8f641130448f6a5a88b1e32581c605f829a3208f427cb417f04480ca5a88b1e024817e0b495bd05fc1c604481f25a88b1e5c080ca00691520a5841a05f860618b81c9181c84e426839254d417f03281125c081f20718296106a7fe29796a22c78c962b78f6a00691521548606072884a0c990da1d6817e1be86fe43d8276538441b57283925a4429707181125a88b1e3da81f25c080ca006915254085fa1b7886e410860605f81ca6309e0262441cb05686da1f198b9071c11207c96a22c7801a45494da0e495fa540886e5cd96fa3d08abd044c0ca024829604481c68fa9731071c0ca53982d25d5801a45488c2153973e1d296ee0e4960a17ea65e5b19806357860e44f41130a580ca006915204481c65718d1a143862e10683627c141c7071a3ea03280920b4811207241c703280922c382d204481c60a5801a4548f321538d1a0a6841a615874a62386220e497fa17e968d106c15a3399cea4209bd10a6c01a18b9151072c01a34691523258c8218b801a4549ce648a8625044c296032809207282d204441cb87c95b9044c0328f688c287c8c96072801a454829a1a381121068a66006915205c9da289d808e8eb86c61718fc51a3c03287c8c9643f841b87d8392824862e739429b00ca3da23080ca87c8c9629981ca006915248a82f294586e66e5874a43f8b9a0a790f687d83921f191021e69669071c296071a1f264841c703280920a595e20b4801a454992605683925a785fa60486061b687de1f19866634874a214a45652c834262781c6106a3621b99cc50a5c0ca024801a45487ea1a386c20a6829644a82d21d2957a5728cea3fe8f328fa95bd0a5cde200691521faa1064388dc24138fd245c82961af95ca616874a4fc98911b6dcde4209bbd0a6c01a454a1f2325862e0a646c30069152032809253a82d2378a0e64388dc23f491721af974287c97351afc7ea9358b363b1468f032880919ec67a77984ce7b3467b14084de75c465b056a7f90bfc2fe2be464f7de850a70642ff0bf85021429b6d18cc27e46d46271899dbe2e79f01189c62613985027c9462777984f676446171f796d5184c4c269545f70069d8917bc4de79d417f969817d17ac01a45485d71fa820515dddca77d84f676742db00682da45440431ab8041153c6ae1f781a514fc11a59c4533674a20a65d45077109c162a49b55135deee7368a927b14477608800910dc80e273440f75e84fe6ec43f70fd84ce24643f777384da6e043af0eb9dce6e0850a77e43af0eb85067e843af14084fe70f42ff77684fe70741fb33881f90becce6338988d0abcce633898bd07ecce65a3403f046803d078d3aa454403f07e803e4a68be2014802e0ab81e20ba8f5e3c641fb00f811a4a683ca0f381fa49182ae3cc82061f987be4b992b60d09f410abc03e4a6a4d207841fb00f811a0e49211078c3c2014802e0f382fa07886b107ac53e0fd41e32f88bbe386403f2f883c2014802e2ef83ce078803e07aa4d25418e1e1ac41eb00f88ca072c01a4548bda0f283c22ef8d12520403f00f88be00691520f283c28eb82ae520403f078801a45481ca1f783ca0f3879a84492c62f68bce00f8d564a081ea34b9ead00fc3ca84483c600fa65a17a99ca286a7fd00fc3ca0f3879a00691520f0802e00f8656472926e0f5920a04180ea69741eb0f283ce1e692c62f683c62f38d564a08d2e7d8857678d41cb078801a45483ca0f083ce1ee81ca07a81fa6d89da61359e960abe38a277a7fd07ec1ea078801a45487ba0f0805200b877676c88ca1af950674041eb078801a45487ba0f283c2014802e0f39e8e75986be73488ca54141cb078801a45487ba0f283c20f3948207a9e8e75986c20729eb107ac3ca0f081ea1dd9d8612f9db107ac3c20f39ef1078c01a45483ca0f181ea07ea4a60aba1120bf865699681e217a42ff4a98bda0f28bce49f8d5611d882a71242af07ea4a600691522f683ca2ef83ce4a88d123389e9507ec01a4548bda0f283c22ef81fa4a88d1252088c63d3849507ec01a45483ca07e92a69aa885649f9296183847622f87c679b41fb3d088c200691520f283c222f9d7507ad1be0ab81fa49fa0f64a591be00691520f283c20f3886e0eb81ea1f1814e93d9b6107ec2fe07e9296214a4a50bfd1be0abd23e0e7920507ec01a454847607ad1be00691520f283ae1f1814e6e641d738c81d5061cbae5d8417f10d9fc223e80d27ef9482277829d015ce86a3b404f13f9d7100cc05600c40431f7820500cc0320109afa5fd40434a78033) (ReplayFast.packedGroup 6 0x224db76407479722495951dfc7961df487321c901532fccbe664999a13d999532fccbe13985026754cbf67b84ee673490f2d08b3e32f890e67a42673a98d0e0999b0d343ceaa3ac9b09342c7e663b493781495d624d46871d886861d74d033428d0e3409a59343c4ee13d9a5d342dab269a84e66b24d031409aa533dc01a4f04cf378f9dd21139ad9333c12a03480590d1c3461ea4cbf6818b552d3cae6a2f4ad71ca91311d5c01a0fe468f0f2a0de1a3a32a33181ca3c846f330b87ed073c1ce8f64607300a1610a4ce061d541cf0328f6e073809a02a808e2998bda43f8292076865d073cf6e3268c862f681ce30b8965073cbda2998b822ba83c227d89e69178ee62d38ad620b86f20dfa10e07386052f6c7da2f64c87a09911931fdef66f984c67a6473342ca7f112ec4ba1cc470312e870131bc4ba5ae4beb12e9e09015c4ba0154be712e8f552f8c4ba8474bdf12ea4f90c2c4ba0c242bb12e82b900cc03245442cf12e82cd2f6cdb64544bd79079151006c01a4544bd312ea29d1e0c4ba1e04bbf12ea3bd2eec4ba5db4a2b12e8a291afc6be4544ba712e8f490d2c4ba0d24ba312e8e3912ac4ba12a4b9f12ea5d92e6c4ba97a48fb12e88f9033c4ba0334b773c3915119bc4ba19b479f12e879d2d6c4baa1f48a322891512d2c4ba89b4b3712ea4e52cac4ba5a6460b18291512c9c4ba3f14b2312e95b5151c5464544b1b45591512c3c4ba7504b0712e8e892bec4ba5fb419312e81912b6c4ba4c44ad712e96c92b1c4ba82f4ac312e9265104c4ba1044abf12e96fd0afc4ba0af4abb12ea8c52acc4ba40e471312e871129bc4ba8944a3712ea2d5281c4ba9ce4a0312e922917ec4ba17e49ef12ea7dd273c4ba8ae498312ea9ad254c4ba699493b12ea1fd24cc4ba64f492b12ea3b1249c4ba8c2491b12ea115241e05e45448e312ea8fd237c4baa3b48db12e8ccd231c4ba45348bb12ea6e5227c4ba9bd41630589151226c4ba977486f12ea5ed215c4ba94c485312ea4e9213c4ba42b484b12ea2e1210c4ba8ac483f12e975d20cc4ba936482f12ea135209c4ba806482312ea17d1a0c4ba1a0481b12ea0c1204c4ba82b480f12ea079202ccf6454453714d9151147c51e454452b14a915105ec17a45445131449151145c516454449b126915105ac16a454440712e8405100c4ba100465f12e865d198c4ba19844a712e84a5199c4ba199465319491511fec4ba346418f12e818d12cc4ba12c44af12e84ad14ec53a45447ef12e8d11123c48e454416f05b91511f6cd0a45447d769d8dfe990417705d91511f4c0860259aca0c89d091f2c8be00887d51eec0fa1ee84c212f99951eed9ce13399911edc626277a52d1ecce5641884ca5eb9f711ebc4ba3fd47a7102851a8ee8e4e1379f311dddc3a70a8e4e70f44fb13e84f21309a1d1dadad26a884da68c471f68c9c166e39b7670c44fb13e9a211c0cc96811a18513ec4da6a3440b102871e7c9440b13084f67b3432f024820313e870213c84f67049c3a2a49b49008c01a5ae801a1028022006832e009a73a080470351e850a44b432f3da90d9008c32e00680223a1879a1e986e254840230068022009840b3da9769008c022080cf6a3ba4023006922a8308ab6024832e1c0915230b92f2102a5da0088202232831d080cab6024a112006910a1da8dba31596a29ff80ca32da2362ba89620e08d162938202396a5fe82487ad1dac76a0d996e91dac3661da83626d0476b024801a2a49b561da8e4e6d1476b325a1821cce046345432f006922a830915223088bea70976a1be80260268ab63ba8092436a73a0c7dbb61cc831e0cb912d1ccce5640384c60d79cd11c8de9613787221da9e921179e051c8c7221179e0d1c8dfb67ae84de7d6471f1379e7d1c0c74a0068f6aa7046ff2ff8bd11b6c06a1b644fb395900e13e9d0a7dc8a927e746df54f87ca55546db97583ed00cc03226046c700c95451b0c03244d46bf00c8dd51a3c03232f467700c8e11196c0325d1462300c8cf1182c0323e2460700c93b9165c032891441b00c9dad0fdc03268a416300c81610d1c0320d142c700ca1f50a6c03281b429700c8d3907cc03287441cb00c9ff9071c03280d417f00c8be9016c032016415b00691528eb88ca044c3f67ad9bba13f9d7d032c1c604486560568d5e032801a454817e5a8a7fe5c08f6a2b78c960a1827a07281f27e3865a6fe41f332581f291f801a45487c60e4a092540a23107cc36670b41cb325801a07c82967e58d6a7e2834a072429707c8c9600691521f188be0d9950a7019c326c882f21bf8ef216590da5f341f307c8d2e34c9915072c7ae6fc82c6106417f044801a072817e34641cb0718112195815a357801a4548c960728a6652187ea64b83867fa85021379dea7b4a0c23339605072c0ca024829a0b481c604486560568d5e00691520a5992e0728ce6641429b07195ba0718112195815a35780ca024801a45487ea0a68a6632594868eca47e3789f91)) (q (ReplayFast.packedGroup 6 0x1be8b462bd82462cf80fa0bd816267c99da130801a01f89ea040407f0bd81620918b3e03e99da02899f213085366838b423b99a02234998a01f809a279836a65086e203e99f2130801a2d18b422a187aa67787720aa853265a8cce66884564d786465bd45330ee812632980b23e0436b0bd81620918b3e03e99da02899f2130801a0f08b462d08a7e65a86e21ea99de22c82361dc94310bdc2462798aee2b792f614a897e09f8189058c2462cf816214c860600699ce2d08a7a14d8ee66758eb20bd41630918b3e03e89e60f08b4205899e6130801a14d8ee667f8eb23aaa6a218f86425c741630918b4629e8af60588c560da810209b837e024890d040c3c22a18aee2b7897625c889a040436b29e820e2cf836a181d2f2347436b29e801a0da41630918b3e03e809a27983c22d084c200685360588ee626d8a923ac8eaa3b08a7e6588ca64098df218189aa365997e25a99813b0ca8664d863e08b9962333996e115a6a25c7463f4d7863e5164eab2a18aee2b7810229a89752cfc9e68e7416309183c229e8a860068b3e040836a083410304081612cfc01a2d18a7a2bb8af62b789760da820e27ac26e2cf436b19086465c642f704698f5091c36a0918a7a3c2424709199462a49959028c9ea21089ea4be89ea023a71e0bd80a20068b4229e8ee60469f560dad98a657836a67c4b3f0df890d27ac9ea006876127acade2bb893225f490f29a93c10bdcaee2b7a0ce0bd92f614a884225f42f70bd8bde00642f70268aee2b7a92ea47a37e9e182f624389ea3659a0d27ae37e9e18b423b98a7a2cf490f2d08ee629e997667399d6a68853227a42f72d08ee62d18a7a67a998268299fa24386d20bd4b3f0469f5527ad9da1b49861279ca6227944c703e84c665584c265444c713684c667349e72cf8aee2b789e627a897625c889a14d40a3028a91132cc4ce65244871219d6a13f8cb1323cc8e13a4e5739b84fe71344873f284da32c43031218301387cc7e1219bc132ccfca6e784ce6da4c8f65484e66524077169807531adefe13f9d8d2efc01a1b888312e9c79a22f80a9185c966006440f18582110b8c40e0b8461700680221fe4613008853902ac53a006a4ba02a80a20c78091103c40e13684ce6de44bf12f8ba618583221849a5912fcbbe12f83227d944bf7ea84be6a44bbf72e83226974ba713984ce91a461772c84c272b448713c84c26e7419339788ca006853a3aa84423b687fa27888c632c87ba064a14624a44433da8e5e232853a121801a2e9a21e1d28eaa2ef844284c8c69121c01a232853a3978abe3aaa16e3da8e1e0428bbe323861694d410b14e9cfa14e801a0248486395906212f81093aac8ca07a413f293a662348813d3a9dca61409c593a7cd9235e8e753a6daf66b184de6a64e5f3d980c9396e0929dba47d387c01a3da8e1d391c01a3da8bbe84c49ef27b9f89375e1f20624a273758e9d0f6df4e28985020f64df737d8e46137850275b4e477b284ce7764bcb69584de69a43db0f69f4d2cac18a00644d31348e6d04bcefe04b81363b48b292c1cc2e028896527bc9ee6ea850a7b349ef13784da70a421327b88ca08489ee006818a0a18b892bece9a006421327b801a08483ae150890a0ef8afa03286623638d761698e752bec8be0068ae28f888512b8e3de3ca421327b801a2c18ae2032821288d8c8d2b8c01a1fe8e5a84442130068ae201387fa27b815a08486624228ea9013cfd601384da3974ae300687fa27ba57232ea75e2be90da032885228196a20848ae243349ef00689ee1ad853a1fe8cba3da9cb67478c163098e4527bc01a3a9818a0b6c01a0328356233886a0b687fa2f2a41a27b4eab3d08c8246c4ea70068f663a6c0ca0624e8b7b79f9a1339df139ddc367e684fe77c4e7307e8ce6338a36e1434bb7385a6ae2ed8f19396ce5a2f24e6f6c59b121339b1d397c4ce6dc4e5b1fe89ce16e8c26a3d9ed5393e3f60e59305382d2720e9a3f5129c8da1e384a519ec67a3824e476df8e4e94b42bb0068b160ae4e3b31b8019237c7fa062a9aa1439bf5129c8da237a1c61294e372ef8c8d388d7926fd4e033808c95175c5d65b7452314880c9387e1f21fe4e130249839381c11a5b44e033268b1e5a88601013c04e6ea43770dd8e4537fc402101802a5a94dd737584de1339dd1375dd6a1409ebd374c1322ee4dc3277818922ec01a22e82d936ec0563b8454f544854e4f6811a5e880ca90083925884db70858189153c3a6544441315380190ffcd6a0ff42bb0ae8411069cf6a069466f19b8019285c566285477f374877d333c3c633344ab12a80190d5c3560324afb2be801917ec5fa006491b246801914ee3ae14e4d570f38dce05f40cf03380191afccd21af42bf2a182bd34fc1f23b846b76d786b534ed8e66388fde6374d3704698d9345cd165244d2f7ea9a59347c0fa34784c213799d5347d9ce13299ed346c2ee1c147970468795345c11a5999841344c11a5154d0f83e8bde20c89f5) (ReplayFast.packedGroup 6 0xa1491a5178c59a178460f02d806e03d860e3f68f91191e59657c46437758d6e77a463f18f8d9235e9df118fddda3599ddd005cf6600546172328751184c8ca1d84607a14a09117dc77a4e8453f14fa8524f04557133820514cd8362919401146c096a3aa9120cd889e2d5874622088d90f3e76215040534028fbe964402f0f3802e0148d19143c2e235d804d133cf3288d8f5a4cb449b811a1e6293a2628b244872778b8911fe4463869cb68e543f71218fc90eac3c20f281e90cee7e22d5432727787f90c5c37208a93790a4c7fa2778c2a02b424704683a9072cc6a6f240438128f2232b81c9007d3c201082460074043091945e010820e51696120584247010820e0ce945a0c98de2058a0e681991464908f328099585010c042091945d010ceee010a7b1091cb160a49422884945a0c69006692944e09194310a4c292a5688860d08e9229e98c66928be61cca4560c588a10a4c70a0c98292a3d401f4e3801d0cecf5e88d91990c9d432516824611f40433d0801f05893c20ce945e38a83264858dbe3a1801e5088cd68108dda80991424518fc281984ce43b8042083a862500433b3d7940d0c9c33226288f5007c47e36f94fe61e945e0d089a62d9801e0ce944a2c7a2062e0945228e898e34a89c242d8fc28a88a09007cdbe508830653f987a5178e860d08b12473890613393e6463883643a905a1c690fa905892219c84164668c7637687a27d08b1e8818ee60c989a21268b823578cd22bc801e0fd44cf2418dbe4f9916e50842471d991ce3a88f4e3378b6209183325ec917a45c90be43a81625d9820e348a4d21338f6e4f0944a29594524f38e4a2b293e64ab95720b99401133ca3a85188e626e919a2638a5651444333d7a6d1041e5be04140eb5cd946a03a95bd07ece8a07e84de1409d79102c7261ca85fd0f6cee20f4ce8623843573ae8bca14084ce6a742fb6b485026c242db7538502793420b140820a166843211a84526a1420b14084ce0f4867a11a9a9d07ecece3a241f71df9cbd069ddee756845e69c40d73638531005c01a08280d60b688be2b88b8a18a860603582ba00680921b282da22f8ae22e28e3a08281a69cda40207d8a5e8fa86560d5818600588fa33186161b89c0a2e981fa27b88060abcde20e141f700682da22f8ae22e2820a1988d4e07d41fb0ab82fa20781f90d5c0d60068b8a0b688be2b8820a069a736900a3ea1958a5e356818638f8b220d589ee143839207e435706982da00688be702a4022b88b8a424820a9cda7fa82483860dc8cea1919c6e1369c850b6c01a03582ba280820a8af8e3a069832e00680d60ae8a02082a2be38e81a69cd886e17d8bb22ca801a0d58bea146a3ea02482da9fe838633a8da651e42db10287b26f640d708281a603586b60b68b29035c1a600688be2b880d6150863e1698ae638f8b8e81f8a5e19840d722f820a069a40200680d6289818a8fa826a32583d9082c1a6900855608285f6184855608285f681181a6900801a22f80d62b88b862e28a2642489620f6c3da9498679184e0460068c96189a0920e4a47d17dc09a185455781181a600685561ad852e0ae911a27ca29a19ba7061b88dfd155c1a600688be2b88b868f888522b985423c8881a8a6420b2e28a4e299a046069a736900801a276820a22f80d62b88b868f890920618ade2b98aea15485b26e2855619e8a2694983d9155e0469348116269801a38e8bde28082661b882f65198ace1c88d06224845e7db420b2e28a4e2998bb281181a69cda40200685f638e809a21b8402045874a8f888ce2fa886a099820a3af85561e9840a11b8acd17dcbb206981ea17d88cd069c40e006a046184a8f638da4028f68b868f88b8a2b78ae6277864230b869a3ca88ce214804e82483960e481a51a6c01a22f886a1298539184c40e006a4d22e289de24a8b862b9a3e28f6801a6baa6aa2c3a15a184426709983863a646470069b266c784f61379b1a18f9b15190c7ee2f88e8e3c7463f9b0801a2148f2a21a8ba1181c286062453335d8e89091c11a091401f0078c710bdc2f656044eb01a93ed0e6cc8e13a84f213f99910daccc632b81e90bde8de50d424748587ce516416305881a7091935a3d981a64d5801a1fa93022374247046934200681a64d587ea046934200681a64d58ce209182f64d391663f081a64d5931e349811a4d0801a069a66223742f709191663f081a68a39355091c1a64d58f422daa8cd069c11a4d08f6a88d9345058c11a4d0405b02f8059040c10204691d1040c102471824647b8162468801a33887ea2348f4e44e820e0bd874a06942f77dd9fa2275a261091c1024718f6a84691da47e801a23488d68118b7e47791e63398b6634a8a3e452410304091fa2dc8e32468824647b8b120c188d229d88d63dea066447a64e083424704091fa4688b720068a76235839a2aa9165058c01a1fa840e062869a4774103468a4020e491a9028c5b219a407f29e807e87ca2bd01fc0a21bd80a2)))) (q (q (q (ReplayFast.packedGroup 6 0x39a42073d09489017c05e0848326002a4d20bc8316005820600580ca1108f420e99559081d516081421300284a23ba405f002a4d202483160178016032801a2c283865af986650584065b78212320906e6258b890e1cf4e17a431700687de017801a10183860c5800a934805e005801a11d8e16888a44638684a25a8a7fe39f847e12e8bc637389ca29397a68ea8d521298aba0d2878a16684a9129c50e0444477002a4d2271801a00284761038b8a2758b8681183860c5a4d200580ca00f82f21d6896219881161ca80ae07f86c62b344770028eea006838615083ae0c582120028016032801a811830a577a3f50e1c00a017801a249832611d84a20e184a5128c00a934805e00f8e163868bc634f43873ba801a1258016032a0460458c96099867a03a8f360e144770c9801a0178316002a4d200f81322ab83da38584762fa8aa216684a68118b86325875a7d2925605f4477332800a006831600580ca22f8662128859a2e1847612acb4e1d644a70058af90c5c00a017801a23384060c5832607a8132246836a006a18218997fe3189f110c9c00a121840d0c5c05e006800a10188ce1ad853a32e84aa1d6414f05398fd035ccba1fb405f002801a0358b5a00580d630d8c2e3ba8c2200689521eb8bb22eb80ca0c9818a017884222f86621299ff616f8b02354a676702a7d639382660c59ca9129c0923ba8dea006818a024883e37888021dd432700580d630d8c2e3ba8c2200689521eb8bb22eba1e68118d527fd809237a8de261242932369605035c326035800a00580ca006875a1c9829219888cd0c9c0d61038c2624089c600580d61038c1633f800a2e2801a0c9a046032875a5b58292198a52d035c00a03544433d094190e0c0160328e09035c3822eb8016032801a0358c3e110818a2768b89110c44200640d72eb801a03584430eb83be15086b6005801a01d83cf35d8d8e39d40d79348bb22eb8016032801a062849a3548e169858bea12580d619e438300289090a4c00a21680160328c26103890281181169868b8a006840e33f803e0c989a630a8c1615482f20a486c23938ace0569fce16681a71c784fe06941bf06f8d2229a89390aecd5e0b8811a25041f729a8a6624441bf2c58b361998539042cb161238bd680586961a4a48a3c6a49a85b83cd025cbea21486b5002c01a07d800a3978dd2002810a2328095051cbb22468142051801a129878e2d5886a9d340971ad801a2e78c362068a022ad832d003c1be00381c1017e7da110832d002c1f604288ca0ae86b604c801a340800a0ea87221cc86c617e805e025809e0e086b21c184ee2ad92aa2fa8c9e860862e189939649a96da2fc8c7a095947a3778e663398ba90e0c8ca1c881f60ae800a04286b604c873221983aa1b1809e17e801a34087462d488e21b483d23a583822baa46e0248e0e306862691480ea43583851d1c8ca1c881f60ae800a04286b604c87320ea86c60278096006a45a2fa8f6a851a7011ccc01a22e880e916472304282ba23286b60068e5e062a1f2325872118bc62e0daa182189846a7658d66766472339686250aec1f604288ca006881a31b8a021c882ba0cb47233978f450cbc32e0064713331a0ed1bcc4f268b46eb13d850a688431f13d84de73342af0c782ad130c4c26a746df73584c273a40db1b78d9e03646df7de8d967bf46d77c19f8a35f9f99100c7ea00642afa2c82ae7cc431fa2c84f61309ee10abc4de7a141f7232810a14b81ea026801a10080222e68d1e23086e21e68016397a74e04d8ac5042c8ca006810a1b5809207d853a30ba7662068c6e0c741f73da840e07d866e32e86d6024810a232801a87c8e4624a86f21c487b60ab9b7d1b5c40e00686d632e8f6a1fb88c624046d7006840e04288ca14e8d222758ad91aac63a43741932128299042c40e2778b822ba8ade3488f6a006892a3978dd61aa81f62328abe1e0a84204b819212f810a1c186b244886dd04bc09a30b812d1aac40e27789e207d88ca006a1ca32e92f21aa8e5e3daa1463758b8229b8ab20248aea1c186b2448a3761f096d6378862e7ca46ab04c801a3978b491a8c0d29d444438afa1f2446430331f830238741f700286e20068832002c8ca07d800a11086b5002c1f600284433b686ea926400b07d88ca00681ea32f81321ba84422048bea2388009110c1f61ba801a37384421a88e5e2af45d73648daa7c1444323281ea1e481f623086ea85c8f6a2ed4413096816107dcf6a39780161b5840e232801a3cc81f687c8e361d681161ca90f610485d507dc6d61038f6a232801a87c874a1f88c9602481f66df82ae94b41f71b58f6a006879e1038e5e00589de2af8b821aa8ade2ba912207d84411b5c8ca00686b61c886e613b8e5e3daa7da062809287c8c96378838618944ef13ba73d1b4ce92238447720484762fa45771b486d677044ef15d850213b9f0d1c8ce5e1c88f6a104472323286b6006818a87c96d632586251b2dc1e7068d66708469b) (ReplayFast.packedGroup 6 0x2584561129aca2269dc1025c0027c181da721818e6b2889a07a86b60da8096215828288a85d209c9f5e00288ae0dc95f5063c00231481da7219f0615980ba08580e20a7828e4329f7201b81c203b8322742886e77081ea0da809630488561d985d27d788ae0dc818e3f883ee1ab851a4a38d51063cfb241e818d070c00207680e20a38c527219f0615980ba0858f923ec907a21b81ea0da809621587661749f5e22b8372063c8460708eee27e8d51000c1da7219f061599f8a1ae900a085818e7aa845a31287f614b81ea2ff902e3e781de0a09aca08c864a0e8800108cc2826b2809a7c19f8a11682161839f7230e81f5077c2327c1418f7c19f8a0639aca077826f0a0823336a9f7d077df060769c861ae900a3ef856602e82166fd811e28581b227e83727d785d23578f163699fa1063c0e23319f060769c861ae8ffe3f9828e0a7813206388ae7d785d212b8dca4129dc1063c1320769c861ae8bfe40b845a1598216192860e7dc89da06341db08582327c181da09d826e6b2852e077827a2678c5a179884e286895a3109f8a7d79e3211b88ae02d8562109427b07682766b2826e6fd806208c86b67c182167e686d63088cfa78c84aa11580b615a83dd077c1da08c826e14b9f067e881de3619f99077dfa23168da67e241db3269f7e08c85d67e29f063629f9a09c800a1a681de076a4a909cdf7e7c18dae7e8423309e9f7e08c9fa28fa8c963689f8908cc47e7708466168827a09c9aca085842a2329f8a197846a08c80b678c8716521442b11f9dc211982726b2826a6fd8062085972e78c844e12e8d623e48f962ff8fe60f8a0121ab8b9210a870a18544bb860882511fc46609a9bf609e9f7e09c9aca1bb851278c882602d8bb22f0847e2069f7111fc4aa018821603c8f9642888ea2cc9f89119c26a6fd827a7df82721508466194869e076881a7dc89f626b853d119c26a6fd9eaa048854209c9aca018827a7df821611f84667dc897a26b8cfa3089e3212a80b603c8f963e9815e128c33e197446709a854209e84a211944ab0c8a76674244a309e826a87c847f150847e7dc8c8682a447f6fd9f7e23989ae27d811a0cf98d511dc46e1189f8a21b9dc1119cd228af44432809d09063c09e063441b115846e78c972e7e2433f002801a7e880160328f420cf818a388433f00580ca0cf9fa23d0a04651a433f00580ca006833e062a0461e080ea6b2433f0cf8019101c882a198419072e50207284e613c9b6d0e7c63651d42db213829d067d81e53782d903ac19e2ca801681180ea3d08c967e5a47e0e9a699067c01a1018b2a81187ea1f197320bd95024e9819e0e794d9101c01a0628326005a04603a801a3208c963d09ff214084de77b8f467b642c70b19ee61429bb90b1c4da1379c3d064c2c606443e73c48bb90e1c596994405b021812a01640c7031a5a10c5c96e25242ff15b837222b96250b6c7e6543423301a9075084c6521d5420f2978a564664007169820e08c8212001801a23289320b68d6a7e1850277840070848232083859a16885a6167800614485160bf9f827ec86127f988aa3ab983e1a384cd0bfcd6a0f982fe1849c990bfcc0635a85521849c26795807202e8c4e0e14007336893218082fe09f80060b68d6a0c583e71849de10c5c50201a9c828b69e290b6df821409ddd084c23208385a635b8d9a084865224c86120b64213169820e08c8d6e36683161688602084431700688ca24c82db7e9850277f4233083859a16885a616782320b683160ddc05e180431724c86560c5837639d89fe325a7a204698350c5c65624c827e0c58cf2381431704696d210183e611392de0c59c610f9ddf20f99c550c5c3720c544076909b020f9c37227f831758ea47260d42db083823224c859a1679dda7df9fae79382fe017860209f9ae6229844e5b4423316885a6006865214582127249c1e08782d9084c01a0b68a4a2918212611a056614421328b811a14c420f16685a2169820e08c82121948512145863e0c58d7a70d9e66729822611493950c5cbfa7f79e4e7249c1e1149231084c59a16885a60838232521831618f84fe0f99fde7939c1e35d84527f8821223283ff09f86010f9c63e3a78d7a368a00279988ca114860209f82110c5c952210897a5b5423316994863648232140850a18f8bde1b242331698d921688d66725859a79480ba3128552144863e114a44e0f9420f169948616685a215482320c59e4a7f59c8e02e83fe31388ca08385121459dd6706807230183870fc8fe22ffa89a10b420f0838bde193431735b9ca20c5850a0838bde70b4317144851677a9c2e01c8c0626c8faa0fc423316685a2169859e7f49c9e7ed9fea3609ff22328232194851670a82260b6c11a50042337fa9fd252182322548bde2108d0e25e9fc670a89ae61142333609ff223286020ef827e11988a65b4421318f85022fe82126b982da7f784ea72442132fe850235e8ea66c080b208c86d9083c50219041570838156)) (q (ReplayFast.packedGroup 6 0x167859a7d7805278c40139d685421ad9dc20009f8a004845201c9e31004c5421ad80020048073166833e19a40137709f8a2fe9bf601c86b60009e3296093ee3ff86ae3f9837686b400734994860019aca0009c866fd9f7e089810227f83ca01c811e0ec8d262a79e3202e859206e8fba429872e0039f7227d89ae51b88f224d82ca0229d09003c95e32540077219f7e27f9bf6089811e3498d7a7e280067219bf67df82260009f7227d946226ba05251b40077df8c1e003844e001400f721818e001e10278c400301d9aca0769c8602c800e0019f8a0049bf60209dc201c821641d80766b281de128800101dc0020a29f7e00380067e2801202085420769c866fd811e08580c678c818e7e680de03d8075037c002004808215082160769c866fd811e003828a7df80c678c818e7e685a60019f8a02e9dc20378d5e03dc0f63689fa103dc002004808215085a600381da72188ca3c5865e7d7858e08440df2f18bae0f28072047821627e829628a801a86b8fe23eca85206d40c7000828a00180f5003c0067e28082770800211a84526b2816e78c400767b80060708bae0039e3210e843e037894a2c78c95003c1da721800e6b280b200181c23079f722348c1a7e78bee2ec80126fd808277080720ec8542047844e0318fe63dda36a95ba9620a986ae12b9d0a00982e9031c1da72180126fd8082770807200181c22fb8c1e7dc800e6b2844e0319f7e3ffa5827e68a5e06140c726b8fa2a42400f031800e7e640c70769c8600080060319e3202e828a7df81c23079f720049bf60209dc201c8542085818621789fa057858e7d7a062325415f26b811e06e8fb63e9815e005865d003c0060708c1e7dc80126fd80020a29f7e26b80c678c86320769c86349859227f97f29e88c95001c0126fd808277085420769c860478002085855219485a6167859a7e69f5e78c8c4e02e81de6b2828a7df837206389fe00383d63ee80063df842e1c39f3e1b980ed077c1da72180120208542000859a78c80ba1679f5e1699f9a1549dc26fd811e0858053113805296341c30769c86000a10278c80ba0049bf604782160709aca0a29f7e83a9f9a313859227f81ba3608fba7e88f7e2328a8210b41c30769c86000a10278c80ba0209dc20049bf60478216113a0ea7e68592960900a3e78fbe48981b20dc83a27d788be5ac418f02e859281c416f0a280f74949485020c0126fd808203bc35e7424083020801a3bd40830049bf60d7844101bc6e22b5401300081da721821609f82866b29f7e02c833e00492f614a9f8a01b8082117865e78c86e2166882216c9eaa7a59d2a7e64083000827e6b2801201b808201986f67424083000828609f9aca00492f67e2852a0cf81da72180b208580f63e48bfe197855243c948616c9e3101bcbde14a4013000827e6b29dc201a82867df81da721821601b8552020801278c80ee7aa8aae1679f9a7d789fe96083724028fbe00340ef000827e6b2806a020801278c85520cf81da72180b20a19f7e085812603b9f5e16ea0727e640ef049806a02c854a0dc8b9206c8fba82d8f7e0fb841e1aba899004c00219485520769c8609f9aca02c82867df82160f1859a20885b27aa9f5e7e681260dc89fe32281b27a58fba1028f9a00480ee28c87d21b09601020c002194833e0a19f7e09f9aca0769c861139e32166882216c9eaa7e68c8a7a5840a1d7406f770833e000827e6b281da721865e1459eaa020806e0fe4083162857a1609f9a78c943e7d7406f67b844e11a9e327e2a5a2325a5e22c7847100dcd8a7df400300086d600d9e3201b9aca7c180027e68d8a7df82821ad808214b406f0769c8601b9f060009f9a15c84563619fa2002839e1d5403701b81da7219f060009f9a15c8c5e10fa10296a8cfa00d8bb26b29dc207a84ae118875501bc0027e69f060ea81da721806e77081ea1ad8d8a36186d67df9fa20a0800a6b2846205b9e321709f5e22b837257d8f868c0829905bc06e77086b60009f9a7c18d8a7df82826b2806a118821611e406f076800201b85f2020df060009f9a36286d67df80969d68081025c86e1474083076828d01bc00233e86d5000c00278c808233e9f8a020800278c9f06025852e09b80820009e32025852e02681da7219f060ea9aca11b806e1779f5e0a688ae0dc8da67e8800a57d406f7c180820009e320259eaa6b281da0a7816e14b809a061806e07d9f7101bdf06020800278c80967aa9aca076829e05b8c663568c9e061846e72180b214b8126156821601b80f63e491162e6848105bc46e0769c8602c8126156821627e8a5a29481ba82a8fba7dc8f9a01ba1c1025cc66172895a372a5aa9e240830009e323199f060ea81da72181ea1ad836a17281323d4868205b84b6006838602082fe111887a7d740830009e3207a895a0768a5e0a740037c181da7218002025818e77081ea1ad817607091ea01a80826b2a5567dc41c322d88ae7e89f5e1748711063c62a00040970009f06) (ReplayFast.packedGroup 6 0x169c869308a628a4405b00382367c1400700d800e7c180067e69bf614b822258a9c85014c2566b240370038b967c1400f0cf800d004c5bea5f400f00380126b2400f00382426fd40130049c860019f9a2b4800e6fd82527df4013003821e6fd400f00086020039e320019f9a0049aca00d9f7e08e9c8616f806900dc52a77080067e68aae7aa800200d9c8601486ce5909f720318a1d014c96a2559f8a2889f7100dc0be16f8a1a918401314a9dc20039e320019f9a000844e096822a7df9c8616f8a1a4d8978e7dc89a6350400f0019f9a000833e02840070039f7e69880820039f7e0019bf6094801a01440070039f7e001852a698400f0039aca00d9f0609580520039aca00d9f06004800200282567e880162fd400f0cf805a02f8036003852e3498a421b5405b00d800e14b99ee0389c867c19eaa1578caa0048d26000841631385f20199da9003c0367c18006016851e6fd800e721822201440671879391016c0367c1805209382366fd8ac27214053004800241c403700d9aca0cf80120018002180852a6fd824241c40370048006000808e0cf805a6fd8036721821e41c4037283811a87c85f5004c036014833e000801272180060169bf60878063046801d014c036001808201485127aa405300180360049c8601480826b29bf6018821a02c8126162a1b640690223e68fbe06c839203c4053000852a01c860100dc01272180060009f0600d80526b280b208b846e11d81027e2851e1518c229d99eaa1b89d0a0ee812686d9f3e0198075014c00600d809a7c1801272183c23498002371811678c845a7e2809625a81067df893608f40370019bf600da76603b40370018d2630886d5004c0060049aca01480367c1841a14b403700180126b2805201b8b3200080060cf86026b2a1b278c80b600d9bf62f1807a15485a216d9eaa7d78caa04884824068f7e10b870a1c39f3e1b8a44aa46407b2f080063089aca86c9e3202d9bf6018809e7aa8caa048857e0228079027cb22144408b000a15d01ecbc6308a766742a1b278c83b601e86e2a46805e00a86861a9407b7aa9f3e1e69e960aa848a4a18f8101bc0126b280060149bf601880027e2845e78c85ae1bb9786176806e7aa8bae7d79f3e1e69e960ee8caa048a76616193e2122928674280e601dcdee406405300080767c1852a014860101dc09a04a800267b846e1159f8a78c8c2282380d29708cce317a7661d0873e0b08c92251893e4f48181016c33e0ff8529003c00200340130008006003c08e9c24007770800600380120169aca02f80761ad808a150407767b8a427e28452038405b11a84621138075004c0121ad81ea7c183aa003800600099ee033807a78c809e0168cce6b287d20958161027c81628486a2027a44101ec0ce01e80121ad800602e9aca030932102ec0121ad9f060039dc216aa18a02e40c3004807a03380060ea9f061ad80c27d781ea00399ee4198a1202740c31fc88ae0309aca016a4424c840cf01e80121ad81ea7c183aa001855217185ce1239e327d788ae0309aca016a4420009f0622b80ce0069095033c01a192937650c90362078f7e10840c3095825d01ec0f6004c012128807900dcc4e3118035027c13a0de878e052407b006801201ac00219a401377085520049aca00185ae78ca58e3ff8fe601a800200385a215080ba01e9f7230483ee1ab805e260407b276809e2f440130cf800e0019dc200093ae1809d0a01e866a16b85a278c9eaa1bfa75a3f8a1ae7e2400f0018d260049aca69f948677093ae742807a000833e18099ee0039f72304808a1508086030a12a7e7857623b408b0cf8002168866901ddf0600ddf8a86c9e31004e02200480367c18006770a1b278c844e02280767aa408b113801a01a86fe3f883e21ab876101dc01a7df80021459bf60929071004c0367c18006349800200485a20338601004c0021508012180400701d9f0600d9c8601d808a6b29dc200181ea037807603ddf060008d8628d800a7e840df7c1822e11880b215c8d2602e8fe23f98bfe40c8b7a1929e321b59f0622b8b3a7d740bb41283ea7e290ca7dc408b01d9f0600d8006021807607a81327c19c8677080020229e3202e844a2de8ffe3f980de0fa96427dc40df01d80020b3408b00180763498a961b540770019c8677099ee01d9aca02085167aaa1b64068f7e0229f7e03780e30439e31037e582031c4529d69f89022c0766b28006020851635e9f8a0cf808600099ee19a808a96da6be2538315022cd2600099ee17f8b2ea598c961cea20d020c0020cf860101dc0067219dc200080e201c86021459eaa049858a86d901a408a0b63ef904a7e280760fa9f724329f7e27f8aa501dc5167aaa1b6406a0b64129f8a038807201a844e78c8c5e01d83f2303a12a7e740771139e3231792ca7aa99ee1ab87521d087361ca9e963229b8a7df40736b28053000801323280e9001dc867709bf61ad854200180126b2833e000866a02c821a0478552))) (q (q (ReplayFast.packedGroup 6 0xc181aa268918e6bc87a9018c00a018a4d2637406300280623a18ede37690ee4348fc24ef800a014924236f98e606a9875018c00a015919a62883320e4a4d28f68b8a59b98de635830e29782d20138986639a97aa3d98763768e2e9fa94c1017c00a5708e2a638a32621d98a1016d8a236f9875015c00a4fa405300293f6002805a5f4805259ba22a997a672628804e6398332015a3da93498d60c38985016c00a6388f4e00297d200293f6002805259b98e288aa65e628907e013833201599f68f693ce6354057002805259b9596015a22a3e1a65e6289876013833201698de2c5a8266358b6626198e6225865a01b8651016c00a3cc97666388f5e639a7ea8d1405700293f5014c00aa2240432208f5e10ca8f63098041013c00a34d4047002811a01193a20e9800a04694d5011c00a0468c9a5c34027021808e1ad402300293c1006c00a1d34017133800b0028016032400b002805a015806216885a616688be15483ca008801a017801699d8ace01180661038702269a0462e18b8a0459f4a27581fe0698e0a33f8025011c0560168046127806222f85a299d801600683260f983da3938051011c05601888be01685a299d8ace169859a008801a011a1ca2fa83e603aa18201481fe082804d011c05a0068812015806222f85a299d805e2b3a4d21d28016169859a1548022019840e1c08a062698046050a51a3c48b862e281fe82789d6100806a069938208140670eb8e0a0f38e020ef4063015805a00888ce21985c22b3a236a2a40570168022006805614983e603a86623404057015805a008801a018866203588ce0e68145018c01601580220068e0a0eb4057006805a01588da01899c62c940630068dba0164053008801a0eb80ea014405b008805a10380120c98062056405b0198022150805a0064067008801a12580630058e09016c01206240530be9a71013da6a35a9a6d00bc81a2808c6e0804023014804e002801a20680220058ada024802e1038c2e2c1a0462598b9e24a80aa2ef88be1e68e0a13585061da84da64e82f500bc052013800a006802e005802238240530068c6e013881a2b6805a280832e22f8092014800a008830a0e0a67639c867d016c02253d4053013801a20680521b8805d014c66e27c404f3d1800a0068b9a30d886e4bc802203a8b2a811811609940433a4804100ec03a0009cd21329cdd012c04a1309ab1012c4de13d9a8d00ec31e1b740371ba9ab100bc2c6138402b71e84de719402707c802637e8edd009c1f20718ee1004c012009800a00e852281183261e080ea0d54013009800a00e811200487ca844401300e8026002811281187ca9ff853a00283f6380804e129801201da67694940270128026059817200d89e227489de0168ed23b6807200ea64200b8b82827806201987061a1834e06487261d7402700d805a3b48eda012807200e805287c807a020802600aa8f60ae903e997a13a029834e1c1878610d83f5020c07a00e80360168ed202081be00d805a3b6a641020c03a01ea1f200d805a0128cfe245903e3d782b901ec75e01c887214e804a2a3803a01380360168eda299a8f63e19ba635e82e216e83f6320807901dce6e13484da39540630ac82be1c1405b8f6804b00d8cfe01c803a018805a01d853a044805219980821338e7a10186220129161020c0622e24077018848600d405b018805a2e2406b39f8ed6751405b018a04600d8cfe00e805a277866604484ce19d8f5a4b3406300e806a00e807600e80363b48a362af806601881362ee86027038d2e12f841101dc60214e406318087b900dc1ea018803501bc65e3e1875d00dc036046803a01b801e87c922101bcc9a325860619e403710c81ea150a1f201b817209a8286a0991124398aea01d837e00d9cf64f4407b45687fe1914073017876101bc03a18081e901ac602016c53a27781e9014c0fa3f384da32c403b0148f5e00e40531f6854205d801a4f0801a1d787da150817607a866a016817a01a805287c86c28778996325806e04685be1249a8901ac01a1d7831a1f6854205d805a05ea70a0e2403b0068b7613387da3ba85421268ea226987da00e805a3b88b423ba81e22dd854205e816a05d81ea006a0d6811a2ca9178cf601e838e8a4801201c87966939b0a6b4806a69c407b00685962f3811a81d849201c9fa677fa00201a9d3d01cdeb601c9ee901dc5ba357407375f9cda7b19ee63028c023288ced016c05a1f6854205d81ea0068072222866901cc01a1d7406f046970d01ad2be302403b01a87da150803a85b406b00e87da150817a0bb97e22768d21016c01a87c87da15081760164067348a841018c432014403b1f681ea10c80521f6854207a817600e801a87c805b0469222007403b00ea54e918a54e16da441014e1f22938992998a7f204f85be95f40371508176299867a07e8d7a37d40070d0887e88993ca99e81e62bd8339000c002001833e018400f0028f6d001c00e7c18052001808600d8002) (ReplayFast.packedGroup 6 0x1fe46e0b9915e92d814602b402b0e9802901dc1662e0401f194801d018cf36394405f001810100cc00600c405b0018609014cd4a07b404f0018905012c0061fe403b001880900dc006334402b046808d008c11a024400f003811a045802e029400f00a803600880e227e85520398016357800e28f92b20599fe5008c036038802a27e8022154803a013805e2c7801e0128f324ac404b0c68e429bea1a62d08b52330403b013802a00e801e046803603889a60e580de502403b00d80e200a803a8fa8f323378f8e186804500eca6a0088e4200d80e200a89a627e855204681ae8fa8f3228f8e4a01da7c6037887a061a3c27eb85821639eca2569e4d00dc02a27e8022154811a011803610c8f5e8848cd634c8a3e1868c8236c9126430a69201680d100dc04600a89fa15480e6005861a32080fe068816100ac05600a402f0e9816100ac05e00780270e9810d008c0223cc811d008c05e00783a6017801e00980e20138006046802202480523d784320438b7e33592920294023008805e0138b1e0078b820468a62295810e07580a5009c05e00783a6017801e013a1f2046810e4aca20602940230138c9a04680960e9801d004e2be057a0f9001c0c200a800600486b60088c3a2e7402300180c200486b600a8026008a29a3b98c36259402300a80c200180121ad8b9e00180c2004852e1ad802a0178c363b983d2008a1261b34023017800603080121ad802e0554013004813200a805e2ee401300180c207a802a01792fa20680ea28082ae9f6813e00e8a923c240070088006004802a03080363b48aba05c839900dc05e00a80060088cba12c8b862c786cd008c012030853a30b8b9e00a400700a81723a180360308012017801e14e8cba00181ca0159cb630a8c26990804e30c80b9001ce8600480c205d812a0178006008403700480c200a889a14e8cba305805672d401300a805e3748012056402b013816a030802a1ad853a32e803672d8c16018812900dc176030805e1aa801d00ac05e007863a00d802a030817643740370478f5e00d802a030a5521318c2e72d8cb6012807e0d0805e007863a03684fa273804e0529ab6295837a09083026e4876e22980cd01fc05e008404b00d802a030a55203684fa01791f2007403700a80c214b804a04e83d23b9882e0368036017801e03a82420d89b39012c02a017801e030916900ac11e017802a04b807e013402b05e80c2036804a017801e095817a03080da012809a017801e08a884a00a417b0178f45056c05e06240134bc8011018c15a0184177298804d02eca46292811a02e403700d86ea1bc417330b8b9d038c16204680e105bca56013416b0158c9a0624167059801d058c05e00740db03680c301780c1051c8fe01340e704680e5036c05e03641430e4806d036c01e05080da3708161036c04e05881460368a620624147036814200740db000816603681460b6816221b81e9058c04e05a8a6a058416b0a88161059ca6a013416300781660958162007416718e9aa5058c2426ef415f1be81d1052c28e052415b17885c6052d16a00741470518d9e35b9f09051c1467bf40830468081051cd727e041430508145027c0a2337809d051defe0969aa5050c2620959ac104fdefa17b9f2104ac53a0e68349007c11a00741273208045048cf5e047e2360134117881804d044cb1e013410f04680a1002c00a3444107002820d040c00a09140fb0028555007c00a00740f70028d0903cc00a34540ef002908d03ac00a28d40e70028941038c00a42a40df0028839035c00a0db40d30028199033c00a24b40cb002819d031c00a7d540c3002860102fc00a48440bb00298e902dc00a60c40b3002967102ac00a60d40a7002959d028c00a566409f00295a5025c00a558409300295a9023c00a55f408b0029815021c00a550408300297d501ec00a5474077002965d01cc00a589406f002963901ac00a52940670029841018d0f6011405f326804d016e3ea013405787c804f046804d014cf5e2dd404f00295960028056466805201798e201898d60e4966e997804e01698de29ea4d23cca2b639298e663198a1016c00a0e4966e0178a8a0b48066639805a34e406700282d229c80626358056466839259ba65e013898e2db805e638a0e6434899a6288dbe49098763cca34d016c00a014882a20d8059018c00a4ef800a015919a299805e638a3daa0989be3cc98de3be9766628405f0028056466805215480623cc8f5e6398e2a2c4839259ba65e01380666378b5e0b482d660b806a63581ce004806e2398a9a4348fc2995805e61d406f29982922f6406b002806663782d22d78a720188f5e0148552015919a6398f3238a839259ba65e357804e2c492ce28f8e2626398a236f987620d830606a92768aa918a463819637690ba43a905a994a0425b08e621c68afe31d867224786bd019c00a015919a01480623d798e63cc8e2a0e4966e997804ea0998d638998a23a18dbe0d0987671f8836)) (ReplayFast.packedGroup 5 0x56001811a000800a02d8082058800e1ef805e00a400f0028082007800603e400b0018002003811a009854e021800a00a804e050400b0028006009800e153801e04680660058b66008400b0058b16002a46e0018026046800e153801e0198b6600f8002961801a0c48e863a08e7e9e9802a05f8332261805202a400b00180260028006009800e153801e04680660058b66004802a008c3322618d2204180a9007c002005800600f8f5e00c84323518059004c0023a180162c58022001803e007848e14ea4b6004a14666e82ea0ad8345009c16200580060008b1668f80fa1ef802a0e98002003811a01e804e01a401b0058b1629ea46e024400300980e2337807600680160088006003811a00087e6032854e02a810a8ad888203c4027001811a02d80f603e80760388de6035802600a986a45c90ea00b4027020800600580222208109000c0162c58006000a6ea600a7da0aca491006c01605b8d21005c006046830e005801a38480b633780260198ea2001811a0318b0a0498061009c00e001801a15380220058ea204680b600980ca123a95a012806d009ccde0468006384800e1538ea201d80fa00080c638580263fe8089009c0060cd888e049a18e7e4401b0058ea201d800604680c60118f09005c00600580fa04880e1005c0e200180160028161005c3660058f0a37a809a01140171ef802a3c28dda0088006009804200e80363b685360bc95da3559cfe005a0c6006404301ca615009cdda01c82de001803e003811a0bc9b5600580423ad8025017c04e01740733cc8047866a066451802f9f98045001c02e0588006046806b0e58069017c39602c404b0e58161009c0720e48079001c00605840230158096017808d001c0560088006017804a36d814e0384023015802601f8b66008407f02781123c2807e003811a0e9807a02f9571027cb5e2a28056003811a0e9807a02880a6008a6722c6a6da03b809e0004023054811a00383a601e801600840a7015811a0e980a2054800e01e8b5e02680a602e8023008835a0cc886202b40bb046800e01ea8f62c680e203b8329029c09a04683a601580a2003807a2d78a720d88352008a8f63cb8b1a03880a64f38029008c3a6008811a003807a0448b8205b80a6261868a02bc02a01380e1026c016a3d8075025c0061fa80e1020c00e02040773d380e100ac11200a8075024c13696140333d787d600c408f0128001))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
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
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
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
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z672:=zu 13 0 [12,15,9] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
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
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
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
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  intro h14 h16 h36 h56 h60 h76 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28606 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 2 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z930 u84 84),(zp true [7,25,31] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1576,(zp true [22,38,41] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z174,(m.conC 4 (by decide)),Z174,Z174⟩,⟨Z1113,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z1774,(R (zp true [35,37,41] [] 0 0 (by decide)) u36 36),Z1774,Z1774⟩,⟨Z2778,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z348,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),Z348,Z348⟩,⟨Z1201,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1201,Z1201⟩,⟨Z2017,(zp false [33,57] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2990,(zp false [18,20,23] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [35,62] [32] 0 1 (by decide)) u36 36),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1353,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1353,Z1353⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,53,54] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3236,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 24 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z986 u84 84),(zp true [7,28,61] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1593,(zp true [25,31,62] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨Z2575,(zp false [5,57,63] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1144,(R (zp true [11,25,31] [] 0 0 (by decide)) u76 76),Z1144,Z1144⟩,⟨Z1867,(zp false [3,57] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨Z2830,(zp false [9,57,63] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z364 16),(zp true [14,28] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u56 Z1220 56),(zp true [14,25,41] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2053,(zp false [3,6,53] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1395 92),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.2.1.1,(zp false [5,9,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u60 (R u56 Z3269 56) 60),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R u60 (R u56 Z3269 56) 60),(R u60 (R u56 Z3269 56) 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 30 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1065,(zp true [7,41,61] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1613,(R (zp true [26,35,38] [] 0 0 (by decide)) u36 36),Z1613,Z1613⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z295 u78 78),(zb 62 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1162,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u36 36) u76 76),Z1162,Z1162⟩,⟨Z1888,(zp false [9,51] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2848 56),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z392,(zp true [22,28] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1279,(R (zp true [14,35,41] [] 0 0 (by decide)) u36 36),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [7,14,41] [] 0 0 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1491,(R (zp true [21,35,62] [] 0 0 (by decide)) u36 36),Z1491,Z1491⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(zp false [5,17,63] [] 0 0 (by decide)),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨Z3325,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 38 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1097,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u76 76) u84 84),Z1097,Z1097⟩,⟨(R u92 Z1658 92),(zp true [28,37,62] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z325,(zp true [7,26] [16] 1 0 (by decide)),Z325,Z325⟩,⟨Z1185,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨Z1967,(zp false [20,53] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z455,(zp true [28,61] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1316,(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),Z1316,Z1316⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3182,(zp false [20,30,54] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1526,(zp true [22,26,62] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3437,(zp false [30,57,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z934,(zp true [7,25,41] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1581,(zp true [22,61,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zb 48 5 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1122,(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),Z1122,Z1122⟩,⟨Z1780,(R (zp true [35,38,61] [] 0 0 (by decide)) u36 36),Z1780,Z1780⟩,⟨(R Z2782 u120 120),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z352,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),Z352,Z352⟩,⟨Z1206,(R (zp true [14,21,35] [] 0 0 (by decide)) u36 36),Z1206,Z1206⟩,⟨Z2026,(zp false [54,63] [40] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2994 u124 124),(zp false [18,20,51] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [38,61] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1381 u28 28),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [5,6,17] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,⟨Z3244,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 26 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z993,(zp true [7,31,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1601,(zp true [25,37,38] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u14 Z262 14),(zb 59 3 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1148,(R (zp true [11,25,41] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1875,(zp false [5,23] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2834 u120 120),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1230,(zp true [14,26,41] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z2079,(zp false [3,17,18] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u60 Z3073 60),(zp false [18,39,54] [] 0 0 (by decide)),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk109.2.1.2.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u60 Z3277 60),(zp false [24,53,57] [] 0 0 (by decide)),(R u60 Z3277 60),(R u60 Z3277 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1072,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1072,Z1072⟩,⟨Z1617,(zp true [26,37,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [6,39,53] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),(zb 62 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1167,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2852 56),(zp false [17,23,51] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z401 u80 80),(zp true [22,62] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1292,(zp true [14,37,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2175,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨bk109.2.2.2.2.1,(zp false [20,24,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1509,(zp true [21,37,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3351,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1101,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z1101,Z1101⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,61,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2731,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z332,(zp true [7,31] [32] 0 0 (by decide)),Z332,Z332⟩,⟨Z1189,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨Z1979,(zp false [23,33] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u14 Z472 14),(R (zp true [31,35] [32] 0 1 (by decide)) u36 36),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1326,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Z1326,Z1326⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3186,(zp false [20,51,54] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨Z883,(zp true [7,21,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u14 Z1531 14),(R (zp true [22,31,35] [] 0 0 (by decide)) u36 36),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk113.1.2.1.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3458,(zp false [39,51,53] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z958,(zp true [7,26,31] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1585,(zp true [25,28,37] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1128,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u36 36) u76 76),Z1128,Z1128⟩,⟨(R Z1807 u36 36),(R (zp true [35,61,62] [] 0 0 (by decide)) u36 36),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R Z2786 u120 120),(zp false [9,39,54] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z356,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),Z356,Z356⟩,⟨(R u56 Z1210 56),(zp true [14,22,25] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2041,(zp false [3,5,23] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2998 u124 124),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [61,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1385 u28 28),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.2.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3260 u111 111),(zp false [23,33,53] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 26 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1001,(R (zp true [7,35,37] [] 0 0 (by decide)) u36 36),Z1001,Z1001⟩,⟨Z1605,(zp true [25,41,61] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.1.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z276,(m.conC 1 (by decide)),Z276,Z276⟩,⟨Z1153,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1880,(zp false [6,9] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2838 u120 120),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (zp true [14,28,35] [] 0 0 (by decide)) u36 36),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u112 Z2086 112),(zp false [3,17,39] [] 0 0 (by decide)),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u60 (R Z3077 u28 28) 60),(zp false [18,51,63] [] 0 0 (by decide)),(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zp true [7,14,21] [] 0 0 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R (R u92 (R (R Z1465 u76 76) u84 84) 92) u124 124),(zp true [21,25,61] [] 0 0 (by decide)),(R (R u92 (R (R Z1465 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1465 u76 76) u84 84) 92) u124 124)⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3294,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1083,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1083,Z1083⟩,⟨Z1625,(R (zp true [28,31,35] [] 0 0 (by decide)) u36 36),Z1625,Z1625⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,51,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z310,(R (zp true [7,11] [32] 0 0 (by decide)) u76 76),Z310,Z310⟩,⟨Z1177,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1939,(zp false [18,57] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R u56 Z2857 56),(zp false [17,23,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [25,61] [16] 1 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1304,(R (R (zp true [19,21,35] [] 0 0 (by decide)) u36 36) u84 84),Z1304,Z1304⟩,⟨Z2201,(zp false [3,20,63] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3158,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1515 u94 94),(zp true [22,25,31] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3359,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,(zb 41 5 (by decide)),Z141,Z141⟩,⟨Z1105,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1105,Z1105⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,35,61] [] 0 0 (by decide)) u36 36),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2749 56),(zp false [9,23,30] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z336,(zp true [7,37] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1193,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z1988,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1988,Z1988⟩,⟨(R u60 Z2958 60),(zp false [17,39,63] [] 0 0 (by decide)),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z495,(zp true [31,41] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R u92 Z1335 92),(R (zp true [19,25,62] [] 0 0 (by decide)) u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R Z3208 u94 94) u110 110),(zp false [20,53,57] [] 0 0 (by decide)),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z904,(zp true [7,22,28] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1537,(R (zp true [22,35,37] [] 0 0 (by decide)) u36 36),Z1537,Z1537⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3488,(zp false [39,53,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z981,(zp true [7,28,31] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1589,(zp true [25,31,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.2.1.1.1.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 9 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1137,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1137,Z1137⟩,⟨bk107.1.1.2.2.2.2,(zp true [41,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u56 Z2797 56),(zp false [9,53,54] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z360,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),Z360,Z360⟩,⟨Z1215,(zp true [14,22,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R Z2047 u111 111),(zp false [3,5,63] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1390 92),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u36 36) u84 84),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.1.2.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3264,(zp false [23,53,57] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 28 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1042,(zp true [7,37,61] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1609,(zp true [26,28,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2626,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z286,(zb 61 2 (by decide)),Z286,Z286⟩,⟨Z1158,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨Z1884,(zp false [9,20] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2844 56),(zp false [17,20,51] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z385,(R (R (zp true [19,35] [32] 0 1 (by decide)) u36 36) u84 84),Z385,Z385⟩,⟨Z1254,(zp true [14,31,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,17,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk45.2.2.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,14,28] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,(R (zp true [21,35,37] [] 0 0 (by decide)) u36 36),Z1471,Z1471⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3318,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 34 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1093,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1093,Z1093⟩,⟨(R u16 Z1639 16),(R (zp true [28,35,41] [] 0 0 (by decide)) u36 36),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z321,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),Z321,Z321⟩,⟨Z1181,(R (R (zp true [11,35,38] [] 0 0 (by decide)) u36 36) u76 76),Z1181,Z1181⟩,⟨Z1959,(zp false [20,30] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R u56 Z2863 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1312,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1312,Z1312⟩,⟨Z2205,(zp false [3,23,53] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3176,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u14 Z1522 14),(R (zp true [22,26,35] [] 0 0 (by decide)) u36 36),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3382,(zp false [30,39,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(zb 42 5 (by decide)),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1109,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1109,Z1109⟩,⟨Z1756,(zp true [31,38,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2768,(zp false [9,23,63] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨Z343,(zp true [7,61] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1197,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1197,Z1197⟩,⟨(R Z1994 u110 110),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2971,(zp false [17,53,54] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(zp true [31,62] [32] 0 1 (by decide)),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1342,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1342,Z1342⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3220,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨Z908,(zp true [7,22,41] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1572,(zp true [22,37,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3495,(zp false [51,53,63] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 3 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z931 u84 84),(R (zp true [7,25,35] [] 0 0 (by decide)) u36 36),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1577,(zp true [22,38,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(m.conC 10 (by decide)),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1114,Z1114⟩,⟨Z1775,(R (zp true [35,37,61] [] 0 0 (by decide)) u36 36),Z1775,Z1775⟩,⟨Z2779,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z349,(R (zp true [11,25] [16] 1 0 (by decide)) u76 76),Z349,Z349⟩,⟨Z1202,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1202,Z1202⟩,⟨Z2018,(zp false [51,53] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2991,(zp false [18,20,24] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1358 u94 94),(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,(zp false [3,53,57] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3238,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 24 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z988,(zp true [7,28,62] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1596,(R (zp true [25,35,37] [] 0 0 (by decide)) u36 36),Z1596,Z1596⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1145 u94 94),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u36 36) u76 76),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1869,(zp false [5,9] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2831,(zp false [17,18,23] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z365,(zp true [14,31] [16] 1 0 (by decide)),Z365,Z365⟩,⟨(R u56 Z1221 56),(zp true [14,25,61] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,30,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u36 36) u76 76),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1412,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u60 Z3271 60),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u60 Z3271 60),(R u60 Z3271 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1067,(zp true [7,41,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1614,(R (zp true [26,35,61] [] 0 0 (by decide)) u36 36),Z1614,Z1614⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z296,(m.conC 6 (by decide)),Z296,Z296⟩,⟨Z1163,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨Z1889,(zp false [9,53] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2849 56),(zp false [17,23,30] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z395,(zp true [22,28] [32] 0 0 (by decide)),Z395,Z395⟩,⟨Z1281,(R (zp true [14,35,61] [] 0 0 (by decide)) u36 36),Z1281,Z1281⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.1.2.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [7,14,61] [] 0 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1504,(zp true [21,37,38] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(zp false [5,18,23] [] 0 0 (by decide)),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3327,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1098,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z1098,Z1098⟩,⟨Z1660,(zp true [28,38,41] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z328,(zp true [7,26] [32] 0 0 (by decide)),Z328,Z328⟩,⟨Z1186,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨Z1969,(zp false [20,54] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z459,(zp true [28,62] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1317,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1317,Z1317⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3183,(zp false [20,33,63] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,21,35] [] 0 0 (by decide)) u36 36),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u14 Z1527 14),(R (zp true [22,28,35] [] 0 0 (by decide)) u36 36),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨bk113.1.1.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3452,(zp false [33,51,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z936,(zp true [7,25,61] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1582,(zp true [25,26,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.2.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(zb 53 0 (by decide)),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),Z1124,Z1124⟩,⟨Z1781,(R (zp true [35,38,62] [] 0 0 (by decide)) u36 36),Z1781,Z1781⟩,⟨(R Z2783 u120 120),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z353,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),Z353,Z353⟩,⟨Z1207,(zp true [14,21,41] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2028,(zp false [3,5,6] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R Z2995 u124 124),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [38,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1382 u28 28),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [5,6,20] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3246,(zp false [23,30,51] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 26 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z995,(zp true [7,31,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1602,(zp true [25,37,61] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.2.1.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 59 4 (by decide)),Z263,Z263⟩,⟨Z1149,(R (zp true [11,25,61] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1876,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1876,Z1876⟩,⟨(R Z2835 u120 120),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1235,(zp true [14,26,61] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨(R u112 Z2080 112),(zp false [3,17,20] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u60 (R Z3074 u28 28) 60),(zp false [18,39,63] [] 0 0 (by decide)),(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [5,9,63] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u56 Z3279 56),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 31 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1076,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1076,Z1076⟩,⟨Z1618,(zp true [26,38,41] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(zp false [6,39,54] [] 0 0 (by decide)),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z300,(zb 62 4 (by decide)),Z300,Z300⟩,⟨Z1168,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u36 36) u76 76),Z1168,Z1168⟩,⟨bk109.1.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2853 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z402,(zp true [25,28] [16] 1 0 (by decide)),Z402,Z402⟩,⟨Z1293,(zp true [14,41,61] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2176,(zp false [3,20,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1510,(zp true [21,41,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.1.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3352,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1102,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z1102,Z1102⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [31,35,37] [] 0 0 (by decide)) u36 36),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2734,(zp false [9,20,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z333,(zp true [7,31] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1190,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z1981,(zp false [23,53] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2942,(zp false [17,39,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z475,(zp true [31,37] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1327,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u36 36) u84 84),Z1327,Z1327⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,30,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3189,(zp false [20,51,57] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨Z894,(zp true [7,21,62] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1532,(zp true [22,31,37] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3460,(zp false [39,51,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z959,(zp true [7,26,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1586,(zp true [25,28,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,39,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 55 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1131,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1131,Z1131⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,61,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2787,(zp false [9,51,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z357,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z357,Z357⟩,⟨(R u56 Z1211 56),(zp true [14,22,31] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2043 u111 111),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2999,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1387 92),(R (R (zp true [19,35,37] [] 0 0 (by decide)) u36 36) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.1.1.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3261 u111 111),(zp false [23,51,53] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 28 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1002,(R (zp true [7,35,41] [] 0 0 (by decide)) u36 36),Z1002,Z1002⟩,⟨Z1606,(zp true [25,61,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z277,(zb 61 0 (by decide)),Z277,Z277⟩,⟨Z1154,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u36 36) u76 76),Z1154,Z1154⟩,⟨Z1881,(zp false [6,20] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨(R u56 Z2841 56),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z380,(zp true [14,62] [32] 0 1 (by decide)),Z380,Z380⟩,⟨(R Z1251 u120 120),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u112 Z2090 112),(zp false [3,17,51] [] 0 0 (by decide)),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u60 (R Z3078 u28 28) 60),(zp false [18,53,54] [] 0 0 (by decide)),(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(zp true [7,14,22] [] 0 0 (by decide)),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1466,(R (zp true [21,26,35] [] 0 0 (by decide)) u36 36),Z1466,Z1466⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u112 Z3300 112),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1089,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1089,Z1089⟩,⟨(R u16 Z1628 16),(zp true [28,31,38] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z314,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z314,Z314⟩,⟨Z1178,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1943,(zp false [20,23] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R u56 Z2858 56),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z406,(zp true [25,62] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1305,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1305,Z1305⟩,⟨(R Z2202 u110 110),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3169,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u36 36) u84 84),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1516 u94 94),(zp true [22,25,41] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3373,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z147,(zb 42 0 (by decide)),Z147,Z147⟩,⟨Z1106,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z1106,Z1106⟩,⟨Z1731,(R (zp true [31,35,62] [] 0 0 (by decide)) u36 36),Z1731,Z1731⟩,⟨(R u56 Z2750 56),(zp false [9,23,51] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z340,(zp true [7,38] [32] 0 0 (by decide)),Z340,Z340⟩,⟨Z1194,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1194,Z1194⟩,⟨(R Z1990 u110 110),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u60 Z2959 60),(zp false [17,51,53] [] 0 0 (by decide)),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,(zp true [31,61] [16] 1 0 (by decide)),Z505,Z505⟩,⟨(R u92 Z1336 92),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z3209 u94 94) u110 110),(zp false [20,53,63] [] 0 0 (by decide)),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z905,(zp true [7,22,31] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u14 Z1538 14),(R (zp true [22,35,41] [] 0 0 (by decide)) u36 36),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3489,(zp false [39,54,63] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z983 u84 84),(R (zp true [7,28,35] [] 0 0 (by decide)) u36 36),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1590,(zp true [25,31,38] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 55 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1140,(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),Z1140,Z1140⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2807,(zp false [9,53,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [11,62] [32] 0 0 (by decide)) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 Z1216 56),(zp true [14,25,28] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2048 u111 111),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1391 92),(R (R (zp true [19,35,62] [] 0 0 (by decide)) u36 36) u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u60 Z3265 60),(zp false [23,53,63] [] 0 0 (by decide)),(R u60 Z3265 60),(R u60 Z3265 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 29 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1044,(zp true [7,37,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1610,(R (zp true [26,31,35] [] 0 0 (by decide)) u36 36),Z1610,Z1610⟩,⟨Z2628,(zp false [6,23,30] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z289,(zb 61 3 (by decide)),Z289,Z289⟩,⟨Z1159,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z1885,(zp false [9,23] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2845 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z386,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),Z386,Z386⟩,⟨Z1255,(zp true [14,31,38] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [3,18,23] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,23,33] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z750,(zp true [7,14,31] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1477,(R (zp true [21,35,38] [] 0 0 (by decide)) u36 36),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,17,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3319,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 37 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1094,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1094,Z1094⟩,⟨(R u16 Z1645 16),(R (zp true [28,35,61] [] 0 0 (by decide)) u36 36),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z322,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),Z322,Z322⟩,⟨Z1182,(R (R (zp true [11,35,41] [] 0 0 (by decide)) u36 36) u76 76),Z1182,Z1182⟩,⟨Z1962,(zp false [20,33] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2864 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,31] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1313,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u36 36) u84 84),Z1313,Z1313⟩,⟨(R Z2206 u110 110),(zp false [3,23,54] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3179,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1523,(zp true [22,26,38] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3384,(zp false [30,51,53] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(zb 44 0 (by decide)),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1110,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z1110,Z1110⟩,⟨Z1768,(zp true [31,41,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2769,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z344,(zp true [7,62] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1198,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1198,Z1198⟩,⟨(R Z1995 u110 110),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2978,(zp false [17,53,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),(R (zp true [35,38] [32] 0 1 (by decide)) u36 36),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u92 Z1347 92),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.1.1,(zp false [3,51,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3232,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩,⟨⟨Z926,(zp true [7,22,61] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1573,(zp true [22,37,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3496,(zp false [51,54,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 18 4 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R Z932 u84 84),(zp true [7,25,37] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1579,(zp true [22,41,61] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z189 u76 76),(zb 48 2 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1115,(R (zp true [11,21,61] [] 0 0 (by decide)) u76 76),Z1115,Z1115⟩,⟨Z1777,(R (zp true [35,37,62] [] 0 0 (by decide)) u36 36),Z1777,Z1777⟩,⟨Z2780,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z350,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),Z350,Z350⟩,⟨Z1204,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1204,Z1204⟩,⟨Z2020,(zp false [51,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2992,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2992,Z2992⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [37,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [3,53,63] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,⟨Z3239,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 25 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z990,(R (zp true [7,31,35] [] 0 0 (by decide)) u36 36),Z990,Z990⟩,⟨Z1599,(R (zp true [25,35,61] [] 0 0 (by decide)) u36 36),Z1599,Z1599⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,9,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z247,(zb 59 2 (by decide)),Z247,Z247⟩,⟨(R Z1146 u94 94),(R (zp true [11,25,37] [] 0 0 (by decide)) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1870,(zp false [5,17] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2832,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2832,Z2832⟩⟩,⟨⟨Z366,(zp true [14,31] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1222,(zp true [14,25,62] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨(R u56 Z2065 56),(zp false [3,9,39] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3047 u124 124),(zp false [18,39,51] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1440 92),(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk109.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u56 Z3273 56),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 31 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1068,(zp true [7,61,62] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1615,(R (zp true [26,35,62] [] 0 0 (by decide)) u36 36),Z1615,Z1615⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(zb 62 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1164,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨Z1890,(zp false [9,57] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2850 56),(zp false [17,23,33] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z398,(zp true [22,31] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1283,(R (zp true [14,35,62] [] 0 0 (by decide)) u36 36),Z1283,Z1283⟩,⟨Z2155,(zp false [3,18,54] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,23,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [7,14,62] [] 0 0 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1506,(zp true [21,37,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨Z3328,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1099,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84),Z1099,Z1099⟩,⟨(R u92 Z1669 92),(zp true [28,41,61] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z329,(zp true [7,28] [16] 1 0 (by decide)),Z329,Z329⟩,⟨Z1187,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨Z1972,(zp false [20,57] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u14 Z466 14),(zp true [28,62] [32] 0 1 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1324,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1324,Z1324⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3184,(zp false [20,39,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,21,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1528,(zp true [22,28,61] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3454,(zp false [33,53,63] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 2 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z941,(zp true [7,25,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1583,(zp true [25,26,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(zb 53 2 (by decide)),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),Z1125,Z1125⟩,⟨Z1782,(R (zp true [35,41,61] [] 0 0 (by decide)) u36 36),Z1782,Z1782⟩,⟨(R Z2784 u120 120),(zp false [9,30,57] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z354,(R (R (zp true [11,35] [32] 0 1 (by decide)) u36 36) u76 76),Z354,Z354⟩,⟨(R u56 Z1208 56),(zp true [14,21,61] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(zp false [3,5,9] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R Z2996 u124 124),(zp false [18,23,30] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [41,61] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1383 u28 28),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3252,(zp false [23,30,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 26 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(zp true [7,31,61] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1603,(zp true [25,37,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,17,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u14 Z267 14),(zb 59 5 (by decide)),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1151,(R (zp true [11,25,62] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1877,(zp false [5,33] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2836 u120 120),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1241,(zp true [14,26,62] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2082,(zp false [3,17,23] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u60 (R Z3075 u28 28) 60),(zp false [18,51,53] [] 0 0 (by decide)),(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R (R u92 (R (R Z1463 u76 76) u84 84) 92) u124 124),(R (zp true [21,22,35] [] 0 0 (by decide)) u36 36),(R (R u92 (R (R Z1463 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1463 u76 76) u84 84) 92) u124 124)⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u60 (R u56 Z3282 56) 60),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u60 (R u56 Z3282 56) 60),(R u60 (R u56 Z3282 56) 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 11 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1077,(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),Z1077,Z1077⟩,⟨Z1620,(zp true [26,41,61] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(zp false [6,39,63] [] 0 0 (by decide)),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z308,(zb 62 5 (by decide)),Z308,Z308⟩,⟨Z1175,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨bk109.1.1.2.1.2,(zp false [17,53] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2854 56),(zp false [17,23,54] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z403 u80 80),(zp true [25,31] [16] 1 0 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1301,(zp true [14,41,62] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2177,(zp false [3,20,51] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk109.2.2.1.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R Z1513 u94 94),(zp true [21,61,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3353,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1103,(R (R (R (zp true [11,19,35] [] 0 0 (by decide)) u36 36) u76 76) u84 84),Z1103,Z1103⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,35,38] [] 0 0 (by decide)) u36 36),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u56 Z2747 56),(zp false [9,20,63] [] 0 0 (by decide)),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z334,(R (zp true [7,35] [32] 0 0 (by decide)) u36 36),Z334,Z334⟩,⟨Z1191,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z1982,(zp false [23,57] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2946,(zp false [17,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z477 14),(zp true [31,38] [16] 1 0 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1330 u28 28),(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2225 43),(zp false [3,30,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3195,(zp false [20,51,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨Z898,(zp true [7,22,25] [] 0 0 (by decide)),Z898,Z898⟩,⟨(R u14 Z1535 14),(zp true [22,31,38] [] 0 0 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3464,(zp false [39,51,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 21 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z960,(zp true [7,26,61] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1587,(zp true [25,28,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 55 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1133,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1133,Z1133⟩,⟨bk107.1.1.2.2.1.2,(zp true [38,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u56 Z2795 56),(zp false [9,51,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1213,(R (zp true [14,22,35] [] 0 0 (by decide)) u36 36),Z1213,Z1213⟩,⟨(R Z2044 u111 111),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u60 bk43.2.2.2.2.1.2 60),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.2.2.2.1.2 60),(R u60 bk43.2.2.2.2.1.2 60)⟩⟩,⟨⟨Z618,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u76 76) u84 84),Z618,Z618⟩,⟨(R u92 Z1388 92),(R (R (zp true [19,35,38] [] 0 0 (by decide)) u36 36) u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,6,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3262 u111 111),(zp false [23,51,57] [] 0 0 (by decide)),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 28 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1005,(R (zp true [7,35,62] [] 0 0 (by decide)) u36 36),Z1005,Z1005⟩,⟨Z1607,(zp true [26,28,31] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z283,(zb 61 1 (by decide)),Z283,Z283⟩,⟨Z1155,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1882,(zp false [6,57] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2842 56),(zp false [17,20,30] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z382,(R (zp true [19,25] [16] 0 0 (by decide)) u84 84),Z382,Z382⟩,⟨(R (R Z1252 u84 84) u120 120),(zp true [14,28,61] [] 0 0 (by decide)),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u112 Z2093 112),(zp false [3,17,53] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3105,(zp false [18,53,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u14 Z688 14),(zp true [7,14,25] [] 0 0 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1467,(R (zp true [21,28,35] [] 0 0 (by decide)) u36 36),Z1467,Z1467⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [5,17,30] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u112 Z3306 112),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1090,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u36 36) u76 76),Z1090,Z1090⟩,⟨Z1629,(zp true [28,31,61] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk49.2.2.1.2.1,(zp false [6,57,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z317,(zp true [7,14] [32] 0 0 (by decide)),Z317,Z317⟩,⟨Z1179,(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z1955,(zp false [20,24] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2859 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1306,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1306,Z1306⟩,⟨(R Z2203 u110 110),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3171,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1517 u94 94),(zp true [22,25,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),(zp false [5,20,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,(zb 42 1 (by decide)),Z158,Z158⟩,⟨Z1107,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),Z1107,Z1107⟩,⟨(R Z1754 u36 36),(zp true [31,37,38] [] 0 0 (by decide)),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2754,(zp false [9,23,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z341,(zp true [7,38] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1195,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1195,Z1195⟩,⟨(R Z1991 u110 110),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u60 Z2962 60),(zp false [17,51,54] [] 0 0 (by decide)),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(zp true [31,61] [32] 0 1 (by decide)),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u92 Z1337 92),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3210 u94 94) u110 110),(zp false [20,54,63] [] 0 0 (by decide)),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z906,(R (zp true [7,22,35] [] 0 0 (by decide)) u36 36),Z906,Z906⟩,⟨(R u14 Z1539 14),(R (zp true [22,35,61] [] 0 0 (by decide)) u36 36),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2521 113),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,(zp false [51,53,54] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z984 u84 84),(zp true [7,28,38] [] 0 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1591,(zp true [25,31,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1142 u94 94),(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1833,(zp false [3,20] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2827,(zp false [9,53,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u56 Z1217 56),(zp true [14,25,31] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2049,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1393 92),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2312 45),(zp false [5,9,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u56 Z3266 56),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 30 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1063,(zp true [7,38,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1611,(zp true [26,31,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u60 (R u56 Z2633 56) 60),(zp false [6,23,53] [] 0 0 (by decide)),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z292,(zb 61 4 (by decide)),Z292,Z292⟩,⟨Z1160,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z1886,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u56 Z2846 56),(zp false [17,20,54] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z389,(zp true [21,37] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1275,(zp true [14,31,61] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z764,(R (zp true [7,14,35] [] 0 0 (by decide)) u36 36),Z764,Z764⟩,⟨Z1489,(R (zp true [21,35,41] [] 0 0 (by decide)) u36 36),Z1489,Z1489⟩,⟨(R u112 Z2478 112),(zp false [5,17,54] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3321,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 37 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1095,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨(R Z1647 u28 28),(R (zp true [28,35,62] [] 0 0 (by decide)) u36 36),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z323,(zp true [7,22] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1183,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u36 36) u76 76),Z1183,Z1183⟩,⟨Z1964,(zp false [20,39] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R u56 Z2865 56),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1314,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1314,Z1314⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3180,(zp false [20,30,51] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,21,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1524,(zp true [22,26,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,20,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3385,(zp false [30,53,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(zb 44 1 (by decide)),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1111,(R (R (zp true [11,21,35] [] 0 0 (by decide)) u36 36) u76 76),Z1111,Z1111⟩,⟨Z1771,(zp true [31,61,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2770,(zp false [9,24,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z346,(zp true [7,62] [32] 0 0 (by decide)),Z346,Z346⟩,⟨Z1199,(R (R (zp true [14,19,35] [] 0 0 (by decide)) u36 36) u84 84),Z1199,Z1199⟩,⟨Z1996,(zp false [33,51] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2979,(zp false [17,53,63] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [35,41] [32] 0 1 (by decide)) u36 36),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1348 92),(R (R (zp true [19,28,35] [] 0 0 (by decide)) u36 36) u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3234,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨Z927,(zp true [7,22,62] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1574,(zp true [22,37,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3498,(zp false [51,57,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z933 u84 84),(zp true [7,25,38] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1580,(zp true [22,41,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,30,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 48 4 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1121,Z1121⟩,⟨Z1778,(R (zp true [35,38,41] [] 0 0 (by decide)) u36 36),Z1778,Z1778⟩,⟨(R Z2781 u120 120),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z351,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),Z351,Z351⟩,⟨(R u56 Z1205 56),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2021,(zp false [53,57] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2993 u124 124),(zp false [18,20,30] [] 0 0 (by decide)),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [38,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1371,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u36 36) u84 84),Z1371,Z1371⟩,⟨bk43.2.1.2.1.1,(zp false [3,57,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3241,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 25 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z992,(zp true [7,31,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1600,(R (zp true [25,35,62] [] 0 0 (by decide)) u36 36),Z1600,Z1600⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u14 Z261 14),(m.conC 8 (by decide)),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1147 u94 94),(R (zp true [11,25,38] [] 0 0 (by decide)) u76 76),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1873,(zp false [5,20] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2833,(zp false [17,18,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z367 16),(R (zp true [14,35] [32] 0 1 (by decide)) u36 36),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1229,(zp true [14,26,28] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨(R u112 Z2077 112),(zp false [3,9,63] [] 0 0 (by decide)),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u60 Z3063 60),(zp false [18,39,53] [] 0 0 (by decide)),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R (R Z1460 u76 76) u84 84) 92),(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),(R u92 (R (R Z1460 u76 76) u84 84) 92),(R u92 (R (R Z1460 u76 76) u84 84) 92)⟩,⟨bk109.1.2.1.1.2,(zp false [5,9,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u60 (R u56 Z3275 56) 60),(zp false [24,30,53] [] 0 0 (by decide)),(R u60 (R u56 Z3275 56) 60),(R u60 (R u56 Z3275 56) 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1070,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z1070,Z1070⟩,⟨Z1616,(zp true [26,37,61] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [6,39,51] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(zb 62 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1165,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨bk45.1.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2851 56),(zp false [17,23,39] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [22,35] [32] 0 1 (by decide)) u36 36),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1286,(zp true [14,37,61] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2169,(zp false [3,20,23] [] 0 0 (by decide)),Z2169,Z2169⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z776 u111 111),(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,(zp true [21,37,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [5,18,63] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,⟨Z3337,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 38 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1100,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),Z1100,Z1100⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [28,41,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z331,(zp true [7,31] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1188,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨Z1975,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u14 Z471 14),(R (zp true [31,35] [16] 1 0 (by decide)) u36 36),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1325,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Z1325,Z1325⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3185,(zp false [20,51,53] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,21,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u14 Z1529 14),(zp true [22,28,62] [] 0 0 (by decide)),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk113.1.1.2.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3456,(zp false [33,54,63] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z957,(zp true [7,26,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1584,(zp true [25,28,31] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 53 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1127,(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),Z1127,Z1127⟩,⟨Z1784,(R (zp true [35,41,62] [] 0 0 (by decide)) u36 36),Z1784,Z1784⟩,⟨Z2785,(zp false [9,30,63] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1209,(zp true [14,21,62] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2038,(zp false [3,5,20] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2997,(zp false [18,23,51] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1384 u28 28),(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨(R Z3258 u111 111),(zp false [23,30,57] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨Z35,(zb 26 4 (by decide)),Z35,Z35⟩,⟨Z999,(zp true [7,31,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1604,(zp true [25,38,61] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z270,(m.conC 0 (by decide)),Z270,Z270⟩,⟨Z1152,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1879,(zp false [5,57] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2837 u120 120),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z372,(zp true [14,61] [16] 1 0 (by decide)),Z372,Z372⟩,⟨(R (R Z1249 u84 84) u120 120),(zp true [14,28,31] [] 0 0 (by decide)),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u112 Z2084 112),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u60 (R Z3076 u28 28) 60),(zp false [18,51,54] [] 0 0 (by decide)),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R u92 (R (R Z1464 u76 76) u84 84) 92) u124 124),(zp true [21,25,37] [] 0 0 (by decide)),(R (R u92 (R (R Z1464 u76 76) u84 84) 92) u124 124),(R (R u92 (R (R Z1464 u76 76) u84 84) 92) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [5,17,23] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u112 Z3293 112),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1082,(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),Z1082,Z1082⟩,⟨Z1624,(zp true [26,61,62] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨Z2681,(zp false [6,51,53] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z309,(R (zp true [7,11] [16] 1 0 (by decide)) u76 76),Z309,Z309⟩,⟨Z1176,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2856 56),(zp false [17,23,57] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [25,38] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1302,(zp true [14,61,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2178,(zp false [3,20,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z3153,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3153,Z3153⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1514 u94 94),(zp true [22,25,28] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3357,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1104,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [31,35,41] [] 0 0 (by decide)) u36 36),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u56 Z2748 56),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z335,(zp true [7,37] [32] 0 0 (by decide)),Z335,Z335⟩,⟨Z1192,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨Z1985,(zp false [24,57] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨(R u60 Z2949 60),(zp false [17,39,54] [] 0 0 (by decide)),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z478 14),(zp true [31,38] [32] 0 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1333 u28 28),(R (zp true [19,25,61] [] 0 0 (by decide)) u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R Z3207 u94 94) u110 110),(zp false [20,53,54] [] 0 0 (by decide)),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z899,(zp true [7,22,26] [] 0 0 (by decide)),Z899,Z899⟩,⟨(R u14 Z1536 14),(zp true [22,31,62] [] 0 0 (by decide)),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,23,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3465,(zp false [39,53,54] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z962,(zp true [7,26,62] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1588,(R (zp true [25,31,35] [] 0 0 (by decide)) u36 36),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,51,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 55 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1134,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1134,Z1134⟩,⟨bk107.1.1.2.2.1.1,(zp true [38,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u56 Z2796 56),(zp false [9,51,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z359,(R (zp true [11,62] [16] 0 0 (by decide)) u76 76),Z359,Z359⟩,⟨(R u56 Z1214 56),(zp true [14,22,61] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2046 u111 111),(zp false [3,5,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1389 92),(R (R (zp true [19,35,41] [] 0 0 (by decide)) u36 36) u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3263 u111 111),(zp false [23,51,63] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 28 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1008,(zp true [7,37,38] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1608,(zp true [26,28,61] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z285,(m.conC 7 (by decide)),Z285,Z285⟩,⟨Z1156,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),Z1156,Z1156⟩,⟨Z1883,(zp false [9,18] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R u56 Z2843 56),(zp false [17,20,39] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z383,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),Z383,Z383⟩,⟨(R (R Z1253 u84 84) u120 120),(R (zp true [14,31,35] [] 0 0 (by decide)) u36 36),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2098 u120 120),(zp false [3,17,54] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u14 Z696 14),(zp true [7,14,26] [] 0 0 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1468,(R (zp true [21,31,35] [] 0 0 (by decide)) u36 36),Z1468,Z1468⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,17,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z87,(zb 33 5 (by decide)),Z87,Z87⟩,⟨Z1091,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1091,Z1091⟩,⟨(R u16 Z1633 16),(zp true [28,31,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z320,(zp true [7,14] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1180,(R (R (zp true [11,35,37] [] 0 0 (by decide)) u36 36) u76 76),Z1180,Z1180⟩,⟨Z1956,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1956,Z1956⟩,⟨(R u56 Z2860 56),(zp false [17,24,63] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1307,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1307,Z1307⟩,⟨(R Z2204 u110 110),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3173,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1518,(zp true [22,26,28] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3378,(zp false [30,39,53] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,(zb 42 2 (by decide)),Z162,Z162⟩,⟨Z1108,(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),Z1108,Z1108⟩,⟨(R Z1755 u36 36),(zp true [31,37,61] [] 0 0 (by decide)),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨Z2759,(zp false [9,23,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z342,(zp true [7,61] [32] 0 0 (by decide)),Z342,Z342⟩,⟨Z1196,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1196,Z1196⟩,⟨(R Z1993 u110 110),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2965,(zp false [17,51,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(zp true [31,62] [16] 1 0 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1341,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1341,Z1341⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3211,(zp false [20,57,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z907,(zp true [7,22,38] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1541,(R (zp true [22,35,62] [] 0 0 (by decide)) u36 36),Z1541,Z1541⟩,⟨Z2522,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3493,(zp false [51,53,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z985 u84 84),(zp true [7,28,41] [] 0 0 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1592,(zp true [25,31,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2574,(zp false [5,53,63] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1143 u94 94),(R (zp true [11,25,28] [] 0 0 (by decide)) u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1866,(zp false [3,39] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2828,(zp false [9,54,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z363,(zp true [14,25] [16] 1 0 (by decide)),Z363,Z363⟩,⟨(R u56 Z1219 56),(R (zp true [14,25,35] [] 0 0 (by decide)) u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2052 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,30,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1394 92),(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3268,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 30 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1064,(zp true [7,38,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1612,(R (zp true [26,35,37] [] 0 0 (by decide)) u36 36),Z1612,Z1612⟩,⟨(R u60 Z2637 60),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z294 u78 78),(zb 61 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1161,(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨Z1887,(zp false [9,39] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2847 56),(zp false [17,20,63] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z391,(zp true [22,25] [16] 1 0 (by decide)),Z391,Z391⟩,⟨Z1276,(zp true [14,31,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [7,14,38] [] 0 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1490,(R (zp true [21,35,61] [] 0 0 (by decide)) u36 36),Z1490,Z1490⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(zp false [5,17,57] [] 0 0 (by decide)),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3322,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 37 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1096,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1096,Z1096⟩,⟨(R u92 Z1656 92),(zp true [28,37,61] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.2.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z324,(zp true [7,25] [16] 1 0 (by decide)),Z324,Z324⟩,⟨Z1184,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u36 36) u76 76),Z1184,Z1184⟩,⟨Z1966,(zp false [20,51] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨Z2893,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [28,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1315,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1315,Z1315⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3181,(zp false [20,30,53] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,21,25] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u14 Z1525 14),(zp true [22,26,61] [] 0 0 (by decide)),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3388,(zp false [30,54,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(zb 44 4 (by decide)),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1112,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1112,Z1112⟩,⟨Z1772,(R (zp true [35,37,38] [] 0 0 (by decide)) u36 36),Z1772,Z1772⟩,⟨Z2777,(zp false [9,24,63] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z347,(zp true [7,62] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1200,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1200,Z1200⟩,⟨Z2006,(zp false [33,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2989,(zp false [17,54,63] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (zp true [35,61] [32] 0 1 (by decide)) u36 36),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u92 Z1349 92),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,51,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3235,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨Z928,(zp true [7,25,28] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1575,(zp true [22,37,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3500,(zp false [53,54,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
