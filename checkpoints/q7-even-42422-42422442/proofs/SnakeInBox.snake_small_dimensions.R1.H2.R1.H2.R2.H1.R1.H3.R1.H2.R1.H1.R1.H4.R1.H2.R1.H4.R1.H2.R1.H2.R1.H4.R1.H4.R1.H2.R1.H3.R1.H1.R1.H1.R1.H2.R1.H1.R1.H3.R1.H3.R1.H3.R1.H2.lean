import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748316999696) (lf 57349) (lf 57349)) (node (lf 1581209) (lf 109961766567966) (lf 1581209) (lf 1581209)) (node (lf 99135164195684672269221896) (lf 1071957875780075532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1657385143260479568)) (node (node (lf 79791760605869320014209030) (lf 17047249022) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416781) (lf 9371783753541599313964) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 107763145932836) (lf 5436448841) (lf 5436448841)) (lf 17114816699)) (node (node (lf 113810124955787) (lf 9297969740255699828752) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573461) (lf 9371900851529957670964) (lf 134702322573461) (lf 134702322573461)) (node (lf 843877) (lf 104465550524466) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 1677910023) (lf 7527136356769936703512) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705591) (lf 16375513171) (lf 69823216705591) (lf 69823216705591)) (lf 7047028777) (lf 3424585))) (node (node (node (lf 1597579) (lf 1144021517937393688) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 7379517371482252951582) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 8781415869095107444750) (lf 15772262603) (lf 15772262603)) (lf 8389566549)) (node (node (lf 9597722763) (lf 1135014321366990912) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 116560447045686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112082825364) (lf 9002803832771928522790) (lf 117112082825364) (lf 117112082825364)) (lf 14093884496544902398014)) (node (node (lf 44531361882121) (lf 10200776728) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578646) (lf 7822284280641524072506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892515) (lf 1071984267011932264) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 1261021641035644936) (lf 864777994168942620) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028272) (lf 6493992579054663139336) (lf 175926223028272) (lf 175926223028272)) (lf 16846266603) (lf 3539285))) (node (node (node (lf 10000343173) (lf 900827138461597726) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 9298113863140357341214) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 96766955749396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1103514964915290292)) (node (node (lf 42334217707533) (lf 9297843639466133225488) (lf 42334217707533) (lf 42334217707533)) (node (lf 12886352016) (lf 116561655005256) (lf 12886352016) (lf 12886352016)) (node (lf 1630359) (lf 127554758180906) (lf 1630359) (lf 1630359)) (lf 3195139)) (node (node (lf 3422724115) (lf 900803493189976088) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719541) (lf 14161084424) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852564517) (lf 130857722298476) (lf 7852564517) (lf 7852564517)) (lf 3260715)) (node (node (lf 2080612379) (lf 16912449564) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 8781442887394336833544) (lf 1613893) (lf 1613893)) (lf 130307900154029) (lf 3482023))) (node (node (node (lf 10134560903) (lf 12482797626) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 954868679756480552) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 8560036937906308562980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 206716105818216)) (node (node (lf 774698310208405636) (lf 9297933711458680799248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273753084066) (lf 9297978767246163886132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728715) (lf 107763951239216) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 83418980840614172431630340) (lf 6862999526919656341528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 950367285326413872) (lf 102816351084699) (lf 102816351084699)) (lf 16040927463) (lf 3440955)) (node (node (lf 1302559) (lf 1135019264605519900) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 8559928838321111941132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1144045712696983758) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144021517400522768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 138549069316126) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 127552744914956) (lf 110514274869385) (lf 110514274869385)) (lf 7852679219)) (node (node (lf 110510650499205) (lf 878307492667850806) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577771) (lf 102266661453876) (lf 130304007577771) (lf 130304007577771)) (node (lf 696403) (lf 130852890460196) (lf 696403) (lf 696403)) (lf 2072701)) (node (node (lf 927820697673220230) (lf 7527091316375616405520) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322458773) (lf 7379562420672666271798) (lf 134702322458773) (lf 134702322458773)) (node (lf 876647) (lf 13154844740) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 3691241495) (lf 7527172385566955733016) (lf 3691241495) (lf 3691241495)) (node (lf 105015911309471) (lf 1062965523690389572) (lf 105015911309471) (lf 105015911309471)) (lf 128108541542600) (lf 3440973))) (node (node (node (lf 1089541) (lf 100066497314844) (lf 1089541) (lf 1089541)) (node (lf 1026919682161262724) (lf 7084387480700872769566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634004080183119200394) (lf 792711605111881742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727329169461)) (node (node (lf 10403045515) (lf 1144024269602144328) (lf 10403045515) (lf 10403045515)) (node (lf 35737416605713) (lf 109963645616186) (lf 35737416605713) (lf 35737416605713)) (node (lf 729111) (lf 1044936279760633894) (lf 729111) (lf 729111)) (lf 17114816759)) (node (node (lf 10035389090457605750792) (lf 954846689523630104) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107957911) (lf 7600959383852160712768) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990851) (lf 129755123646526) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 1261056275853246472) (lf 327708) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575609) (lf 8781388844198808289288) (lf 12953575609) (lf 12953575609)) (lf 16040943819) (lf 3359067))) (node (node (node (lf 11074117765) (lf 1144021518340046878) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 12214255656) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 107762072190996) (lf 130305886822541) (lf 130305886822541)) (lf 974963)) (node (node (lf 80999653353768227677749252) (lf 86871082516496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30240126951443) (lf 116561923440716) (lf 30240126951443) (lf 30240126951443)) (node (lf 729173) (lf 1044928579018293290) (lf 729173) (lf 729173)) (lf 3293443)) (node (node (lf 12013723795) (lf 9371720692151699734552) (lf 12013723795) (lf 12013723795)) (node (lf 864792845495992472) (lf 950356287928270862) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15638241477) (lf 1062953972912488510) (lf 15638241477) (lf 15638241477)) (lf 3195187)) (node (node (lf 10671579275) (lf 864790088797028380) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 1071957875511640072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 98967589650476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532717199) (lf 828759099465662500) (lf 131405532717199) (lf 131405532717199)) (lf 206715971502168)) (node (node (lf 918828891648401540) (lf 102264245534736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 130853695766576) (lf 1663131) (lf 1663131)) (lf 3244303)) (node (node (lf 117110136283283) (lf 9371756720948718764056) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078618) (lf 1071972721602969648) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16577847527) (lf 3408193)) (node (node (lf 10551960982613777367054) (lf 10603528222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503794375) (lf 8560036924712169029644) (lf 15503794375) (lf 15503794375)) (lf 139654017630414) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 878301993096364056) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 7084360459103108497438) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 1044912086343876620) (lf 110514207752328) (lf 110514207752328)) (lf 16443662515)) (node (node (lf 7379382255801213173892) (lf 1144021519950659638) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1071946878650286116) (lf 1728659) (lf 1728659)) (lf 1711436586065690716)) (node (node (lf 1187857) (lf 9371783738148436525072) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 9298059833138968330294) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892581) (lf 15973417070) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 12282175639) (lf 9298077831044803428376) (lf 12282175639) (lf 12282175639)) (node (lf 864796144299327646) (lf 6493884492663606050824) (lf 864796144299327646) (lf 864796144299327646)) (lf 7449976939) (lf 3440975))) (node (node (node (lf 4630585349) (lf 109964249595932) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 7379562407478526738462) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535388872717) (lf 9530114062) (lf 44535388872717) (lf 44535388872717)) (lf 134706483601589)) (node (node (lf 13624500363) (lf 1144052856904466556) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 139650460008506) (lf 4362477609) (lf 4362477609)) (node (lf 974919) (lf 130853024677926) (lf 974919) (lf 974919)) (lf 17114783935)) (node (node (lf 9731956873) (lf 6862900447727854010392) (lf 9731956873) (lf 9731956873)) (node (lf 101717107859607) (lf 9371864829330008408128) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 129755526299716) (lf 7315726437) (lf 7315726437)) (lf 3260711)) (node (node (lf 10268893321) (lf 12080021532) (lf 10268893321) (lf 10268893321)) (node (lf 12953526449) (lf 91268592222216) (lf 12953526449) (lf 12953526449)) (lf 9224444023324234301610) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1135001675037114412) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 13690830888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062962225558880396) (lf 134150351650836) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523800631)) (node (node (lf 81000834017453136398098436) (lf 9297870661063897497616) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 133602945179827) (lf 139651802185806) (lf 133602945179827) (lf 133602945179827)) (node (lf 729113) (lf 12349472816) (lf 729113) (lf 729113)) (lf 3514795)) (node (node (lf 15944596496403) (lf 105563317338136) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638576115755) (lf 14161182740) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906676901) (lf 1062977062656868432) (lf 15906676901) (lf 15906676901)) (lf 3326259)) (node (node (lf 837756402512576650) (lf 918836583665713180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 127552476479496) (lf 125908377215173) (lf 125908377215173)) (lf 1135037413930401964) (lf 3449251))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 130855776895118) (lf 8707655926492527198244) (lf 130855776895118) (lf 130855776895118)) (lf 8389615675)) (node (node (lf 43432789794823) (lf 113259361976336) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987297813) (lf 7527136372163099492404) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 8560172052492199690288) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 810731505810817156) (lf 7822239225953552613400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 14161526846) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3522881)) (node (node (lf 10671546511) (lf 94568603549726) (lf 10671546511) (lf 10671546511)) (node (lf 15503777927) (lf 96766418878476) (lf 15503777927) (lf 15503777927)) (lf 7449976881) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 7822230222052832739358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 8781713105571002810380) (lf 1663051) (lf 1663051)) (lf 2007157)) (node (node (lf 1006739467) (lf 900825489529700416) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 105565330604086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762089264516544363790356) (lf 96768163708966) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549869)) (node (node (lf 26939175854089) (lf 9371810759746200797200) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307680279) (lf 9372080996614564446262) (lf 34638307680279) (lf 34638307680279)) (node (lf 1876131) (lf 127555697705040) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 12282224791) (lf 86864103194652) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 78074452492296) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7449960491) (lf 3375445))) (node (node (node (lf 2483200005) (lf 139651063988252) (lf 2483200005) (lf 2483200005)) (node (lf 126456052375714) (lf 9298023791147809767454) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344237589254090412032012) (lf 1098956382189256718) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134705544077493)) (node (node (lf 42333143932939) (lf 6862873421732043227152) (lf 42333143932939) (lf 42333143932939)) (node (lf 105564995944592) (lf 116561118134336) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728711) (lf 12349423658) (lf 1728711) (lf 1728711)) (lf 2089153)) (node (node (lf 97316510998665) (lf 7822131139562495524888) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651925158) (lf 9371873840927309676616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852630117) (lf 16375513168) (lf 7852630117) (lf 7852630117)) (lf 3522857)) (node (node (lf 101715094446217) (lf 13422362652) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 8560054936911655288840) (lf 581699) (lf 581699)) (lf 8389500973) (lf 3375473))) (node (node (node (lf 2617319431) (lf 12214255651) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 17046683688) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 6494001601647080685604) (lf 61028331806735) (lf 61028331806735)) (lf 17114783927)) (node (node (lf 95117487743109) (lf 1134986279256391696) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213631667) (lf 6863008549512073887796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007691) (lf 1062950678941237296) (lf 1007691) (lf 1007691)) (lf 3293449)) (node (node (lf 46731190542357) (lf 116558433779736) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 14161330214) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 8781713156148537688168) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 1279072873654468628) (lf 954868679756480540) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172896167502018) (lf 8781695088973470040072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523735147) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 139649520484396) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465229) (lf 12349374500) (lf 5436465229) (lf 5436465229)) (lf 16980599019)) (node (node (lf 113809185431691) (lf 6862999522521609830416) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716973740181) (lf 9371810779537410097204) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369885) (lf 8707908134668730171440) (lf 8389369885) (lf 8389369885)) (lf 3227925)) (node (node (lf 954862087250813060) (lf 7379535382582227583000) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738356211743) (lf 15570985064) (lf 35738356211743) (lf 35738356211743)) (lf 860261) (lf 3227973)) (node (node (lf 1302681) (lf 98966650126366) (lf 1302681) (lf 1302681)) (node (lf 44535120437257) (lf 8781442889593360089100) (lf 44535120437257) (lf 44535120437257)) (lf 7315726417) (lf 13087408144))))) (node (node (node (node (node (lf 90117) (lf 878307490117713936) (lf 90117) (lf 90117)) (node (lf 1581201) (lf 112160789856286) (lf 1581201) (lf 1581201)) (node (lf 99135754527523827993837576) (lf 104463000387596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1657385143260479536)) (node (node (lf 79791760605869320014209028) (lf 864790095440904244) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 9371900847131911159852) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 11006509092) (lf 5436448785) (lf 5436448785)) (lf 16846315707)) (node (node (lf 113810124955783) (lf 9371756716550672252944) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973625493) (lf 7084387493895012302902) (lf 101716973625493) (lf 101716973625493)) (node (lf 876645) (lf 129754318340146) (lf 876645) (lf 876645)) (lf 3473689)) (node (node (lf 3691192343) (lf 7600923333064909127704) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 16376291444) (lf 69823216705567) (lf 69823216705567)) (lf 128108541542600) (lf 3457353))) (node (node (node (lf 1335443) (lf 107212987154460) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 7600878300367170224158) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980235) (lf 828759097989267470) (lf 13758980235) (lf 13758980235)) (lf 8389566517)) (node (node (lf 10403029131) (lf 1144021520621748288) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 138550679928886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134154714497172) (lf 97867675353126) (lf 134154714497172) (lf 134154714497172)) (lf 14093884496544365527102)) (node (node (lf 44533509398541) (lf 837753097467166744) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503480342) (lf 7600959380553625829434) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990891) (lf 1071986466035187820) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 10330573011789929414664) (lf 927828389891653660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 828752500516749320) (lf 175926223028272) (lf 175926223028272)) (lf 15906726091) (lf 3359063))) (node (node (node (lf 11074084997) (lf 1144001175226703902) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9371900839435329765406) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 97866467393556) (lf 130305886871749) (lf 130305886871749)) (lf 9298262528114529304756)) (node (node (lf 24740957888517) (lf 9371630615761105649680) (lf 24740957888517) (lf 24740957888517)) (node (lf 105564995944592) (lf 138551887888456) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023575) (lf 129753781469226) (lf 2023575) (lf 2023575)) (lf 3227907)) (node (node (lf 10134659219) (lf 94568200896536) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 950356287794053132) (lf 101717107974297) (lf 101717107974297)) (node (lf 6778560549) (lf 134156257230956) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 3959660571) (lf 17046683676) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 9002803816279254106120) (lf 46734412161093) (lf 46734412161093)) (lf 139104127590605) (lf 3506545))) (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (node (lf 129205167038635) (lf 918844280247222312) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644899552838074382) (lf 8781397866791225835556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 206716105818200)) (node (node (lf 918813498284261508) (lf 9371720687753653223440) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 9371765743541136310324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 11811815472) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 83418980840616371454885892) (lf 7084360455804573614104) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109995) (lf 116010288545840) (lf 138001260109995) (lf 138001260109995)) (lf 16577798375) (lf 3506491)) (node (node (lf 10551960965571011592206) (lf 1144026463994478620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (lf 139654017663206) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 107212584484888) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 139648580960286) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 129751768203276) (lf 128106595147913) (lf 128106595147913)) (lf 8255332403)) (node (node (lf 110511187370117) (lf 900827140072210486) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 105565196386356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 134151425392676) (lf 1745107) (lf 1745107)) (lf 14020088513050675347548)) (node (node (lf 927828394321764490) (lf 9297978747454954586128) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 828761849185206420) (lf 7527136373262611120182) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 942187) (lf 1507408) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 10268893331) (lf 7600959361861928157208) (lf 10268893331) (lf 10268893331)) (node (lf 140200551866551) (lf 129756532932688) (lf 140200551866551) (lf 140200551866551)) (lf 15638249672) (lf 3457357))) (node (node (node (lf 872488965) (lf 107214597963804) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7379535385880762466334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 8707655914397899292686) (lf 1679437) (lf 1679437)) (lf 112434676543674628493180980)) (node (node (lf 11476787339) (lf 954875284275494988) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 112162668904506) (lf 4362477613) (lf 4362477613)) (node (lf 680007) (lf 1071957877524906022) (lf 680007) (lf 680007)) (lf 17114816751)) (node (node (lf 10035389090457605734408) (lf 1143997876691763224) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802102669491) (lf 9371846814931498893376) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 130854635290686) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 10268893333) (lf 11543085084) (lf 10268893333) (lf 10268893333)) (node (lf 12953575601) (lf 6272640657369000624136) (lf 12953575601) (lf 12953575601)) (lf 16040943787) (lf 3391835))) (node (node (node (lf 13221601413) (lf 548904) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 12482723880) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756131049668) (lf 9932767252) (lf 129756131049668) (lf 129756131049668)) (lf 1040503)) (node (node (lf 81000833945388945089052676) (lf 6641539514444890226704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 138552156323916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385241) (lf 1071950177185169450) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897432) (lf 14161133582) (lf 105565532897432) (lf 105565532897432)) (node (lf 15638241445) (lf 1071961172301447230) (lf 15638241445) (lf 15638241445)) (lf 3227955)) (node (node (lf 12550660251) (lf 927841584031383580) (lf 12550660251) (lf 12550660251)) (node (lf 117111747322053) (lf 104462731952136) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413930598604) (lf 3375481))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 100067101294636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 96768029491236) (lf 131405532684431) (lf 131405532684431)) (lf 2056315)) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 7600896326860307644468) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056347) (lf 134152230699056) (lf 2056347) (lf 2056347)) (lf 3293455)) (node (node (lf 117108257235077) (lf 6863008534118911098904) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 1098994319367241776) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040911047) (lf 3440961)) (node (node (lf 10671579287) (lf 810734797835272222) (lf 10671579287) (lf 10671579287)) (node (lf 13490512007) (lf 8707610877302113878028) (lf 13490512007) (lf 13490512007)) (lf 1144045712696983758) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 878304192119652376) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 7379508364282998194206) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 1062926485121794060) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243)) (node (node (lf 900803497552822404) (lf 954870335869190202) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577765) (lf 138550545711156) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 8781695104366632828964) (lf 1744981) (lf 1744981)) (lf 1711436585663037532)) (node (node (lf 9346855575561) (lf 7379562399781945344016) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476296204436) (lf 9371846809433940754486) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1925349) (lf 16376070260) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 10671546515) (lf 9298113859841822457880) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287689398) (lf 76974940848136) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7315742795) (lf 3457359))) (node (node (node (lf 1409392645) (lf 116559171977244) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 7527136360068471586846) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 129751902421006) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461525)) (node (node (lf 7453250302387237781643) (lf 684626310076760080) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670225) (lf 109964048269376) (lf 3288670225) (lf 3288670225)) (node (lf 581655) (lf 8560145025396877279270) (lf 581655) (lf 581655)) (lf 17114718399)) (node (node (lf 97316511015049) (lf 7084261376612771282968) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802102669479) (lf 9371873836529263165504) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 15570108496) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 12416393367) (lf 12214255644) (lf 12416393367) (lf 12416393367)) (node (lf 1581241) (lf 8560036922513145774088) (lf 1581241) (lf 1581241)) (lf 1941613) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 1135014320024813612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128457) (lf 13825065000) (lf 57727649128457) (lf 57727649128457)) (node (lf 129756131000460) (lf 1044916484390387732) (lf 129756131000460) (lf 129756131000460)) (lf 17114783987)) (node (node (lf 95117487743115) (lf 9371657637358869921808) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816485367955) (lf 138552693194836) (lf 102816485367955) (lf 102816485367955)) (node (lf 761931) (lf 855785096081817648) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 29139004465171) (lf 109961363914776) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 14161313828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 1071984262045827152) (lf 16443547845) (lf 16443547845)) (lf 3522869)) (node (node (lf 51129237020685) (lf 954865381221548060) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111478853765) (lf 129751499767816) (lf 117111478853765) (lf 117111478853765)) (lf 9298226494919463764140) (lf 3473785))) (node (node (node (lf 13745036271623) (lf 14227767363) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055131661) (lf 113261241024556) (lf 26941055131661) (lf 26941055131661)) (node (lf 130855776862350) (lf 8781442902787499622436) (lf 130855776862350) (lf 130855776862350)) (lf 8523833403)) (node (node (lf 9961376916589078724614) (lf 116557896908816) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1387172460461703188) (lf 7600923348458071916596) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241820701) (lf 1044931877553176624) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 954846693886673028) (lf 9297978751853001097240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 14161576004) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 12819095695) (lf 6862963501421172195358) (lf 12819095695) (lf 12819095695)) (node (lf 8486430125394151096454) (lf 792710505600253964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449944145) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 918841536568459288) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 9297969747952281223198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 6493920524759159963662) (lf 5302231115) (lf 5302231115)) (lf 8389566579)) (node (node (lf 2885787659) (lf 900827140743299136) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907620) (lf 109963377180726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400632852) (lf 7010555472807673069606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105000128748)) (node (node (lf 44531361898505) (lf 9371846788543219826704) (lf 44531361898505) (lf 44531361898505)) (node (lf 65425170161715) (lf 7379562422871689527354) (lf 65425170161715) (lf 65425170161715)) (node (lf 1925351) (lf 129754720993360) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 12282159239) (lf 10603446300) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 81372987424776) (lf 1581121) (lf 1581121)) (lf 8255266859) (lf 3391829))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (node (lf 126455045701766) (lf 9371810767442782191646) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827885064449117683724) (lf 90169885884436) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1135041812513980628)) (node (node (lf 15944059559941) (lf 7379382255796850196496) (lf 15944059559941) (lf 15944059559941)) (node (lf 12886352044) (lf 138551351017536) (lf 12886352044) (lf 12886352044)) (node (lf 2023635) (lf 104465013653546) (lf 2023635) (lf 2023635)) (lf 2072769)) (node (node (lf 11879456909) (lf 9371657641756916432920) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 9371900862525073948744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 129757942218856) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 12416393353) (lf 13690830876) (lf 12416393353) (lf 12416393353)) (node (lf 1614019) (lf 828759097586614280) (lf 1614019) (lf 1614019)) (lf 7315497005) (lf 3408241))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 10994520700901422022666) (lf 954862082686615592) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929465414) (lf 828753601907441700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577781943)) (node (node (lf 112709673787525) (lf 1143993478645350416) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602945163411) (lf 7084369478396991160372) (lf 133602945163411) (lf 133602945163411)) (node (lf 614427) (lf 1071957878195994672) (lf 614427) (lf 614427)) (lf 3326217)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 14161362986) (lf 105015911276699) (lf 105015911276699)) (lf 7047274535) (lf 3522871)) (node (node (lf 1279072873654468620) (lf 1135012667535654940) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 7822338331541218279556) (lf 6493893502061884063756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523735119) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 16913031292) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964941) (lf 9297969755648862617644) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 1044936279626416164) (lf 44535523155985) (lf 44535523155985)) (lf 16980598971)) (node (node (lf 87420906365063) (lf 7084360451406527102992) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025331) (lf 9298059832039456702516) (lf 134702591025331) (lf 134702591025331)) (node (lf 778319) (lf 8781695110963702595632) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 1237015) (lf 7527109335172172431384) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 15838576723) (lf 69823350956087) (lf 69823350956087)) (lf 860233) (lf 3293509)) (node (node (lf 1302673) (lf 100066161770526) (lf 1302673) (lf 1302673)) (node (lf 57729259970569) (lf 12349177868) (lf 57729259970569) (lf 57729259970569)) (lf 7315726385) (lf 878300893047848976))))) (node (node (node (node (node (lf 90119) (lf 900827137522073616) (lf 90119) (lf 90119)) (node (lf 105563720712336) (lf 113260301500446) (lf 105563720712336) (lf 105563720712336)) (node (lf 99135754527527676485877768) (lf 107761535320076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1657385142991847472)) (node (node (lf 110510650499207) (lf 878307492533633076) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 9372080991117006307372) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416017) (lf 127554355527716) (lf 5436416017) (lf 5436416017)) (lf 16846250171)) (node (node (lf 711647915559436422) (lf 6863008529720864587792) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 7379535399074901999670) (lf 134702591025317) (lf 134702591025317)) (node (lf 942181) (lf 134152364916786) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 2080563219) (lf 7822284261949826400280) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 16375513183) (lf 69823216672799) (lf 69823216672799)) (lf 15638249700) (lf 3375437))) (node (node (node (lf 1597587) (lf 1335324) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049378) (lf 9297978755151535980574) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772278987) (lf 96766553096206) (lf 15772278987) (lf 15772278987)) (lf 7852564565)) (node (node (lf 11476770955) (lf 954873085252239432) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 139650191573046) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 12349390886) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884494345342271550)) (node (node (lf 44533509398537) (lf 918817891967795224) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091763) (lf 9371846811632964010042) (lf 105015777091763) (lf 105015777091763)) (node (lf 1925315) (lf 107764890763326) (lf 1925315) (lf 1925315)) (lf 3227941)) (node (node (lf 1261056275853262868) (lf 954849988058529820) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 21475369008) (lf 90169080578056) (lf 21475369008) (lf 21475369008)) (lf 15906726059) (lf 3424599))) (node (node (node (lf 13221568645) (lf 1144003926154002462) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 11543085096) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 12349243412) (lf 112713566560397) (lf 112713566560397)) (lf 1135041811574325428)) (node (node (lf 42333143932933) (lf 9663905808) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 135254024700054) (lf 130853293113386) (lf 135254024700054) (lf 135254024700054)) (lf 3252619)) (node (node (lf 10403094675) (lf 6715389545532692463640) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 14161117196) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906709733) (lf 134156391448686) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 3959676955) (lf 819754091852234780) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 12349145096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590573) (lf 3539313))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (node (lf 837764100167843978) (lf 1135017065582231592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405532717255) (lf 93469494558756) (lf 131405532717255) (lf 131405532717255)) (lf 1693418338862825560)) (node (node (lf 918828891648401546) (lf 98965710602256) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929061900174174208146) (lf 7084387492795500675124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728667) (lf 127555160834096) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 99516071190675) (lf 7379508360984463310872) (lf 99516071190675) (lf 99516071190675)) (node (lf 855786745484361882) (lf 1044951123838697520) (lf 855786745484361882) (lf 855786745484361882)) (lf 15638257863) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 1135023662652096540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 90169349013516) (lf 5302198343) (lf 5302198343)) (lf 131407344877774) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 10201096216) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 6715425577628246376478) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 130851279847436) (lf 128106595131529) (lf 128106595131529)) (lf 16577896691)) (node (node (lf 110511187435657) (lf 954870335600754742) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 109963242962996) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 8560145024297365651492) (lf 1728707) (lf 1728707)) (lf 1711436586065756268)) (node (node (lf 927828394321764486) (lf 7084387473004291375120) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476296319140) (lf 7600923349557583544374) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 876611) (lf 15570763880) (lf 876611) (lf 876611)) (lf 3440925)) (node (node (lf 10671562903) (lf 9298059816646293913624) (lf 10671562903) (lf 10671562903)) (node (lf 140200551866527) (lf 1099008065611399276) (lf 140200551866527) (lf 140200551866527)) (lf 15638233288) (lf 3490125))) (node (node (node (lf 1409359877) (lf 107214866432028) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7527109338470707314718) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 9002803819577788989454) (lf 44535388921869) (lf 44535388921869)) (lf 139104664576213)) (node (node (lf 13624270987) (lf 1135023667417153620) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 116560715481146) (lf 3288702993) (lf 3288702993)) (node (lf 974931) (lf 127554489745446) (lf 974931) (lf 974931)) (lf 17114816703)) (node (node (lf 79724190736521) (lf 6346391613663047041048) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091751) (lf 7600977398250670227520) (lf 105015777091751) (lf 105015777091751)) (node (lf 8929278100447367282850) (lf 13153992772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 84122774184073) (lf 837764092583575580) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575601) (lf 6494001586253917896712) (lf 12953575601) (lf 12953575601)) (lf 16846250155) (lf 3490139))) (node (node (node (lf 11074183301) (lf 11543085091) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 12885426216) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713499443340) (lf 127553281785876) (lf 112713499443340) (lf 112713499443340)) (lf 974951)) (node (node (lf 81000834017446539126980612) (lf 6862900443329807499280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319405306755432466) (lf 139651667968076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729161) (lf 8781695107665167712298) (lf 729161) (lf 729161)) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532881048) (lf 950349691261059092) (lf 105565532881048) (lf 105565532881048)) (node (lf 16443613413) (lf 1071964470836330564) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 12550627475) (lf 954863182198259740) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 107761266884616) (lf 125907840344261) (lf 125907840344261)) (lf 1135037413930598572) (lf 3408249))) (node (node (node (lf 11208417415) (lf 13691805772) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 102266124582956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855776895174) (lf 7010555471708161441828) (lf 130855776895174) (lf 130855776895174)) (lf 8523849851)) (node (node (lf 43432789811215) (lf 109960827043856) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 9371783757939645825076) (lf 64324987412517) (lf 64324987412517)) (node (lf 137453047988378) (lf 8560145030894435418160) (lf 137453047988378) (lf 137453047988378)) (lf 3375377)) (node (node (lf 117110136316053) (lf 7084369463003828371480) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 14161428530) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040911015) (lf 3473729)) (node (node (lf 10671579279) (lf 900806791724859422) (lf 10671579279) (lf 10671579279)) (node (lf 15503843527) (lf 93467883945996) (lf 15503843527) (lf 15503843527)) (lf 7449976937) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 864780748853870616) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7527082316872943042590) (lf 1466531) (lf 1466531)) (node (lf 127556839325832) (lf 1071933684510752780) (lf 127556839325832) (lf 127556839325832)) (lf 16846315699)) (node (node (lf 900803498022609030) (lf 1135014320964337722) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577741) (lf 139650057355316) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 8560054953404329705510) (lf 64327135043605) (lf 64327135043605)) (lf 16980599029)) (node (node (lf 26939175854093) (lf 7527136352371890192400) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 9298077847537477845046) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 104465953325118) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 12282159251) (lf 9371900836136794882072) (lf 12282159251) (lf 12282159251)) (node (lf 9371810785588751548574) (lf 8559919828922833928200) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7315742763) (lf 3490127))) (node (node (node (lf 2483134469) (lf 116561319460892) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298439) (lf 7600923336363444011038) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 1044913185855504398) (lf 59928551661581) (lf 59928551661581)) (lf 139104664461493)) (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 4362477585) (lf 112163071557696) (lf 4362477585) (lf 4362477585)) (node (lf 974871) (lf 8781695105466144456742) (lf 974871) (lf 974871)) (lf 1148555360443678910)) (node (node (lf 11879456911) (lf 7379409281792660979736) (lf 11879456911) (lf 11879456911)) (node (lf 100617327796375) (lf 9298113881832055013440) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 15838576720) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 10268876937) (lf 12482723868) (lf 10268876937) (lf 10268876937)) (node (lf 1581233) (lf 8781397851398063046664) (lf 1581233) (lf 1581233)) (lf 8389501035) (lf 3309923))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331929608) (lf 14227767336) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1695823) (lf 1071938082557263892) (lf 1695823) (lf 1695823)) (lf 16577880247)) (node (node (lf 112709673787531) (lf 9664004112) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213615283) (lf 139652204838996) (lf 133603213615283) (lf 133603213615283)) (node (lf 1007709) (lf 101166881570864) (lf 1007709) (lf 1007709)) (lf 3178761)) (node (node (lf 15944596496389) (lf 112160387203096) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104751532957843482) (lf 1062965521542905892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547813) (lf 1099005860212703312) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 1279038238836817932) (lf 918839882200645660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 130851011411976) (lf 125908377247941) (lf 125908377247941)) (lf 1135037413527748780) (lf 3506553))) (node (node (node (lf 13745036271621) (lf 14228676692) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926672416811) (lf 116559775957036) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071970524325265550) (lf 9002803831672416895012) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114833147)) (node (node (lf 9961593089371192508422) (lf 138548129792016) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1387172460461588500) (lf 7822284277342989189172) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8389369933) (lf 1062946276331094064) (lf 8389369933) (lf 8389369933)) (lf 3522833)) (node (node (lf 954862087250813074) (lf 9371765728147973521432) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244511) (lf 680016) (lf 35738356244511) (lf 35738356244511)) (lf 1908841) (lf 3178821)) (node (node (lf 855771350710796430) (lf 9297933719155262193694) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 8560081960708442816524) (lf 1646665) (lf 1646665)) (lf 7449944113) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 954870333587488792) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 9371756724247253647390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167996939) (lf 765690007347609614) (lf 5167996939) (lf 5167996939)) (lf 7852679221)) (node (node (lf 2885804043) (lf 918839888039215168) (lf 2885804043) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 112162400469046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704470204565) (lf 8560081975002093977638) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 44533509398543) (lf 9371873810140984098832) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638307581975) (lf 7527136375461634375738) (lf 34638307581975) (lf 34638307581975)) (node (lf 1990887) (lf 130854232637520) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 6715326495144419672198) (lf 810734797835190300) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 6125057697579801018376) (lf 175926223028272) (lf 175926223028272)) (lf 7181262891) (lf 3424597))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 9371846796239801221150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 91269397528596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135041812513980596)) (node (node (lf 24740957921293) (lf 7526956208386795044880) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879678096) (lf 139650862661696) (lf 11879678096) (lf 11879678096)) (node (lf 1728663) (lf 107763548586026) (lf 1728663) (lf 1728663)) (lf 17047716032)) (node (node (lf 11879456905) (lf 10200875032) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 9372081013107238862932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693605) (lf 130857453863016) (lf 7315693605) (lf 7315693605)) (lf 3195179)) (node (node (lf 828746454143238280) (lf 13825064988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630403) (lf 96766150443016) (lf 1630403) (lf 1630403)) (lf 139104127639757) (lf 3441009))) (node (node (node (lf 4765048839) (lf 12482723875) (lf 4765048839) (lf 4765048839)) (node (lf 10994736873683535806474) (lf 900822184887795752) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 91270471270436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144050111280365750)) (node (node (lf 112711552868493) (lf 94567664025616) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213598867) (lf 7527091336166825705524) (lf 133603213598867) (lf 133603213598867)) (node (lf 1007643) (lf 1098979475960266800) (lf 1007643) (lf 1007643)) (lf 3178765)) (node (node (lf 46731190509573) (lf 139648178307096) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015911211163) (lf 116010826203184) (lf 105015911211163) (lf 105015911211163)) (lf 7449927719) (lf 3359035)) (node (node (lf 10478164980977407000588) (lf 1144019866924613660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 78074720927756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203773485263) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 17046683683) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465225) (lf 1071957877390688292) (lf 5436465225) (lf 5436465225)) (lf 17114816755)) (node (node (lf 113809185431687) (lf 7379508356586416799760) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 9371846808334429126708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1040479) (lf 8781713125362212110384) (lf 1040479) (lf 1040479)) (lf 3375385)) (node (node (lf 1677910035) (lf 7822257240352062128152) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956063) (lf 15839420524) (lf 69823350956063) (lf 69823350956063)) (lf 860201) (lf 3342661)) (node (node (lf 1581215) (lf 102265185058846) (lf 1581215) (lf 1581215)) (node (lf 57729796874249) (lf 101164465651724) (lf 57729796874249) (lf 57729796874249)) (lf 7315529777) (lf 878301992559493136))))) (node (node (node (node (node (lf 155655) (lf 1135014318145765392) (lf 155655) (lf 155655)) (node (lf 303139) (lf 116558836432926) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 9395896332) (lf 128106595147973) (lf 128106595147973)) (lf 1657384043480219696)) (node (node (lf 110511187370119) (lf 864791194952532022) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292621) (lf 100067638165556) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 129753378816036) (lf 1728595) (lf 1728595)) (lf 9372081034555501134010)) (node (node (lf 7600770206283894702214) (lf 7084369458605781860368) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702591025301) (lf 7527109351664846848054) (lf 134702591025301) (lf 134702591025301)) (node (lf 827459) (lf 12752191550) (lf 827459) (lf 827459)) (lf 3522841)) (node (node (lf 2080563207) (lf 9371810764144247308312) (lf 2080563207) (lf 2080563207)) (node (lf 106115691405495) (lf 116011630723140) (lf 106115691405495) (lf 106115691405495)) (lf 128108541542600) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 1597468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 9371765731446508404766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 7231916388498450808846) (lf 13893197963) (lf 13893197963)) (lf 7852433461)) (node (node (lf 13624254603) (lf 1135017070347386952) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 105565599039546) (lf 3288703017) (lf 3288703017)) (node (lf 974937) (lf 101166210482214) (lf 974937) (lf 974937)) (lf 115457101795695841518534718)) (node (node (lf 10035389090457605750796) (lf 927825091356753944) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101717107957927) (lf 7527172407557188288576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 12751339582) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 1261056275853262856) (lf 1144001175226662940) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575609) (lf 8560027915313891016712) (lf 12953575609) (lf 12953575609)) (lf 16846282987) (lf 3490135))) (node (node (node (lf 10000375941) (lf 1144001175226966046) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 12080021544) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1098979474081218580) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 42334217805837) (lf 837748699420655632) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 113263388508236) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385289) (lf 134151828045866) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 12013707411) (lf 9297933715856727310360) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1062965519932293132) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443580645) (lf 1044939574134571070) (lf 16443580645) (lf 16443580645)) (lf 3162419)) (node (node (lf 10671579283) (lf 837768490630152220) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 1044936277747367944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307497500845) (lf 3309941))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (node (lf 1053944578930204834) (lf 1144024264971190312) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 113813078204559) (lf 8560054952304818077732) (lf 113813078204559) (lf 113813078204559)) (lf 206716105719896)) (node (node (lf 918828891447050372) (lf 100065222246416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061901273685835922) (lf 7379535397975390371892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2056395) (lf 129754184122416) (lf 2056395) (lf 2056395)) (lf 3211535)) (node (node (lf 117108257235091) (lf 7822230218754297856024) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078634) (lf 1062965522348212272) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15638257831) (lf 3375425)) (node (node (lf 10551960982613777399822) (lf 1144030862041055260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893181639) (lf 8707601870102859120652) (lf 13893181639) (lf 13893181639)) (lf 139654017663182) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 6862999530218191224862) (lf 1351843) (lf 1351843)) (node (lf 127556839325892) (lf 134149814779916) (lf 127556839325892) (lf 127556839325892)) (lf 16846332147)) (node (node (lf 684626317392527492) (lf 1135014320695902262) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125901) (lf 112162266251316) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 1044925280483409956) (lf 1990867) (lf 1990867)) (lf 1711436586065756252)) (node (node (lf 927828394254614662) (lf 7527109330774125920272) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098979476296319124) (lf 9371810780636921724982) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106994141370981130044981282) (lf 15839199340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693)) (node (node (lf 10268893319) (lf 9371846792941266337816) (lf 10268893319) (lf 10268893319)) (node (lf 140200551833759) (lf 5239505895649074839560) (lf 140200551833759) (lf 140200551833759)) (lf 1925227) (lf 3359055))) (node (node (node (lf 2483101701) (lf 107215269134364) (lf 2483101701) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 7822257243650597011486) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 42336231399437) (lf 12349194254) (lf 42336231399437) (lf 42336231399437)) (lf 139104664576181)) (node (node (lf 11476885643) (lf 1144030866671910996) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 138550948364346) (lf 35737416572945) (lf 35737416572945)) (node (lf 679959) (lf 129753513033766) (lf 679959) (lf 679959)) (lf 17114783983)) (node (node (lf 9731956877) (lf 86871619387416) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091735) (lf 9298077853035035983936) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 101715094462613) (lf 918828887084204060) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 828753600028393480) (lf 1581247) (lf 1581247)) (lf 15772246187) (lf 3318163))) (node (node (node (lf 13221666949) (lf 11543273516) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 13422362664) (lf 57727649128485) (lf 57727649128485)) (node (lf 129756131049612) (lf 129752305074196) (lf 129756131049612) (lf 129756131049612)) (lf 974903)) (node (node (lf 81000834017453136398098442) (lf 7084261372214724771856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816619602099) (lf 116562057658446) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973286937) (lf 97868346441776) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 950356288330924052) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 1098986069003206724) (lf 15906676933) (lf 15906676933)) (lf 3309875)) (node (node (lf 12550627467) (lf 864793387331960860) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 9127460872) (lf 112713432342661) (lf 112713432342661)) (lf 1067481769849749676) (lf 3424633))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 113813011087502) (lf 8560081973902582349860) (lf 113813011087502) (lf 113813011087502)) (lf 8389615723)) (node (node (lf 43432789794827) (lf 112159850332176) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987412501) (lf 7379562419573154644020) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820749) (lf 8781505959779352690736) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 117110136283269) (lf 7379517368183718068248) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 1728696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16577781927) (lf 3506497)) (node (node (lf 12819095707) (lf 1144001175226744862) (lf 12819095707) (lf 12819095707)) (node (lf 13893165191) (lf 828759097855049740) (lf 13893165191) (lf 13893165191)) (lf 7449976913) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 7600869293167915466782) (lf 1351717) (lf 1351717)) (node (lf 127556839309448) (lf 8781695091172493295628) (lf 127556839309448) (lf 127556839309448)) (lf 9224480056519836713138)) (node (node (lf 900803498022609028) (lf 1144021520219095098) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 102266795671606) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 828759099599880230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599021)) (node (node (lf 44531361898509) (lf 7600923328666862616592) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307680295) (lf 9298113876334496874550) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876163) (lf 1071961177267748926) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 10671546503) (lf 9372080980121890029592) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287689374) (lf 6493893499862860808200) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 8255299691) (lf 3539279))) (node (node (node (lf 4630618117) (lf 138551552344092) (lf 4630618117) (lf 4630618117)) (node (lf 100066766635142) (lf 7822284265248361283614) (lf 100066766635142) (lf 100066766635142)) (node (lf 100344827939109294114947140) (lf 1071934784022380558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664330421)) (node (node (lf 15944059559947) (lf 83572547584016) (lf 15944059559947) (lf 15944059559947)) (node (lf 11215908654132547092496) (lf 113262583201856) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038938879508502) (lf 96768432144426) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2089213)) (node (node (lf 9731940489) (lf 7600770210677578252312) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 9372081002112122585152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258149) (lf 15972810832) (lf 7047258149) (lf 7047258149)) (lf 3457321)) (node (node (lf 12416393365) (lf 12885426204) (lf 12416393365) (lf 12416393365)) (node (lf 565315) (lf 93467615510536) (lf 565315) (lf 565315)) (lf 8389501005) (lf 3342691))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 10920940892388331913224) (lf 16912449576) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 61028331806795) (lf 6272640672762163413028) (lf 61028331806795) (lf 61028331806795)) (lf 17114783975)) (node (node (lf 112711552835723) (lf 864770297587630096) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816619585683) (lf 139654889193596) (lf 102816619585683) (lf 102816619585683)) (node (lf 761883) (lf 1044936280431722544) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 29139004497941) (lf 113259898847256) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 1071972720797663268) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369543845) (lf 1071986461069115472) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 10478164980977407000588) (lf 927847081589604380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 134149546344456) (lf 117111747289221) (lf 117111747289221)) (lf 1957999) (lf 3539321))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 138550008840236) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 97867541135396) (lf 44535523156041) (lf 44535523156041)) (lf 16980599027)) (node (node (lf 87420906365067) (lf 139647641436176) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 9298023803242437673012) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241755165) (lf 1071953475720052784) (lf 6241755165) (lf 6241755165)) (lf 3178773)) (node (node (lf 954862087049461892) (lf 7084387477402337886232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 1728592) (lf 69823350956091) (lf 69823350956091)) (lf 860263) (lf 3195205)) (node (node (lf 12953313433) (lf 9371720695450234617886) (lf 12953313433) (lf 12953313433)) (node (lf 57729796874309) (lf 8707655913298387664908) (lf 57729796874309) (lf 57729796874309)) (lf 7449747505) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 1135014318682636312) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 7084369466302363254814) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 8560054940210190172174) (lf 13893214411) (lf 13893214411)) (lf 8389566565)) (node (node (lf 5033517067) (lf 954870336271843392) (lf 5033517067) (lf 5033517067)) (node (lf 1062946280693907596) (lf 113261912113206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134154714497220) (lf 8707655927592038826022) (lf 134154714497220) (lf 134154714497220)) (lf 14093884496544902529118)) (node (node (lf 26939175837705) (lf 9372080975723843518480) (lf 26939175837705) (lf 26939175837705)) (node (lf 65425170161703) (lf 7600923351756606799930) (lf 65425170161703) (lf 65425170161703)) (node (lf 1892547) (lf 1062977067757174888) (lf 1892547) (lf 1892547)) (lf 3522847)) (node (node (lf 1253401) (lf 837756396002066460) (lf 1253401) (lf 1253401)) (node (lf 21475369022) (lf 6272631650169745866760) (lf 21475369022) (lf 21475369022)) (lf 16040960235) (lf 3490133))) (node (node (node (lf 9463472261) (lf 810737553727979550) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9371873817837565493278) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 93468420816916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1135041812513849524)) (node (node (lf 42333143965709) (lf 7600743184681767469072) (lf 42333143965709) (lf 42333143965709)) (node (lf 105564995944592) (lf 112163608428616) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023623) (lf 11409162282) (lf 2023623) (lf 2023623)) (lf 3162371)) (node (node (lf 792713258540826760) (lf 837753097467265048) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9076653868811560468630) (lf 1728607) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 134155988795496) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 1269787) (lf 14227767324) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 8560081958509419560968) (lf 1663171) (lf 1663171)) (lf 139104127639725) (lf 3457393))) (node (node (node (lf 9597689991) (lf 12483584058) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 1144016568389681192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 7010510435711887654948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1693418338862825560)) (node (node (lf 112711552835717) (lf 6862963493724590800912) (lf 112711552835717) (lf 112711552835717)) (node (lf 6863008549520194945170) (lf 7822239241346715402292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608356753915930) (lf 104465416306736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195149)) (node (node (lf 46732801187861) (lf 6715425574329711493144) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610987) (lf 14161412144) (lf 138001528610987) (lf 138001528610987)) (lf 6912794663) (lf 3391803)) (node (node (lf 1279072873654419468) (lf 927853678659469340) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670170696942895236) (lf 639588118269378572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773452495) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 17046986878) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 9297996777246626889772) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465169) (lf 104464611000356) (lf 5436465169) (lf 5436465169)) (lf 17114816747)) (node (node (lf 113810124972175) (lf 7600869285471334072336) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573477) (lf 9298113875234985246772) (lf 134702322573477) (lf 134702322573477)) (node (lf 778271) (lf 12349489202) (lf 778271) (lf 778271)) (lf 3408153)) (node (node (lf 2080579607) (lf 7379562404179991855128) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 15973638254) (lf 34638576148511) (lf 34638576148511)) (lf 7047028777) (lf 3408201)) (node (node (lf 1253521) (lf 105563719991326) (lf 1253521) (lf 1253521)) (node (lf 99135754527527676485877828) (lf 1062950676525318156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047094321) (lf 878304191582781456))))))
set_option maxRecDepth 524288 in
private def p25097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a42762c0bf03ad3b0e20f84ec9d8313c43cd4ebf834a389433144c382be13cc3138e4686731f843e64337866e130c19c4ebd8e221ec43f3479b8cda192c24484c90c421e6a75dc6711d73188c3474d799af2079275bc4891d6b188424d4e7189f213443108e709d67192c1bb8e5e9d631c740f24e379c6e0e823cdc49b0f361e7c3f087b10f9a1fbc3f3865f0d3e17b43454eaf9b2e1f32756c5b71b6d39463258e508ebf1f843af47558fda1d52755c7cd0cc53aa673387ca8f471fb43d184b69cf7194c32b852c9c770de471d8e7a9d4f13747304ea58c32198a751c5f50ccd1dc63b987708fe71fcc3c9c7c10f253a860ac86211c9d3a7e03c81a69d3b05640d24e8b89fe0e147454e9b86e60e7a163c2c71ae53a660b684a29d2f13342bd86669d2b123c2764e939abe009a748c15703b139262a582249c5f0704336838303b238bc7244e8b8cda3a2c6b04e8f8fda1fac731471f8ee61c7a3abc7d10ead3a363e887009d1735dc7304e899c76079272ec37b1cba398a71bce370fd50e763b3839c9d0f19fc33e852c9d0b011c0b8801d01cd39a6247867d0c2d1c7638e8e6907413a0e340838d0d693a0624584a29cff0f2c24f4e7d883e113273dc1891ca939e62a285cc9cef122c24f42df828e0b7a73ac1c303b139ce0ec8e318e161bfa6bec1c102fe38c40f240979afa069204ac0950016025a738c1591c8f12247234e6f859e0d92736c6710d1d34061638d009cd70b3c1b44e4989fa1c543f58e489c9713e47254e4f89961224727475b8ee61d6a734c7b10edd399e3f687ea9ccb044c0eb4e6389fa19441bd86a09cc313f432883850d41392e1be8e4a9cbf1a8472ec7eb0fda396e3b3839e9cb30f9c20a4e578fc21f7a72ac4ff06ea07140f24e538fc61e7424d477f8f361f843bf479d8fa21e72728c4fd0cda38cc35087df0fc21fba727c49b034a39363cd87e10dfd392e27e866d1c661f7c3f087170fde39260f284b50d41391e24d879d0fa21c340ec4e4589ba1a3a721c6190d1d39063d8871c9c7f0dc40f2470b8fc21c2a71ec3791aca38ee1cf8e398e2a38de3f687669c6b064432c833a9c6719b43474e3183b21c54717c7ed0e11086e01e821a9c5b0f2c2504e2b89a2069a714c4271b0515c605285d48adf15c42b784c49c4f16ac2f14e0b84220d1c19984c50ae2382a712c7d51c471ec43824e21814a0382383c7070e41387e2a9849d0c8916262a48da10b1138762b685e281d302bc27640e581ca00340744e1b8b4a099a70cc5670b0936fe10a8dbe9c2f154c31e4e158b323832709c5671bb538460828e0f80ce13126dfc147060236fa706c09d04b9382e037823a9c1302ac1344e07876e10d41e44e058e761c823bdc7af0ef5380e0738e01888e13b26ffc3e9082937f602381709bf70a1c1354df987d6009a6fbc3b7092a0f1a6fac37506e628326f9c099022a03226f8c5450b0937be027849d02ed37b62a385849bd7167c2e64de9839e073401346df8fb61b7a35fc6bf00110ade08a82b69bcf07341b44dd58ac23752360c6c1001137962a885cc9bc716b427643e1877611241f047c7876e14fc24a83c88e8f110c27647078fb21d1a369c6d30e0d1b2e273844e8c5718ac0b186cb0f8d37861dd83e09bbf01bc2624ddd856629326edc0690475376611b8239002a146c1364dd788d61312395c7d90e551ede10780510aae08a2397c5610b091b16362872e8d9f143c36787b69bab1acc2f14dd38b9637462d085a309d9373e34e86bc9b9b167c2f142358a5a009c11a852d004e196c0cd833c9b97184431e473d8fb61cf26e1c20f1b92089c28885131b853726005800d0476146c134474d8b4a09a2363c6c70e99371e1dd80510aae0f726e2c3bb00a2155c1ef46fb82c21b2e36586fa8e771f6439d47498b4a173a11ec72d0fb61d22003c20d000e015416583150479370e11d801504d13706211844e8dc71ebc37147798dc21f243bc4dbf8c220b92392c20f00a2155c113453d8f921c9201cc53d007208726dec5af016209aa3d9c6c50f66143a2eac5ab04d117462e885130ba936ee105805b04651bb63768db98fda1c523d2c5610b05043625b87190fa21e92085c10b002a04326dbc4810af635426dac0590ab608ca6d9c0b109d936c605684ec9b5f02ac2d2826c8bd7167c2f54dad8c96199c6d5c3a31b531f3c3e8876a93db15ec2be89ec9b4f1f4c6d2c7c10f0516362bd8a128b171634288858a9b47122c2624ba7849209045d34da1880e13126cfc5ab0bc936762d682689a3f36742ff85fd1a3d367666b85f919b1366e6cc85e08d0b1a14341852c839335c40fa81c9004d36662d485a709d9365e3f0879a9b2b07240594d9389e612646c8c1d71b1f1e746c6c7d10e191e5626286a909d91b4636887949b1708044d04d8987ce361e20f846e9b0b0f9c2394d8387ce11ba6c0c67b0d3517a62d5826c8bcf17a428d85e69aff069c6bec7150fda1bf26bdc4ff038a19cc0f38d798d4235de38e87b10fe935d6262865b0a5935ce0e1835286cf16bc276436586ce13ac1b24d718326071c0fa4d6f8a8e160a6b6c5bd0b8614b26b5c2b5090602fc0934d6589fe07046b245bf8b7e17142964d69858e0c826b3c4d10cc535961bc8d609ac717cc2f78d3a9ac306240f24d5f8146029c2764d5d828e0b8a6adc2070435) (q (ReplayFast.packedGroup 6 0x1f461c18d7a8437150c10d47cf89f238ca3e4c2131bb11f061098e1a8f6b084c6fd47b1841238323d7c53b1c0d1eb61238ba68f57092c6da47a98426372201cc20700711dce0fc8d8a83cf13fc0f3422f841208ba165c20d05950b3610682cc846708241194231841208c212ec20b04b9096e105825a84bf082c12f43c5876e0f121e3c3b7078d0f261db83c8843b081c10e445d89f6117224dc4890935125e24484968d4313f435041e389fe078a0f4c4ff03d11a8e27e86a28d3f13f434f46a789fa1a9a231c4fb08c5118627d846088b713ec22d445f89f6117a10cc20704311ce63b987388ea71dcc3a944df8f62137a25bc7b1096d1c463d887108d871f2436146f98f921be2360c7db0d811dde3ed87768e471f6c391478b8f821e2a379c7c10de51cde3e087368f4f1f443e746cd8fc21b323c3c7e10f0d1df63f687a68ebb1fb43ae47658eca1df2375c7af0dd51b663d786d88d7f1f6435f46e58fb21b92287c7b50a1d137e3d684de8f4f1ea426f46cd8f56137a25bc7a7096d002636680088d871b0c0044f678c963b5633981c51da93d960c481e589fe0792352c4fd0d493d8e3278d6685bf085416f47c780761f1a70ac20b1c2938261098e089bb708446ed4571842615c26d7c2131b5d3d862b68d9e9b3b084c6ce45e9842617a2115c20f045508a6107822887b30eec1ec43df87760f7a30bc48f0c2d0536248814c844b083c1124227841e089a111c20f044508fe108823e84cb084c132423b842208ea11cc211047108de10882368943122c25044a589161292214c3bf08510f6e1dd83da87bb0eec1ee43f3877a0fca136c21304d9099e109826684d7084c1354269842609a2172c21505c90b9e10a82e685c7085417142e1842a0b826aec2151ab93b2e1c48eca9cd3194c7344e138422384a6dec2131b79370e1428dc29ebf01140474f5d87d213127adc41f089d3d662a3863b1eaf14742c24ee9891618cc77444038b02100a7aac3e709893d4e1788c789ea312545b54f4f8b66114a382c6290e093d3615986049e9713e473a4f458c523d2a729c1c11d151e363f387838f621e32382c48909f21c123bfc79f0fcd161e2a585868e0b1a3c0af8e52893f1dfc1ff4403891601f42688f45096a12c40d387030e0a1f043d887830faa100c33483c10c32127a332ceaf0cc93ad626884f91d693d2e27c8f0e9e93193c3314f479ce60682770c17f1dc13d1624584d10b023d0c33384b30fa61f543e087b10f061c1420181a10782053c2504f4389a201f42c08f41834e3cfe71286669e7b107c2254f3b8c9619b427c86230fbe1a3a74ec7cd0cbd392627f817f03c91c5627981591ce91c061078e4885731adc53782b9148a1c543804a83829e0682380ca6d1d662524158857d09a20e943b587d10f9e1c043338669096a186474e81a515062a060a78e808e2b29bc38a81c3148a3acc158857d03f227dc4f9c3751d1212a478f471594de0ae45228a81056213f40ff82c311be33441d2876703f206ec3f689f319c62ef438a81c106fa046c0f34f398cf219dc2964f3789d61a6a3c0c7d10f011c4e3b987129e6b13cc0ac81a11c6239d2759c4fd0ce63aca799c6670f961fae3f684fd0fd61a823a5c7c90e953cc674681a09e5f19cc27e83810ca21a82796c67307020b1a795c64f0ccd3ca606d80268933122424c4eff817e076a15cc2b914de070452286b71dfe29e2793c49f1cfe0f442e74f2582ae3c8e77c83a49dff0df41588eb109523bfa790c15709e6189c7274eb189fe3ac278fc4ff07461d9c3b587ed0fa21c543e781e51e3b12d43334f1b8e161da278cc2b11dfd3c5e1f284049d8b13dc7624f158c0e1f3c3e887bc9c8f13cc7234f13841e0c32788c69908a53c3e0af8e469e1b0bbc0ec46c980121ebc3644e35871638d2785c6371d313c261b281cf0bab084c2ea4f078a8a14b2782c17f03493c0e15883a49e0318cc2964e3f89fe38fa77ec1cf1ddf108c2764e3f8c8e12d471f833a9ddb02d409f4eeb80ee069a6b0c14f03b12ed627f83851ac12ea66d2870285730ae44f84b5d8cce176c77587d28f3f1ec43cf46f58ee61bd2539cbd9175209145da478f8fda1e3a538c5610bc10ae60fc81cb1dfa19ec5378a4503f63bbc735834d1dda0ae446e8b5d09da335423f848314e6107c5384e6b8cf639aa77fc57d1b593bbe1a58a451dda0ae466986b71ddd3bf65228a6f03f219ec1c4834b03f607cc77682b918463bb45ae8cd511ba045c08d8bef1776357c3a6c03f01c106a6109874c834306a425481a09df7137426a81d89df3069477bce8d0ed53bd624484c902be189c279849a9cff122c73f4ef3817e11ec0934e2d891638b2778c77107493bbe535837b14f13bb615788dc9dd718143dfc7c10f7d38d61678e349dd30f4424f4ee78afa199a251c48b0c6e128a772c4cb1d393b8e6688bc5049a31e2770c6710c963b5276fc15903b13a2627f8e889c6b0d0c71a4e9989163a623efc66306730ce43ef4e3986ea05fc1cf8e391ca93b761cf8ebb1db7395c3b44e9189f2055c7488ed99c62069276bc6731dab0e0c6bcc4fd1af13b4e0ab86231d7f134475f4d8d89ee02fc3808d8d03ad3b4626884f909120564310849b1d9f3abc3314e5f89fa397a75ac48902b23ad2766c16f02d2009a765c1991d93072c0fa4ec78386) (ReplayFast.packedGroup 6 0x9a83ac0a501c541ce02684a4941b193c5065071809a0144250506f8a3e14942f2506d8a32004429581710c7a3a02835c5130bc941963d38e8d20c927d673f8e2d0c32053c4fa506989a20692814c4d12051419626890651ec5419e26c845aa0cb3e240d25061a0be18446ae906093eb193c4fa50638a9a18f2752ce771d4a3a02830c63d0aa6128282fce8120bb39dc0a38ea5809e05c204bc64f09a23f9c0e28719012e1e9c0a78ea4a05b0e148168bb49d53198c754869ea0b715bc11f41979ae2065c0fa81c909d20fbc23741978982065c2378427004d4166023804b0941415e0508108a0ab139c225505387de03f42374f71838e3dc2828c66306721a4a004c0bb00113b6676c8ec6a09f00fc071504d8c323afa7d3c4c91f4d3cb62ed86a48327065c0c949499e5a1d7c3f78f2e896f12dc33342f392920bca825c63f18a13d960e08e4890a716dc338869082b7056c42944df89be1f9a04bc189012e3d92824c67f0d69411e29e86e09b5f0a646d782a2a08341048249047196d4126138827d17d9411e13b8bf0a08331ac8208c64a08b09c413f8cc2a08709e4673504184e62f920cec143033940fe28e8640a07b0134819c55504553e7e0bf80971c913df62b2856309893b5e0c181a49d572c5c5208385167939961e184989c671dfc7194e4d8c4e24024bac64b0c9e25d2542c4d10f4e3a3433384b5034929fe006826890a713c44294a7b851e06a24fbc2630a591d6e3ad87f693eb060c75f49498ea61f5a4a3c6270c46264a4a2c1c309f2076a496d033081d23860ab81a482f301dc0d0417582f2003c0ba4853830618a472748518c421a3a3cdc79b14e91f0e7b48e570e2d1e6e53786bb128629bc4d581fd040605643e184fd0f363b044fa479b89fa056449684f3040607040bf879b0c96214442988e11f3e3b5c4718a7b14fe18641a082cf070e0cdc1b2830d061e01346e18173002e12440a281950ade0da4342854b148a023c2be82b300ee2efa471c17f0382132c0ac84f31c9a126c3cc87a11b721c4c73281e28f8729bc3e186b913ed1f0e53786b9150a1f0c471492d8d7607f47558945125a07044a38e8b0d722522793ce570d1d3aae0ac81fd040640f47938eab13e93c9e53b87c382fe07047be8eb51e4e044c3e1503d9d5623822ecc6c90bb1002605f80b7078a1d94004503b8092038281cc0ab004d01ce3678073001140de0ac8eaa8bb317642874de58b4a379281acfbd08c140ce0228de0a0630efc276502f8aaa18ea816cd770d4940ae3108f7ea05301e42bd8e24a04f16bc13450258b5e02c413447598eb21d5c7208ea78fe23a9a811c1cb1cd54086024822aa03f192c331501d8a9a406e2cf852ca033143c3bd83c4a02f0b3c80ac68106d1404e336864b0d16197c808c5ed0d3d403e2be86689fcb03b47f2845ea01b03b40f14fd5838a3f524d7c5b7135d1ca63b287288bbb177c2ee852ca017153c1ee4bb583822ed2804c3f3098919963328496a00f18a40af8c50896f12dc3ea50058e1236e43c78fe99fd2078a779cef30be210f26b7c5471ade400e28e863ca003183c31e4fff814203827fec6810d693fee25f84149ff315946b74ff787ce11b27bbc70b1cae3dda7fac4d908793b863d387811dc13fce20d877c9fe313a42274fef80d208fa7e7cfcf0d35164e2c9877c9fdb0b6430b4feb8aae37827f4c4b308b93f9e1bf81c51ec93f9626d81e29fc7167c2e74fe187823f7e30c8e769fbb02fc7d64fdb83063b927ecc4e70d353f5e07687d09d9f3b3c24d4fd5870639227e9c04b07b93f4622d87f30d3d3936726849a9f230f040a784a088033e442004fcf89ce11427e6c0b508a13f2e32c838f0d693f2607581f49d4b3a947404fc7887a3f163c5870e9f8719b47dac64b1f693f060488fbf802e05c27dec7930e353eee79c84ec9f7306947dbc4b50cc53ed62ed869e9f67011401f84529f630f042254faf8896012c1ef4fad89ee1c2c3c381d71f57136c21c4fa9808e03827d3cef50c4e3b3a168c65505a2185a7d2c4d90d3d3e8e26e86a09f4336e47338ea79d4e2ed27cfc62702b63afa7cec7ef1cae3da279dc4d11e753e6e3368f998c961a7a712cf851c4a3caa7cbc01d02e13e5628e863a9f2702ac2ea4f7f9f0a38947b14e61870a3dfc7304f918966069a7c7c6731f1b192c3504f8b8782114a7c4c619150111a66cc846908513e1e211844c9f0b060c0d343db808a0f6a7c1c54d0b993e0621084ec9b17066c6c54f7f8fea39040f447c38f861e62788ce7f07963c427bec4f902b2364475a4f7b82fe07040f147c39b72078a24fc4ef0786127c24c46d188b6180436887c28327064c0134f798c9619b43504f779df61a3a7bac55307b93dce75784968c8b107c236463f8c8a145431f4eab89961884278849b1c9e365c25a8eaa9ee3064c0a64f6f8ada08fa7b6cd990bc93dae364850e9e3b3a343d384d11e3a3b927b4c4f91cd93c9e26881591d6a393672681a29dc33b8432f4f0f80a2155c1154ee189620ffa717c41b08b5386e16783369c1b39dc740816f07b9381e02783dc9bf70f9c2074dd980be01942374dc9808201142504db58336364e03284c49b1706540134d7d886e116c3c787849af7122c7934ba789e63c3a3f6c4f91c5d1f8627f8d7c800f084400347db8912364a3ecc1c51dc1))) (q (q (ReplayFast.packedGroup 6 0x149c2e75173846e08e4036856ea2e33a047ba84a0a2df08ec036833aa2db362c2624d1d8be234728b5c0b104d945a61f58da28883083c1098298887710ec26984409c4b01dc2be8e24a247448c3f24eb7828e0da2691c4c91d6d346e2a291611be1336666c8d230bee346a8b3c54f0b46172a8b2c5510451458e2d285caa2c3146c2e5515f8a26148c31e5151a2a2418a8aec17f0c963afa8adc05f011d45662bd8978a2af0a5c2e851558a26148c31d515382fe403214ac2950ba1454628a85230b9508ae2a8822aa29f09841b5514d8832360a8a5c55504513a9e38c8ea6a293193c3d387571ec60c848a3c619058a0c3a76ac64b1da945161f38da2a287087c1514f8f87063e3a8a0c5550c7944fe2a6913da15241242e5513b8d0236cc1b55139856a23d289bc3390cc144d63df876c9dab05fc76a5133873e3a243b484dd1cae3ae276dcedb074144c6005800d02091fae1be87eb095236b24f9c1c513e53e3615882ab1489396e1be8e5b1b72399c7c64ff58d2213547fa512f8cb60fb46d147eb8c960df41d18eb10ece13743f5512d8c4644ae2db868c9f1b0df47c684dd1c9144a61bb8e379c6e39a286bc4d10ccd3d062688f40966b193c3258b0e95ef2bdc311862115e92bde57b8627166934a66948cc306a2340a867c26b0a2608aa06cc3bd091a1312069c0d301b2009a7b9c4c91ee52d76169814d83160532419cce119d61254620482b891213bc3664829906620d40134083905620a401340818c962d72000c0810002020a330c661094e19a27b9cf730cd11b462db857b0902106c1f286d0a1371dfc24b4da78cd2369c1ff49418afa15ec4a0500f8422433a68fc21121ad237e68f909a918f231c46f485389ea214a77fc4f71dfd23860c188e09dd713447754f7f89a23dfa730c4d1201d38962688e24898f0624730449f898e127a855c2732155449e2a3872ea08709c482150178716405a795c4d11e553e162688f849c97070472551258ac237c20d6c06103590406213810098b3029462c50238086088a10dc3892045081e103821a8f5f00dc3d74ec189fa3b0281ec309207939a633983771f190b5616a8e689d4313e4750511f8992447a88ec5db20ce1a8a3b1c3530ec61d7c72087ef22391c7638e81e6a2471efc303446588ca1792890cdb909fe19c472a81c5095e1df2234c4ed015a11a26bec41b1af9447e7a284dd0e0935460e58c9c996b09a41b54bd9877e14941de851f17b1318e1dd83bf08952e761dd83bd0a3e145c2c2840e94e72e74539824b04a2318a637c3bb0a52145c2508e7702da18f2343c68709d931866a88cf30be2354a5ecc5e308d911d62f18474976715ec40c48818bb622025cecbd9196a090c64947ad973a31bc3d68c61049a2eca84ad095197d44760e2911b87061a840f2c4b503c90d761ae84eca23312341de91178cb2445a64ec67b09d931be5ce8bbf18de090c64e51178322131288ac19906791ed613f82790506334465c8bfb014a1ed2889c0f9084e11ba349c5610b4e14b2346c68d09aa1a4a04bc37f012d0f86025854f07c14446005800d021d21e643c887b0a59443e17e8368a21b0994133800d2209442e134836ca2130854109836c94f7029453d45b18b6214b23d5c2090f551c1e38382cca20f0044073508980924222882c513044d440e0528264a203152c87fc049044d43f630482cca1f7093c13e8a44a1cb00d487250f98ace0cb411c50f7838a392287ac54b21e7010c11350f1859e0e62877c07f21db1b6439350eb8a36173a874c5671be1439e01a809921cb411c10e423f8ace08fa871c38316053816702821ca1c3018c11f45958b2a097286fc3af07313d060bf8f40a1bb15b411c50db8bb626f286cc37d070a2a6286bc567219d4356031823aa1a7018c11b50d180c6159c11d5047a08e0322867c23b003614b2866caa713fe0e0c55e50cb80b242ea864c063218f15b411d50c58222042a861c59904b9430608880e2a17f016c85d50bd80b608ca85dc55d046542e62e0852ca16f016c2ad8232a16b02ac2f450b38ada376a858c24f04a22eea0d6c1ad033942be186849d0615032e01b83c50ef2032a856c06f00d211ba3b2c07f0db71d9436d50ab81360972854c59f0b9504060808d94a14f10342a4804507bd42960a280a9004d428e266857b1dc142865f88c6b0506339a84fc26704da0294151509d808a152420683dca137346c66a85fb1a313aa62d28551051a173a62cc28b0092039a418c57b10612eb63258ea897430fd42c14b9d9742093c124825317392e865d08251048a2eb25d0cc59174142666608c8504e2339284bcc85181209f46725095990609dc60350938626051c1735083a126420c5f6827917c9420e13d9082a127302c643827719854246006801d02e5423e005801702e529f6122824918d526b60f680a90209237e46f89ad017e29f2846c019003639ea845c043211315441134c6d848a09246365087817e04aa4e8c5550449231e46380c7017a243a17ac62705e9231e46380c113a142166418c0704fa338a841c28318c9420602482228ea7357c7d442f59dea057c3d0875305e941fe2d5826698b3092c62c507d9abe416407044c38992130a7f7c5510449077627b80c703b9077e2b68fee83ab075426b81dea0f7158c32e50798d3a25d283bc1030202) (ReplayFast.packedGroup 6 0x118c3f986a68f2f106c23d80ed09ee02fc0e081e30f2e1c5c38d87870de63bca93fc3fb078949f6146822aa4f7057c5f1437986f206240e08eb0a04f3b2c24584ed015a409c1b54e098b4a3822817d02f061d45be19b851d0caa45ba93cc19b0675486e0ac87e0a2d707141ba81e69fcb1e3c6dc8fe4a2cf0ecc1a44fed8caa3fb288dc44322cd16be2d7916aa0fb122c83e506d804641b27dcc4d11f7140ae264902a9dc313347704d4ba43611326a4c1c51cce36e4339911a9a8f352c6a485ed1a8d49de2b68e26a4df0624937479781da1e5c22f4f279e4e1da2936c2a524d907966dc8e670d461a9426e81e48c8715543214e5d8cda39725f2c28117c949d631491f2a4e716942e64c29a07a45ec34d4bdf97be047c614511d8d4a12c488e527187da11ba937c6511af149b6038813ea4d705ec0de40b3884602ca91cd2390c5e14b431a9238a0631234818502fa05e0c2a934c56b0bc9499e6a18cc704ea33aa932c48f0c81498e20f8470a4c3172434d525f88a6113c24e8fd8a4bb05fc834525b86ea135a916c375245948a62dc869092bf257c91484d6a4b30aa41578a44a4af0f5c250504d829e41327f2c0ed1fc945fe156917e9fcb3f942598460a4ab0ab43034bbf80f62efa929c41f1fed3a5629686851d293fa620d80ed1fd13abe3138ef51d5e1982749c4bd031e3a4a928c3ed0989493e7be8584a49b013c20846018aea1802925c0b503a93c860bf8f20a493004401181709e7f13442be8f3f1dc9491e8328ea6a48b357c073482b8c32407a217c42f1055490e2a78de0a483397c917d22f073d48fe542876a9e1319647844f338c963cca91ec0dd247717247ad523985a235b434d52379c7a2c125aec16516b948d60b583d2a46735847405231842a084419f522f8ed21c2c77d522d86f22a5a3f5c2b10afa1faa915c62d1fd9432e12390caa4530de44a65227842a084c1b252258c6e1a6a911ce391551488632c838b1ffa0cfc7b0836e9e2f153c2a68e7697532ea478b521f808e05ca3cbc7970e3e078a8f7c38b23dd48767188f049e130e2c80b82cf1e123ff290dc54f0b99486675e86908a37146c2e652179cf6131290ac5270b99484e1eb844c9aff05fc6bf81e2a4230f2c2264e0f80d6383a907c63105a1127e240849ea41b017c0134339899213c43108f49067239b2905c3a11e36076a904c17f031225ca5aec1cd16b9481e27b80c703b5441602480a50516441413446cd8d9a079a902c4f12407188473652018c323eda37dc1410df547fe3188616a3fb09841b642cd859a141410e46fb8df61d3a8fdc69d239d38fe6dc8e3e9e9f02d47a751f99dee0e928fbc0bd03b547961ba91e4a3eb0aac1d251f38b721a328f8c37913653fd682c80e29fc310dc7f0868a87a70f4c6e4905920e2014a7e2c5b709f202fc24181db0e1e1c4c3c587e91fe910e620d8fc5087147be167901706ca084c6f44d2389e2348a8f6c3cb23d713bc0428410a3d336ac33051e789e239b2531c57d0af6298a8f2c6711db61a3a8f1c2b501da1c728f0c3751511477e6c58eef9bd23bba8eec3d51ced400631f84e720020f542a6844aa3b71dac3d38660a3b30de45514ef1a3660ac44c5cef10fad22fe3b887a0917722ec23f8485131522ee45d847d117d44ce34683a50bf6198226bc623073e1dac3d38fb72266135c7444fb789523eda732c669056a399270bc4a11c2e3a028ebcebd03b54016076841b200a076a8eac2b5116d474e80191d1a2be17928e6c4f72399473e1cd86bc8cd315ec26687a70cd212c474b51cd817e076c3858769235d2e9e2648627174d3f1e05f8fc71dfd472e7399068a26b26c40ac894a8c0744d430151c98cda397a5d3c1c1174d471e3138a92a38b0dd41cf51c3855e0e8a3e2c37506f22b6237ac6f50f89438e1c290e2a383063c8b44f5d8cb63d728dfcdc9037946f632c838b1ff927ce158857d13e546ee0c886590686368c20481bca37318d4317852ca34f0f9c496840f0aa6469c34d4665899219928dbc1c506ea1c728dac7a7236715f433051b19b56198a214c5af085146be15a83a4a35b042c618509ba1361a328d5cfe1087d0ca619484c4a353188c3108a909ccb1dac1d24df987ce1042277c3bd1bf1127e277857b1cca127c6cb84b10f9a3a5a89ad135074924b61f3892d1cb1469e2a78545081d46966c591771ea919a63d387810cd23f841ff51a38ed60e8a7d1c5751cb11bb6268864b06fa3e8a366c6ed024d12ae25586cca3431b3438b519f81d6360a8cecae51ece2be28cdc5450b051eae3b583218f4e3a343ab8f2b1ec641a47158321064618240a082cd047a1eaa878c36d21e20daa3aac6330b8a1a6a0d2c64f09a21d9c3b587550f4e3a341908f6305de06928ccc5190a5618f28cbc07d034d4656024914aa0071444801519398f233fc1758c44a2c3145c294863c8cbb14448b040d98a3e14a432e80d88d0f14a429283bf0d0d464628b851f0b05463e7be8582a31b147c11d44758a3e0ef429283bf08e9462e28c85210b093b3e2648ecea31302848c3c05f02093fae0288feaa30b192c33983831e65460e289851b0b094606181804d045145fe2dd8606a2fb1d641c283209f47198c3e58db91cce3e8c7244f4180ee3d028bdc04d0455424e849830ca2f3051c17251778cb619542df51758a32)) (q (ReplayFast.packedGroup 6 0xb42920c64b24811d6e3ad8d69830635a27e6c5b31f991d660bf9246864706243ac83229fa311fc7e8511d9cce1e3c2ed847f223949a60e08e889fa30df40f344ab8cda192c23c841b1f86176c2558fd0a4b3137c42944ab89561fba0f3c5db03d203b40f34ec182b23b0281ac3e50bb603b481a900ca35307048d48ec4a06741c48194ef38c32238a718c15709ee0764718925c9dbf13cc76f4ddf9bbe3bca8b8c011249245c2832cbb520ca1c5a1b3c36706dd0c063088300834738c40d14fc180823f0290dce311dc93d360188f4ca1fb32a41278c96a0cb1c2c77f4c5f849e317a196c32d21b906be0d784c49e8b07047a2500589e6486a7e9c4f7200934061b98d009d2307040bf8e909d3f07047cf4df783c203ca45ec5491fa50276105809d00ae1afa459c03b1bed1fde00a80e08f57050487e4793808a402a060c7930182031c4594793917a02f4492472984de174238fc26f01c902461fa80908c57125401d81410c120bbc31541a5834a1eaa202c4051d3d06960c181a48e37060c83241e98e3e1fdc38d879301da176c0f442078a860f1c03ac729040d01ce03a8072a497053c925507380a241ca927c19309891a8677d86a085a319dc168449982b21262908c6c30dd203ca3c6c78d0d2146ae38787130f161fa4348868d09b246aa8f6c15723da0754386870b1d1a1da40d08125074947b609181211def0e9477b81a0a3471f343ea87d70e16388c3b8815703aa468c0d051c782de0f4a6aec62d0cf635741b441d789e605640eb4129855e04a2802c1c1017e11ec80251a99fd21c228d1c11f07493f260bd8fc8a08b3a348d15043a08613a47169211253e051423180d523da3b32821c4e9079e036c2264fcf8b923f3a813c6b71cb2179a7c6c54b249d084610a8211066d3d3629a927e9e83072c340838d06d536ee395873b1b7614243d84ed18c961a92749c5450b9539361e5844a9b43410414c8a6e993736f42d280e904d531b62be8f4c950711fc04040e38146038a53cc21504260dba153cf8d14de0a9c15688d694eb02b40844a6d8c46189c5204a6ba45a27ec1b989fc94d331b464d451b8a22146a4f8d1551f050ae615c88f2935746a48e38ad286ff2a9c4ff837f153123762628d9924d1213e0c58e928573188472640bb81760ae44a1484d890a15ec67942b9857229e435b89ab03f227c40e0820114de07fc46e8a7709f20afc15a83a50ed21c2c0ed8cd119c606ec0908bbc8bb30df40e0866d1cbe12d474442b9840229bc0fc89f106fa192c15c91c914ed0ae610082b9135502ee427884d09a226ac6d089f103fa07ec53788dd14d629e43258a6902ae0ad479283a5030205f43b387690ed6399c38587a7150a3bec0ea8d670aee15e434f80b7017618742ec4a6b9b4227c40fe8a6f03f623744d586b714ee0ad41d287691b2e3ad453a928514da072c340838d204e4a22534ca691b4227c40fe8a6f03f623743258eb3150629ac0c1837b06421dac721c2b507452a0e6d089f103fa29bc4d58eb314da192c0fd88dd043629dc768866d09f229d4522925900ee0e943b4876b1cae3a345418e429b43368453c864b1cb629bc10188dd148a3c262be8f409b4326ac0e0817f09a21ae435b8a6f14ee38e471e8e9114da29ac7848a689ac7158c6d0858a9a47348c6b18d330bda34d2691cd371a7a17e46a04c6598ca41148218cb698cb31ac643827518c91dfe3108f690efe348a7a9cf5318890bb663c82ed19fd3d4e7a98d12a57f021c045914f804e37a48a74fe588fe3f9295ec1b30989382e705917288c3176c2308fc289631e3c7338e2f09621a7a914c4f924511d8e33981c507061d8a6b9c6711ae53e067c0852ca57719441bd9240a57301bc11d4ed982ae3b6295bc37d03ca0e7295ac0a520754ace6e49170a563035c06f8026a033117c32c90b3067d1c1e1db90188a07140c285870704394abe35985e68b63123424784e109c616c2956c26f0b9d0b3639f853d0e960b32705c3311c150aee13782ba9a0b152c70c403984f200e2645c28d21e9310e6218c3b19160bbc63b4c439a0a310c1768c509a0b0bc41758d04a5570054006808e82c305040b052a98c120b2a876c03121da01fa953c09d1c2a03d43758742a54b066422f84eb03e93a7e2678e9ea54713bc013808708214a8602f90569fd31e3c6dc81c11fd110e627b8e811cee053c1e0843903a94a7e04683cb1c5a48d4208816709de03547c3517d8ca245f2180c3011ab94a7615982b111d54a6e00b801d021143b687682068cf30a6c34d8d810cf209b2721ce431d011b6e36d83c4a2cb459414f8222a533192c3278ae2a52f010c94ac54b04514a4e248848b02ed1fce1e18cf088c31fcc230529180ae00ac089807ea51f06ec047528d9d9a3a02945cef502be1e8438981d49f4b00340844be59f4a2f92202c4a909661012944ca6b03064a243d38e8d1ec641a47ed8619029e3a0453a528994de1dac1d282b1148916b62d6826aa50f38d4102528589f21c2c72b8f4b1f1239b2941c7090fba4a067a58f891ed117562ea801504754286182914aa01331a463d824918b53e967d290a104fa302a7d2c28304fe2fc25f2cc8717ca4282779c56f20110c8e32883228d4f16b41334463828a05c222fc6590d6907a6230845f09623e920f3c1e903ce12cc25a84db09ba) (ReplayFast.packedGroup 6 0x204602190a090170a448804809852e4222214c0b1085108d60c191488423084411a4009876e0022403c4d11f3d20163409220893f132424f47ff890645fa3fec18922f91fee0b691ba8ff3073c89d47f58caa48aa3f2c37d21c50f2601e83c88f871f0c7f347df89ee1f7c26d84d924323bfa3efc4f7017e10f47e3878b09ba1f943484715838247da368c03f1ffd1a1e3418fec8bc3013418182228bb30ebc1c945298a522ebc64b8253195114a6294824704922f1a294cbbb0496335a292c5290a4a4022294d0fd18b51496120824519ad140611282230a26003413544619ab6140485e43f387ea0fca19cc5151ead020e4e6897115be459c012c17502ae3112009c0130a4a14a428f851710f2009419c8868804b020c009882706720094437880b03c238f423086870bc217644314687902240dc44645e18a52145c31d8205237a2e7406c85d7103640dc45286d11155118604188271c7a13e401281c110160eec2508e77029e18640ec8e4b0e1a1e9c7468fb9102241bc410402590de020c00988270672202c0f085290042145c00d8c6f0c7607fc08380251142227c401862101da11fc61c402583fe31bc01288f3100e2e9c3108e3d0ff6392c3fe8e35101100962308e3d0a52145c637863b08fe2e748c8802522321af2012c88d111618840124461891a0ef47e882b511620de488b888e8673080c04181e110de1494010851f0036041c35c85e10ff203b423f882883d303b423081e90966403206cc5250a2e1a1a012c57b1aa9004e35b886f0106202c19c85250a3e178406c85db1072004c0128b9d232222a423e857b0e2a07fc92c882102e622bc0ac8c528e2b020c0f0886f0042006c0838715101103663ef80d9173a22a23efc64b06fa3f4479687f51c82210406c81bf1c922e7440c81ff10090ce635d886f0a4a147c35b88a30bc2176c06c8b9d113503661fa847d0af646446a94083915a0ce40418813105a1f7c92c889302b2004c012817310de20f406c88970a4a147c2f085db03f6315423f87fe8fbf020c19c886f107a22b406c8897105a204c44a87df1d82224a3efc339010621bc41e88ad01b2225c416881309a20eec73b86190fbd03664168813077607ec3ff86b7112a40dc44984a11cee21d41838830810720f4010801b01062eb4765408390de20f4456808301b1205e25083071ced020e0bd81cb108207ec40b80830d024b02041c083103e2044410897506f64722041c3bb105e020c4318891094239dc327904c810713441dd8013004a008400d8e5d010640dc3ef8fdf111920be40388371161205e0fe81cb10820eec40b88a1111220bc3278ea1113e12848268e7681b320f4010801b01b20e347648bad83f60422456c1f910791e463c887f120cd229e73b83090941220617e82ff094921d61dd8013004a05c48b084a490c722bc4588839206e208241ac6210d191f7e32587df0f9d1a1e63188350d0d21061df848d1939079e23f81e6906f0e744474829910230da405c33910c51a1e1dd83bf089904a603b8128895719cc7da433986720d3c00980250042006c4058201095620a492c86b9091a0094010868689570ce440584ab106e1aec4564837906e0ce4100834f091a009401092590d0f1a1c0fe81d0895721bc40584ab106f1ae419c44ab8ce2070c1dd84ab094239dc40ec14f0c32208a255c4f909f622bc7e184ab0fde2074455480b867221bc42088370ce2188443a880b1ed21f747338fb50d72208243ac8370c4219c4264833910de1dfc35c88390bb62eb241bc013092600944208173067221bc41b8875103e05645ce9191114e15ec23e8c5290eb1aec19c48378d7620da424c5250a52147c28b88789083080419c483581ba173240ec4f907760efc3858e5703b63f34348481b8776206c40c881f103a11dc31083c31a9d0ce65ce8338906311fc685482389f23d2c38987e91cd91c560768c3486734644434886f0776004c012882306721c542508e7702e20c1c4188e391a1611fc23e880503f62102418cbb31a191c5635b91910a52145c31d88310e2a20645d9881d103e11f442447158e2a15ec453903711491c5641a88ad0e2a3c743864835a06e21d2418c831106e20d4310913723cd49661dd8013004a128473b863702e10ce629485170d6e31bc31d83389c6f19c427d841b24b10ce61de848d222e1adc71b88a711160ce44524e3788fa15ec71b884910e938de35b887a909318846aa482390d221bc71b8eb3104621241ba8e3923c620840ff88089c6f21a4292851f0bc2464443792c903f638da964c8a90af621bc23e91911a6538de2ed8e3708fa15ec6a94e3786ee201415a8e368eff05643bf52c7894240f473b52a5871e4a9274ec68f1cae3a728a9c1c522a50bb61768d12904707140e188228d4719cc2ed86a2a58b18647dc52c3838239cc78252c1839640c2837d06f23794a7e27184c49d231344748521da43a0752299c53307f622ca944c28521e549fe77f8ac89f4b002c7d24f9d9f3a24f403c8a4e9f3b01dc03d89529ef33de43108f9ca48f08242ae86cea23b2e941238c5c8eb70e04328875b1e5d0e7615a837b223a0e720d2c1830c9e0dec89481a507453bde0ab8ef69b6b36d46e4808ea0cf0f9423e85db20ce3e62202c0790af6121474b87d30faa369471184048c5f055c92042d18c5e)))) (q (q (ReplayFast.packedGroup 6 0x3d6a10ec5b72246214a10cc433106e2e2a02ac3430379001e003805511422dfa01cc48f09161412003c48d05d2097c01c8503043a0adc10c87210e5601540038b5b090e122c2ba822f0ace143c34c8313062214245b88b7f167e2d6485d8231063e0c7452a805d099212da284c48f09221422287c54509c6123c24884bb086a0c4c18885070d6a14261ac832505cd141e1d986bc886b123c245863a859b10d45b942b780722d4a10ec21d00730adc02a800716b612e425d803904de0b34283403984be001c5ad8a45051a0adc01c450785022df2282c6990c750b362a882cd044e1ea42b942b7856e123602a8b7d0be22dfa15bc00716b63aa421587ab059a159c645825f00aa122c34c8b5916822d445bf8b83023e00ac86580590e5a1ccc3bb86d90f8e141212fc00716b60adc123848d04be0a34283425f84be0ada246c2b70482015424682b70412015405a8b5116de2df45bf82f7060a16442ae82ef16da2e0c5b986090a7212541db850f0ef61eba283d08b16810ade15b8b58891b2d5c2f88b54845f084c247848d045d0ade15b85070ace2d4c1278b788a0f0adc86a8b53049a2d0215bc2b721aa2d0422d800716b60adc1668b5104a600cc05a8b7d17062dbc5bc82f71c260bbc5b68b4b16e608340a0809900ae0edc24a86bf0eea1eba22dc30516dd0bbe270848b089e3faa166c213091e12342d285510a590ade2b382b704a62de215bcb410a22001c5ad8043044e0a345be800716b6010c24684910426018c01380ab1696159c5bc800716b614440218227091a12441098063004e09843e4826f0ab22d4402a8b6f0a620c5401982e909160bdc182834316fe2db45c18591041a050430492a90e9e1d4437186cf1be621844068f3510e508be2d28f0680ab01540038b5b04260a9405a822f1f260a8c4448b790bfe2dda11ec32721b908be02a8503047a0b345a9826f0bae0ba412082190e421c9c391872b0dca1b8c3a28b4b0132045402d90bd1be6033415b822f01e603d42af8d65083611e47de845a859b08f402a800716b60a9405a821316de2d64151856d059a0c441938238847b001c5ad823d16b215b42ea423d80aa140c5b7823d04bf09045a9423d85d22d4c5a5805b022a026413e82190e421c9c1d9872b0dca1b8c537822f01e638f46f94055800e2d6c2d5821304be2dbc17b8305047a0cb45b68b8316a22de45ac820d028200cc124855b00aa2d2c04c805b217a1cb442586c080ab00cc10985ab04be2de4246848b092202ac7c990b5043e0d3c01382ef00aa017c3a78b410ef61b6408f85330a0b01fc4498b72847b2dbc18282f7000e2d6c10985ab04be0ba427284e306d242d42828b6d17062d445bc8b71169608f45ac45058b56084c247848d0ada14b4110907e847b050418b8249216e08f4954425f891e12342b0854b0a59087613e8b5280732df42fd8b78800f001c01c8b6f05ee2d4a01cc00704be14145a88035042e0854139809b04b202d417484e316de0bec28388890d3629dc2ca85090dc214f401c821d0a822e322cac2a5056a0ecc6d04509819a16dc5be4507a1f62de2282c21704b20a9405a82988a0700d40198b4c886710c42194007800e2db212fcb51000e09cc04d82e900662db45b782f705f62dfc5a98b8321861504702423f83e61422003cb51000e00d4139809b04160ba40a0825f21861cfc3a1853d0e96086410e824f0482141428382cb0d920c5402a8b59047e2de212fc00704be140a284c1310409140e1398503042e096415280b505322912281c24116b10b36247848d203908c62ae8230800f09cc04d82cd16a6097c2cc90c30e7e1d0c5b786e304e6026c10582e909160c145a88b83006605040038b731fd610ac066812316ed001e304874b076e14fc36487b30ab2001a12fc25f06a22dbc5b8832d16fd0e9e286825c859b2d4c12f8351069e09cc04d82e916de0c145a88b5916e22e0c0a083a7059a0c5495486c70e621d042ca90c321562df45bf8509224a08c41248b78859b2d645b8827301360b34861873f0e861b1437590cb1682010c0dd889716960e4408a805b1bed0b365bf8b710d66176212fc2730136097c5a98b6f060a2d444518b8284bf09cc04d82e9006a097c0a08b5084bf140c166825e91470bbc363874104b522862fa8b78913f044444dc3b50581225e098915a912b12e420a489387ea3712448c0452485223e1fa809491131584444488d8a921042445c34f05dd2226247848d0a8a406a43dc59f0bc921e6847823a90df015c08c807e90db00fc246849101424832435c1b502e521a62458491243d218e22c90bf0e661bac07a484199ce2fc413d8cb6907b09bc15f483984420c3241bc435170d20c628885130bc510ce2198b88905f006c010810488cf12e423384ec905b1384236482980f62f3a1d5c5470c810d7e1d5813505810d761af835c904f051c0b9451f8396405228bc0130a2e21b41dd83bf089a0ef42368d871026123400d812f135a1aac276451790261adc43d85b70856004c1de83bf08da147c28b90a910da2e742c18db710d520861fd83c686ff29ac1bf462b89a23b5a103c53f0c5500f601e82068933132c24c4543827a4a3a1e4c54307911eae1468de485df0bbc3d5481f8b3e39e240dc12d2311206629f88b28feb1a0c3fa447588ea004a409cbd90025) (q (ReplayFast.packedGroup 6 0x1c9e24584ec82ef0044011817683bb057c77a8d8f03b910ee6c88ef4878712041e1843a8e4344d454847179e1e40cc73b414b82960742382c00f0296380a37dc01d001e0382375cd490e111ba60da804102e11b962aa90208dc712f425d833a8db302f494546cf82ae134490e46c7854a049408c8bde8d8b14447ca467f860a2742314ce1b237a0b3c2b686288cdf179c418892c8cd719ec930445189d207346f784508c5308e411d865924f1176666b824d18f512de24185b7096d17560ac8d8d1dc9164e33785930d21166673f8e2d0c32053c29c4595829e49aa2c8c1fb11d1157e27c91ca86df1a041b7455b817e1c443c18fab1dfd08d67468235029e18aa2acc4f9090602fc2db84b71dfd14f60ba88270619099e134902504ce073c276453989f23dda28fd1f9034d100626787811d1a1002285c38d0a3d0b2e37486e70e961cf4165850b04b914ce562837d140114c614987248a1f14dc1288d5a8a07144487544d78a96161225bc4db09ba1e3421e449d83863f12246c6391d01121e0e184f923ae3da222bcf5322f20bb218fc88d0b150c767ff800b20ad0c660058fbe85c344dc7b440298d7200a2034c06917610ade0068f96831b377c19f40298cea1a04170818d0632070c27c80290cfa19fc27186a90d5a0c7c24388851106115c70b82b7029e45e438b81d90e2607e43f48a111ed2214c7f3861915e22b6c8ee81910639115e24386ab038613e433a84e70cd62bdc31f8e6d1a8a2e145c087dd03fe1df469c88fb08ae12145798ff715dd121e27c867d0cea3aec88f87e70e223d2c0a78e1715710c7e18f82e1031a0c64014867d0cea13e475d911f0fce1c447638f4b130a053c70b431f8d5a1aa4170818d0632070c27c80290cfa19fc33a868109c6258c44288831ce22bd470b82b7029e45e437f81d90c561c4c56d87e91ed2214c30c8af11d4a47740ca831d8a5a0c6e2b7833e862f0c5c1764319831a0b8427c80290cfa19d4340866b0d722b94311868f0fce1f8c3888e230f3e1e9c77a8b21063228a4340867d0cea385c0a781f91f7225da18cc4f90382358470b4317836e310a170c6b9005226da164ce0b067d097e2a485471ced063635c818c8463055c74f8a6d188d063601486751575056e57b8c50805319d40148a93046207e4340802902b606341cd83910d0200a43558d2b02b619ac693825f138e271471d899c84bf13e42f785f71db61a42118c15b0d0200a41cd8349090e08c41b98a88846300a40ad8a86831b37d43e28a0e82b7056c0fc815b03f600a4472839b056a0d341608cd082b7056c01489b082b7063427c815b062a00a433582310e161d7c72b8d7324061a3c12f819f1cea2514019c14100661bec954425f89f2395c901825f250a286212fc4f91cae480c71c928512cd08c60c6815b005208c44fc8e39129508c63b481ff01060e820c6c68100522a220adc681005247844fc4083856a2392014c02904be19d433e866b09ae0e7c3b48e571d7213c427c8487010606dc70b818c81070e6c12f8029090e19ac1cf87691cae3ae427c86230d1a1dac3d386ab09ae0d24041838f1335020e31186610bda34aa034c231195900f63118eb90fce1f8c71187a71f7100a6034825f0cea00a4249862907360d3431f8d12805319f4340808302b645e403480290cb20dc433a86810cfa19fc0ba839b069a0cec0ca81711d4a010430c803c82b70e6c034834d1889020e0a7806904be19d41cd867d069a385c31f86231a2501a6014865906e2097c33a86810cfa01a404186231c2e18fc628815b041b07e4503418d83f226920adc15f1de207e44cc408384be188c1ba86810cfa0dc4014865900d219d470b863f18a2140c0af89b480d306448bc81b7067500f65e28d131c3e18f48a085470a9a342463c8d0d1a1e0fec12887b5007900a634080690cea1a0412f867d05c20dc40148d010106385c0a78623104626ca041c39b069218fc04186291a2501a60fc8a6a8053056c24682c90d0219f417083710cea0e6c275850f00d207d46b8818d1d4a385c1a48cff041a053c24e8029076e3422034c25f091a056c340867d05c219d4034822d063a0c7c18b8e17036e12da034c50f03e21a0433e82e109c60c64651806920b50c6612f848d02b6143c0f886750d0219f427584e709c60c6c18c879500d607c470b84b7036e416c652431799fe0c5c652450f8d0229aa0adc2c904be1a040ad899f145e19ac264870482b7056c24645059e4e46ba281c6811559056e340839b03f205d40ad89d312fa055c1a48c4482b705d412f86750d0218a40ad892302be412a25bc9b51da6253a246c681152d0b26340922c856f13e4335870b1cae07647c4868e84bf123415b825f0d0219d433e8a09155e07041ba8ba715a60b244ad848f82ae201a246c2b70cea28243408aaf06ea121e3568d06859306dc70b42b7856e0b2412f44339a961742164c38f03320e6c33e86750d0207e40fd895b02ae0b248bc913905823102164c65907360d3419d42c78ed20e8215bc25f0d0219d433582b706e210cc55782c703f21d844ad8e8d0eae23842538d68856f1a0433e82e1056e19d416444338cea2a8a164cd01154500a66178cff188a0b240b88029008e01045fd8bc50132044c02b9210856f19d43408aae84bf19d44e0423184a23172117c41f1f5e) (ReplayFast.packedGroup 6 0x484c6f444d38cf6126c456445d89a61172371cdb90dc612bc72a49d38cb649424e8c3c9084218cc6ba433b89160f24246921685930644164833a939b16fc91249c7856a23da1b3c68506ce14b24e2c16b24ad26b66f4802704c20dba4cfc48b1b6926762418fdc93334a6c6b849958e16395c7228efe93271a147c044b7817e12dc7e2497d837e48ca253d22f1cbe0e7c25a84a71df125c60ab92ba92cf122c78b8dd2802711bc00949599c5a207473f49479ba217324a2cd850e5e469a442c0bb0552221249fc66b0b92107c49f822f089e449c6c4881b204d24fe33585c924a618d411746e389f63fca2b7c2cf1cde0cdc37182630ade403a41cc635107124e6131829a925b394c4a6487386f621ca1b9caed06e62b8a491c37b11cd238627281f49167145c01348b187360dec86c89fa915f194481648ad9eba16fa455c56b1b3522a656e8379142922960e0837d106d228e49f809512f220a62428828906f20dc05d48a1898a15bc95c489386f22a92442c37b01760e8441b876709ba3a3a441c37b208a3f6a2dac5b5017521ce1bb8ad890e30dec4a6449b8336362c6f491fc831338cc24d410d8ca213f45da8189021921866dc916a9097171c85c47c9892a10fa3d9c41908991e6e0cc838f0cb21c7417c833e8e430e3c0cc87c91d951c7632c838f2229186e14d87b3053d01ce2498072841b14741064603856227a22efcebd0d19083629185e480e7057c390403d89f2055c01e40338fbe01cc019820d03fe23cc15a8379154100ce03987df041a07fc4798033056a2b541be8fd10bbe2b3a019c19f00661adc71a89ab1de22952019c3150d6e46bc5568ad30ece1da41ba80328bbf070495b83a10e3a175c3b480eb0e16498c93f44ad83820dd490540f19e360752039c95901e21f7c03984ad0d6e2b540d282b503f623ca256ce3d140d03c64ac87df00e603c42568aa1039619ec35b81fb04363b2c47982b50792177c325840515222b040ab91a3074a3bdc86b87670ed201c42ba8e670e16396477d8fb5159d177e15a84d11602468c7928ef7096a01c403c90d7167615d420a44ad8fbe12b40394559a3ea3c6c90344ad8d6e2b5472d8a0681e31f7c03986b701e22b520e4c1c32399055637e86ff1cce1c2c77d8fb480e701cc4ac40efa35e3c6c2ac407395a61f7c07781e9095a23cc8d787690ed61c2c3d38e8d0ab22b240aa807315423cac7c2857500e21af4479902903961a041c692c114f22b0420b8415079e13041f583c9039101ce25688f300e62ab2256caa11c7a1e6a077c1e91b9e03ba078ceb3155903be0f480f10fbe03bc25686bc8a0f0f2426244ad83d219641c5868102a212b449c819903963b2c3e483c90c7e259c2628947170512b6479865907161a048d7876b0f4e3a3442081550332072c76587c9079213145bb91ed14b505560f4820482a3078410240ef8fbe03c456a8ad303f6281c0778ac90b6e46f42eb8a55056215f430140ef92b207048de865907163a44548887110e60b3c52a82b101de0e945678767083e177c8298db904763dec19f80eb0982361a078c507155903be0bf855f02aa054427f84f9056215f41d287670ed21dac6dc8e570f4e3dec73090d701de03c430f861b095a19342c98f6a8a0f141c56948418afa3bac25a90d68a0f141c3cd87df11e601ce4ac887110e601ca3efc1e915711e6e0fd8a068a0f07a455c8e3912b1131e83a829a818b03147b541e9937e1aec569820311e607a411a8ac88683148429385e4846b16dc24187de8463139c274836883d31aec10188f303d208c442089e5139a0ecc35c83af076a279c3368385098e345408e8cd28463080411a817503d207f411886b9109508c610091670c7e07f435c834113263aac57f84d104610d060e083411d1625c47488ade846b07f450381e90d7207f4100879b167a264c7558b170a0e08d23cdc1c115aa3a2c55041e9937e218435c81fd040207a44258ad3040225647488a90868322144ca41e995a607f4503839b040207f410188f30d720d041c38e1b1cde2b5433681c112b2220c3cd826111262b040f48acf083e360c856810483d311fc0f4489382fe192c7a18a5490c32184556488d8be6339211ac2351d4d212e4258a18910b3a44580488389f248a475e91f690c3080435c81fd15aa256476a8a069097269449c8a431e762902420c1fd134920de05e82a924152036273844c80671d743858e570065201e06f91428f930b3c34090188f8f0ed462047c581aa3ca23dac3b319a116d605e81d4816f1f2c7a44073a35e1dac74687a70ed2395c38584f90ce2141430d8e75128a1a440aa8151016e16d43da861f21ae12d432680731c551ed62bc85771ed601cc0c08e2a8067070c6b984f91ed23d2c4a28f0d00651a8e8818be48963176c33684f50b6e106c25887850fba3f82233c3830d450f2603584b909da119c53a407580ea0f223d9c04925291ebe10a820f188509ee5f18c4f04f630fa3d4cceb04e2331a3cfc1b925651e56245905924891e063c08c828f1b19ec1b64781997e09c4671477b99a22fec1408d0e8eef0b4c6f347618cf61a9a3abc0a504d51d4653f82268e8b31e465c827119a11d0600e8ea48e7b07040bf921b03ad1cce00f91068e6333ac6078273198d1cb6420872d0e6209cc605473199861cb6140827517d9))) (q (q (ReplayFast.packedGroup 6 0x1dac3d38e970b3225e20cdc111091619640cc88a10f3638b445140ef89f212dc15a818701de25ea0c3c2b5250a06163b483a481df258431183a50ed21dac29c87a7029e1984716915880eb0e6c04f8111040a01d407781c9235e040c3b587a71d1a1c6c19d857b030a2b2c0c38b111c5a39fc0a792c4830f122c32c8199114229943cd8e2c830b46bc3b5833b0af61c6c74687a703920ad40888acb0052122c0c286191cee3a0473f8ea507ae118c5888ec3071e26620c2c4d11f6e3ee4792814f1c5a2bea077c0d9155e01d604f82b501b203bc1d28769250a2aac04f82b5074a1dac19d857b0e361da49428103007a0e6c088820501b2061403a8a5c830b122c0148ad915ce3f2c32c81991cfe3d747aa91d0813f066c04f81fb116d027e0cd895b0336027c163830905d24a143b48e9b25061d746dc8671038613e4497895506ea1b8c8908e5522d616dc50c8d7306aa10740c28187059603d2184c4f906123b744a5430986ea24ba163c0d9129d066e0cd810303f623520cdc0d9033638e408189e88337292c081c57d1e060cec3b5409f813e07ec45b809f03f623d406c809f03f6040c03a88ed0af60cec386859105c23e247a54103807a23e4942876901060e9204fc09f12b603645578e391411027e06c81030336027c16392850ed23a6c4a642c792d638f4498409f813e253c4ac8952813f0c5417484f90af613344a781c30ce24a0c6dc875d125e0b1c1ba91211caa0aac6b983550b3a027c25a818504ba3a7439f874b2551066e03a819b07c901d621584931c5a0f2c73f814f0612205c30c8a6d0a72342463c876923ea01d21f2d2231401066e27c857b03360cec3b5870d0fc60e942fe86910f061a3219dc7a7150a3e24330419b880619a452587e30e1a4a02081c1030676066c2bd894b0c460b844a7433b9c5a25640a789611262070453a419b92f224d492d8964820700f44fc8e39151103668e7839b01b2044410281cb09161a041c684ed258229e40cd8429084a109c1f28103001605bc946848d0c6239ec2ee8e828207122c2768427084a065c0c981031d9a0cea1f2c48b08d20f92214c1cb0d020e34214419b840a157c0cd40d987361af41cd80d9040a072c28387210abe259c31488b707361c6c3b583a5253a2352314c39b121624242db834b1a1d157e1c681cb0d02122c5218ec31331141e1cd80d9033511a60e586811d9611a48de419b840a066c1f2d0610a15066e34081cb09163b2c32c81990a0d03660fd819b07ca07ec06c8e3d125e38f427c871b0e1a1f8c501912b0b6e20121f2c55f12b5036606c8e3d125e38f43278681030613444fa883b140222b474b8a050f9613ec23e83e516ea1e8a2afc71b0e323594504419b83f61ba40cd86291546066c0fd894d09f213444fd81c102fe157c744814f153a0dc474085b70c3244ac82887e30fd2191c3d38771227e19841d2880f8bfe34d2402c6910f0718645408efa8c531a0406c8aa3129a13444fd81c102fe157c42d814f115a12847408e2d153e0f0430c8a9b0af611f41f28da6833707ec245838b059e489c31489e5033606543c188051092256c0e08acb0ab229dc4d6816f07a6295c2018ac2900b1e0c245862913ca066c0bd838b244e1a04167865923fe46f440281c1091618a44f2819503360e2c91382cf0cb2203c4aa85b71432250c80b89ad039e05bc1e9858b251a250489f8d3a900b0704340855f029e3a0424685170c32177421481cf1bd2043c6e4905907a604fc15283a50ed21dac72b87a70cc244ac5314783891618a44f2819b098205ec1c592270d020b3c32c91ff237a282449786810f06053c2af81bf206210a48898ecc8f071a042508e81091a0eec30c85dd0852073c6f4810f1b9241641e9813f054a0e943b587a713da1982314c38b244e036431446e994b60704374878312be2c544b98e3115c11e0e3c1895b0f0605fc0e08a931596055c83484f71ce51e0e8de8805129613e40e0862312aa44ac2db8a750fba1f9c3f187e9029e36e43c187a70ee212847408fb70cc20e941e0900322be078c2bd85ff086e1794075914d12a529d631184f903b214e438987690f9a1fa4899480589f207042688e9102fe157c0a78e810c322a3c89587dd0fce1fa46dc87111c461dc47bd81db034e0e9407580b524d91ba652d8a7f0dd248248ec92688dd341b443a8681115a29d40a786e912b605fc92e86fd0dfe36e43858f7b01d6134479181d5054a3bb2374c2b71b921ba42318d8b05ae201253fca7f12bf257c7488a8694ff13e48368875038229d40a781d90e1a1c2c38987a71d1a1da43f4925d1296188c8994a75a37a1a0445691d31d01296e0fd8a5b141129b62be923f1e05296e0fd892f13f200f6311803d02ae137429c855f0f9a3eda214c48b09da10a41b54a558cf6122c31b92250e8e39da521c48b03961a04276842108460e3453c92c11486064c0138ec900d6368c846863923b9291617e8e80948705bc92b4a4189160f2c91a8f111abe4a8a517ce2d24963c423b7c7c5027d119e6bb84668ab702fc24184f7235e1da43b7870b0ab63e440ea40f181e247d250cc4f9018e46ac90342c786ea4a141634a079b724a0a4f3cec307de37a2314c6810716122c4f2819b0c52205c1eb91de93cb0b3c1c5865911420cfa456c48b083e3b0c82981cd0f8a) (ReplayFast.packedGroup 6 0x1e440cc87f5090247d41d28efb11e2274c05d869f0b7e17c469a439f959a156c48d857b06760e7a1b9c6b700e90d562c181fb038e22dc2af855b1311071e03a92590916071c7748e2d1cfe0f2c78882b706324924316869908964164013842102860dca0e3c07508ba1adc0e392590b22123c1aa8599152a3acc1638a0f0b1a20fc33d833b115a1e4450b459991960b1c481448f8b2201d422e86b7091e18bc299864b02ae134403a857b1d2e0cec3e987d50ed61c343f88da51c4647d41d281d51df641a405d80b50d3e12cc2e485f71f160ffa247c5990b2201d422e86b70b3a28f40e08533091d16760ab80750d6e15ec19d876b0e1a47d40ea80bb016a48f42e48ad124be11f4625459987361174102459188ba160e28780b1125d143e03a86b712b9117603a86b700ea071c0fd88b70916117447e89030af63acc19d88f90f22072c33d8ec311fd11760e381fb11da01d40e381fb116e055c2bd8a850ed61c348fa81d5017602d42e48f5b08ba1e44478445d82ae15ec542839f8ed60e4e4e383a4838f01d492c848b073604440e38ee91c5a39fc1e582051e220adc924862d0d32112c82c842103260dce29683e91efa103a0e3c1110736071c102435594260b1c57e41c786aa01d435b8373038e157c5738eb315f9071e1c9815706aa0dcc268819900ea1adc92c848b23da143c73b8e8123ba3a941e09249038e10041cf82b5235e3bdc79187670ed212cc3c78e670e16075477d811308ba3acc7da8b2288bb2c9459c845d1d8d100620f89d31f750e7e088807908021dac1cf83711331143e8d184d10c323edc15a8f24872701d435b83930a1e157e2428e648a1f25e4759898e87270d541b9c199022201d492c848b039619ec76583890fea354453c89d103290d56088839b040a01d435b850f0b060d542e483931eb602d41b9864b1d66157c2028ae6872701d435b850f0b0616441c980b506e716643b5870d073e07540ab83728b331c6c19d857b16250e4e28780750d6e0e4c2c145919d66157c575839d15b1157e32591a312e2435c2bd8b048727134403a86b707360d24088839313323a9430c855f0c96407c15a91a310e646c22afc55f17f5160e4ba91af0ece1dac73387a71d2e25bc4bc8f2f131d143e03a839b0692496424581cb0cf6354476184230a1e0d5433585c90c5a18cc2c1910913264164222819309423df4180878d050e237a1aac4d100ea1adc05d82a906aa12d479292988b0701d435b81110bce160c6008bfd23da4a6404183550b9217bc5ff458389a21adc08880bd017619ac30c855f203e1f5c8d1877101060e8c1bd8a868abf342c8f681211efe2b8a287c11111760e6c1a48d0a88f711ec8d44323870a0c8a283c535104113be23d8fe8895300bc2874499825a1b4201cc54d007110d62a38434891b13cc24c446983d22762190c1830641119691392be887f11fc81a44298c6e357220ec4f90e290f9605f843e8743184470b436f9abe3fd21aac3a50ed21dac38587a70b6a3e246b3433d8e361c646b2431b86f6192c44284d51cbd0c5675989fc8613070450542cb8d06483a163c4d103821bb41be861915023e7a0cac48b20be3a9434391dd039a065416342c9899a263206cc4a11d0203641ea900322be0632163c3670cb60c6a0c6c1cf08463a5206cc48b1d02385c92b86550c22362c0c6405583220152058c37d24820e7c934814f0ed612a474087a7105501d61cd86bd00ea07e40ff80b101b20b1c15a80ef14110b1e468890b22720de2077c3791545036605880d901de05364f98a5681df01d40fc80b11411036603a80b10736036455740b180ea02c49428769235e4a143b481f903fe471446440b1816213e403a81f903fe03bc74c816d09420f0416382c9096e05347168a2d1c7a2c1a0a6c2b50c3205342bd84851dc21dac53583a08593233471e8904858f01d4077816d09423a6405881ff0916445c3fd8ff911d22aa40cdc57b030f121469940ef816213e403a81ff11d203bc25b8aaa81df01d40ff80b111d200a4637848b138a03bc0c38e2d079639fc0b391992546108c6af844c830f01d40fc848b029a15ec2428d3304be35bc2c18e8103563df20a6d237145503be03a81ff03f202c447482b509f219645448623074a1da429c814f1c5a0ad4245839b1d02385c30c861105920dc41d087691cae1a3c26e83a10ed61e9c8f48fb70af63ac451540b189f201d40fc839b01b203bc25b80b1029a2a7471e8a02829b05b474c861903f238b40cd40b189f203bc25b82b5073601d406c868103f231bc24581871152188c1d285050ed21dac26e85390f4e053c7db8e811c2e46643298611058e48d48e08de9029a13b401380b106de0dc47588a02858f13e425b82b51152188c0cd41878d0201d4637848b138a061c71683cb1cfe059c0da841123320fac77784ee830f03bc15a839b00ea03640fc8187029e3a0430c819b856a0e943b587a70cc215ec54d8e3d1401061e27c83a50ed21dac38585390f4e076431181c1141a3a5c50940ef80ea0e6c06c81f903fe239c71e88c881b31a040fc81ff18de122c94391bd0716196488b81910ad648c416482d91c2e05ac0db833d00de37a42768d9908c9027e12f918e80eb0e6c35e807512b6036403a809f09f212dc0778955030e0e6c0888205033625ac32791af0ed2)) (q (ReplayFast.packedGroup 6 0x21540ae8a4686ab16e42ef841c858f38f431082c714910bce08182f30341061631084f302fb26540c2415d8c420d5426486211c8e05742798489074a05f43b387690c9a19246cb8e57092e20d42c9853b0e0d0d562c0833da3b60e92179c2f505e62ac217ac62109e648148f284870fba045443042f385e60abc52c42f3873604440a88001152a070471e8aa5059e1324310834303220e940be8e3f0ecd068608181a114120ad40fc895b10ee00220c0c159030106868e78103056a068431081f9058e27a20d0d037034224ba163c98b236506860d0862109e619c428241a1a06e253c310811100ea1a040e581a10e42066432c8ecb0c7e0f245c184c483430ad42648621034240dc4a641a18c9e05f20c0ce4f096a3b3a0bec98b0cc500260ac84f309923c8c1d284b502fa06043b4876b1d9e1c2c6cb8e8d1e3a18940ea848d03420fec00440c5a06e2572000c075000202e65d38032800301d416380c50066057c77a8fa70f4212d4369800120d20bcc0fc81ff01710bce17986b712750bce0fd86b71185000603a80331dea1e743f18eaf0afa15ec0af82f50a6e0b1c17982e90c7e07fc0cf86271a2631440dc8bd7005e000436b87231ab649d446c42f385d201d431f80330c4e057c0ba8c50818b01d406242c780ea00cc8d788bf1de9040e03a8032818b192c7d3803281731adc46940b18d6e23da03ac103016202e4062807503fe23220e4c3bb0b22318a0e3c5db0c0a1ee43c78e6720cd01d608180c50162156c50182b5074a1da43858075145e040c2af80b1018a2802081c10300ea1adc05c81a583fe23da081c2b500ea1adc1d2855b0ed22b343858a2f00ea1adc2af8ac481e339342749108818b07e405cc355018a3acc163810313fa040c03a80b90946053c1aa80c5034a3acc31b92590916071c7748e7f03f62a5c0cc8f5d039202ec46380f083930b4442f8f391399071e0818355018a3acc32581fb091d040e1aa80c5058e02e403a84a302de053c31b92590916360408181c705e607246bd84a70b4a0dc473742f380ea02e408184a3029e0d5406281a5058e27ea0d2c64b09a206941bd871b1dae1fc436986a50fae17d486b41c9859e0b4441d84d2838f040c03a80b90c6e39dc6c0854f06aa0314163864b0946053c92c8e0d0cd602ec8fa84a725761dac1b887a7244e3a5c1798a20820701d405c86371b0216cc33d8355018a192c73b83c10946053c24581c70396086c27681fb0832040c47788e7124613dc0d2871b0fe21e2435285f7086d040e15a81a5153a120c7ee87690dfe1bbc72190691ad60dc47e440c586aa01d408186b7039238e406241c980ea0cf435b8ab0820707ec03a80b90d6e040c56684f7067a0d5431b8e770782128c0a781c9122239d438587690725072605f848303923eb43e686ff1082297a1b3c33b0e19040e03a86b703f623dc05c80750d6e18dc73f83550206157c533433d817201d4251816f0c6e39dc2458d810d6e0e7c566900b067a02ec6bd8559037e374219ec33d017201d4251816f0c6e360473b839f20161adc92c848b154a0b44167887f09a50cf603a83670d6e0d5419e8a0a873f0d9c03a80b90d6e0d54251814f0c6e39fc335839f01761dac8fa436780ea02e431b8d810b661adc33d83551cee0f0424581c70396086c56684ed03f6106455284f70e361e241f288f686ab0d541b3850e86e74754894894e86cf3acc4a743558a1e02c44978075017218dc2878e770782128c0a7821b038e07ec8ea88710746255445b899d0ed10bce16884a302de18dc2458d8114aa35b40e78de90cb60fc48b641c78396295205cc0b9038e0bcc2ce80750d6e02e454a41c78172071c0fd8a8f0ab62392184c9f706d50bce4a580b980ea071c17986b706ce02e41848e5b06290c260ab84d1159a13dc96180c5820627ba05cc36702060bcc05c8e5b13d102e61aa836702ae134403a82f30d6e3ba40e3925909160c2456687a71d1a0cec38d8fb91e0a068483485750aee15e451386190c3a2114421884700e205ec0be81810fea39647ae8a3f0a5a11e421c858f017203121b3c58305e7071c0fd82f306ce3acc4748eb30ab62aaa1b3c2f306ce0d540fd807506e61adc2ad84f702ae134448881c31cea3b647a387090e1a1c2c25980710f1e0cec3b48575074a39642ff85f51c5e24721b9c1c700ea1adc56642f386ce055c268835503f601d477481c724b2122c0e5867b06e618bc4b8837114f2117417988e688bb0d9c03a81c706e618bc1b8864b091619ec0e584ed2346359c30c905f04610dce03a86b703f62b342ad88f686cf07ec0e389550ab622da179c1991eba1fd41b382c520be1864179901e86ab16641b9835508ba167616389f88b330dcc2cc835488bb0dcc22e459988ba192c0fd8a8d0a671014472445d80ea0ffe35b8a9486e70d5422e862f0d3a0dcc299845d0c960d540ab84d100ea15ec74b833b0fa61f543b5870d0fe2369471183a51df641a434f84b30bee17c41ff8d350782164634c8e7688bb01d435b837306aa055c184839f89a23a3419d8f050af628f2184c1c7159a13dc0ab870d061207621b9c1fb06aa071c1b9839f0c963acc22e848f91d21014554445d86aa071c1b9839f22e201d492c845d11da156c55f445d92e2192c0ab8075091615ec2af833b11ce23bc3b5870d0fe2) (ReplayFast.packedGroup 6 0x342c315871b0da61c343f887d71df63e6411ac5f31e5501760cf834903f6055c19180010612072c0cf8001188a08d41b88373120e2cd402e437380021944475805d80ba342a11ac1750cf60da4214905e80bb017411a811b1e610c8e0ab819f00022c3c6228175166a0c8c0fd8918864700042028d0b1656120c4fa8b3086130c243ad8a98861300045534079838e01e419140ef8d0a0c2203cc1fd0736286c50e84f901de192c33684f909a2080c4658079096e285473f83cb1c5a18640a785391d3a1fbc2ba8fc31bf6285a03cc2031196192c33684f909a2067c50980790b1a3a74242861906e63a021cdc1fd007a2822077c1e902b203ba1c9c4c303d10dee0008aba86f311e425843739f822f3a191c1c7058e0c8617a800115f200f459b42f580023cec55d42358e1a1fc435041c7838e08d417a431b89160fd4242809f8af6027c699431586de301a11ac6bb04690bd635d817c85e70f241b583691b46098c82f865b1e010b1e0008a8a846b07e40c042338c4613e4728422f80022af20e3c6bd034307f4100892e830b256c4aa8235116d060600089fe82fb00044a8415d99a209f463c4151859e0b4491291c709a5053630c86211d3200ca086c41f20a61dba081c5ed0ccd03162618032810746f48598eca80eb097c2c2405d9a0e07cc61740098d320a82000c05d00ea00243f5800103fe24f203ac0c50d6e00040ff895c80bb01d4004803309e607040be4001810600243f588d50012020c3f582b52252292c1cd80c50012020c7e887eb03820df403a8033200a13cc452800100ba294c15a8103059e19ec160893d14a20d0c05f848310721b3407589450b16293c1ec857b0fe5040e0f0866b0c6a24fc529405d8106002403a803300ba1fac5244001810600243f58001148d0176244837d038222bc3fe926f06f2165c305805c816313cc27b8ac88107031435b80b10106002448889f311b502c606286b70106002403a803309e60ad40588acd017e0432058c103056a01d401984f3010600240e0814d016220da0a6c4f3001203142e48f5b016a04362568ab08207020c56880090382478c058c3751561020e06280b100ea00cc27980090206020c0a680ba8107043406282d1059e1adc15a80750066132400481c1010625740c88343107229642b7857d06e23c7a081c0c50d6e040a0a6c1c123ea3c6c8fb410380120ad444940838012031439e88e3017e18643358acc8013040c0ff8185001223240c280090342040c0ff818500ea00cc26480090c96020c05d91f50ed61e9c333857d13d1020e0a6810302ba2d7406281850cf601d401984f300120e6c46482b50a2e280441d80831406120c0a889fb06860b0466a414d82ba040c0c280090c96031474b82330fae02ec3b888c91c860dc44588191059e0d0c16888390add040e0c28009062a053406280bb02ba01d401984f3030a002400091f50ece1da4733870b1b2e24bc0ac8103094e12340ec8efb03aa0dc41e081bf1f6a02d40638e6b144639f4501414d830a00240ae814d0d3a204c500892f018a01d40198185030218646c084c90012192c000883b020627ec16885bf13d23cfc78c817b06e23d742728e6a829b0614163814d00ea00cc0c28009125e056424f8a02829b0fd4062815d0cf60614004814d0c0606920d0c2b5225227f20aec185001206820a6c0750066061400480c524c2172430c8635045e060449b4083899249842e48619203e1f346cb84970782112c229842301be4a8a004c1f903f6020c03a8033029a3acc42e88e9056a0022041c0c500ea00cc0a6800102ba086c04188e510aa00220aec00102ba040c473415d856a220c42c8008829b07ec1b991d5018a19ec0ae8075006613240008953129622dc10d894d10e20c6c1ce814d1b5a255c30c85750cd6469a0d2c47d038d05760fd80750066192c062815d02b23acc0c08619034a0bcc1198e97093e02ec3e6890f1b2e1724930848d09ce3ec2179c1a502ba01d401980c5058e060430c81590cd6127c47741a5834a05720e3c57b038d08ce325823282bb0dcc0ae80c5043601d401984c923aa21c42bd8dac82bb057432580010a650b1e32580bb04673a5c6d491f4834b192c2024185830a1adc0624185941607ec06286b70309068600089f8830b06140fc8a0a830b23dc4e380750066257443e8008830313cc0c0410d818a00041ff405d915e0c8c2ae8ea70f4e192c26486630cce043431282490772017492387350465054605f837b09e6132432591b11b5a0e8c3b387691cce1c2c3c38e631da2137426c85ed0f923b12081ceb30992192c1bd88831fb60c8436987f10fae3a8c76840ef899218840c440c5a3f603140ff8150818b03bc0e080c5020613cc4ad817d82b239cc26481591e0903be06280ef11ea03140fd8a0882a303bc47a80c582a203bc0be81ff018a23a44f988d4818b05441cd817d03fe040c07780c51c7a078400088e7250e23920bec1030c4240dc778893c82bb00044a540c5834a03120a8c10301de40dc0a881ff206e05440fc88c882a322dc0fd892e829b36ac7a440ef856a05440d080ef029a2aba077c1510342040c0ae800101de21dc54980091c6a256a0aecad702a3068408182f3056a05440e082f509fe2174525862109e605f40ae415183820e6c088815109fe00041638e35030a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f920bec5b90b762cba05bc025001205f405b8194830b00040c241bf855a0afc5f84195800207e40ff8a11119e1b6451b4185817a031c48a41679912303413b8cc481b32f948208f170e9102de137800103f207fc46780bd016e07e400081ff119e28440aa8c0701b2120c51941558e2e1bec83e86770cf61a54172831681b3301c7888485146102de0008a11147213e433682330c46121c347837114521f9c38881d503b6053c0df80b71c2e3a043078368818b37442e7405d8df641f434a8ea4804b0024012822f040208bc35d8969045e265c311820306aa230a012c22f12ba07dc505400981760314012800902aa017406c86bb1525036606c81670fda2a220b3c17f0382053c0ac81e90406060474088f90c321f3c3ee87e71b72399c3888f7b201a3e6c77f80eb15d6175c9318ae881b30704745866d09f2067c0b381d90fc21c4c1b887e90f9e1a443448a87135603642db8a8e82cf070474584f90d12067c0a7815903d2080c74086190f9e1f743f38db90e223d940ed8371150e239406c80bf151d01760128009018a0554748818500ba1aec0e3405d8d76080c0cf906d10ea055c02e817f033e07048ae906902ce186437f83710e1623d45518eff032a2b2a0e3ced5155d055654a8025001203147488154830b3c840f441558d76080c48f8155076a1ed20aac1c109a21b3c08a811f1afd03160128009045e03140008a8b02aa3c84019415582ae05fc0cf800105ea059c1b8864b20d23afc0aa8619156e06141c18aa6830b3a94007801d1cee4964245867b244e065434d91a52015059e0bf81c10fc213543258d78818b0094004822f033e00041a480c515b63e8445787cb046a342a062c15709a2436474f40b787423a0202ec1c100ba3e843848efa801300940c286bb001101761c2926e801302ec05b822f000205f400480c501e201745d382f281e307fc47d405d80ba070400081ff121a24547c78673070613dc3f7875f06a63e3c3f887a70fde1c2c0e08f671e1a3eda02ec48b032200040ff85c918c62004486864b1f1e1fc43d38e9700ba244a062c1c10002031405c8ae515ea192c6a484f31fae1c240ed8af31dfe02d491d8af081c728bc18d8aee818b03c432580c502ce071a062c191018a038c89781c100023ba48a28b9d0caa079c77f87091a922a9a0f3c89d163a14b43e88425233d071e0e08001164e0e2458d4167800213342bd9185154d03c62e48c630916064400080f102ce107c726844b07aa0c6c58d88991ece352420087cb24023cda0b3c64b00022c7c6a487cb0e123a5c5178b2881e3192c00085db1fae3f943e58709145e3a5c58d40e38382000458f8389165903160008fd31fae2c72004c2c70176070400480c501e21fd433d8191000207fc4008803122a038c0b3912f0b7e1a6c319852d04c60a84838822882cf07fc48b84790bb60c2204fc48b07ea027a078c7f50cf6064400081ff0b92318c33588010c3218cc3258167122613342bd865f0f4e1e440e389168013070406280090175038e245836e8013064418d80f1022206440f38315225e0b2491a9145173a038c10a801f041e084c7fa8009062d038e77487f50cf614b48bb8263084a1c9c07182c1053d0c560008ab683cf11fc0f340f18b9203c20f3c11103c2115407691ac81e303c40c8800106362aca0e3cf5b225e465429682c1127102de11781c10002071c05b8adb070a07fc47d90651f4249bc578870909aa17240ed81e7016a3d6c57940b7838e08bc18a80b701710c560ff81c1000201e41c28fa124de1ff43e5870909aa3c348d988d6816f070400080b70fca079c1b98323062a2c2c58183898dd63bfa18ac1c100020c52191c0010b920e24584832316190e2600089491f422c6c3848a2e86e71214266857b230a2c0c3348ea6862b25248328b1c816f122c0ff80010cf602dc1b98b0b017e120c18a4373838200048328ab4816f19ec2e4866b0c3203c416481c1000202da078cc630cf603c40b342c980022aca05bc9c518c6133405b8887063605ec427843f1eb62c3205bcfa1016d071e11781e1000225b41a483850732341a02ecee900ba059e52081671c59061601286bd06e608044a586bd1286061410188b6830b256c0e084c303d206044a781c1098607a4164838703820364088818481b313e483688750916065430c87cf0fce1c440ec814f1c2e38b492b860f0c1a0b6406c849b038d0b2683c81c1125a25cc904838520ca3a9c7d087fd1af226443d3870909aa0764786814f1e9238b416443738d7a08044ae4367816a0f043ed42f383fe23ca0e3c9e7098906066a4928280f325b40ff8906804b01e435d802480bb3d7479c4025858e071c03c8025033e0d32012c05d0302067c17980248613179c69b42f3800229bc0cf8157045e0bcc62282b703f60c2219dc5db156d0c2627e8157000229bc19d890d0ce600040ab8d0b06ce24547fa84f717f610b418443679a1631142e4925f1a1e02d42fc836703a90cee325800114de342c1b9867306763fd45fd80bf15690cee622864b0b92497c68780b503aa1c243868e6720220cea1b9c405090611fc58d8b1d163e1724191c41f1c990bce92c81990cf6072c3fa81fb07123b2c88482f28613070c0ab8ec70e121c343be8e8d095e41a202ec157033e000402e8a3b143e0d240cf8c4502ea) (q (ReplayFast.packedGroup 6 0x132c0ac81a31e950f0e0e08a288187030c1cc433b86762af21dfc4e51c1d0ef650390f68777119c7ea43b98bb6249a072c00101c90e8600089ba873f1ef4303439d9d86043a1cdc11d02462e3a090c12117b50df61be899a873313c4428439389a205fc28f4389800226a21bbc00113710dce017825106370ff487784a8846b08d418d436f8b3e38720b8c33102e10d562d2828d0aa21d421a9c169094500c60188506864704b4950431b9a662f3c1fd8d2c862f3ce430b85be822b0c5c08a831a864309cc6034013877a0efc0094317862e2f7218dcc25022e338a184c5a506121f0218bcbf1023a301a08ac123022a30c218acb5316be09f45a243098cf6099a003c00716bd0bd65f18c05092a303a06ac0d5177a2fc40908ce284ef32146048277198108be63f8cbb04ee300a0dfc22f037e32620fbc459254d071e0e38c6b177a094467240d181a207dc5de42f380161fda134c26f04d107de0fb8ce2859323ac00088c4857f01846c940e184de0382117c1bf045e31aa15cc7b70c6e3faa15bc5610bce178c41885a91b061e92141ccb91a1e09e463c427ba49e3842132c41f215908ce1198d0c81b33e7406c88b6846b08d469783fd179908d61fb83f917a108ce652824518f101a60348233048a092c5d24233990a2f441218cac845f090c5de41f7823630920f3c1b1098907862b08e2683bb0bdc30b41d5802a003404940d581aa07520edc0c513b5047e2a5872e8233064c0fa40d5824a047c60340d182322f3c08e8b98819f03544cd4003819e000c0684007800e2d120eacb9302462f3a0e4cb8316e612545a841c7838e2e941298c84838f093c1268bd0837f44741268241176106961fa83dc83430fd41fc88bd1a610466092811918610656088810483130a142d58750830b158486a417b805e411c2544171866613120afc551052643ca0aac099022e0552065c1210862032a0adc5610b0d05561fb84310a6a032a064c09902260322078c03f22b503a64db80e5936a0ddc4e140e3a1b6270a06cc8ed00fa235206ac8c501da26f2063c5a50b5e03a413640c58c4211a2061c621226d030606080bb0b762782060c5b9135d02de0e291a0816316bc6f1405d8a2a148c2e64059800213dc27c8b2e801301e400486bb058d00961378d810d3616b463240098012009403c805900b9027e0b884631d6d01660cf826f0d7601640ba82b7016e027c05880b51d0a07ec0ab81d50e1a3a343d380010d9e2a147dc857b0c32030204fc13b013e067c1a68bfa813f067c0ba826f0e2e031c137908302ea0adc0008265204a36746c0872708a22ad202cc15700b2310404f803301aa09bc627827f050209d461d927b187e012437280a51b02433a04fc26f0e2e3a0461d869904fe313a02cc11102ae027c019813b01aa09bc93d80d904f6030c0638f0f0e02408c6e18c49189a2e6c61e83fb1e9a01641258764813f09bc38b813b013d0176012807900ba0022058c26f0e5a2f94614867b0b5901760ab819f00ba05d401980b11882031462780d58d32189c62840c584de09fc1408275187649ec95a8c3e80bb055c0cf826f0e2e017404f80b701622f9205bc48b0d2e1a6478b8e771d4a05143a380c481631aec41e409f9d021a6406c4079801200940588203016201e40cf809f02ea07a426584f302b202dc06a409f8162067c137871701c60adc7d4809f076a02e204fc26f033e02c407182b71f5209bc38b83b5013e2f9482091dd24e5038e137871709163a0470b915f0c1e3e0c83e8267210502c60008a8b00f3067c0ab807902ea02c431f8c51016e080c15c40b7855a1f1a058c19f01c601e60cf826f0e2e0c8410180b70ba203945f283b10162067c0ab826f0e2e174410180e501b20adc03c9082816f067c05b832081c705d40ab80010c7e056a06ccc3b189e0a0c5f140d58572240c0c48900818339fc51840b984de036203cd15f04d1009600480250d760684100894b017209bc10180e50182174403c8c0a817307041c980b784de1c5c10183b3076a027c058d05f05d9027e137915f20023e0c83e8be480f316e42dd8990804b009400480b70d7a070403c809f016200cc05c81ff038200040c280d501e22bc415685bb1fa63bfc2418af30e1e1bcc3c587bf210e0f0c3ff80711f462bba06ac1850382057c21d40b98002258c0ee8980813f027c0ff826f0916070400089810b7613dc06381db0e1235244bb867b0f2a302c34c8f170b9e37440e68ea4813f061413780e50002301c04f89150b76120423c8c0b1226245c78b8fe30b9e168c7fb409f830a09bc07281be80f301e400080b9151501e635e826f00021c5c03c81ff01c6036c06a815512ee19ec04f41558c9600046a487cb0e123a5c517897e813f00040ff88150392122c45689830bb622bc4b687f51b16027c4bf8ee920863d744c9409f88fa027a071c1ff102a0724788897f099a15ec8c289770cf622b44c181a508fa301c13e8c8280f309bc0f086bd0002081403c80f1017a00040aa907d0cf62b948ce8d4902f61c2407141559e22301c2428aee80f3078435e8205038e0784102826f02aa0784000820504de1c5c03c819109163c440ca89130d32170c2bd8e81231e06dc68640798002192c03c8fa10f963c4474b8912838f02f4137871702aa065434c8e81036e2fea0cac26f0586) (ReplayFast.packedGroup 6 0x145c06c45a38a2e4ac22cec51720ed0c5e28b831684f7145c13d45998a2e493a08cc5170231043628b810c82a3145c0a845978a2e264a00fc517003d164e28b884a8937145c24d45918a2e1f122c6c5172085161e28b91b88327145c0c944658a2e11922c1c517109d15e628b92388aef145c74a456f8a2e47ba2afc51722ed034e28b80d28ab7145c6c545598a2e1a4a29dc5171bd114e628b85dc8a67145c79c452d8a2e39ea295c5170b7d149e28b852c8a3f15f467245198a32485226ac51709a9143e09c84528a0f152482a436980360da405d450585d2002227fc01b0b9d009e28b84bd00ce37a46d8802689b3145c262924f03e23652269cb611ea22d3a220d06309490ec61488724875b0104926417782ee0ea6000882482ef05dc432429b8426083c2209041017509e614d8c65017505de00d80bb0762084c10a83a90a4e083c28c8177098e134c26c8c7704f2173469441778426083c00d80bb2082319428c85270762174c22488570a56418c0bb43a98762215c00d80bb0a56084c1078215075a31941d4906305d90ec61d88857075a006c05d8213041e31941078215075213fa1d8c3b1098f084c10a836510bd0ec642b801b0176084c1078215098e134c26c8c7704f234a41d884ff8d320bb226cc4d306a20ec468344d384260ec465c44c7803602ec109820f18ca45d4109801b0176083c8208c650892215c34c81778f5e39dc0bb44b78cd602ea258c51120d5125e28b821320710b1e16389b088cf36fc8bc86150d3510be1da8c64853f1cb414f80ba85430a8484180ba87b310846e8844a879315ec23e8d3282d70a940b581fc820b09d465c40a9879202a403581048713006c15e438593e6119a1a2c38914990cde1618cf319f217bc67d42c3858617e42f98cfc8587125c67a41fd98c217dc2fe8d5882d717d42ff8d56817305ac74080b905861a640fe42c383220cdc1a281ff058102e60c88337068a41c482c89c5017607fc16180b887072f947108c6486d31a8c632433782d646fa16fc69906190b760e782610f190b566cb870b03ae10bc246401b8406006a165c67d241d0ade2be8d0c819f033c47b401b8d76006a11bcded09ae0c4a10fc7b720e2452c73b41fda0e24164151418189a23b9a058c0b104d902de27f80b721ed051e17682df1ea503be11884b106c903663428de9004e0da416e80ee819f134c46440798626051c186401b80f2295c03c80d9019e1ae40fe820105aa24f446a801b13d229643ec8a4a80370ecc1c3801b13de00f4760833713d5006e1d983870596006c11b40d980f2295c03c8a4900f2033c35c81fd13d2394c52c40cf935201e60fe80cf1412033c03c81810d72087a067c0cf00f20adc0c080d903fa0ecc4fe807703fa08043bf8bc503d2025495583b512b2461c827811481b3033c03c82b703021ae410083b3096e05fc03b8ab107b207a49418db922a63dec56880eb093a15f45668d8901b10606100895b056e07f410080cf070a253c497818107063de40f4438584021ae44ae421f896e2b5a00dc2cf0036087c0f48ef3061901e60fe8201019e0ecc15b86b900f20e1446988d1119a19b4325877f1a1607a41da928319a2399c2fb869e870b033c15b86b9076608040fe80790a0e23da03cc8c3116a230445c87ed1a92053c3ee80790ec6451c7b44337803607a215bc0cf056e0e1c35c81fd04020ecc16582d500f2087c167801b1c360c34282902e856f033c1d983b50d7208040fe8385056e23d426384d905660cda26cc4b714490cde0fe83af19a60cdc50442b7840207f41c284d9056601dc0fe82010a1e2a94268857d096e2eec5418cd7144602549559187056e3612287c07703fa080466a8bbb012a4aac8c38c23022e2fbc827902b0a1d136647388c91ca623da1c2c95b09b2253219bc38515ad020e041871c819f0ecc10088c5124201dc19b81fd0402033c28f9131112d147e1da8bba819f01dc19b81fd04020ed46118bbb19aa045c04a92ab17de413c6c480ce8a1f27d40f445079daa23a2282c6c510f1036604a80d90b162f1a26cc95d1ca624ba26ac6811bd20daa269c38511cd133635c86bb00f1131e58c8e25132d130e39b8702896f192c7844381936626d41c089c2896713a4226829708950eae19c83aa88eb0c0c74043378566231211bce91148d084628a82e2802f08e411b851d002e0b8a04fc041013d00860108015001a007410842d9a0be379c75242d5905e11d2165c2d922dd08862fc85fd19c90846913914e834f05fc0d341698c620b5200dc2cf066e05a400d918c82d339bc1318261059e0b2c10f830b061a05bc0b486390421087e7378261244e087c1108d8b0add12c62258a7b089912be25f86b4895b4a7c35a44a9904e0c4a253c2151e25127e26382a2892f17b467b44398a2e42921f2c5171d99065e27c843881970fe406540138026065a0c6c00123e1032601580c8825b07a41f240f1825a03c200fc01f0319123e00e870488d313448cb4467934e000451d445d8a2e3a1a228c7390fad058e37c8162887f13d471b443b8a2240fa21cc67103861df20abc4d102ae3a7a216c1b5256507160e289ce834707040bf81a2885301946c3441d80c201946d14405800226d20d1c4cb1dbe05640d144018c423bc21ffc00113610fc6241821c87cb28dc00089a487b3))) (q (q (ReplayFast.packedGroup 6 0x26fa007c327001d08562ad833e815f02bc6d940238986095a008c2150022008c34a437f86e2117c1bf44679b02119a22dc20f042609e2209c4f11ee505f64ea847913ad03060be800101810ec623f848516510c2e8c9830b058d0bbe6858d110bde343a175c24b18ad0b361668c9504862ee2166c251048a2eaa10cc5c908a5057e2d5859f04f102765b68b5305d62d4201dc13b107900c61db803b006202743ba415d82ba01440af821909161244435421982ba1edc1d8848b04320b320afc2cd041e0ec425c84151112057a166c15d09160b3485385c90762006c2ab8b5f168238645ac824706890b360ae85c905de0a2c2458feb041e12442d180dd0036155c27284bd112a21b403180871b120b3420942ef85de05721d8c15d09163fac27085310762113a209c4b9097615ca166c205255e07d210cc3e1000d07262f78b6882bf2d7c5bf85f716ed0576382815d06062dba0aec70508b605740af87030972202c148841302721c7a0aecb5f02be07240ae820f092212e4208840f0bbe0b320aec48b11e616c438182190d460aa40ae8ab88433122c00d82188b631c0c62c45738ae616c2166c08501a5086615982b514c1057e25c84110e0a08640af800684331c0c24581c915920b3410c8b46859b0b345a24707856226da382c4b9082212e494b840e8e07138425c844b089a104420785df052d1c060f48985000224a2377c48b24c913fe660827319c9057600d8729070e057437783b50b7d05762d286ef09fe15441da801b076605745fd46fb85da0b1a190ccbf0642338a37cc2f503d10ee61dc892a8ddf006c101871e82db05b425046ed9ba219ac95686971c011b6618986d88dd717cc2ff8ce88dd3006c1da83b30e8918be6c4862f1b091b96237847107da178a371cc21183e17cc60e46d99ea60b1a368c30d058d18be418862e899b0afc04740e181c2028c6af86970cd50ffe2a8804d044d089628d919a84470ffc4e4421182220382007c223044a003c10841a98352003493e42c7858e13344d8414780f2051a16dc2db136d1b3e8b285be8d9b427c13c43a584260e92305c269003516fe8208298894f129c0bb415189160542012c0250c150c5e2df8316891f124424742a397ca0a8a351cb5b16be09d45be469582e60c4222bcfb3112d0b5e16982d706910e6e0888fa486fb3d4c176905d02e909fe5a98b7d04fe2d7a090c121179e0e6c3518b9685b700041be89c282431a54090414788ae051c16d82ec8d8f0d34167834a8d8b2f4c5de827f174918c63188e988d771404229468d8a760db21cdc39b0d8e2f3a302c60509d9145e5b284ec87371b1c1cd43a58ac2145a19ec3a50d1a17e42fe833c874b1f8c3f487a70ee219842ff83a48d4f181422746478c8e04fa214c05f08511a961248c5e81270fd404946a3823a045c5c8469582361a52090cbdf024a0482350d0471ab5005e19380168bb315942c942538bb2094c1288c68867f196419f425384a6176234ec00112551a563638bdf02262fca33fc5510b750cde0978135053d07f62a8851882d70cdc0b585fb03f909be137867e8d2709bc3ab468f84de1d8228cc26f1bd50b76137851881770b7405d46878eaa02ea1c1c26f0705036606c80ba896712cc05d46859b5e02ea2d1c5a301751a0e40380ba893f127c05d4021804202ea00dc01b0175146e137851a8cfb09bc3a64317862e02ea179c26f05e50c26137830880bb09bc02e40c184de030233cc26f0f2919b6137907c82a3054405d45938b2602ea24dc49b017519ae1378946835309bc0d4461b8c3602ea334c26f0e65140e13785028cc709bc3a9465f84de4b1a32ac26f2075099e1378266893309bc24c465384de1bea247c26f091d19361378c9a8c9309bc73c443384de10ca18ec26f06390a9e13782a68bc309bc2f0464784de3822319c26f103d18be1378fe28c5b09bc879462984de3c3a313cfcf0175189613787008c3b09bc4f8446588ca02ea30bc26f0d4d182e33c80ba8c0b09bc812460384de3e0a115c26f045517b6137917a8abf157c05d40d381a602ea2efc26f21e9177613791008ba709bc7c945d184de3ffa2e7c26f20451736137903c8ae309bc2b845c984de1c922e3c26f1b7914ae29580ba8b83170405d4297852e02ea149c29301750a2e14580ba85230a4405d428f851e02ea06fc0df01750a3614680ba850b0a1405d4289851202ea143c2870175098e13180ba81af035c05d422584de0892113c26f044d088e1378222857b09bc15e40e784de039a135c26f04d50a8e15180ba853b0a7405d45c58b8e02ea2dfc5c501750a6614c80ba8b7709bc2e6426184c202ea2dad261017514062e480ba894b06647ae40dd81ba02ea138cb5b16be09c45a94387803602ec1d983870aaa43fc34c83b50ef50ebe1fa858a870f0ed400d8725070e1544113804d094a003440480bb03d206a417a4387876a006c05d838721fe144c6c087570766041666881051a1d0e1e79b838700361c9405d83b5075e140433d9225221e16d2280c01b076a443414f438780363fbc84083870a020ed414f43878036088c007800d044a14542898fef1e6e19ec2dd82e3070e32d22ddc67b0036442a17ac73110660bd41398c3f092a32f22dac1e90b5b20cc17a8281189e34c424a8d428b5334d4641827f19c5145e2d5852681b3) (ReplayFast.packedGroup 6 0x1fe35b803b0d2e16f401a807f107a178c2df827107b214842b483ed00da44c413d407f80761a5c054403b84f20a8401d803480db107c938404f80da0b1c35b803503fe141402782830d320df2027c06d03fe00d4163807f009e16fc13c827101b61a6434b8e0108c6032c15589b6809f00d403f806d03fe0b1c35b813b06920a8434c8697009e07ec0ba82db18860c94117406d858e01fc01a80b90d321a5c03680c9054e032e63582f10f51032630185be817309e4036c06d00ff01fc16340b7823608aa03fc06f0d320ecc0d482ec80df10bc01a406d907a00d202dc0e52199012606e801b040900d600d8501054203741608278806329f46728241190900ae1c68118801f1734015800e805f012406f85d304f100ae0158ce71a6a048c605811d186604945e9881b03f203c2016c04b0ba1003e00782c88057003c44d4017881a162a007c02b17a609fc6198017005e34ec0168d3500ae003c64381110b9a0aec13b4017805e34ec0078c87005a094400b402f96fa00c4288802f195e08e411d806f02e2343a017c27f186600bc605800f190e00d4018852f0a9234c402d8bd3048634d41fc84310db64a4202dc05b00da350202dc27f186600b48688caf00b634d401885491a6200bc605800f190e00d415081110962078422a8431013203d437386df019a1ae415d406d80621524698802f181600b469a84310a1e09fc61985d708b22b1c6c2858a806300b400b827f18663864657800f190e00bc60580990222090c3978d411a6a016c431402b827a00b2007c5cd068a00b40078017827a2f4a007c27f186600bc6058099005a015c015800f1a76152c00b8cc3050a370c0c485c90c4a089c6578d411a62003402682090aba0edc6278d0f04de0bdc6a18d030a7e05043048f6b0d92163c3a7888b04d5005e0078d3b0a9600bc605802b04fe30cc02b80990222343c8c08c4f002e124c0188d43092a34c43db8feb05ee10ac68181410b92082c03f4031860a0eaa00bc00f1a76152c6828caf1a1e46046278017003600c494a806d069a0ce41a3914101721902036cd05195e152c8c08c4f00621edc698827f18660b1c0178c0b0056015c04c8d430a7e01b40a980cb1a6901b61db820b04fe30cc0178c0b01321afc36487750e860f1c70a83f502b63502018c01b04fe30cc0178c0b005604445bd82e905ee340c0a080310a1a219c3d8800102c61cfa018c141041600ac02b80990d7e1b0436486dd0dee1b9c3a180cd0192058407a80f304ba096c20d81d30b360d4405b4017801e34ec2a58d0f2302313c105802f181600ac13f8c3300ae02642e4862504de34c417482f71a860edc68181410d7e1bdc3ba816100fa2062007c27f186600b41258d0f195e370c661800f002e006c5be8e0a802f00b413f8c331b86330c00780171a06082c0178c0b0056015c04c811106060c146278d43028200c4698806d09263fac215807f819a1b8436e86c30e760e9a036cd3507fa17cc6a0832d218e43741b28d2900da0ccc5549169155900c624a8030802f0bdc00b400f8b9209bc2f08d311a86313c24a80310282340c17b800e805f04ec016cce7005a0d8c6a0402d805a32bc0178d050b5500be6738c8704f20a8c2b8802f1a76093c13f8c33022204dc5e98d3500ae09da017c02d195e09e4151857101ba321c673827f186604440c28bd300ae093469a81a121da34c42a48e18805b16ac2b0802d09ae0a8a016cd350b5609fc6198ce7022204dc5e982470bba03740d0802f190e0a2c2a58cc31b761b54437802d189e4604687402f848e016c017807f0daa1b5c395872308c117762ee857104f117762ee85ab9a76203c673427f9a6a04bc605827f1a6210c422985cd026a339c55a82b114a109fe09a812f053e02ac1518d3519ce116c02885570bee09fc6a08d3b0ac2174c2d590b51b3e375407e80d889e31884278909a8c0b04dc15145cd8766343a1b1c5f71a6902a632280a924c50c1e2e6830706c616fa301c2710cc50f6605280a304e23802183c6990b9a29ec394860304e211242d083d90cc605142e681ff1bfa0c1c3a245fb907a09c22f6c2ed0da10f0e1da82ba84a7094c1e145b58e0e26a22c6c0350d41147629c8f608637147428a85330b6909de017831a844b338c4468ce882cf16942dd404f8bda3c5c245804f212a19ac16e87290a3216340b382250be609da027cf170d6e1a647408e77009e17ec2df81350c0a18bc1ee84430b7a1b92302c5e702ce0cec00080e28bf7112433c45ed8cda16c641e85be8a6314c464644ff85a622ca220c245193d08861108d330bf6338a1b4c4ff18110386024855101c106a60d4880904cd08ae6168c27092a306a0d4c1a9070e099a0d4c267003617240d4826705fa006c1b48881076a006c0f487ab05e906a6133801b06d208ac83985ed0c520ed437c81a900350da62e6861105fe1a64321862908810d8e2d286990c0509fe2fc85ff19cd099e1da801b06d216fc13383630c2d099e13f8369076a16fc2d2801b062a099a1b4c27f14f61ba21b0c0a51f0d0bc61788c4084ff0ed413c836906c20d8c00d827f0c090da61da83688ae709b42f490488a6332cc1208cec87872f1c8588ba2838b07140e183c2838b07144d044c384862f2219fc38f067d0a766af80af053912ee29686b4867f066419f445f8066)) (q (ReplayFast.packedGroup 6 0xae4114869b03ee139c072813d01ea456c237857d020e3462027cfeb008a155c84e822903ee237a01dc02d0786038401d82a3019e089c07083c300760a8c2aa80e107860bcc01dc03b014a00b4027867c807703841e18279005a013c34481051022173c17b85c904fe17849338e8119c200ec24a8033040e333a082c0e107860412070c02d066e0f0c1848a7b005a013c07a83c3069209440088449088e03840aec5df09720574436846f01e20d4415482a716ed0d4627284e316c22d8c1fb8516869b1a5c365434b89c206142254349809e1c7a15dc2bd0b7d013e15d804e819b105c06680f084fb3014640827d19c1013e1e183490612013a1a4c04f005a0cde2a8862c809f0f0c15d8337068a013a19bc3c305760af415142f385e60a7a18ec4bd11c10bce347869a858311f40514251841e084c008410788fe120c083800104a1013e672804f18110af62ef802c857704dc0164275a1be0b3c1044273866e03d2129c2bb138107fe0ff80f483db01c41c9412f80be010c04741258582006a089c5310d4a29a206cd22701b1041e241847f13bd039e12980e481c715942b0847281b7116405140d18b7e0a8c32685c70b4a1a5c21940a782760af2051c9bd00020622050c111057900be5e7802f1861012e071800104e900b61e1802c805f046c0898c06805b09cc016802f009611242a783e10cd2039c05180a70e52140c2998726805f04bc139816305e600b42a280f501a2028413f80db16be03c46fc86ed03da041a016c12f01ea09cc068802d0e3e17440179253063900b6139812f01ea034405080f1005a19542d4402d825e00b407a827301a2028409286550d8900b607a80d104e600b406d4347890a338a097c12f04e50cee299869a84e709cc14f800f067604fc2e981be868b15f4072433d9c1e043a139c33d0b7e172419e827301e20d141a384d70b7d0d1e2b2841084e70c8406d834707f22e4c1398bb6868f30141398cbc868b058c19e85c90b7d0cf6323833b81aa03d2164c2b5059108f633a869a819b2ef40668ce483ef0c1423a41c7854615341964057978a30bc02b8c2f197207dc68841bf837e17f41a2412f8276039409b833d001e0884097813b01ca04dc19e8d05023e003c07281bf038e2f5419d8ce8838f17bc00741bf8692338a097c13b01ca04dc19e800f025e09e40df81c71dc6029411e83470bfa0d262f88d36868f04bc09d80e5026e0cf413c81bf038e3b8c052823d001e338c1a2c5ef19d108f687c85e91ec2162c11e82311b050cf640481bf21d2071a124cd0d19a20924652433b848e32c2066c3fb19c100c601880cd19590cce6718ce507ee3382184c5bf062a0c22196c2a322c616fa185c29308a50c1e19e8ce2860712442cc42f587ce03c2178c48102450bb6280811c85bf090400089a2842b03940b491bd059e39bc28e8403042a0b6e8e380f0846b2494000823485af0e84101413984f204e4150405b869e1b3200dc01b00b5071600d81c48593006c6ee40c180360302160c01b06fd0aee00d837a854f006c1d8417d803605f2141c01b05ad088e00d82228503006c36341db8036076a13fc01b054d09ee00d838484ef006c16d427580360cea02cc01b00b103a600d80e8847f006c11f426f803643c2135c01b15ed099e00d8b3484bb006c43242058036081212dc01b1661094600d8b2c849b006c599424b8036260a120c01b146908e600d8b0c846b006c4c0422f8036261a115c01b13b9082e00d834c8413006c1cb420380362ad2100c01b12a107be00d89fe83d3006c50841e1803624ca0e9c01b0695074600d8394837b006c55e41a98f5a03920d0c45b08920a6a0c4c01b156d0616245815d1b8905963078615061d058e11a8161882e03c20adc3e71b06361471484e1084a178c2b485610b3219bc1d683d282a710fc23c8b74828b18dc73b4141883e048e7fb80f0823b006c35e41198a4a0392086c01b080a2a9a085c01b0b6903d600d82c881e716dc00740f186ee006c55940838036142c363808281cb006c1a240db99c62ef41fc8ce0819f00fc02182a2819b00c464c824f18b9032e00d847f13ad0326151869304f102e600d8a98816f01b46e692628153062c0b281bc80ff006c4db404d80360e42023cd9f0541006e101804d04ce006c1d983b5061617b418382a3008e0e0a026c01b0b92013440486550e3e029c225404d8036172432f81e9070e01341c485c9053e0ffc30e82f4809b080400d85c90cbe0e1c3d582bd03d2006c2e480a90b5a013484882270a2601fa054c387003615548aa8227001a01fe305829e80df179c0b5404f8502003a01dc00f187e09d462040358b72003a008c011009e00d41d981a905bd00d6037801180fe02e401d8449016e1a5c34c85c3009e00d40ff86b71cee004409d812f026e09c43c090990dd61bb4054810d0bcd02e601a82bb0b7d02de01a82bb00761a5c03f804f006a16fc13883d91c02162c34c80db23161a5c0548591089247aa054c145091e0c4203fc0350b621adc01a803b0d2e01fc1538699088e112473b80a90bf638046af8d510cfa20f43c08bbd03da02e40008033016e23aa05cc1ef01d2337a054c66303f221a203fc6b700761a5c34c804f006a01fc41e85bf04e2180c1ec86531c020c4441e85bf0216074433e82cf06b60a9c66f80d1019d) (ReplayFast.packedGroup 6 0x91c08e84a10602142a0c0c1f902f30004100416f82b2094c0fc800106ed05660fc801300021adc133815b02de00cc2798159055208041cb818082b307e40ad816f0066004c000810d0402070c27980010d6e099c13684d102b205e47ec81818c323b3a0bcc44b06ce113a0b7c2470289056e0fc80130002080481480b8810f021c45940ff8b0a141c1844013802613e40fc80010402134407f87df0efe3ad4310810d0f32365c3ce87211cce1f343f19013037903fe2458013033203fc32c815b1d0222843cd415b8e4204340fc8001040218647b487e30f4e398407240ff80261a2408e401383f2000410084d103c2094c35b821b037a0434339864b072e03940ad87df094605bc2be81811e661f2c3ea83711cce388c2558179014603fc009415b838600040de864b0ce613f401d84f31d9e18640c087cd0e16365c16a815b04050e5e000814f02b20e5625187de8653063c19440318062086610c82a280630cdc2df85a505720cdc018827f21c10e4e242831b08fe028a1c8c56b07e50e2612e8387843e03c21c2c34f0d090be635586af05f20efc1b54383974215942b0864486ff09e422485be86fb46f4086437b80fe1f7c1bbd037040108de7be823686cb0afc04943638b4a0ae21adc2f504950d4e12d801d01e10c1e3118306865f0ad4197857d073d0d465b18b43022e2d221a4c41f02210cee01d80dd05c90cd6153800e82530cbc37887bd025231b407585d725490cbe3d38e8d10810cae01d80dd05a103de07b88b2865308842624325843e096a18dc2f508e50c5e12384a082230bd4237409182220242047c111011d04260888108840b044444740f582220812044c08901e9021604280f481bb037407a413b827603d209ac13501e904f609e80f481f703ec07a40fd81fa03d207fc0ff01e903de07b80f4826f04dc07a40f981f203d2098c13101e904ce09980f4825f04c4097402b839600aa189c4c909e10c3601d8316861309442bc42fd84da0cea060c03b01810be691384d485e700ec18d41678076059a172c03b0d7507f601d81fc85c700ec33f42dd80761462168c26d089d0ae601d8648856f00ec2dd42a9807612da153c03b0e510a6601d82dc84ff00ec28d405d8076017213dc03b0c6509b601d850084bb0fd41ef40f1882a03c212dc40f01e1092e20880f0848f0f2c078423d879e03c2044c08901e108e620480f08467101c078422f87a203c2115c3cd01e108a620580f0844f10340784085810a03c2043c08701e1022e04580f084430fac078421f87d203c2104c24b0002249a103c2390002272a0fdc25b0002278a0f4c69d045d07861d4825c83af09ec11541af835e082a0eac00103dd06e629c91bc82a319ec01d84a30c6e39dc34381511c0d00f600081e904a600f40f0417183f603d20adc48d078205640e18f4b03ae094c05a8626829b32ac2618c7c827f04147b18f890c5504e635b825282430534089c623058d04160008fdb0fbd011e43d804681c31864310825301a700ec280823c81771524397408d807614cc046401b803602967f581f70f6d0236295869a809f0884007401b85721edc7f580511d02023400d8185003a00ec052869b052e02bc1078f8d00ce013c1f240a581ca023400d8557041e007433b85330d2e15642b38cd9014a02c62fe85ef19b502965e78ca7048e3352046c2b91b8e00747fd8feb0aae3a046e3808d003a029401d820f1bfe0c5c17e905e815f0484056c13f01e9029610780a4803700ec14282910526371c0288557030a083c00e82b90d36360427386750a660fa46ff811f0ac63fdc26c804b0036082468b40a58d3637fc29940958cae1312027c439015a1c9a00ec04f003a02367f58f0b043d00760278045003a3dd434c803b011a127c046889a803b013c00e81bb036a0c4a00ec04f003a22440da8e80803b05dc0278045003a02540468087209e22cc15084910d363cdc33d80b0812b013c1ed879f012a3a0200ec04f003a10b41ed401d809e00740dc809588ce17b200ec03b008a00740278e811bc214541638f5318860b9417183250cf61192027c095026e013c05280af012b039400c804f213a3d7c031820b04650066052804f008a00ec00c83dd07b61a1c33d804507ba144c0ea809504da04e200cc04f008a00646f080bb03a6011402780a5081200646f080bb0c6a1a6c27180cf0622034c8478f5e81a704f430240cf86560ca205dc63509520c3200cc0a5009e42742458ee9244a18dc33d86770032129c85790930a6612940678f5c8033029491283531dd2122c027803b0032021409c821301a602be09e82a28033011400c84cd03a6196c29940a5809e427402288910f26102405280bb015d006600c8f5e8177074c25182f9091600ec168817101ca038404281050abe14ac1f28da3094a02ec197815b02261adc00d415b810a150a082c0850a86084c09b829881c300ec4cf808f0032157a057c8910f260294022804f015d033e19a8205027a0462057c03b0c6e129c1a984a309161a5c067808501a60f94057813d0b7d033e31b84a706a603d468586b7040a041c2ce815a814b1e4c20480451122013c34c80cf02ee00ec0529166819f417c37d40a58abe368c3a0855a809f00ec027828d052e0a4c7f58045213a1b3c0fb82b701c9013e0278dc708123fac0228557213a)))) (q (q (ReplayFast.packedGroup 6 0x1c0044059800e016402ec6b70011016602e800704a6016416b85b7058e44b400787e712ce4544388897c80bb001c163805d000200cc77a879d0fc644b4101405d800e04e400440319e8a07ba00cc0bf0076094c27c80070b72003c02e801902e207fc01e81c100621f9c38881d9029e01cc70b8032806300ec0038253022647ca00cc03b04a616e40168071017a006415680bd0076001c12985b9001e01748318001038609ac67580a7181d006615684850af604ac37a9254800f00640038031055a12140508ce28063001c05f8007005a006405e82ad0142338c5f8847f0932004e1a480a2800f006400980d101d600c407a800704a609b434180b501fe094413686b701ca460c19c82b320f602ec5388121065204fc0c585a31b8222ca09fc26d1efa16246f690550d3502ee17a864501763cf207fc0b50062001c12986b701a2006400980f501d60644072918301fe0acc10f85610c8a09b453880ff1efa04865b181c916cd03fe13680fe816b0344018800704a609b400c801301d60394159857d19e611fc051808b85ea0d247ad881b01e1001e003801901d60394164851e800f006400980d1006203d4003810d16ba15d40f084f90d1203ac000811d024238d434080b90c9e02d4045816d049600cc0da808705923d642698efc81170f0412386650065021e0458086816b087c11082330b4637c422940078002004c0f786890032034407a80eb023a048441184870f86053c05a80b900aa001c060c229222d020626081b101e100c6000801901d6020407282b3006203040da81b10afa04fc071cb63046e33ca060c0310102030406882f501e2092c2a4858501a20bd407880310032004c2b1856101c611b4270842706520652060c019002600040f78203014611ec2ca87968103006400980f50032020412980e5024215f433087d30f7e03941598001018204fe24182028183000430385b704050206072834301a23c2c01986b701020bd41a981bb063e0ce483d872f105a4af2040c019020e13242be82b300021adc13386670f9636e409f8081018207ea09fc013000209041038bb50499030600c84ef0181049e7c680f082071bcc3df81271e9e181a008c28705220042075c89f0031034600c80e5012f16041d78186806305e400c8013033e03d200cc00100620064101407d837e003a00cc4f700fa0344018809703fe004c075815b0bb60de412986371cee0f0400c81030b6636040ac410388f2106c21b8d7d0f0e0f8c3dd860101e103ae009800103de01f435b82530b6e025c23c80eb083613dc06880310382040c0a9810d027e10dc21e83c1016a39dc45381c7027a0584125821f0b0904fe0f080d1091607fc3c287891b721e9c7468f65027e0dc43fc821482b700040de40eb83fe05e2068c1ff0066004c00081ef0402070406886b71ce2094a068c1ff00660004075820080fb00c404b81ff0026000407281ef0402080c0bf847700fa133c2c08ba908d100c604b8031075e0f22018c09703fe004c01880d102b3043400081ef04020eec0de40d18062025c22a81ff0026000406883c1048e07bc100804b037a1f7c457848d01721e6416781e506e208c40a2c32b0239034619d811c8063034401880dd012e07fc00980010d6e094c0a281e106f6091c0b4824b08a6087c2c941458d6e094c27c84fb000204340e28671028a114c2278247083200cc24484df0731034601880dd027a03442298227009d0346136803101ba04f414d8085011204c404b80d10f56051429d80b311660b4c1b681518d0204720a2c26d04a613e42d984fb021a19c434887e70e223d2c0a7831704da094c2d984f90ce21a443ee8033062612241e087b3032d0346136825309f216cc072803101ba04f414d808500e207fc00980010b7e0964068810d038a19c434887dd0fce1f8c3ae87110f4e0d5c7a582c5029e0c4430c91b281a3004c000826103de08040d187df07ca0c5a018c097007600b4129813d026e16e4007812508fa022404280e5066e0c5406880310ade0472092c03b210a1eac1904105883e3d6c2e2844d008a097204bc1ff000208040098001012e04140f78001023a06f400087591daa043405c8637055207840a84105812e00043ef800101d7004c0f7817f037a192c79f80e4812f1adc12980c10382025c7388032812f03040bf81c10d6e094c04b8681021a4a0c6dc81e301d6028c27386ab08e1025e35b82530026030400080a30206041416581690172025c086410583c205fc0e08001020a14e405c871b0e32078c7b280eb06e212bc23941039e2e040a082c1e1037214e408681250779040e000863923ba097c73b82031d5a08ba060c1d50027004c0b840bf81820cd2009c1590002080c082811d02060004009814f0729004e00981f9090602fc1e08145020600ca05fc0bf1f5a1f3437f813f8002080409f80b8820b040c0ad815900660b6c0828139017e120c34485b702de1274086416f8916072c1c687f912ce4304609410582b20b5a081c15905ae13cc24980130002120c05f8181099602e40c1816f037a175432884db09ba041437e86ff0da6399c3c387d70d3e040c21e416f8d6e40dc129415982b605640e1816f00650b562ce83488387091c73b415982b2094c000861902de070c0868823029e0c5c3ef41c382de056400980010fbe) (q (ReplayFast.packedGroup 6 0x97403781d305ee4284086820f042e039407a82b3006606642be80231f1a1c041008209225211fc0f480e11aa9009e00a810d078200ac123802700df05c4035c0e500c315f4030825300c627cc200812c80c315f413686b7065603147ec86190cc21f2c7338d491cd207ba013c02b00a2005c0c2820f00c2009c14880d701ca03d415981930afa3e3466b40278d6e09b4107821705a23d6c21084231fb2161c10f80e501ea16642be80230ac615a40698d20804701dc159857d09a2008c25a8026804701dc159857d00463baa030c02b048e005c00a810d00a2039412982b30ce215f403080c30e01018e12987df01a2104a030c07719a2342c5e28291112e2fec08b8c2e80570ebc00b80e50afe0184102802a80c301842ab805104ba03942bf801701ba018c1498f5b1a66100c23e820880c70394057809300c60922030c05101ca15fc00b806f00c203ac09a8cd680c315fc015c2b3113e2efa013c25708a2199a00bc1ff01ca025c07281ff002e155c00a8185041e091c11c822703f202040dd81e7036a00ac01381650b26149c36585a7052205aa015c2b3021a196c04a85690162074417680c50c8a351c89480ca804f04341078027061e184c2c98527084213b422780d70295009e07282b3041e183417f85930a4e40bc21086b70afa113c06282912252038c04580ca802f155c028801503fe0394159802700c200ac1c380f1044212fc072857d002e08ec0354017841e005c2c985270842113c1488ce480d7083c05485290b4622cc1498dc0805703942ab8051005501861d7805100c201540c2820f048e3e3419c818f0b06062c0d982e7116640bc21182d080c3061403d402781ca07fc2ab8185041e009c14b8291105201ac030407b83563e32035c557041e0ce42ac807c80c313ac1c380f102d6117417a88aa8057097403d80651789009e0ff86cb0526035200bd0a103b900560158015030a053c035802701ca0acc5ae820f00a222cc00b818f030a01841108126802f021c00b84850afe33ca035c1cf01ae09843a3829e802b00ac00a8027029e01440c2820f00c23bf407a81cb03263b0c2768445015e0424035812680c30394159807b177900ae44f8026802b009c44f8027040a0144047805f0692005410780e5056603d4015804b0bce0e4c67b4027804e0182037c05f0125019685091811d01018606e806500c202b2032c0dd029e0a4c1428ff106da0bdc1b5806502e209ba032c6b305dd009e06e814f00a2155c0c2820f00ca13a40e6853b1fe2009c195806b0b821314033c52d023901960a78051030a083c3a3806500ce01bc1b5868d05a603dc13a406f84c2125c3bb81f30739019e2ab818501f6019c07e826f050a01bc6b1858480cb03740a78557030a083c032806700d602cc131852d098902ce0c28747016501960c2814f0e8e03740288065016704d414f406584c2125c169850b073901860988185029e051406e81510e8e005c0288557041e0184032928904c205ac45986b30eed019634680b309fd01860c280510aae083c042806100ca09740b480950b2d054606e80510aae083c29d8ff1010a018403285c104ba14b46d14145828a005c107818500a2053c0a88747027a01ba0a2c4e902890546761841f1bb214ea0a7c67b02a104ae1c5810c8243027c677804b05ea191416b400180024392085c00121cd032e00080ca81ff00042c640eb8002042a074c00102f9034e00083b881a300040ed40c58002075a05fc00104ed02f6000817a8177000406240b580020552058c0010701027e00080e8813b00043b940038002000a046c001124101fe00089c280eb00044cd40738a9e0ada02ec2251a6617d469b405980ce0652024c303116500ce7b882d4802309b40198011009d00a617980d310620232008c033005209b400882d11eb610847ec804908761794691404985ca066c123403d8ac201f2019c02904da00ec44f83af0c3600cc06b9105004a151c1d58ded224e1bbc18b85650ac606bc018403384da0b943db82a2802300ec008403199b202c468e8cd480530cec136832b1fb200ec06e8f5b0d6e012c2f381ff01ca082c2be8d2107560ebc12340078b5e1384707810f0a16064c00340198002088c949809c8013000403f400789d213841ac88dd1ff9000600480290032001c00086b703f200cc12984c900620b1a014c019000e05d400486b70c7e00cc1299007058d006602e8253000e00040048073007a006474084a11c2e400c2a986111742142c05d82c704023a440f74019807a15ec00c825f013e016400c83d51e2e3cf412f803d0af601cc0048007096246f405a4019807a15ec0398007001200a403a80bb00320b641c580b4803301d405d80730012017402c8019000e05dc8af90031c3e18f46e5852d0a1602f420f8049089902f60038319007a01cc004848b07e613140ce820d237902ee01e857b013f061c0ff4075807a122c003805d17423df4801814303563a9201ec059000e01740e1900300ea01cc004800700b2070c02e80bb1b96142c18b8247005200040b081b5013e00f41b882c702ae080205dc059062e091c0398007001200a400c8f1704be114c0b080dd036a027c1c680f480e7016402e8253021a01cc0e1881d062d02d68b38d0c80e701742bd8253021a001c163862305c10176003805c8013) (ReplayFast.packedGroup 6 0x11fc009802d002200a4018811d009a001c0208195001600b401486b3015100c6008811d00961acc01c402d802a00a40038485028200441c990c500d60472014c029000e005424280110426038c04b802d007600c40a08393021200cc862800b044207e41258549048e019c05984350b3100c6014802d006200ee00b828d08a500c62b080291b3e00b401882891eb500c66f882a2805b00a404b80e30426001c00a848501be0a1c14782c9006215842f18d9f06920bd402c86af16be1312014c01500520d8c01680250ae201f2016c02906c6001c2428453048e429c01640298052009415d40298052029c15e82788053001c13d802d09320e4a012c0a1000d005600c80070592338a008c01904da004401e8011007609b404580d704a20054012854b05f900566f6801184da0944008803b02d602ac01485870842057c00a844a815709b40b5803b0116001c16480d700221a0c12885690ad61adc2f3884d1b0e01641c3886d098902a617c810c8107020c08640a5869e032204fc34f028d023e06c810c804300840864089869e027a00fc01f021901ce1a790b480d73d0408640619b020432029c21b021901360e7810c80971a0408640418396043201cc36b0219006644f80078032001c01c80e50afe0b046994039875e0062003c0070032034c01c84530a920e0a01cc007003215141c140078072058c09e80068073001c09e80d31eb6001c09a9263083e023c2a782dd002e03948638068800f034c025811d02e2034c00c800700720104056804d021a1a1400b800900ea0dd45e58d2707f23492026c29b011617142e0852d0d023ff402680ef00a612cc146836a80a716fc05781a901ce3d8413283271edd013614d808b0b8a17042968ffd002e02bc85981a88083034c14d8039011617142e08007003201042df8017101a12ec057801701d60cca020c03903fe0104130810d0012023471c80748083034c00c80070072022c2e2829b0b8214b41aa813103fe15cc3408ffd009a21ec0588f610ad604640298061008a010406180cf01dd0186069829b0032097406180ef014a0a0c45940538916368c20e8dc90ab606b429d87470941013600c80d3083e01b40478105089a0f5c06c403981a600640168039009a16fc2ef857b06d101362d28355057201cc05440078d66001a025c03b04da022a003c6ad003215ec0698039000e107c322844d09720fb42a78089174216fc1b4801680730a7c353808a800f07fc00c80d3000e0314092847d03120b7c10481ed0059001e0ff86b10032034c00385bf002e030c22684230072010c1b2403981a60cf405640078b8a07fc35886ad01a60a6c00c83550072030c2268361018e46f4020804b000e02b2025d1bd00821ac41b240418082014c86983af03a6046201cc01901a6110c044848b04ba011488880ac8033034c06a804b0536022c13685c10b8a01840268017048e0dfc11e844303fe01ac08e84bb0112124401c817301661424188801880d7034c06a804b011609b408e8171009a091c1e0868100d60432044c35d018d013605580d301862034030814101aa012c04585c50b8209b414d842b03fe11340b880670846029408780ad011208a407588b3098a156c0a1814909420374026868d06aa3d640e980b281bb1ad4118812081570184025801a80c30354069806101861134274841f1eda02c4192406182e207fc06a80d30096022c1e08017048e0dfc11e80ab10f6179c0588f61070e046404281d301ca082c030856f021902ae06980d50096022c221823d002e17142e0829b06920bd407e81310d0a03c429d85610aed012e09e80d30096114c0618161049637c42608f7c809703740a080ab00960354072800903fe05c406980f9054a0f04123823d00c204348de806503a60e8c059876b0c3246d2055c17103fe037406980d501f2039407b80e12316460c19c80fb078208ac11e80610156347c086814d0502074c8de811d06560d34270849b027d03ee22985d9049503e600b830a81ef03c41c38a73044208ea071c263021903861238453049615946f840dd81aa034c09a8349016205841c38017008d02c6258820d0ac20e9443d80b108a503561e180d301aa006c06980dd04fe21ec0fe859f069216fc07c826881bb034c10c40d58076094c2dc800f0a8a059c15d40d381ba04dc01640c585560022061c4e1089902e626b83af0aca092a059c53d0db1022e04584528163005c1504041a222010405640af8ac22e82055c5630b0902a6842827d07ee425a052c2bf1c1e02b204bc2610219024e11e8160811f0fbc07e846e8117005c1514081857e024203dd129018901be32c811c80cb063403a40598326016202ec2cd173e0bac6334057863a13140f584ec805718640154051815600ce02f8108805715ec851839e802f005c3db401b80ba08942ff85f71a79005e00d8017113e07fa00dc0151fd6005c2ab801b041e18c40fb81ff001203941578cd5023a15f40838cd70a72346c018402383fe03940118027855e3342011c09d01ca02e47f391b50e31005e00a8feb0036085c00b80e501ea009c129811d056615f4011850b046a0fc40864017802e03940048d0b0aae014400a81a50afa0ac46868cd1044e047c142813500ad009e17f8a44802f029400ac0510aae06141e08015021a005c013918100ca))) (q (q (ReplayFast.packedGroup 6 0x94c072857d0cc21f343e987d51cae1cdc711811d002a16dc27a868b001e19c42a6812b005500562be8019003e0ac42688255045a0cfc0d38014806f009400d400784a60394005857d0cc216dc2418f14800b00340044003806a001c29b8005049e00dc01f828f0006301a01fc09901fd00de01b857502c600d41478289015a16942ba854f004600fc00d4037800604c4618400780060d546414005806a0a2467180038bfe000c01b803505121694002800719c1001601b8035051e0d542d282890bfe17cc2ba80cd0a9e008c00880ad007e2fe46398bc1017a00141b9403f86aa00d414482130352039c93b856d03be1abc34c8327061900de2fc800e800717fc2fc8037000600fc16185d3185602d42b88bf6807f0f0c001c0370aea0f041fb81610a6a17cc2fc8003007e0a1c1428c1917ce43245f5824501c900fe00880370bf217fc29a83f700062fdc1458c71058615d41e08161010a03948638440806f00d414785ff051214d41fb8bf1000700442188037078a1de4001403d85ea096a003c0070a9e008a00ec0f300150036005800d007a094a006c483003a07e4072800d002215f415a91c30ed61db43d387bf2366181c30c85b30d6e01ec030403d81ca15f400e82b5002200348e1876b0eda1e9c3df91b30c0e186431186210b6e0b1c74c80208067153c88d8025024500761a28011011a00741298033065e0392019c5b700150076008808d0d6e0074325807e803b0ad486b87d70ee20e8c006c01d01ca003410581d301ea00f4129803301060472019c57d056a44a410e801f025200ca01ec6b70112014a006c01d001a094c15a889f03f206ec0db830700ca0154163400d8d6e003200ec2b5113e3352003c007003900ee003832c8073001c0744035800e0a9a019c007159900c60038e92805f001c68d402d800e1972015c007227900a60039156804f001c14a4025800e42a2011c0070b9500860038ac8803f001c11a4019800e080a00ac0071405004e00382a700690046241800a801b07e405f400b85ae001e0058007001a227c00d400d801a00440038015002600440058161048e007a009c0110016004c0494015890a0052009c007090a00440068013005d0056009802f000d004600c80130016001c0088043008a011c2b582c904b6227c42640118032179c009800b000e004424586af057e00541238453064a21ea00ac3910041004600c84b10682179c00980150016001c00884530186170443d852d0ad6096c010c1e701010046006801909620d042f38013002a005c12e8047047215a495786ab0022008c00980070592227c1a84011863a015c2118598801b0064258820d0026004400390c503f20e6c010803300be0244211844d048e18ec0064021800e00641cd8013218a07c42f380150042005c00f8047091615ac04a401f803212c40098015002e007c02340218016058a00fc00b071100360098007218a07e4019805100be04bc00685bf0a8602ca00cc019003e004c20f844d002a3d6c0228429078216cc0038349090a041404881b5059200ac740401f803e004c20f844d002a005c003889f0709007e0098f5b003210a420f844d008a005400f846b002e002c01086b3047e0d7c1b780248043004c20f844d002a3d6c2e28045085217040088007098e019c013809700420404271802383ce008a013c0490329007e00a85c10b8a01b405b801f0d66023a00cc019002a004c20f844d002e002c01481a88027005400580070032004c1648027019a005c1bf81a91ec200a613290c6804f001c16480190016213400980150016009c00b8297069612cc1928f3d1ed9009e0098019002a035c06f800b0022001c0af8029064611ac12d81a10456019c01340298032004c0af800b06924abc2f385e50d561abc2b6856b064a009422280570045009e02c886d1bad004e00c8012804b04640dd81a8804703d40034015804a002c027801514f6005400382ad00161124066803f04fe009c19982710f024264375802905ea17ac35580228053002c12d4027802a001c156800b0892033401f844705320b8c0ae85a10047357c10840158016013c003801303fa16fc2e981148027006c005c00b0022001c009811d03a6196407a8199071e00546f891250aca12b200ac0130016074c003801101ea047404191830032094c01a8015002e016a00ac0150026002c008845703a6047400380f50106006405c905504f201cc7e540158016004408e801303a6001c07a838f0332196418e81f5254a3df427491250b12112a009c0150026001c07282b30022002c2ba83af036e027418b806301a20f048d9824b0fa60bd40c480cb01da040a00ac1bb0015004e003889f0022002c00381b7075e0c5c7ac8253037606cc07282b3060e0b1c1a1845f0c422dac8b98ca117862dac1218f8d18e9002e0048d0b00262f1400a81f9000e002c15a811b236e01d200ac013000e039400a820100ee2f1200ac00701ca227c0134013800e039415980190026081400a81c30022001c01380d119b9005600380e50566449c0a0802701963352009c0190022002c0098619086a0ebc08e80c10045004e00c8011000e0394159800b002a08a45af81e70ac6047426b91831be21aa400980a50539005600c800701ca0acc1a34013894e021c04f8079058d002e0038015090a) (ReplayFast.packedGroup 4 0x188c44f80e50bae1504000800d17c211c406d400d8266376c5ca824317d10006085800101361b8c0998ddb00b9001e0038345005e03ac6724007800e0d140178015006a0a2401380391a5e3214660802b1811001e129800d002a001c00f4003802a094c31180210a9e00940018027006a0a24017801504a6187c01b801101ca15f46668c930032305a01bc0350a9e00946a98c91199630542be809b000a03fa010c01504a6001c020802f0042002c2408479007a028a010c01504a6044c0018027006a0a2400a82e9004200946a68c9119963054015c53f00310086174803501ca009c144802f0a5e00842c0813d02c100866648c11191e006604d8000800700bc00a803504a6001c01b828f0076153c02080030032008401f8cf28043008407282b117ea10c46784019803200ac6994041801a007a01fc2b101c900e61298623002900de0048037001a16fc017813702c500de017854f006d008673b8621004100ae240803d0071007e73b80ba802b039401780070afa34fa003c619002a15d412986610f9a395c08e800710a6002a003c619002a001c2a3872f06fa07fc0e94015802a186400381fe802b0054072820b060a01a4072857d03a601bc1988b791141005600a81bb00de074a003c0e50566001a00ac1bb03a6082c17d80710c32)) (q (ReplayFast.packedGroup 3 0x1d40018006800b00140b84007800a07fc04640039cb60022000c139001616dc007800b000e120c24084790d12000409e80a300660d6a000c00b000e12042418689000204c40018033063600f42a280248007002c0038479014500060058003000e120423c80130d12000400b835b01450006000803b0a8a039a001c00b000e120c344800108f204dc09d801d0052039c2a280310006028a003c6890002342a001c00b0902120c291842505e2044401283a504e50006000801d04a500060048001006a0a4c01780e50afa0ac46724001805e0054016803504a6000c2eb8345000e446c2a780230b4a321400d8d33004e) (ReplayFast.packedGroup 0 0x807f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25097 : (runProg 6 (evenMask 217) (s25097,get4 s25097 0) p25097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [29] [40, 46] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4010,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 (R u80 Z822 80) 112),(R (R Z5226 u23 23) u87 87),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨Z1859,(R Z6998 u28 28),Z1859,Z1859⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z166,(R (R Z4420 u23 23) u87 87),Z166,Z166⟩,⟨Z1111,Z5463,Z1111,Z1111⟩,⟨(R u56 Z2061 56),(R (R Z7454 u30 30) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3147 109)⟩,⟨⟨Z341,Z4836,Z341,Z341⟩,⟨Z1343,Z5642,Z1343,Z1343⟩,⟨(R u49 Z2490 49),(R (R Z7697 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩,⟨⟨(R u43 Z521 43),Z5013,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1585,(R (R Z6593 u30 30) u94 94),Z1585,Z1585⟩,(R u60 Z2648 60),Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,Z5249,Z927,Z927⟩,⟨(R u109 Z1924 109),Z7104,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z221 65),Z4584,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u94 94),(R (R Z5526 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z2203 u108 108) u110 110),Z7510,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,(R Z3234 u64 64)⟩,⟨⟨Z366,(R (R (R Z4907 u23 23) u78 78) u87 87),Z366,Z366⟩,⟨(R Z1383 u28 28),Z5711,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2514 113),(R Z7760 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5063 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6781,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2712 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z5301,Z990,Z990⟩,⟨Z1969,(R (R Z7229 u30 30) u94 94),Z1969,Z1969⟩,(R Z2996 u124 124)⟩,⟨⟨Z263,Z4749,Z263,Z263⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z5553 u23 23) u87 87),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2239 107),(R (R Z7600 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3319⟩,⟨⟨(R u1 Z414 1),(R Z4943 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1440,(R (R Z5994 u30 30) u94 94),Z1440,Z1440⟩,⟨(R u49 Z2531 49),(R (R Z7791 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3522⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,Z6826,Z1731,Z1731⟩,Z2770,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4379 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,(R Z5376 u84 84),Z1076,Z1076⟩,⟨Z2021,Z7406,Z2021,Z2021⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z294 u78 78),Z4811,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1302,Z5596,Z1302,Z1302⟩,⟨(R u109 Z2322 109),(R (R Z7653 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z483,Z4980,Z483,Z483⟩,⟨Z1509,Z6466,Z1509,Z1509⟩,(R u113 Z2602 113),Z3593⟩,⟨⟨Z724,(R Z5170 u78 78),Z724,Z724⟩,⟨Z1782,Z6896,Z1782,Z1782⟩,(R Z2834 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5233 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R (R Z7004 u30 30) u94 94),Z1867,Z1867⟩,(R u49 Z2902 49)⟩,⟨⟨Z180,Z4476,Z180,Z180⟩,⟨Z1125,(R (R Z5510 u23 23) u87 87),Z1125,Z1125⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7458 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3158⟩,⟨⟨(R Z349 u87 87),Z4841,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1353,Z5663,Z1353,Z1353⟩,⟨(R u49 Z2495 49),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3451⟩,⟨⟨(R u43 Z531 43),Z5021,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1610,Z6638,Z1610,Z1610⟩,(R (R Z2678 u84 84) u124 124),Z3674⟩⟩,⟨⟨⟨Z35,(R Z4142 u78 78),Z35,Z35⟩,⟨(R Z933 u84 84),Z5258,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1939,(R Z7112 u104 104),Z1939,Z1939⟩,Z2965⟩,⟨⟨(R u65 Z231 65),Z4620,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1215,(R (R Z5533 u23 23) u87 87),Z1215,Z1215⟩,⟨(R u43 Z2214 43),(R Z7526 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3238 128)⟩,⟨⟨(R Z378 u16 16),(R Z4915 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1389,Z5754,Z1389,Z1389⟩,⟨(R u113 Z2518 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u128 Z1658 128),Z6790,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2719 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R (R (R Z5328 u23 23) u84 84) u87 87),Z996,Z996⟩,⟨Z1988,(R (R Z7258 u30 30) u94 94),Z1988,Z1988⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z268,(R (R Z4770 u23 23) u87 87),Z268,Z268⟩,⟨Z1257,(R (R Z5560 u23 23) u87 87),Z1257,Z1257⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7618 u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3325⟩,⟨⟨(R u65 Z446 65),Z4965,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1462 u124 124),Z6122,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2551 113),(R Z7804 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3555⟩,⟨⟨(R u109 Z659 109),(R Z5117 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R Z6845 u28 28),Z1756,Z1756⟩,Z2780,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4384 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),(R (R Z5418 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2038,(R Z7424 u28 28),Z2038,Z2038⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R Z299 u78 78),(R (R Z4815 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,Z5600,Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R (R Z7657 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3385⟩,⟨⟨Z495,Z4990,Z495,Z495⟩,⟨(R Z1515 u94 94),Z6482,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2612 113),Z3615⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5194 u23 23) u84 84) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1818 107),Z6954,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2838 u87 87) u120 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4076,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5237,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z7022 u104 104),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨Z189,Z4512,Z189,Z189⟩,⟨Z1133,(R (R Z5515 u23 23) u87 87),Z1133,Z1133⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7476 u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z353,Z4858,Z353,Z353⟩,⟨(R Z1358 u94 94),Z5678,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u113 Z2506 113),(R (R (R Z7738 u28 28) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩,⟨⟨(R u107 Z548 107),Z5034,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1619 u87 87),Z6719,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2682 49),Z3683⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u23 23),Z5268,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1956,(R (R (R Z7139 u30 30) u94 94) u104 104),Z1956,Z1956⟩,Z2982⟩,⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 Z1219 56),(R (R Z5541 u23 23) u87 87),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2222 43),(R (R Z7536 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u80 Z384 80),Z4926,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1394,Z5767,Z1394,Z1394⟩,⟨(R u49 Z2523 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3503⟩,⟨⟨(R u80 Z596 80),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u128 Z1669 128),(R (R Z6797 u30 30) u94 94),(R u128 Z1669 128),(R u128 Z1669 128)⟩,Z2731,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1005,Z1005⟩,⟨(R Z1994 u110 110),(R (R Z7263 u30 30) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u43 Z3018 43)⟩,⟨⟨Z273,Z4782,Z273,Z273⟩,⟨Z1284,(R (R Z5571 u23 23) u87 87),Z1284,Z1284⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7643 u28 28) u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3337⟩,⟨⟨Z460,(R (R Z4969 u23 23) u87 87),Z460,Z460⟩,⟨Z1477,(R (R Z6198 u30 30) u94 94),Z1477,Z1477⟩,⟨(R u113 Z2555 113),(R Z7833 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3561⟩,⟨⟨(R Z665 u78 78),(R Z5140 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R (R Z6851 u30 30) u94 94),Z1771,Z1771⟩,(R Z2784 u120 120),Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4397 u23 23) u87 87),Z141,Z141⟩,⟨Z1096,(R (R Z5423 u23 23) u87 87),Z1096,Z1096⟩,⟨(R (R Z2046 u104 104) u111 111),Z7430,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,(R u45 Z3115 45)⟩,⟨⟨Z318,(R (R Z4819 u23 23) u87 87),Z318,Z318⟩,⟨Z1327,Z5609,Z1327,Z1327⟩,⟨(R u45 Z2335 45),Z7668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3394⟩,⟨⟨(R Z506 u78 78),Z4996,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R Z6570 u30 30) u94 94),Z1572,Z1572⟩,(R u113 Z2617 113),Z3619⟩,⟨⟨(R u80 Z755 80),(R (R Z5208 u23 23) u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u107 Z1830 107),(R (R Z6973 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 Z2844 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z5241,Z904,Z904⟩,⟨Z1890,Z7031,Z1890,Z1890⟩,Z2946⟩,⟨⟨(R u1 Z195 1),Z4554,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u94 94),(R (R Z5522 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2177,(R (R Z7503 u30 30) u94 94),Z2177,Z2177⟩,(R u128 Z3195 128)⟩,⟨⟨Z359,Z4867,Z359,Z359⟩,⟨Z1372,Z5707,Z1372,Z1372⟩,⟨(R u113 Z2510 113),(R (R Z7754 u28 28) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3463⟩,⟨⟨(R u107 Z557 107),(R (R Z5057 u78 78) u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1623 u87 87),(R (R Z6739 u30 30) u94 94),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2694 49),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4188 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z5275,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1965,(R Z7161 u104 104),Z1965,Z1965⟩,Z2992⟩,⟨⟨Z256,Z4740,Z256,Z256⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5545 u23 23) u87 87),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u107 Z2232 107),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨Z391,Z4931,Z391,Z391⟩,⟨Z1408,Z5801,Z1408,Z1408⟩,⟨(R u49 Z2527 49),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3515⟩,⟨⟨Z605,(R (R (R Z5106 u23 23) u78 78) u87 87),Z605,Z605⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6813,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u56 Z2749 56),Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4373 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1042,Z1042⟩,⟨Z2006,Z7399,Z2006,Z2006⟩,(R u107 Z3044 107)⟩,⟨⟨Z285,(R Z4797 u84 84),Z285,Z285⟩,⟨Z1293,Z5587,Z1293,Z1293⟩,⟨(R u45 Z2309 45),(R Z7648 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3357⟩,⟨⟨Z472,(R (R Z4973 u23 23) u87 87),Z472,Z472⟩,⟨Z1503,(R (R Z6366 u30 30) u94 94),Z1503,Z1503⟩,⟨Z2575,Z7843,Z2575,Z2575⟩,Z3578⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5151 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1778,Z6875,Z1778,Z1778⟩,(R u56 Z2789 56),Z3866⟩⟩,⟨⟨⟨Z159,(R (R Z4414 u23 23) u87 87),Z159,Z159⟩,⟨Z1102,(R (R Z5430 u23 23) u87 87),Z1102,Z1102⟩,⟨(R u56 Z2052 56),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3139 109)⟩,⟨⟨Z330,Z4827,Z330,Z330⟩,⟨Z1336,Z5616,Z1336,Z1336⟩,⟨(R u45 Z2339 45),Z7678,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3415⟩,⟨⟨(R Z511 u78 78),Z5003,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1578,(R (R Z6582 u30 30) u94 94),Z1578,Z1578⟩,(R u60 (R u56 Z2639 56) 60),Z3635⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R (R Z5222 u23 23) u87 87),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1850,Z6979,Z1850,Z1850⟩,(R u56 Z2852 56),(R (R Z3996 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4012,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u80 Z823 80) 112),(R (R Z5227 u23 23) u87 87),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1861,(R (R Z7001 u30 30) u94 94),Z1861,Z1861⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z167,Z4430,Z167,Z167⟩,⟨Z1114,Z5498,Z1114,Z1114⟩,⟨(R u56 Z2065 56),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3150 109)⟩,⟨⟨Z344,Z4837,Z344,Z344⟩,⟨Z1347,Z5653,Z1347,Z1347⟩,⟨(R u49 Z2491 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3436⟩,⟨⟨(R u43 Z522 43),Z5014,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,(R (R Z6594 u30 30) u94 94),Z1588,Z1588⟩,(R (R Z2675 u120 120) u124 124),Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z5251,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1925 109),(R Z7108 u28 28),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z225 65),Z4588,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1147 u94 94),(R (R Z5530 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2204 u108 108) u110 110),(R (R Z7513 u30 30) u94 94),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,(R Z3235 u64 64)⟩,⟨⟨Z369,(R Z4910 u78 78),Z369,Z369⟩,⟨(R Z1385 u28 28),Z5718,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2515 113),(R Z7763 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩,⟨⟨(R Z587 u16 16),(R Z5066 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6783 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2713 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4249,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z5302,Z992,Z992⟩,⟨Z1975,(R (R Z7239 u30 30) u94 94),Z1975,Z1975⟩,Z2997⟩,⟨⟨Z264,Z4750,Z264,Z264⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5557 u23 23) u87 87),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u107 Z2240 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3321⟩,⟨⟨(R u65 Z434 65),(R (R Z4952 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,Z6054,Z1442,Z1442⟩,⟨(R u49 Z2532 49),(R (R Z7792 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3524⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1742,Z6827,Z1742,Z1742⟩,Z2777,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4380 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1077,(R Z5382 u84 84),Z1077,Z1077⟩,⟨Z2022,Z7408,Z2022,Z2022⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R Z295 u78 78),Z4812,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,Z5597,Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R (R (R Z7654 u30 30) u94 94) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨Z484,Z4981,Z484,Z484⟩,⟨Z1510,(R Z6470 u104 104),Z1510,Z1510⟩,(R u113 Z2603 113),Z3595⟩,⟨⟨(R Z746 u16 16),(R Z5171 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R (R Z6908 u30 30) u94 94),Z1784,Z1784⟩,(R (R Z2835 u87 87) u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5234 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,(R (R Z7005 u30 30) u94 94),Z1873,Z1873⟩,(R u49 Z2911 49)⟩,⟨⟨Z182,Z4480,Z182,Z182⟩,⟨Z1127,(R (R Z5511 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7459 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z350 u87 87),Z4847,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1354 u94 94),Z5664,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u49 Z2499 49),(R (R (R (R Z7735 u28 28) u30 30) u94 94) u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩,⟨⟨(R u107 Z542 107),Z5022,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1611,(R Z6658 u104 104),Z1611,Z1611⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4144 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5259,Z934,Z934⟩,⟨Z1943,Z7114,Z1943,Z1943⟩,Z2971⟩,⟨⟨(R u65 Z232 65),Z4628,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1216 56),(R (R Z5534 u23 23) u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2216 43),(R Z7528 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z379 u16 16),(R Z4920 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1390,Z5760,Z1390,Z1390⟩,⟨(R u113 Z2519 113),(R (R Z7773 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩,⟨⟨(R u80 Z592 80),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u80 Z1659 80),Z6793,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2720 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4259 u23 23) u84 84) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R (R Z5329 u23 23) u84 84) u87 87),Z999,Z999⟩,⟨(R (R Z1990 u104 104) u110 110),(R (R (R Z7259 u30 30) u94 94) u104 104),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z269,Z4771,Z269,Z269⟩,⟨Z1278,(R (R Z5564 u23 23) u87 87),Z1278,Z1278⟩,⟨(R u43 Z2246 43),(R Z7620 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3326⟩,⟨⟨(R u65 Z449 65),(R (R Z4966 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6134 u30 30) u94 94),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2552 113),(R Z7805 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩,⟨⟨(R u109 Z660 109),(R Z5131 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1768,(R (R Z6848 u30 30) u94 94),Z1768,Z1768⟩,(R Z2781 u120 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4388 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R (R Z5419 u23 23) u87 87),Z1093,Z1093⟩,⟨Z2041,(R (R Z7425 u30 30) u94 94),Z2041,Z2041⟩,Z3105⟩,⟨⟨Z300,(R (R Z4816 u23 23) u87 87),Z300,Z300⟩,⟨Z1315,Z5601,Z1315,Z1315⟩,⟨(R u109 Z2327 109),(R (R Z7658 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3388⟩,⟨⟨Z500,Z4991,Z500,Z500⟩,⟨(R Z1516 u94 94),Z6486,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2613 113),Z3616⟩,⟨⟨(R u80 Z751 80),(R Z5195 u84 84),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u107 Z1819 107),Z6955,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2839 u87 87),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5238,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1887 u108 108),(R Z7023 u104 104),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z191 u84 84),Z4532,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1134,(R (R Z5519 u23 23) u87 87),Z1134,Z1134⟩,⟨Z2155,Z7480,Z2155,Z2155⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z354,Z4859,Z354,Z354⟩,⟨(R Z1359 u94 94),Z5679,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u113 Z2507 113),(R (R (R Z7739 u28 28) u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3458⟩,⟨⟨(R u107 Z551 107),Z5045,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1620 u87 87),(R (R Z6722 u30 30) u94 94),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2687 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),Z5269,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1959,(R (R Z7141 u30 30) u94 94),Z1959,Z1959⟩,Z2989⟩,⟨⟨Z244,(R Z4733 u78 78),Z244,Z244⟩,⟨(R u56 Z1220 56),(R (R Z5542 u23 23) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2223 43),Z7541,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3246 128)⟩,⟨⟨Z385,Z4927,Z385,Z385⟩,⟨Z1395,Z5773,Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨(R u80 Z597 80),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6801,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,Z2734,Z3769⟩⟩,⟨⟨⟨Z87,Z4364,Z87,Z87⟩,⟨Z1008,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1008,Z1008⟩,⟨(R (R Z1995 u104 104) u110 110),(R Z7278 u104 104),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,(R u107 Z3037 107)⟩,⟨⟨Z276,Z4783,Z276,Z276⟩,⟨Z1286,(R (R Z5575 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u45 Z2299 45),(R Z7644 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨Z465,(R (R Z4970 u23 23) u87 87),Z465,Z465⟩,⟨(R Z1489 u30 30),(R (R Z6314 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2556 113),(R Z7834 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3570⟩,⟨⟨Z689,(R Z5142 u78 78),Z689,Z689⟩,⟨Z1772,(R (R Z6852 u30 30) u94 94),Z1772,Z1772⟩,Z2785,Z3862⟩⟩,⟨⟨⟨Z146,(R (R Z4399 u23 23) u87 87),Z146,Z146⟩,⟨Z1098,(R (R Z5424 u23 23) u87 87),Z1098,Z1098⟩,⟨(R (R Z2047 u104 104) u111 111),Z7431,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z321 u23 23),(R (R Z4820 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5610,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2336 45),(R Z7673 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩,⟨⟨(R Z507 u78 78),Z5000,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1573,(R (R Z6574 u30 30) u94 94),Z1573,Z1573⟩,Z2626,Z3620⟩,⟨⟨(R u80 Z758 80),Z5211,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1833,(R Z6976 u104 104),Z1833,Z1833⟩,(R u56 Z2846 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,Z5245,Z906,Z906⟩,⟨(R u45 Z1892 45),Z7041,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u1 Z200 1),Z4556,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u94 94),(R (R Z5523 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2178,Z7504,Z2178,Z2178⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z360,Z4875,Z360,Z360⟩,⟨Z1373,Z5708,Z1373,Z1373⟩,⟨(R u113 Z2511 113),(R (R Z7755 u28 28) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3464⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1625,(R (R Z6755 u30 30) u94 94),Z1625,Z1625⟩,(R u49 Z2699 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4198 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z5276,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1966,(R (R Z7193 u30 30) u94 94),Z1966,Z1966⟩,(R Z2993 u124 124)⟩,⟨⟨Z258,Z4742,Z258,Z258⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5549 u23 23) u87 87),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2233 107),(R (R Z7597 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨(R u80 Z393 80),Z4936,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1409,Z5806,Z1409,Z1409⟩,⟨(R u49 Z2528 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3517⟩,⟨⟨(R u80 Z608 80),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6819 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2750 56),Z3827⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4374 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1063 u23 23),(R Z5346 u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2017,(R Z7401 u28 28),Z2017,Z2017⟩,(R u107 Z3045 107)⟩,⟨⟨Z286,(R Z4798 u84 84),Z286,Z286⟩,⟨Z1296,Z5588,Z1296,Z1296⟩,⟨(R u45 Z2310 45),(R Z7649 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3359⟩,⟨⟨Z475,(R (R Z4977 u23 23) u87 87),Z475,Z475⟩,⟨Z1504,(R (R Z6414 u30 30) u94 94),Z1504,Z1504⟩,(R u49 Z2579 49),Z3579⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5155 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1779,Z6889,Z1779,Z1779⟩,(R u56 Z2795 56),Z3868⟩⟩,⟨⟨⟨Z160,(R (R Z4416 u23 23) u87 87),Z160,Z160⟩,⟨Z1105,Z5441,Z1105,Z1105⟩,⟨Z2053,(R Z7448 u28 28),Z2053,Z2053⟩,(R u109 Z3141 109)⟩,⟨⟨Z331,Z4828,Z331,Z331⟩,⟨Z1337,Z5623,Z1337,Z1337⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7679,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3418⟩,⟨⟨Z512,Z5004,Z512,Z512⟩,⟨Z1579,(R (R Z6585 u30 30) u94 94),Z1579,Z1579⟩,(R u60 (R u56 Z2645 56) 60),Z3639⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R (R Z5223 u23 23) u87 87),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1853,(R (R (R Z6992 u28 28) u30 30) u94 94),Z1853,Z1853⟩,(R u56 Z2853 56),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4016,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R Z5228 u23 23) u87 87),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1862,(R (R Z7002 u30 30) u94 94),Z1862,Z1862⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z174,Z4432,Z174,Z174⟩,⟨Z1122,Z5508,Z1122,Z1122⟩,⟨(R u56 Z2068 56),(R (R Z7456 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z347 u87 87),Z4838,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1348,Z5654,Z1348,Z1348⟩,⟨(R u49 Z2492 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3437⟩,⟨⟨(R u43 Z525 43),Z5015,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,(R (R Z6595 u30 30) u94 94),Z1591,Z1591⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z931 u84 84),Z5256,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1930 109),(R (R Z7109 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z226 65),Z4600,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R (R Z5531 u23 23) u87 87),Z1201,Z1201⟩,⟨(R Z2205 u108 108),(R (R (R Z7522 u28 28) u30 30) u94 94),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R Z3236 u64 64)⟩,⟨⟨Z372,(R Z4913 u78 78),Z372,Z372⟩,⟨Z1387,Z5724,Z1387,Z1387⟩,⟨(R u113 Z2516 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5067 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6784 u30 30) u94 94),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2714 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4250,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R (R (R Z5313 u23 23) u84 84) u87 87),Z993,Z993⟩,⟨Z1976,(R (R (R Z7248 u28 28) u30 30) u94 94),Z1976,Z1976⟩,(R Z2998 u124 124)⟩,⟨⟨Z265,(R (R (R Z4754 u23 23) u78 78) u87 87),Z265,Z265⟩,⟨Z1254,(R (R Z5558 u23 23) u87 87),Z1254,Z1254⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R Z7602 u30 30) u94 94),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3322⟩,⟨⟨(R u65 Z437 65),Z4954,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1445,(R (R Z6066 u30 30) u94 94),Z1445,Z1445⟩,⟨(R u113 Z2549 113),(R (R Z7794 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩,⟨⟨(R u45 Z634 45),(R Z5115 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1754,(R (R (R Z6839 u28 28) u30 30) u94 94),Z1754,Z1754⟩,Z2778,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4382 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1089 u87 87),(R Z5388 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2034,(R (R Z7414 u30 30) u94 94),Z2034,Z2034⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R Z297 u78 78),(R (R Z4813 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1305,Z5598,Z1305,Z1305⟩,⟨(R u109 Z2324 109),(R (R Z7655 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨Z488,Z4982,Z488,Z488⟩,⟨(R Z1513 u94 94),Z6474,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2604 113),Z3613⟩,⟨⟨(R Z747 u16 16),(R Z5181 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6937 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2836 u87 87) u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4067 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5235,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R (R Z7006 u30 30) u94 94),Z1879,Z1879⟩,(R u113 Z2921 113)⟩,⟨⟨Z185,Z4492,Z185,Z185⟩,⟨Z1128,(R (R Z5512 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7463,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z351 u87 87),Z4849,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1355 u94 94),Z5665,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u49 Z2500 49),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3454⟩,⟨⟨(R u107 Z545 107),Z5027,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1614,Z6694,Z1614,Z1614⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4148 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z5260,Z936,Z936⟩,⟨Z1947,Z7116,Z1947,Z1947⟩,Z2978⟩,⟨⟨(R u65 Z233 65),Z4688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1217 56),(R (R Z5536 u23 23) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2217 43),(R (R Z7534 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 Z3241 128)⟩,⟨⟨Z380,Z4922,Z380,Z380⟩,⟨Z1391,Z5761,Z1391,Z1391⟩,⟨(R u113 Z2521 113),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩,⟨⟨Z593,(R Z5091 u78 78),Z593,Z593⟩,⟨(R u128 Z1660 128),Z6794,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2725 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4313 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1001,Z1001⟩,⟨(R (R Z1991 u104 104) u110 110),(R (R Z7260 u30 30) u94 94),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z270,Z4773,Z270,Z270⟩,⟨Z1279,(R (R Z5565 u23 23) u87 87),Z1279,Z1279⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7624,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3327⟩,⟨⟨Z455,(R (R Z4967 u23 23) u87 87),Z455,Z455⟩,⟨(R (R Z1465 u84 84) u124 124),Z6174,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2553 113),(R Z7820 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3559⟩,⟨⟨(R u109 Z663 109),(R Z5132 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1769,(R (R Z6849 u30 30) u94 94),Z1769,Z1769⟩,(R Z2782 u120 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4392 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),(R (R Z5420 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z2043 u104 104) u111 111),Z7426,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,(R u45 Z3108 45)⟩,⟨⟨Z309,(R (R Z4817 u23 23) u87 87),Z309,Z309⟩,⟨Z1316,Z5607,Z1316,Z1316⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7662,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3392⟩,⟨⟨Z501,Z4992,Z501,Z501⟩,⟨(R Z1517 u94 94),(R (R Z6498 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2614 113),Z3617⟩,⟨⟨(R u80 Z752 80),(R Z5199 u84 84),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u107 Z1827 107),(R (R Z6962 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2841 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5239,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z7024 u104 104),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z192 u84 84),Z4548,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1137,(R (R Z5520 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2175,Z7496,Z2175,Z2175⟩,(R u128 Z3185 128)⟩,⟨⟨Z356,Z4860,Z356,Z356⟩,⟨Z1360,Z5685,Z1360,Z1360⟩,⟨(R u113 Z2508 113),(R (R Z7742 u28 28) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩,⟨⟨(R u107 Z554 107),Z5046,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1621,Z6726,Z1621,Z1621⟩,(R u49 Z2688 49),Z3686⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z5270,Z982,Z982⟩,⟨Z1962,(R Z7158 u104 104),Z1962,Z1962⟩,Z2990⟩,⟨⟨Z247,Z4734,Z247,Z247⟩,⟨(R u56 Z1221 56),(R (R Z5543 u23 23) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2224 43),Z7558,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u80 Z387 80),Z4928,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1400,Z5777,Z1400,Z1400⟩,⟨(R u49 Z2525 49),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨(R u80 Z602 80),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6803,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u56 Z2736 56),Z3773⟩⟩,⟨⟨⟨Z88,(R (R Z4369 u23 23) u87 87),Z88,Z88⟩,⟨(R Z1014 u28 28),(R (R (R Z5334 u23 23) u84 84) u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1996,(R Z7280 u104 104),Z1996,Z1996⟩,(R u107 Z3041 107)⟩,⟨⟨Z277,(R (R (R Z4785 u23 23) u84 84) u87 87),Z277,Z277⟩,⟨Z1287,(R (R Z5576 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u45 Z2300 45),(R (R Z7646 u28 28) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩,⟨⟨Z470,(R (R Z4971 u23 23) u87 87),Z470,Z470⟩,⟨(R Z1490 u30 30),Z6334,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2557 113),(R Z7835 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5149 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1774,(R (R Z6853 u30 30) u94 94),Z1774,Z1774⟩,(R Z2786 u120 120),Z3863⟩⟩,⟨⟨⟨Z152,(R (R Z4400 u23 23) u87 87),Z152,Z152⟩,⟨Z1099,(R (R Z5425 u23 23) u87 87),Z1099,Z1099⟩,⟨(R Z2048 u111 111),Z7432,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z323 u23 23),(R (R Z4824 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5611,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2337 45),(R Z7674 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3399⟩,⟨⟨(R Z508 u78 78),Z5001,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1575,(R (R (R Z6577 u30 30) u94 94) u104 104),Z1575,Z1575⟩,Z2628,Z3632⟩,⟨⟨(R Z776 u111 111),Z5220,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1837,Z6977,Z1837,Z1837⟩,(R u56 Z2847 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5246,Z908,Z908⟩,⟨(R u45 Z1899 45),(R Z7101 u104 104),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u1 Z206 1),Z4558,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1144,(R (R Z5524 u23 23) u87 87),Z1144,Z1144⟩,⟨Z2201,Z7507,Z2201,Z2201⟩,Z3211⟩,⟨⟨Z363,Z4888,Z363,Z363⟩,⟨Z1377,Z5709,Z1377,Z1377⟩,⟨(R u113 Z2512 113),(R (R Z7756 u28 28) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3465⟩,⟨⟨Z559,(R Z5060 u78 78),Z559,Z559⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6779,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2700 49),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4200 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z986 u84 84),Z5284,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1967,(R (R Z7206 u30 30) u94 94),Z1967,Z1967⟩,(R Z2994 u124 124)⟩,⟨⟨Z261,Z4743,Z261,Z261⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5550 u23 23) u87 87),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2234 107),(R (R Z7598 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u80 Z396 80),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1411,Z5862,Z1411,Z1411⟩,⟨(R u49 Z2529 49),(R (R Z7788 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3519⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6820 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2768,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4377 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1065 u23 23),(R Z5364 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R (R Z7402 u30 30) u94 94),Z2018,Z2018⟩,(R Z3047 u124 124)⟩,⟨⟨Z289,(R (R Z4799 u23 23) u87 87),Z289,Z289⟩,⟨Z1299,Z5590,Z1299,Z1299⟩,⟨(R u45 Z2311 45),(R Z7650 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3372⟩,⟨⟨Z477,(R (R Z4978 u23 23) u87 87),Z477,Z477⟩,⟨Z1506,(R Z6454 u28 28),Z1506,Z1506⟩,(R u49 Z2588 49),Z3589⟩,⟨⟨(R Z696 u30 30),(R Z5156 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1780,(R (R Z6892 u30 30) u94 94),Z1780,Z1780⟩,Z2827,Z3873⟩⟩,⟨⟨⟨Z161,(R (R Z4417 u23 23) u87 87),Z161,Z161⟩,⟨Z1107,Z5456,Z1107,Z1107⟩,⟨(R u56 Z2055 56),(R Z7450 u28 28),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u109 Z3143 109)⟩,⟨⟨Z333,Z4829,Z333,Z333⟩,⟨Z1341,Z5624,Z1341,Z1341⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7682,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3432⟩,⟨⟨(R u43 Z516 43),Z5006,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1582,(R (R Z6586 u30 30) u94 94),Z1582,Z1582⟩,(R u60 (R u56 Z2646 56) 60),Z3641⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z5224 u23 23) u87 87),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1856,(R (R Z6995 u28 28) u104 104),Z1856,Z1856⟩,(R u56 Z2856 56),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4044,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5229 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R (R (R Z7003 u30 30) u94 94) u104 104),Z1866,Z1866⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z176,Z4474,Z176,Z176⟩,⟨Z1124,(R (R Z5509 u23 23) u87 87),Z1124,Z1124⟩,⟨Z2102,(R (R Z7457 u30 30) u94 94),Z2102,Z2102⟩,Z3153⟩,⟨⟨Z348,Z4839,Z348,Z348⟩,⟨Z1349,Z5655,Z1349,Z1349⟩,⟨(R u49 Z2493 49),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3439⟩,⟨⟨(R u43 Z530 43),Z5020,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1599,(R Z6630 u104 104),Z1599,Z1599⟩,(R (R Z2677 u84 84) u120 120),Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z932 u84 84),Z5257,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1931 109),Z7111,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z227 65),Z4616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1214 56),(R (R Z5532 u23 23) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u43 Z2213 43),(R (R Z7525 u28 28) u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3237⟩,⟨⟨(R Z377 u16 16),(R Z4914 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1388,Z5753,Z1388,Z1388⟩,⟨(R u113 Z2517 113),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5072 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u80 Z1657 80),Z6788,(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u113 Z2718 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4251,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R (R (R Z5327 u23 23) u84 84) u87 87),Z995,Z995⟩,⟨Z1979,(R Z7255 u28 28),Z1979,Z1979⟩,Z2999⟩,⟨⟨Z267,(R Z4757 u78 78),Z267,Z267⟩,⟨Z1255,(R (R Z5559 u23 23) u87 87),Z1255,Z1255⟩,⟨(R u43 Z2244 43),(R (R Z7603 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩,⟨⟨(R u65 Z440 65),Z4964,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6086,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2550 113),(R Z7803 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3553⟩,⟨⟨(R u109 Z657 109),(R Z5116 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,(R Z6843 u28 28),Z1755,Z1755⟩,Z2779,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4383 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1090 u87 87),(R Z5389 u84 84),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2035,Z7418,Z2035,Z2035⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R Z4814 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1306,Z5599,Z1306,Z1306⟩,⟨(R u109 Z2325 109),(R (R Z7656 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3384⟩,⟨⟨Z489,Z4985,Z489,Z489⟩,⟨(R Z1514 u94 94),Z6478,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2605 113),Z3614⟩,⟨⟨(R Z748 u16 16),(R Z5182 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1815 107),Z6942,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2837 u87 87) u120 120),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5236,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1884 u104 104) u108 108),(R (R Z7007 u30 30) u94 94),(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z188 u84 84),Z4508,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1131,(R (R Z5513 u23 23) u87 87),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7474 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z352 u87 87),Z4851,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1356 u94 94),Z5671,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u49 Z2505 49),(R (R (R Z7737 u28 28) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3455⟩,⟨⟨(R u107 Z547 107),Z5028,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1617,Z6713,Z1617,Z1617⟩,Z2681,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u23 23),Z5262,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1950,(R (R (R Z7128 u28 28) u30 30) u94 94),Z1950,Z1950⟩,Z2979⟩,⟨⟨(R u65 Z237 65),Z4692,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,(R (R Z5540 u23 23) u87 87),Z1218,Z1218⟩,⟨(R u43 Z2218 43),(R (R Z7535 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u80 Z381 80),(R (R Z4923 u23 23) u87 87),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1392,Z5766,Z1392,Z1392⟩,⟨Z2522,(R (R Z7777 u30 30) u94 94),Z2522,Z2522⟩,Z3501⟩,⟨⟨Z594,(R Z5094 u78 78),Z594,Z594⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z6796 u28 28),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u113 Z2726 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4315 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1002,Z1002⟩,⟨(R (R Z1993 u104 104) u110 110),(R (R Z7261 u30 30) u94 94),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z271,Z4774,Z271,Z271⟩,⟨Z1281,(R (R Z5566 u23 23) u87 87),Z1281,Z1281⟩,⟨(R u43 Z2251 43),(R (R Z7634 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3328⟩,⟨⟨Z459,(R (R Z4968 u23 23) u87 87),Z459,Z459⟩,⟨Z1466,Z6186,Z1466,Z1466⟩,⟨(R u113 Z2554 113),(R Z7821 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3560⟩,⟨⟨(R u109 Z664 109),(R Z5138 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R (R (R Z6850 u30 30) u94 94) u104 104),Z1770,Z1770⟩,(R Z2783 u120 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4396 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5421 u23 23) u87 87),Z1095,Z1095⟩,⟨(R (R Z2044 u104 104) u111 111),Z7429,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,(R u45 Z3113 45)⟩,⟨⟨Z315,(R (R Z4818 u23 23) u87 87),Z315,Z315⟩,⟨Z1317,Z5608,Z1317,Z1317⟩,⟨(R u45 Z2334 45),Z7664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩,⟨⟨Z505,Z4993,Z505,Z505⟩,⟨Z1518,(R (R (R Z6534 u28 28) u30 30) u94 94),Z1518,Z1518⟩,(R u113 Z2616 113),Z3618⟩,⟨⟨(R u80 Z753 80),(R Z5207 u84 84),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u107 Z1828 107),(R Z6972 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2843 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5240,Z883,Z883⟩,⟨(R (R Z1889 u104 104) u108 108),Z7028,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,Z2942⟩,⟨⟨(R Z193 u84 84),Z4552,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1140,(R (R Z5521 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2176,(R Z7502 u28 28),Z2176,Z2176⟩,(R u128 Z3186 128)⟩,⟨⟨Z357,Z4861,Z357,Z357⟩,⟨Z1371,Z5696,Z1371,Z1371⟩,⟨(R u113 Z2509 113),(R Z7745 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3462⟩,⟨⟨(R u107 Z556 107),Z5056,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1622 u87 87),Z6736,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2692 49),Z3688⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z5271,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1964,(R Z7160 u104 104),Z1964,Z1964⟩,Z2991⟩,⟨⟨Z249,(R (R Z4737 u23 23) u87 87),Z249,Z249⟩,⟨(R Z1222 u23 23),(R (R Z5544 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2225 43),(R (R Z7569 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u80 Z390 80),Z4930,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1407,Z5788,Z1407,Z1407⟩,⟨(R u49 Z2526 49),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3512⟩,⟨⟨(R u80 Z603 80),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6809 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u56 Z2748 56),Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4370 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1015 u28 28),(R (R (R Z5338 u23 23) u84 84) u87 87),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1999,Z7398,Z1999,Z1999⟩,(R u107 Z3042 107)⟩,⟨⟨Z283,(R Z4789 u84 84),Z283,Z283⟩,⟨Z1292,(R (R Z5586 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u45 Z2301 45),(R Z7647 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨Z471,(R (R Z4972 u23 23) u87 87),Z471,Z471⟩,⟨(R Z1491 u30 30),Z6338,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2558 113),(R Z7837 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩,⟨⟨(R Z693 u16 16),(R Z5150 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,(R (R Z6854 u30 30) u94 94),Z1775,Z1775⟩,Z2787,Z3864⟩⟩,⟨⟨⟨Z158,(R (R Z4413 u23 23) u87 87),Z158,Z158⟩,⟨Z1101,(R (R Z5429 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2050,(R (R Z7435 u30 30) u94 94),Z2050,Z2050⟩,(R u109 Z3137 109)⟩,⟨⟨Z328,(R (R Z4825 u23 23) u87 87),Z328,Z328⟩,⟨Z1335,Z5615,Z1335,Z1335⟩,⟨(R u45 Z2338 45),(R Z7675 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3412⟩,⟨⟨(R Z510 u78 78),Z5002,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R (R Z6578 u30 30) u94 94) u104 104),Z1576,Z1576⟩,(R u60 (R u56 Z2633 56) 60),Z3633⟩,⟨⟨(R u80 Z809 80),Z5221,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1849,Z6978,Z1849,Z1849⟩,(R u56 Z2850 56),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z5248,Z926,Z926⟩,⟨(R u109 Z1918 109),Z7102,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u1 Z213 1),Z4568,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1145 u94 94),(R (R Z5525 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z2202 u108 108) u110 110),Z7508,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,(R Z3232 u64 64)⟩,⟨⟨Z365,Z4903,Z365,Z365⟩,⟨Z1378,Z5710,Z1378,Z1378⟩,⟨(R u113 Z2513 113),(R Z7759 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3467⟩,⟨⟨Z565,(R Z5062 u78 78),Z565,Z565⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6780,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2708 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4202,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),Z5297,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1968,(R (R Z7218 u30 30) u94 94),Z1968,Z1968⟩,(R Z2995 u124 124)⟩,⟨⟨Z262,Z4744,Z262,Z262⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5551 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2238 107),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3317⟩,⟨⟨(R Z402 u104 104),(R Z4941 u84 84),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1412,(R (R Z5919 u30 30) u94 94),Z1412,Z1412⟩,⟨(R u49 Z2530 49),(R (R Z7789 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩,⟨⟨Z618,(R (R (R Z5109 u23 23) u78 78) u87 87),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6824,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2769,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4378 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1067,(R Z5372 u84 84),Z1067,Z1067⟩,⟨Z2020,Z7403,Z2020,Z2020⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z292,Z4802,Z292,Z292⟩,⟨Z1301,Z5592,Z1301,Z1301⟩,⟨(R u45 Z2312 45),(R (R Z7652 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3373⟩,⟨⟨Z478,Z4979,Z478,Z478⟩,⟨Z1507,(R (R Z6458 u30 30) u94 94),Z1507,Z1507⟩,(R u49 Z2591 49),Z3591⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5165 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1781,(R Z6895 u104 104),Z1781,Z1781⟩,Z2830,Z3874⟩⟩,⟨⟨⟨Z164,(R (R Z4418 u23 23) u87 87),Z164,Z164⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R u56 Z2059 56),(R (R Z7453 u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3145 109)⟩,⟨⟨Z335,Z4831,Z335,Z335⟩,⟨Z1342,Z5641,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3433⟩,⟨⟨(R u43 Z519 43),Z5012,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,(R (R Z6590 u30 30) u94 94),Z1584,Z1584⟩,(R u56 Z2647 56),Z3653⟩,⟨⟨(R u112 (R u80 Z821 80) 112),(R (R Z5225 u23 23) u87 87),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨Z1858,(R Z6997 u28 28),Z1858,Z1858⟩,(R u56 Z2859 56),Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25097 ok25097)
