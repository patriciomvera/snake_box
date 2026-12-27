import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s42989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 954842291477413904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028280) (lf 927833887450071080) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443613413) (lf 9002776797980024717326) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869320014209028) (lf 98966985670684) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 837753097870065688) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 837769592691966006) (lf 114912455598217) (lf 114912455598217)) (node (lf 909391) (lf 11409817642) (lf 909391) (lf 909391))) (node (node (lf 1140973579) (lf 98962489499700) (lf 1140973579) (lf 1140973579)) (node (lf 32439284441139) (lf 954862082686615580) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 954875277631717452) (lf 131405532717199) (lf 131405532717199)) (node (lf 3260675) (lf 1098981674178215972) (lf 3260675) (lf 3260675))) (node (node (lf 46731190509573) (lf 684626310076760080) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282380454) (lf 6863008537417445982238) (lf 12282380454) (lf 12282380454)) (node (lf 974919) (lf 91268592222216) (lf 974919) (lf 974919)) (node (lf 3522863) (lf 134154378182736) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 774702701744455704) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 837764092986343468) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274569) (lf 882793497827508244) (lf 7047274569) (lf 7047274569))) (node (node (lf 110512261243017) (lf 6442737692) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959791659) (lf 7600977376260437671960) (lf 3959791659) (lf 3959791659)) (node (lf 15772278987) (lf 927841587118587958) (lf 15772278987) (lf 15772278987)) (node (lf 16846332147) (lf 104464342564920) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124955787) (lf 100066497658934) (lf 113810124955787) (lf 113810124955787)) (node (lf 6863008549520194945170) (lf 102261024309276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 1071972719723921428) (lf 53331750412305) (lf 53331750412305)) (node (lf 3293453) (lf 846774597621006374) (lf 3293453) (lf 3293453))) (node (node (lf 1677910035) (lf 900799095143366672) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 918821190502973470) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844098957338) (lf 8560145008904202862600) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3522875) (lf 127555966140472) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 711652308303462424) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912811079) (lf 954857687324721196) (lf 6912811079) (lf 6912811079)) (node (lf 7181262891) (lf 8781397857995132813332) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 107212987432990) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 918821190502694940) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 918836585008037946) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662517) (lf 1062953976402378814) (lf 16443662517) (lf 16443662517))) (node (node (lf 88520417992845) (lf 109955995140131) (lf 88520417992845) (lf 88520417992845)) (node (lf 11363716797751741530132) (lf 112158508154908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912791199944) (lf 1062965521677123622) (lf 114912791199944) (lf 114912791199944)) (node (lf 3424537) (lf 7010564482205951082538) (lf 3424537) (lf 3424537))) (node (node (lf 10330573028832560971784) (lf 711647912404434960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 927828392979054622) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 747674507715854348) (lf 778271) (lf 778271)) (node (lf 3424585) (lf 1062963873886077008) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 878301993096364056) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 6715425574329711493144) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 954862082686713908) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389501005) (lf 1044938477575929876) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017453136196747268) (lf 107213658521640) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 810742494416699420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 112158508154944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056427) (lf 12617809956) (lf 2056427) (lf 2056427))) (node (node (lf 82814444134824463330082835) (lf 13087244352) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 756691607138664478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 116011228954686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227941) (lf 12752224318) (lf 3227941) (lf 3227941))) (node (node (lf 10671579283) (lf 810727106085814288) (lf 10671579283) (lf 10671579283)) (node (lf 4362592315) (lf 810740296198815784) (lf 4362592315) (lf 4362592315)) (node (lf 1990851) (lf 855787292689154060) (lf 1990851) (lf 1990851)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 87971601793166) (lf 7600977371862391160848) (lf 87971601793166) (lf 87971601793166)) (node (lf 565315) (lf 7822338313941447966760) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 103363622928398) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325703) (lf 107214866432028) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786378440712) (lf 7822257240352062128152) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 936859236700815496) (lf 927841584031465526) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976937) (lf 1540256) (lf 7449976937) (lf 7449976937))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 100059853537308) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071971074416656526) (lf 954876379022393422) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 3326211) (lf 93469628776486) (lf 3326211) (lf 3326211))) (node (node (lf 99516071190675) (lf 6862873421732043227152) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 7600878300367170224158) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 93467615510536) (lf 1728711) (lf 1728711)) (node (lf 3391797) (lf 130857722298476) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 83567178907672) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 900814488306450476) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282128667113555558440) (lf 90169885884436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 10939760668) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102815948431499) (lf 7822347312344609701912) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 900822184887844922) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 129753110380600) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764490) (lf 102265520652346) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8929061901273685835922) (lf 113254932676636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 1310815) (lf 44535388905489) (lf 44535388905489)) (node (lf 3408145) (lf 1044926379994841126) (lf 3408145) (lf 3408145))) (node (node (lf 2080563219) (lf 79171279880208) (lf 2080563219) (lf 2080563219)) (node (lf 11585104751532957843482) (lf 86869740617758) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 720657313635139596) (lf 1810587) (lf 1810587)) (node (lf 3440961) (lf 1062953972912341048) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 734173610343907344) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 7822131139562495524888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912794631) (lf 7527091336166825705524) (lf 6912794631) (lf 6912794631)) (node (lf 15906726059) (lf 12617678868) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 86867861331998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 86869740339228) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 927843786141843514) (lf 130305886871693) (lf 130305886871693)) (node (lf 1103514964915290292) (lf 1071971071261786192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114909770817679) (lf 113254932676643) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702859460787) (lf 116554675683356) (lf 134702859460787) (lf 134702859460787)) (node (lf 696403) (lf 1728568) (lf 696403) (lf 696403)) (node (lf 3440925) (lf 9002866885365735079978) (lf 3440925) (lf 3440925))) (node (node (lf 10268868744) (lf 756683906530738192) (lf 10268868744) (lf 10268868744)) (node (lf 9224227824150620029098) (lf 6641602578033813061672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556818512) (lf 846770197829599244) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293515) (lf 1071984267280367720) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133315338247) (lf 83567178965016) (lf 40133315338247) (lf 40133315338247)) (node (lf 1035920284480454790) (lf 7600869289869380583448) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 918833286473154612) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 110016824868412175078228012) (lf 747687708834709540) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835723) (lf 94568939257900) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449436199) (lf 900814488306286620) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898083468) (lf 116554675683392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 208915598884980) (lf 129753378816036) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 945853788618653843) (lf 954875282128011340) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 31339772796967) (lf 7822194193255813709854) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 129756533588076) (lf 134705007206549) (lf 134705007206549)) (node (lf 3211559) (lf 15839232108) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 819734303461523472) (lf 12550627467) (lf 12550627467)) (node (lf 4362592287) (lf 819747495453573160) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 9002866868873060663308) (lf 7852597349) (lf 7852597349)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 104464276209806) (lf 7822347307946563190800) (lf 104464276209806) (lf 104464276209806)) (node (lf 1663171) (lf 810742495222071340) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 936852086116188174) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454789) (lf 13086752796) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 918817891968090136) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 7527172402059630149686) (lf 1663051) (lf 1663051)) (node (lf 1657385143260479568) (lf 15570567272) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5301723143) (lf 107214598045750) (lf 5301723143) (lf 5301723143)) (node (lf 100617462112403) (lf 954863182198259740) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523156041) (lf 116011094310920) (lf 44535523156041) (lf 44535523156041)) (node (lf 3178761) (lf 12617826342) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235077) (lf 684626314640162832) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 837756396404949022) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 114358336749576) (lf 5973385241) (lf 5973385241)) (node (lf 3424567) (lf 855787295239290930) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 954846689523630104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907840311429) (lf 94564442964012) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241449) (lf 7674584206371291693076) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 819744752982736926) (lf 1006739467) (lf 1006739467)) (node (lf 1053944578930204834) (lf 83571205996568) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388872717) (lf 102261024358458) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329300533) (lf 107764757299268) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9346855575561) (lf 918841538850160698) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 918844280247222300) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 114359947386960) (lf 6510223433) (lf 6510223433)) (node (lf 3522835) (lf 1071960076548161574) (lf 3522835) (lf 3522835))) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 900806793335734302) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056395) (lf 936836692819181580) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 1062963868517138488) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 6715371531134182948888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 837768491032854580) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 801722101290909716) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143932939) (lf 89620801880094) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 837761893560287260) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 918844280247222336) (lf 130306960662733) (lf 130306960662733)) (node (lf 1999080) (lf 846768000416923684) (lf 1999080) (lf 1999080))) (node (node (lf 114909770817673) (lf 116559171977280) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996881045) (lf 6641584558137745408030) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 14161674320) (lf 1728707) (lf 1728707)) (node (lf 3359007) (lf 134152364916786) (lf 3359007) (lf 3359007))) (node (node (lf 2080612379) (lf 774698305040252944) (lf 2080612379) (lf 2080612379)) (node (lf 9224227823600260169882) (lf 7379472340983537303592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 104463000387596) (lf 1925349) (lf 1925349)) (node (lf 3457357) (lf 8560226103384309628990) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666230281) (lf 918841536568459288) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 6863008534118911098904) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 954862083492184116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307833233580) (lf 103365100175396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 112711552835717) (lf 107213927448620) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600039) (lf 94564442800156) (lf 7449600039) (lf 7449600039)) (node (lf 100949364644900102929465358) (lf 7822338331533634011208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056383) (lf 9002812838871671652388) (lf 2056383) (lf 2056383))) (node (node (lf 29139004465171) (lf 116554675683363) (lf 29139004465171) (lf 29139004465171)) (node (lf 65425170178103) (lf 6862999530218191224862) (lf 65425170178103) (lf 65425170178103)) (node (lf 1098999269653364884) (lf 1062965524495695952) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3506473) (lf 114361960628286) (lf 3506473) (lf 3506473))) (node (node (lf 156132597514260) (lf 7527109330774125920272) (lf 156132597514260) (lf 156132597514260)) (node (lf 4228309023) (lf 819747499480105000) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 855771899660582926) (lf 7315693605) (lf 7315693605)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 88521290481808) (lf 954842294161932304) (lf 88521290481808) (lf 88521290481808)) (node (lf 46734143692805) (lf 819749694476828716) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 10738630676) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 116553869975580) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 83571205734424) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291179273090748661770) (lf 918834385984782390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317388120144) (lf 97867272749106) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 113809185431691) (lf 954863187500105782) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619585683) (lf 900822184887795740) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 14161182740) (lf 53331750412361) (lf 53331750412361)) (node (lf 3326217) (lf 127554489745446) (lf 3326217) (lf 3326217))) (node (node (lf 954846693886673028) (lf 810727101253779472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 7822257243650597011486) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 936852085713534984) (lf 1007699) (lf 1007699)) (node (lf 3359035) (lf 1098981675117740082) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 918828888426643500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 846767999343181844) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 837756396606275614) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 819741997224149020) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 900822186498523194) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13724904574675183108148) (lf 130854501482606) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023080250851340) (lf 102265520914490) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339638464533) (lf 109959484866588) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 116011094540324) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293461) (lf 114360618450986) (lf 3293461) (lf 3293461))) (node (node (lf 10330573011789929414664) (lf 7379409277394614468624) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399648923) (lf 918821191845249054) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 7674584201973245181964) (lf 14832804045) (lf 14832804045)) (node (lf 3260741) (lf 1071961177536184382) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 107212048171024) (lf 9597689991) (lf 9597689991)) (node (lf 3691307015) (lf 6862963498122637312024) (lf 3691307015) (lf 3691307015)) (node (lf 1646665) (lf 837768495059386420) (lf 1646665) (lf 1646665)) (node (lf 8389501035) (lf 936830091722686484) (lf 8389501035) (lf 8389501035))) (node (node (lf 42333143932933) (lf 837761900606865448) (lf 42333143932933) (lf 42333143932933)) (node (lf 846771849111306380) (lf 927833887449874460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 109959484866624) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389615675) (lf 93469494558756) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233932) (lf 13087014976) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 846776247694688404) (lf 7379454321087469649950) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 64327403610133) (lf 16376291444) (lf 64327403610133) (lf 64327403610133)) (node (lf 3490079) (lf 15570108472) (lf 3490079) (lf 3490079))) (node (node (lf 2080595987) (lf 6862999522521609830416) (lf 2080595987) (lf 2080595987)) (node (lf 12685099180) (lf 774711501327269928) (lf 12685099180) (lf 12685099180)) (node (lf 1990887) (lf 7010564465713276665868) (lf 1990887) (lf 1990887)) (lf 3440975))) (node (node (node (lf 79790579942186610048679940) (lf 89620801110044) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 7600878297068635340824) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 7379535399074901999670) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 11141382182) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401546) (lf 98960543318068) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1360147563424301070) (lf 98960341893148) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 114912858267791) (lf 954873078608461896) (lf 114912858267791) (lf 114912858267791)) (node (lf 3162371) (lf 1098968476816965668) (lf 3162371) (lf 3162371))) (node (node (lf 46731190542357) (lf 8322285603) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 7600869293167915466782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 103364831543304) (lf 974937) (lf 974937)) (node (lf 3457325) (lf 114362363281476) (lf 3457325) (lf 3457325))) (node (node (lf 10551960965571011592206) (lf 837748703850086416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 837761896110571560) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 846767998940528654) (lf 15906709733) (lf 15906709733)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 79171280175120) (lf 88521357615247) (lf 88521357615247)) (node (lf 21475369022) (lf 954855485616947240) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 12617629710) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432583) (lf 100066497314844) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 7379535382582227583000) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 837769594571014198) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943823) (lf 93469226237994) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 837769590141796387) (lf 1140973575) (lf 1140973575)) (node (lf 30240126951443) (lf 98962489376796) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405532684431) (lf 954875279510765644) (lf 131405532684431) (lf 131405532684431)) (node (lf 3285391) (lf 8560226089090658467876) (lf 3285391) (lf 3285391))) (node (node (lf 46732801187861) (lf 5829855753602429288464) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752183462) (lf 819741997895434270) (lf 12752183462) (lf 12752183462)) (node (lf 581655) (lf 846767998537875464) (lf 581655) (lf 581655)) (node (lf 3162419) (lf 129757942218856) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 810731499300290584) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 7822257251347178405932) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274537) (lf 936836693356052500) (lf 7047274537) (lf 7047274537))) (node (node (lf 6198790635083801870468) (lf 10939531292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959775243) (lf 7822338305145354944536) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 954863183003811894) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 107762877497400) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955783) (lf 100062001127478) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061901273753084066) (lf 102262903357468) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465169) (lf 1098994317488193556) (lf 5436465169) (lf 5436465169)) (node (lf 3326221) (lf 103365233541158) (lf 3326221) (lf 3326221))) (node (node (lf 2080579607) (lf 918813493921284112) (lf 2080579607) (lf 2080579607)) (node (lf 11584834533905444192282) (lf 927828389891932190) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810643) (lf 8560226073697495678984) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 129754989428792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 7379409281792660979736) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528711) (lf 94566322274348) (lf 4899528711) (lf 4899528711)) (node (lf 16040960235) (lf 846770198366470164) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 900809546275553310) (lf 13624270987) (lf 13624270987)) (node (lf 1351139264859291660) (lf 927828389891653660) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 114912724082829) (lf 918836586887086138) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547861) (lf 936856485370658884) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059469) (lf 109962102112320) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716797751741415444) (lf 954876376337989660) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912791199888) (lf 1071947978162036774) (lf 114912791199888) (lf 114912791199888)) (node (lf 3490073) (lf 855777391849963562) (lf 3490073) (lf 3490073))) (node (node (lf 88520954912905) (lf 711647914283483152) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 954849988864278558) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315920) (lf 93467883945996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490121) (lf 1071971073140834384) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13356032135) (lf 837753097467224088) (lf 13356032135) (lf 13356032135)) (node (lf 127005875298439) (lf 6862999526919656341528) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 98962489475124) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389500973) (lf 1098981673104474132) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017453136398098436) (lf 954855490918711336) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062952877763625100) (lf 819749693805658140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 954876376337989696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056379) (lf 104464611000356) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 109957605818403) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319459988) (lf 6715389548831227346974) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12544308434414017740820) (lf 116011631607876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309861) (lf 13154877508) (lf 3309861) (lf 3309861))) (node (node (lf 10671579275) (lf 6863008529720864587792) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 7822230227550390878248) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990819) (lf 1062952875548573708) (lf 1990819) (lf 1990819)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 104464343359642) (lf 7822338300747308433424) (lf 104464343359642) (lf 104464343359642)) (node (lf 614467) (lf 954855486422417448) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 855761998687174670) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 4295254044) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 837753100017549336) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 954863182198341686) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976913) (lf 12751994942) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080497675) (lf 100059853537315) (lf 2080497675) (lf 2080497675)) (node (lf 92487031319406406334308386) (lf 900819985864507420) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416623758) (lf 113258019946574) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 3350935) (lf 846770199574429734) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235091) (lf 684626312492679184) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 7822239229252087496734) (lf 31339772813337) (lf 31339772813337)) (node (lf 1720518) (lf 9127264264) (lf 1720518) (lf 1720518)) (node (lf 3424565) (lf 134156257230956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 900803493189877784) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 918828887084367916) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 6567779561946705330196) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767399558) (lf 756694358199435294) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129205167038635) (lf 927825092565123096) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 918836583665762362) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727329415253) (lf 130852622024760) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 927828394321764486) (lf 102259078201402) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482805) (lf 116553870213148) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 12617777235) (lf 6510223437) (lf 6510223437)) (node (lf 3440913) (lf 1071947978161717286) (lf 3440913) (lf 3440913))) (node (node (lf 2080563207) (lf 79173158928400) (lf 2080563207) (lf 2080563207)) (node (lf 11585104749883086422042) (lf 7527172388865490616350) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728715) (lf 10738565132) (lf 1728715) (lf 1728715)) (node (lf 3473729) (lf 936856480001851448) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 878288798419763216) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 711652310450946072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893181639) (lf 7822239241346715402292) (lf 13893181639) (lf 13893181639)) (node (lf 16846282987) (lf 104463537258516) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 89620801650718) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 774711497837576220) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 954865382027067450) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986896951) (lf 1098992669026058320) (lf 7986896951) (lf 7986896951))) (node (node (lf 88520417976457) (lf 113260637044800) (lf 88520417976457) (lf 88520417976457)) (node (lf 99517816152213) (lf 116556554731548) (lf 99517816152213) (lf 99517816152213)) (node (lf 942163) (lf 1728700) (lf 942163) (lf 942163)) (node (lf 3473693) (lf 11945836594) (lf 3473693) (lf 3473693))) (node (node (lf 10738671752) (lf 7822176171160722800656) (lf 10738671752) (lf 10738671752)) (node (lf 9224227824150620029082) (lf 6715389554328785485864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 9002776796880513089548) (lf 942183) (lf 942183)) (node (lf 3342667) (lf 1071986466303623276) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541666164743) (lf 89620398735384) (lf 22541666164743) (lf 22541666164743)) (node (lf 8486322021408760414342) (lf 7822230218754297856024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 918833288352202804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307900154029) (lf 11007164452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 94562496806956) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228210703) (lf 918828887084204060) (lf 4228210703) (lf 4228210703)) (node (lf 1695823) (lf 116556554731584) (lf 1695823) (lf 1695823)) (node (lf 208915598884972) (lf 134151425392676) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1220629) (lf 954875284275494988) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 774706003769131038) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 130856045215854) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227943) (lf 15973449838) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 819734305340571664) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 7527091329569755938856) (lf 4228341815) (lf 4228341815)) (node (lf 7047258181) (lf 738678309348737038) (lf 7047258181) (lf 7047258181)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 927820694518611984) (lf 88521357598865) (lf 88521357598865)) (node (lf 1613893) (lf 810742497369554988) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1098981672701820942) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 109962102112284) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919873962120) (lf 927825091357048856) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302231115) (lf 7822320307239519846454) (lf 5302231115) (lf 5302231115)) (node (lf 202317522370664) (lf 15839002732) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 5301854223) (lf 918834390481076278) (lf 5301854223) (lf 5301854223)) (node (lf 133602945179827) (lf 100062001020956) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412365) (lf 950340894631034892) (lf 53331750412365) (lf 53331750412365)) (node (lf 3211529) (lf 104464745218086) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 711647907975233552) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 7379535385880762466334) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 127552476479496) (lf 6510288969) (lf 6510288969)) (node (lf 3178809) (lf 936852088532107314) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 83569326391320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 94566322012204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474212521) (lf 9002749779680795328532) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885787659) (lf 878301993499017246) (lf 2885787659) (lf 2885787659)) (node (lf 1053936882281627786) (lf 756691601501437980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 102262903406650) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329169461) (lf 114361827065936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 954865386523361338) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 927851479636181020) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 116012436684880) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178773) (lf 8560226090190170095654) (lf 3178773) (lf 3178773))) (node (node (lf 31337759301641) (lf 6715326490739862650896) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559963) (lf 900806795214782494) (lf 105016045559963) (lf 105016045559963)) (node (lf 1663131) (lf 1062937482385784844) (lf 1663131) (lf 1663131)) (node (lf 3178821) (lf 1098992666072973368) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 79171279937552) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 756688304577249304) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 7527109350565335220276) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 846774596413046804) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 107212987924510) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304812884133) (lf 92363272028188) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 927851479636181056) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056315) (lf 7010510435711887654948) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 116553870237760) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460773) (lf 6715371534432717832222) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990867) (lf 15570985064) (lf 1990867) (lf 1990867)) (node (lf 3408159) (lf 1540152) (lf 3408159) (lf 3408159))) (node (node (lf 1946378259) (lf 7822194185559232315408) (lf 1946378259) (lf 1946378259)) (node (lf 103916399665325) (lf 7527046293573482151976) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885)) (node (lf 3490125) (lf 9003074061943710777406) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852274697) (lf 954852741401444376) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 819738699360550936) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 954862085371232308) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 855774099891798052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774698310208405636) (lf 878304193998700596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449403407) (lf 94566321848348) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929432590) (lf 918844281589432392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958079) (lf 103365099323428) (lf 1958079) (lf 1958079))) (node (node (lf 46731190509587) (lf 116554675683395) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508519) (lf 810734798640676894) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 76974940848136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522857) (lf 127556100358206) (lf 3522857) (lf 3522857))) (node (node (lf 156132597514252) (lf 7600896307069098344464) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911309471) (lf 837761893963087912) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852564549) (lf 882793497424855054) (lf 7852564549) (lf 7852564549)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 10805772432) (lf 79173159485456) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 801728704534691860) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 116559171977244) (lf 92919001391241) (lf 92919001391241)) (node (lf 127554691580040) (lf 7527172385566955733016) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893214411) (lf 918834387863830582) (lf 13893214411) (lf 13893214411)) (node (lf 8255348851) (lf 103366039699506) (lf 8255348851) (lf 8255348851))) (node (node (lf 87420906365063) (lf 954863182198366262) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213631667) (lf 918836583665713180) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 116011094409236) (lf 5436465225) (lf 5436465225)) (node (lf 3178765) (lf 129753513033766) (lf 3178765) (lf 3178765))) (node (node (lf 954862087250813074) (lf 819734300642738192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11511025036863824265240) (lf 837756398552432670) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007691) (lf 1044938476770623496) (lf 1007691) (lf 1007691)) (node (lf 3391803) (lf 8707718984583891894322) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 6641539518842936737816) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 918828890305691692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742795) (lf 7674593213570546450452) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 878304192522305566) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 837756396002066460) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 900822188377571386) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 112434676543674628493180980) (lf 134153036365940) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1225023080250851336) (lf 102261024383034) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864357) (lf 927853678659469340) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858316945) (lf 14161330214) (lf 114912858316945) (lf 114912858316945)) (node (lf 3326229) (lf 127554758180906) (lf 3326229) (lf 3326229))) (node (node (lf 10330573028832560988180) (lf 7526983229984559317008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001394393267) (lf 918821193724297246) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832795852) (lf 8560027917512914272268) (lf 14832795852) (lf 14832795852)) (node (lf 3293509) (lf 936856487249707076) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 734173610880778264) (lf 11208302727) (lf 11208302727)) (node (lf 6912663591) (lf 774702703086764056) (lf 6912663591) (lf 6912663591)) (node (lf 57729259987013) (lf 900818886352961588) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 1098959680723943444) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 92363272028195) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 954855485616750620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 927853678659469376) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255332411) (lf 846770199440212004) (lf 8255332411) (lf 8255332411))) (node (node (lf 936836693155217544) (lf 8322023459) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1098981675319574692) (lf 7527028273677414498334) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 14161510456) (lf 64327135043605) (lf 64327135043605)) (node (lf 3522847) (lf 15838576696) (lf 3522847) (lf 3522847))) (node (node (lf 2080595979) (lf 810727102059282448) (lf 2080595979) (lf 2080595979)) (node (lf 12685050028) (lf 774711503206318120) (lf 12685050028) (lf 12685050028)) (node (lf 1892515) (lf 882782497342423052) (lf 1892515) (lf 1892515)) (lf 3457359))) (node (node (node (lf 79791760605864921497911300) (lf 107212987154460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 7822239225953552613400) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 7527109351664846848054) (lf 114912455614601) (lf 114912455614601)) (node (lf 909419) (lf 91270202982438) (lf 909419) (lf 909419))) (node (node (lf 918828891447050372) (lf 107214463828020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1360147564766511118) (lf 900818886352863260) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 131405666967695) (lf 954873080487510088) (lf 131405666967695) (lf 131405666967695)) (node (lf 3195139) (lf 855787294299766820) (lf 3195139) (lf 3195139))) (node (node (lf 46730922074117) (lf 10939760736) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 7822230222052832739358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 936836692550746120) (lf 729111) (lf 729111)) (node (lf 3359023) (lf 127557308317776) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613777399830) (lf 900799095143661584) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015844192414) (lf 837761897989619752) (lf 105015844192414) (lf 105015844192414)) (node (lf 16443580645) (lf 6567806580245934718990) (lf 16443580645) (lf 16443580645)) (lf 3375457))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 79173159223312) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028280) (lf 92365419708456) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 114358739402766) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454791) (lf 107214597963804) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920940896786378440740) (lf 7527109335172172431384) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035209) (lf 900819985864589366) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911055) (lf 11946688562) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080514063) (lf 837769597188259894) (lf 2080514063) (lf 2080514063)) (node (lf 63225610018867) (lf 98964368424988) (lf 63225610018867) (lf 63225610018867)) (node (lf 1071971074416656582) (lf 112158508318796) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3293443) (lf 8707800041680603316260) (lf 3293443) (lf 3293443))) (node (node (lf 83418980840614172431630340) (lf 6641512492847125954576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465887019174) (lf 7379517371482252951582) (lf 104465887019174) (lf 104465887019174)) (node (lf 974871) (lf 7010510420318724866056) (lf 974871) (lf 974871)) (node (lf 3227955) (lf 130857453863016) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 819738698689249304) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 837764095133827116) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258185) (lf 1062937482922655764) (lf 7047258185) (lf 7047258185))) (node (node (lf 7379382255801213173892) (lf 6442999836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181131819) (lf 918817893310365720) (lf 7181131819) (lf 7181131819)) (node (lf 15772246155) (lf 954863184882860086) (lf 15772246155) (lf 15772246155)) (node (lf 16846315699) (lf 114359947362360) (lf 16846315699) (lf 16846315699))) (node (node (lf 711647915559436422) (lf 107214598307894) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 109955995140124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 91270203203622) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 855775192826708006) (lf 3162383) (lf 3162383))) (node (node (lf 1677910023) (lf 927820693310242832) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957909034) (lf 954849988058808350) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810635) (lf 78074720927756) (lf 1810635) (lf 1810635)) (node (lf 3375425) (lf 130854501072952) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 7526983234382605828120) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912860231) (lf 6863008549512073887796) (lf 6912860231) (lf 6912860231)) (node (lf 16846266603) (lf 97866467393556) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 954852741804097566) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 954849988058529820) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 7822347331036307374138) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547829) (lf 1044949473497514064) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520417992841) (lf 109955995164736) (lf 88520417992841) (lf 88520417992841)) (node (lf 103915996995749) (lf 113256140750876) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912791167120) (lf 14161362986) (lf 114912791167120) (lf 114912791167120)) (node (lf 3375389) (lf 855787294702420010) (lf 3375389) (lf 3375389))) (node (node (lf 87971199090824) (lf 6346436645261274316816) (lf 87971199090824) (lf 87971199090824)) (node (lf 138001260109995) (lf 954849990743326750) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457315920) (lf 6567806579146423091212) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539273) (lf 1098992670905106512) (lf 3539273) (lf 3539273)))) (node (node (node (lf 891803995215036551) (lf 837753098071392280) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 819747502366670982) (lf 810731500105793560) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 98964368523316) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 7674701299961603538964) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743115) (lf 92369916264488) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228210727) (lf 837764092583575580) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132620) (lf 113256140750912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846315707) (lf 114360215797796) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 109962102308936) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 6862963501421172195358) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 116012436914256) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326245) (lf 13960183888) (lf 3326245) (lf 3326245))) (node (node (lf 12550660251) (lf 819734301314039824) (lf 12550660251) (lf 12550660251)) (node (lf 4362592311) (lf 810740298346299432) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 7674701295563557027852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 855771900802187406) (lf 918813495263854608) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1614019) (lf 954855488301465640) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 936826793187803150) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 10939269148) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 837753101896597528) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249747592) (lf 100062001102902) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449944145) (lf 13154648132) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080497671) (lf 100066497396790) (lf 2080497671) (lf 2080497671)) (node (lf 92487031301390908245950482) (lf 918834384642424860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071970524325265550) (lf 116556554829908) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3514795) (lf 97867675353126) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283283) (lf 7526956208386795044880) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 819742000042917918) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 12617580552) (lf 6510288981) (lf 6510288981)) (node (lf 3359031) (lf 103366038847538) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 918817891967795224) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 927836086473326636) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257833) (lf 738671706507608084) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793767399556) (lf 810737553727979550) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129204227498123) (lf 954846690329395224) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710733) (lf 927843783054721082) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329415221) (lf 134151156957240) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 927828394254614662) (lf 107214866481210) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579237) (lf 6442975260) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 14161510560) (lf 53331750395921) (lf 53331750395921)) (node (lf 3457297) (lf 855787294433984550) (lf 3457297) (lf 3457297))) (node (node (lf 3691241495) (lf 6198817656675055681552) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124557991190806554) (lf 7600959365160463040542) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056403) (lf 87970325921804) (lf 2056403) (lf 2056403)) (node (lf 3506497) (lf 1062957271447273528) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 89619861864464) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 711652312329994264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 819754094670823476) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 114359142055956) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 86867861594142) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884139) (lf 810740295393411100) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323589) (lf 954865383906115642) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 91270471270436) (lf 7986798647) (lf 7986798647))) (node (node (lf 114908697043081) (lf 113254932701248) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 8322285596) (lf 134702322573477) (lf 134702322573477)) (node (lf 679955) (lf 14161526846) (lf 679955) (lf 679955)) (node (lf 3490077) (lf 12617924658) (lf 3490077) (lf 3490077))) (node (node (lf 87971199090824) (lf 756683908678221840) (lf 87971199090824) (lf 87971199090824)) (node (lf 9224227824150619963546) (lf 6862963506918730334248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 97865930522636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375437) (lf 7674728344649111994430) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40133852209159) (lf 83567380529176) (lf 40133852209159) (lf 40133852209159)) (node (lf 1035927981061849222) (lf 810731502253277208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 7822347327737772490804) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130307497500845) (lf 801730904363253796) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787525) (lf 107213926957100) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449436175) (lf 927836086473162780) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465414) (lf 8322285632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 208915598835820) (lf 801730897383931940) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15944596496403) (lf 112156629106723) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638441930791) (lf 774706005648179230) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 134154580099188) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3375401) (lf 16376103028) (lf 3375401) (lf 3375401))) (node (node (lf 15944730714125) (lf 837748699823554576) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 7822239234749645635624) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 10738581518) (lf 7852630117) (lf 7852630117)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 10805821592) (lf 927820696397660176) (lf 10805821592) (lf 10805821592)) (node (lf 46734412161093) (lf 810742499248603180) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 738678309751390228) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 112161125400604) (lf 92919001325701) (lf 92919001325701)) (node (lf 127554691580068) (lf 954846689523925016) (lf 127554691580068) (lf 127554691580068)) (node (lf 7181295691) (lf 900819987475267638) (lf 7181295691) (lf 7181295691)) (node (lf 202317522370640) (lf 15973220462) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81605370651179753903570950) (lf 918841538581725238) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 102816485367955) (lf 100063880069148) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 116009215295500) (lf 5436465229) (lf 5436465229)) (node (lf 3227913) (lf 107763280150566) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 756683904920027152) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 7527109338470707314718) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 103363220275208) (lf 6510288921) (lf 6510288921)) (node (lf 3211577) (lf 1044938479589195826) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 83571205439512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 900814491796176940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638012073) (lf 91269397528596) (lf 15638012073) (lf 15638012073))) (node (node (lf 5033271307) (lf 837756396002107422) (lf 5033271307) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 774706000279355420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 7600959380553625829434) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781798452) (lf 127555966599272) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361898505) (lf 954870335869190202) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 954873077803057180) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 129756533358700) (lf 5436416017) (lf 5436416017)) (node (lf 3227925) (lf 12617859114) (lf 3227925) (lf 3227925))) (node (node (lf 31337759285257) (lf 6862900443329807499280) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528627387) (lf 7600977379558972555294) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056347) (lf 90169349013516) (lf 2056347) (lf 2056347)) (node (lf 3195205) (lf 936853188714823742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 89619862126608) (lf 2617319431) (lf 2617319431)) (node (lf 3691323431) (lf 756688308603781144) (lf 3691323431) (lf 3691323431)) (node (lf 15503777927) (lf 7822257255745224917044) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 9002812830075578630164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 774711505823563816) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 900812289282998300) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 954873077803057216) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389615731) (lf 7674593222366639472676) (lf 8389615731) (lf 8389615731))) (node (node (lf 7674566190327676371080) (lf 116561319460928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702859460757) (lf 6862945487022662680606) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 15839420524) (lf 1728659) (lf 1728659)) (node (lf 3440927) (lf 12751192120) (lf 3440927) (lf 3440927))) (node (node (lf 1946378251) (lf 774698309066784784) (lf 1946378251) (lf 1946378251)) (node (lf 103916332548268) (lf 7600833269868454576168) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876131) (lf 129751768203276) (lf 1876131) (lf 1876131)) (node (lf 3359055) (lf 8707908152260916215888) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 83569326448664) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 7379517368183718068248) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 98964368785460) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833036972) (lf 936838893184614436) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 918813498284261508) (lf 98960341893155) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600015) (lf 819754091852234780) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644899552838074382) (lf 7822347338732888768584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282943) (lf 882795691481956388) (lf 16846282943) (lf 16846282943))) (node (node (lf 15944596496389) (lf 116559172304980) (lf 15944596496389) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 7379508364282998194206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729171) (lf 78074452492296) (lf 729171) (lf 729171)) (node (lf 3162411) (lf 129755123646526) (lf 3162411) (lf 3162411))) (node (node (lf 156132597465100) (lf 7822257235954015617040) (lf 156132597465100) (lf 156132597465100)) (node (lf 12819325111) (lf 7527109343968265453608) (lf 12819325111) (lf 12819325111)) (node (lf 7852564517) (lf 936836692953399310) (lf 7852564517) (lf 7852564517)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 711652306021744664) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 819749696624312364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071984270166769830) (lf 87970862792724) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 110511187435657) (lf 116553870237724) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554691563656) (lf 7600959361861928157208) (lf 127554691563656) (lf 127554691563656)) (node (lf 15772262603) (lf 7822347328837284118582) (lf 15772262603) (lf 15772262603)) (node (lf 7852679219) (lf 936846589766008882) (lf 7852679219) (lf 7852679219))) (node (node (lf 113809185431687) (lf 954870335600754742) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945163411) (lf 927843783054671900) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523123217) (lf 950373880517230612) (lf 44535523123217) (lf 44535523123217)) (node (lf 3195149) (lf 130853024677926) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 837748699420655632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11511056563710483300376) (lf 837756400431480862) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 614427) (lf 7231979435594699227144) (lf 614427) (lf 614427)) (node (lf 3473723) (lf 104466221613112) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 6715326495137909162008) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 927836089560449068) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 8560036929110215540756) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 86865713848350) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964965) (lf 86865713807388) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531337228) (lf 7600977394952135344186) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13724936101521842143284) (lf 882809991307231294) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1225023080250834952) (lf 107214866743354) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325255864341) (lf 954875276826345500) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858284177) (lf 950357389050527782) (lf 114912858284177) (lf 114912858284177)) (node (lf 3375385) (lf 129753781469226) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252196339615170568) (lf 7600770206279531741200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911276715) (lf 7822347315643144585246) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 8781388846397831544844) (lf 794719) (lf 794719)) (node (lf 3342661) (lf 1044942878306795588) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 878288798956634136) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 774702705234247704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 918833285130879028) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501029) (lf 855787293226024980) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 92369916002344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 92365419511836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 954875276826345536) (lf 130306960629901) (lf 130306960629901)) (node (lf 8255266875) (lf 97867541135396) (lf 8255266875) (lf 8255266875))) (node (node (lf 1204243) (lf 10939760704) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574676) (lf 7822176178857304195102) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12544308436063486623812) (lf 116011227922488) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178789) (lf 15972810808) (lf 3178789) (lf 3178789))) (node (node (lf 3959676955) (lf 7822230214356251344912) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 6715425583125804515368) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 936825693676175372) (lf 1990891) (lf 1990891)) (lf 3490127))) (node (node (node (lf 79791760605869319544422404) (lf 92369915805724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 819738701508034584) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 7600896327959819272246) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927759) (lf 103365234393126) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828891648401540) (lf 954870335466537012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1360147564766478350) (lf 918833285130780700) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 131405532717255) (lf 109959485063240) (lf 131405532717255) (lf 131405532717255)) (node (lf 3227907) (lf 936852087592583204) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 8322285635) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465887019174) (lf 810734800788160542) (lf 104465887019174) (lf 104465887019174)) (node (lf 680007) (lf 1062937482117349384) (lf 680007) (lf 680007)) (node (lf 3408175) (lf 129756331606096) (lf 3408175) (lf 3408175))) (node (node (lf 10551960982613777399822) (lf 918813493921579024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 900812289283194920) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 765690005736996878) (lf 15638241477) (lf 15638241477)) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 105014166282383) (lf 7822320286348798918672) (lf 105014166282383) (lf 105014166282383)) (node (lf 21475369016) (lf 92367298756648) (lf 21475369016) (lf 21475369016)) (node (lf 16443547845) (lf 846774596010393614) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 102265520603164) (lf 110510650499207) (lf 110510650499207)) (node (lf 10920940888539839889416) (lf 7600896311467144855576) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044949476249747652) (lf 918834384642506806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407344877774) (lf 1310776) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 43432789811215) (lf 837769590745808950) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284424723) (lf 837769590141796380) (lf 32439284424723) (lf 32439284424723)) (node (lf 936862535504150670) (lf 954876377143345230) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 3318163) (lf 9002947946860493013028) (lf 3318163) (lf 3318163))) (node (node (lf 83418980840616371454885892) (lf 6715299469142098378768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 7527091324072197799966) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038938879508502) (lf 8781397851398063046664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3309875) (lf 134155988795496) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 837753097467166744) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 837764097012875308) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047028777) (lf 1098966279941685268) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454313395251101828) (lf 13087014940) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90068884532266470469812234) (lf 918817895189413912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 100063880413238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126034063570387122) (lf 127554087092280) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 927820697673220230) (lf 102258876825635) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061900174174208146) (lf 112155286831132) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448841) (lf 1728672) (lf 5436448841) (lf 5436448841)) (node (lf 3375377) (lf 936839987327336486) (lf 3375377) (lf 3375377))) (node (node (lf 3691192343) (lf 954842291477118992) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 86867861569566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 7010402336126691033100) (lf 2056413) (lf 2056413)) (node (lf 3408193) (lf 134153036005432) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 7600770210677578252312) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181895) (lf 819754092523339828) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 9932570644) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 954870333990141982) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 86867861291036) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 927843784262795322) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443416757) (lf 1062963872007028816) (lf 16443416757) (lf 16443416757))) (node (node (lf 114908697059465) (lf 112161125400640) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996995733) (lf 113258019799068) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912656949392) (lf 14161428530) (lf 114912656949392) (lf 114912656949392)) (node (lf 3391773) (lf 1062952877561839658) (lf 3391773) (lf 3391773))) (node (node (lf 10738671764) (lf 6715371526736136437776) (lf 10738671764) (lf 10738671764)) (node (lf 7010609527555859234970) (lf 86869740879902) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 193520556818520) (lf 765688906225369100) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244363) (lf 1062977068025610344) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 1035927981128999074) (lf 7527082313574408159256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 9002947938064399990804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787531) (lf 94562295316515) (lf 112709673787531) (lf 112709673787531)) (node (lf 2886000655) (lf 94562295316508) (lf 2886000655) (lf 2886000655)) (node (lf 8707854107422429315212) (lf 113258019799104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250171) (lf 127554355527716) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 109957605818435) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930803) (lf 774706001621647390) (lf 34638441930803) (lf 34638441930803)) (node (lf 121510330671253) (lf 127557510332520) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162407) (lf 15570796648) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 7822239221555506102288) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 6863008542915004121128) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315726437) (lf 8560145011103226118156) (lf 7315726437) (lf 7315726437)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 104464343359630) (lf 918813497142902800) (lf 104464343359630) (lf 104464343359630)) (node (lf 1630403) (lf 92367299018792) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 855787292823371790) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 4496818204) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 900803493190172696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044949476249731208) (lf 100063880151094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315726417) (lf 13959954512) (lf 7315726417) (lf 7315726417))) (node (node (lf 43432789794823) (lf 100060054945846) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816619602099) (lf 927841584031383580) (lf 102816619602099) (lf 102816619602099)) (node (lf 1712209) (lf 14161084424) (lf 1712209) (lf 1712209)) (node (lf 3490055) (lf 11140530214) (lf 3490055) (lf 3490055))) (node (node (lf 99516071190661) (lf 7822104113566684741648) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 819742001921966110) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 104462731952136) (lf 5973385289) (lf 5973385289)) (node (lf 3408183) (lf 1098976173398360114) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 927825091356753944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 954857684640202796) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241481) (lf 846766899831537684) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 878300893987373086) (lf 1138699) (lf 1138699)) (node (lf 837764100167843978) (lf 954846692208443416) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162629) (lf 954865381221597242) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329300565) (lf 104466222415934) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1187857) (lf 918836589504331834) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 8322023452) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448785) (lf 116011631378500) (lf 5436448785) (lf 5436448785)) (node (lf 3522833) (lf 936852087726800934) (lf 3522833) (lf 3522833))) (node (node (lf 3691175943) (lf 6346391609265000529936) (lf 3691175943) (lf 3691175943)) (node (lf 105016045559987) (lf 7822320294045380313118) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728667) (lf 855771899526365196) (lf 1728667) (lf 1728667)) (node (lf 3522881) (lf 1044949469739221048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 954852740864573456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 6346436649659320827928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 819754096549871668) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888523) (lf 107212987695134) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125901) (lf 819747494782369820) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 102262903668794) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007273) (lf 747687701855387684) (lf 2007273) (lf 2007273))) (node (node (lf 114909770817677) (lf 116553870213155) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573461) (lf 6346436652957855711262) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 14161576004) (lf 1745107) (lf 1745107)) (node (lf 3522845) (lf 104465550524466) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 6715389541134645952528) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 774711499179786280) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892581) (lf 12617613324) (lf 1892581) (lf 1892581)) (node (lf 3391821) (lf 8560172060188781084734) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209157) (lf 107212584779800) (lf 40133852209157) (lf 40133852209157)) (node (lf 1384489) (lf 810731504132325400) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 927840485727911988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130307833233612) (lf 90170691354660) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112711552868493) (lf 94568939749420) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228177935) (lf 954857684640038940) (lf 4228177935) (lf 4228177935)) (node (lf 100948774286038799349235726) (lf 7600977402648716738632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056431) (lf 846774597486788644) (lf 2056431) (lf 2056431))) (node (node (lf 46730922074131) (lf 112156629106755) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930775) (lf 6715425577628246376478) (lf 34638441930775) (lf 34638441930775)) (node (lf 990909030104334484) (lf 1062963868517163088) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3424553) (lf 107764890763326) (lf 3424553) (lf 3424553))) (node (node (lf 1279038238836817932) (lf 7379535378184181071888) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228341791) (lf 819747497601056808) (lf 4228341791) (lf 4228341791)) (node (lf 7315693637) (lf 103364831592462) (lf 7315693637) (lf 7315693637)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 10805821584) (lf 954842292282884112) (lf 10805821584) (lf 10805821584)) (node (lf 55531042054213) (lf 6863008545114027376684) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 765699907515662356) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 113260637044764) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 83569326686232) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214667) (lf 7822338321638029361206) (lf 5302214667) (lf 5302214667)) (node (lf 202317522337872) (lf 16375873652) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 87420906365067) (lf 954863182198259747) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213615283) (lf 102258876825628) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 116009215361044) (lf 44535523155985) (lf 44535523155985)) (node (lf 3293449) (lf 114360350015526) (lf 3293449) (lf 3293449))) (node (node (lf 810731505810817156) (lf 774698303697944592) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638497305) (lf 7600896314765679738910) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 882808890184990728) (lf 5973286937) (lf 5973286937)) (node (lf 3227961) (lf 1071960077353467954) (lf 3227961) (lf 3227961)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 6198817661073102192664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7822338316140471222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 747678905762365460) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 837759151492251678) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 810734797835190300) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124497688531386436) (lf 7822320309438543102010) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13724936101522781667380) (lf 129754989854828) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 44531361882121) (lf 102261024309283) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 109957605818396) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223377) (lf 134154579869812) (lf 6510223377) (lf 6510223377)) (node (lf 3277077) (lf 104465013653546) (lf 3277077) (lf 3277077))) (node (node (lf 10330428896601853558792) (lf 711647910256951312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 7822338308443889827870) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867216195738) (lf 846766899294666764) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3227973) (lf 1062953978281427006) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79187223900077411688054791) (lf 79171280199696) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 2751782919) (lf 6715389545532692463640) (lf 2751782919) (lf 2751782919)) (node (lf 8486430125394151096454) (lf 837768493180338228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 103364025581588) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 878296496611885096) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 918826688060915740) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 109957605818432) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389615723) (lf 8781397866791225835556) (lf 8389615723) (lf 8389615723))) (node (node (lf 936828446616682632) (lf 10939531328) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 756691603112132638) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 15973638254) (lf 1744981) (lf 1744981)) (node (lf 3473695) (lf 13959299128) (lf 3473695) (lf 3473695))) (node (node (lf 3959660571) (lf 6715425569931664982032) (lf 3959660571) (lf 3959660571)) (node (lf 12685099188) (lf 7822194198753371848744) (lf 12685099188) (lf 12685099188)) (node (lf 1925351) (lf 134149814779916) (lf 1925351) (lf 1925351)) (lf 3408207))) (node (node (node (lf 40134926082057) (lf 83569326710808) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 7527091320773662916632) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 837769590544482358) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307430383788) (lf 1044925284241702948) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046280383705464964) (lf 98966985769012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1360147564766511142) (lf 837768490630152220) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 131405666967751) (lf 927851480844189768) (lf 131405666967751) (lf 131405666967751)) (node (lf 16779165886) (lf 936838887815708708) (lf 16779165886) (lf 16779165886))) (node (node (lf 29139004497941) (lf 116561319788628) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 7527082316872943042590) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729159) (lf 10738532360) (lf 729159) (lf 729159)) (node (lf 3244331) (lf 130854635290686) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 837748701971038224) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 7822257249148155150376) (lf 12819325087) (lf 12819325087)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549)) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 756688302966538264) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 819749698503360556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 103364831641620) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 116561319460892) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 927841585239539766) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395719213236274) (lf 12617777208) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 113810124972175) (lf 100062001020963) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213598867) (lf 954865381221548060) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223439) (lf 1062965520469164052) (lf 6510223439) (lf 6510223439)) (node (lf 3244301) (lf 134151559610406) (lf 3244301) (lf 3244301))) (node (node (lf 954862087250813060) (lf 79169132396560) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1531963) (lf 900806791725056030) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 7674701293364533772296) (lf 1007643) (lf 1007643)) (node (lf 3506491) (lf 114361826410552) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 6862900447727854010392) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 954857685445673004) (lf 5302198343) (lf 5302198343)) (node (lf 7449960523) (lf 8707610881700160389140) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403045515) (lf 89620801388574) (lf 10403045515) (lf 10403045515)) (node (lf 59926403964941) (lf 900806791724777500) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 7822338323837052616762) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662549) (lf 936853186835775550) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 107214866972730) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 112156629106716) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 855775195041349670) (lf 114912724066449) (lf 114912724066449)) (node (lf 3408153) (lf 846774597889441834) (lf 3408153) (lf 3408153))) (node (node (lf 10330573028832560988168) (lf 7822131135164449013776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911211163) (lf 927828391100006430) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 91268860657676) (lf 778319) (lf 778319)) (node (lf 3408201) (lf 1044949475376562256) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 774702707113295896) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 927840484519837748) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 936852086518841364) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098442) (lf 92363473551400) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877763674252) (lf 92367298560028) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 112156629106752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056435) (lf 11006312484) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 8322048064) (lf 3422724115) (lf 3422724115)) (node (lf 1098977826827436180) (lf 756691605259616286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544182333624451366932) (lf 114354779979832) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195173) (lf 16375513144) (lf 3195173) (lf 3195173))) (node (node (lf 3959644171) (lf 810727104206766096) (lf 3959644171) (lf 3959644171)) (node (lf 35738356244535) (lf 6862999535715749363752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925283) (lf 1062926485121597452) (lf 1925283) (lf 1925283)) (lf 3539279))) (node (node (node (lf 79791760605869320014209030) (lf 94568939094044) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 819738703387082776) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 7822257256844736544822) (lf 128107132035269) (lf 128107132035269)) (node (lf 909415) (lf 1044926383753330726) (lf 909415) (lf 909415))) (node (node (lf 1171471) (lf 98962489376803) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 927840484519739420) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 927853679867445324) (lf 113813078204559) (lf 113813078204559)) (node (lf 3252619) (lf 1062952877159186468) (lf 3252619) (lf 3252619))) (node (node (lf 29139004465157) (lf 13087244384) (lf 29139004465157) (lf 29139004465157)) (node (lf 12752183474) (lf 810734802667208734) (lf 12752183474) (lf 12752183474)) (node (lf 679959) (lf 846766899026231304) (lf 679959) (lf 679959)) (node (lf 3457327) (lf 130855843250256) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613777367054) (lf 927820693310537744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 918826688061112360) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 846770197963816974) (lf 15638241445) (lf 15638241445)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p42989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8e8458b4f0b823f8c5ed86e3179a2f3c3548bd921e220ec41e87530ffa430484ec57b0b8d422e7f18bdb0dc62f342d690f5149e43ac354821315962f644e281d70b7a43c441d8843107a20143fe874d213a17247f081f117a614cc5eb816b20fe2f427f1cacb213e422c5eb90fd1fc61bdc724908b17ae1b0c35f854f17b216f446a88d70ad2162c30b85e521421a0c0e78bd520e707c428f874f0b921ec44034fe38d8e2f2435f854f17b22f6c87a8a4f179e427c46a8e49031641cc5e58325070e3f8c7c68b4f06020fdc5e650738b160fd483b9073070143f68458bd70d8e2354361824b1792427c87dcee106723d4a845cbdb17b243d45278bcf21d61aa42a48fe10b1a1ff4403883d0f621d1c3f1883b0e5e15842ae86ed21d21ba40b581830826195c3308bcd0b3e2f245e981f32116032c18784e31796143c7f18b4f07ee084c0f281c9138a084403390f781fe04ea87acbd90b2a16f42e387fd100620f4402883b0f5a2f6c5e786a921e243a45e690f50dee1aa45e790f121d22f3487a909f21ee101a87cc6c10d8a179287bc8d5071e0e545e58bc9061e0f2c1e381e9205143d61ee83f5179643ce1c78404a1e31b4c37450ef82f242a62a490a8a1db0c3c1e350eba13e3a22874c6d90dd1439e1808f90a1cb1ba4871c83b107a43863d38402a1bf0e2c1bc50dd908e1fea86dc75103f541ce8099072a1b3078c08b8208a15f16442a490aea1af3f8486ac40121a7200c868c8050f59433e187837ea19b05f485950cb830642ca84ec213213a1722855c3f31fd5427e855909ea19316542e350c783ba1b642e081ad06020fb41d3879b107a1d4c0fd50c588961232861c83d107543062e083e303ba07ea85fc83f0fca158285ec7fd1fc142ee3f4880510861ba26d9c67501ae19846d950b988e21f8c41e87bea16f1ba485ad0071fc11f9641987e4a16715242c68561216340447f050af8ac206ec856c7e3107a1cfa855cbd915960f645e7858d0a921aa47f083db0ffa0d541a4883d0fc615840bc8a4f2116071a854c561214f1f94419874903e1429637485c7200f401c41d50a3861e0f6a850c54f0d86192c2f2509f97ae1b1c1ed509d8a5a27127f1c5c10d520f9c84e8401070e2f243638bd71fc21fec7f187fca13b17043d287a71fc7211c41e875110763f8c2cf86e8a13720143ac5099a01207c2846c83d0e8d422e84683f507ee2f2c5a78fed0ea21b1c4238bd70ff6422a846c37f179642343fd8807108e1ec45ec87510e5e3fb45a7821303ca08444e29097839203fc29b909580ce04ea849c3e71fda4246200908f8ea2211c3d2508d8d8e2f5c845cfe117b142260e88fed210f07c4842c751108e1d12841c4a50b6d42060f1820a846700e4119507f8b7210842b7507d817640a2831c2270c36418a0b3c5dd0bbe059c193507b808603ea3a1c8050e8519ce2fc8672a0bb185482e40fd818a16da07cc0f9001203f283cc649056141de1158165069e40ba83ac6350da141ce0318268a0e3030415947bb8ff21eea837c4c909ba16da836c44d091941ae0b28043032d41a626c85b6a0cf113c01150658812156c20e506380c609aa809c61b0b1520be02590128e171c2c41750618c8619c282fc1e903ce008a82ec05f04d91c7641b871c8df31be4002505b83ce0f2a37dc6fb000941663028670a0af19442db443b881a136c21d5055881217cc2ad841ea0a70894024835104a11cd639a88310e3d414626b84c50b6d1e0e41a87828e0f1c1c416504f881a10ea826c0630b15412e3088636a0931ee4415c81910551c0e34e87b90e0620ac35c5047844a01141688248a08b017c134502d844a40b233bc2250ced205e38588168ecf20d43b35043844a0134305824e8ed717b42048033096a107c35986688dff1bfc3b5480f8b9a1c2c4075041881e0184281861708ad40fe337903d8c8a191c2db42638bca008c1318382a077192415950398f0620d43c950378eea1c6a81ac40d009a182c21b5033881a013430584388e730614383c7070e711dd641a877489d317fc30486d089c713a42d284e2a063127c27247218ff21c823dbc8310f6d40be35183268ec30894026860b049908de4188760806b17c401a8236a05b1824351832700160942405c6ff10161732815c0c12053193c159467786420c8c00585d304a119d633a85d10ced363e393812b908e1d42094c129002204aa6c4cd891b020b946c75027818e16da812cd8f1aea0bac6c450238182192415b502188ea162a80fc64f0d0d353e6a7858aa03b3d643478f5aa0371b9c37285e4a0333fcc108901783c6008a80ac44d089e09b2809c40d0ad6181c21d464b8c9a192c2db50118ffa403e41e87e2a01b078c064500b83de1714804c747200f20f43fe50058cc2329a801c49309711f76112822705311c3638687dca003064c0e44fff8896126c29c85069ffb112c2854ffb8dc61a941934ff99b02362c13c8d929fef193c15b473d8ea2211c39e4ff583ae0e9a1e4c6530b6d0f1e1e485b5078d3fce0f082109fe31a0c0934fef8a5e035c09c4fed8b8207447f14feb83ca082a7f4c38707be0c041bc4fe786020d027f2c4090a6214ac20d4fe387ce3f7a7e3c68d0d163f1a7f0c5bd0b1a171a7efc1ad03f53f762de85371fb716542e140bd817202f42db4fd982ca0c927ebc04301e9) (q (ReplayFast.packedGroup 6 0x42962de90a4a41320f441d86e8a17f1ba40c190bea40f16f48645205822e046c011520393a230cc615867501f2198406b8dd4a403211c3a88fdea3ff16f42e351fd96ce47ee0e88fdea3f344240db51f78326071a8fac5c1034607ea8f9c179221547c633c85310d2d44d61129134a3df095478851ed82d6448a6acc55b1ab2162a8f5c2551e1d47a641987c0a3cf0ff48f2d191037d478e2cb81be8e831d0441987a9080147860b5835ea3bf201c885874f8f621d3a8eec38d22991e164188784a3b70e5c608513b8ffe20cc3e08741227547662ca80770a6211bc21e85830b1606e42a78179185d475e6a88f1723ab418c2c551d38a6e164c03a862708de04ec34b843d087e03fc33c858b185a47462d5850ca39f019c0e551cd8aaa162a80bc1e1202d446634884ed0cae446246bc44b0a7a235a8e5c68104aa3c728e4c11f1859471e12a8e78a38b03b4011455f8a92157a8e1c0d703e547060bb9193a326101a8dfd08d0f4d46f640d86968f231d54419879122f91cae3e088330e5546ee21f846ea37340ec39351b7871a10128dac22506b542a60c190a8a367019c04e813b13a146c60c181f0a35f14ac298851f185630a47ff8c2ca33b0d6c8ce835ca35b0cdc0f84705800a1fe438251ab83a21d6e2e0875aa05308a481451a9834606ea8d3c1e9234b127c2db51a38ad6123a8d0c16b03e1467e2a4816b0ac14676024824c9fbf17047ef47e9900a1fa28cdc7b10e5d46665ed872aa077211c3ea41c1845240ea0dbc1c10af606da8cbc78d0f4946562cf81f0a32706ec8c8cbdb0f51463e2bd857906f544962a791248a2f035c28b8138a31b153c83f518b900e1ebc20351898846138a8c3c697103f208440f4f09834e436a176cf091bee0bb478e51858862013a815d02b2251460e0e781f0a12b42540e4518184aa3c4a8a5c591229545fe10982090396071c08b917e9ff33c641418ff8a2ff06248aa47818f621e028bec25506f51dfe410877ea2f705e40f84bcf8b822f3a2b8c54f0ae145e61f181a30802423c860511d8b82041488e8402a2ef430c3d3517582ee44f488381baa0571b8c1fa81e5205645c28b9c195031a008a8b8c1e5042145be0eb913ca2db035c0f7516b893616da8b4c3e121a1459e2d984e6a1a343444015165836a04ea8b1c74d100a210a8b0c5a70b520f2a8afc49b0a8d457627d8128a2b716a4105515987ea433a8abc09d03954556047808300451e3e1d3878f0f3720f43cd51538a9210542ae478d908e1e328a8c43f0fdb211c3f685868f5f1ec43d747db90421f6a8a7c073037d45361f28400a29705e40dd4fdf87e23f7a815d02b079945261ef8400a28f0c047fa514587ee3faa2b8c1930ae1170e2c985310b85450e08f8ffea283185431b513f8092008a89ec17703e144ee23791398b0606e289bc073037144d62ff824aa267164c29985c4a2630bfc1bf509d8f4a1eb442388050ea2200c84e81fa8eb743240d1880703f61ec43ad51179d3e3aec19d8e70a1bb20cc3c850db8b2a43240dd8fe38ffe2f6e419874097b320f441d86ea97af1eb440288030b8d2f4e423878d06f12f3e84881fa91ab23545e74bcd8b7a07742e287fb108e068c1f790da979743743a84b4f89f61a1a565c6e10dbe1792527c5530dbe1a9a46acfe317b62f642de8acb11aa2f4c330852b0b921ff441e87470f9e20ec37586ed0b3e166c0f884b702d6104c2ad8bd7138b153c2b948d59596445c5ec89c51fc623545278b4f179a1b8c37b83dd07ea2f2c897cfed0eb31d64868d0d108052f365658fe3138a2f645ed911711aa293c5a781d10b7a2f341ec86d907c6447c42387510f3207f41d4912d85da3daa527c5bd0426293c86487fd107a1d1c8948bcd03ae07c40b5817917aa2f5a894c6e307ee1bda893c53b1793126c46bc11f0a0d23565ec91170b7a2f6c46b85c90ffa20f43a387fb108e1e6456589c51fc623545e683d903ae1b640f8816b17aa2f5c0bc8183149e2f24109835d169e0bfc1f183a697ab153c89448d597b2445c2de88d70b921fec42387d50de619e44e288d5169e0794893821101fe047c5ea84f31aa244ae21e858aa25316e42b851278292084246acbd9222e16f42e487fd107a1d1c3fd88470ea22b2c4e288d503ee07447f6821503e22f2c0b5837f03920c3c047815117920f6c1248bd19f3e0ce477e48d78de61bbc88b8bd9138a3f8c46a88d70a1e14c428f8bd117aa112c7ff86850d06051408f811d023212342448b4f07d218bc2128d4d1ec2179401183d9063e1a9a891c54f0ae1445e5ec85bd1fc6445c8918fe10b922f5c29585310a9e2f4c5e885b9224b10842b65123900620143d69123179a1b8c87886f6a2470e7c1ec8e88a24306b4860511f8f4a100a88ec7ad213607f288dc5f90ce1446624884e6a22f1bcc7458e8907d20f647f58b4ea22b032c0f951138cc21bb2888c54f0ad9443e40288028ce7190c339510d82ca0c82885c1d703e144260f89107a11a1cfa882c1d10346421c0fd473d8e7a06ea87ec1a3218127164e28fe317b216f429b85c9100620143d6882321e243f437b91038cf2440634b90ff8c3e1b4287ec9c517b214dc2de85c9100620143d686e3179a43d61f08402a1e30f7420140ad889e162a055c0ab000e02b2875c6110bf218da84fc5c1020a07fa845c6790d2d) (ReplayFast.packedGroup 6 0x1bb48ca86a9107b05ac4e2483395ce1d446198833029620dc61586750cc230c410a91c91ef920de2dc8421224a138c2708601093a19c241ac5150cc21f3625b84ed20761f32419cae718661d4452d8c31042a472490387fd10021f1c40f88210c3e20c636791251856209e33086989043123c90984130842456a40cc5bf2231203635f90a0901316fc90a4805872a47023fcc5bd21b51fde2de8bd68feb170488247f38b7a4272381c3310e051fc62de900a8fdf16545e647d1870e3f9a3e7c5bd226508ce2fb82328f6308a483c4035843a00d20fec5c103f90c36111830c8617088c18542a784420a9a20dc40908351076204841c883f102420f4231843a08c2277c5bf09dd15862a485608abb15242ae45638a92158a2e4c5bd0b9108062e0820083f317040fc41ff8b8207fa27ac5bf09e913ce2df84f289db16fc27644f18b7e13c211ac21d046908be10e822e82c31ec40b047a18f621e823b9c7b10ee5168640285a08e1f20143874057900a015a3a6c8050e991f0e40287c284bb20c412e471590621c523cbc8310f2d1bee41b86fa8f6b20dc3da475f906e1d7a3e5c8210fa11de641087788e5b2084396469f90661a7a2c3c8330b0d1dbe419876e8f1720cc3c54731907a1cc23e3c83d0f9d1e2641e87888f47211c3e34799908e1e623bdc8470ef51c063d187008f7b1e8c3de44998ff2126238bc7f90e2d1cde40c87368b9b20d42e646f9906a1be2392c8350e491a7e413869e8b9b20242e647c9901a17322d0c7f70b411f1e3f985a08e631fd42d045878fde161a387c7f10b0d12663e484988e131f1c24c47018f9612620b0c73102c1015e3878056800b1c2400246fd8e02001212ec6fd0009087e10f825c8b8716f42e15223835a07ee2e081faa44316542e2c5bd0b8944962dc9124a21b08ac8865055806e415282ec22720b941c61149070a08b089c822507d845241f2811c229204540be115902ea05b0d348165015844e405290fc619203d3fee1158ffa9fef08a47fb4251844a0942127c225049d10ce20684328873103421c46a78aa61a9a0b4c55502d1092e112824a849b08941264249844a0922135c22704d509b6113826c855f08a41574269844e09a2133c22704cd099611382648adf153c2b744a78822129a21ac40d086910de206843688af103c22b42b784520ada158c22905610ad611482b4856708a4159432784560c9a194c22b06510c961158324864308ac190432384560c8a7ecc22b1fb148761f99170a437187c140848f0ec239d290cc6750cc23aa290bc44d0b1548560fc859d09dd484e225853d0919472628f91c9235d456e6158c2d0cc241fe24984b69fb7069c2ca85bd037e3f8c7ed4f05893613922e3d0d9004515ce1fc915a8adb1d442a788d51862171c2b68c110d8e064c83f85730ec21b446158c3308fe120c33a852b0cc236447d8827d1e0915b619583db0b8e30c43a8854f11d223548398c2d0ada30641c4858b20c63c8c90984790a3e3e7a909c6d11f421b0c13a824b1de541ce225858a8adb1d442a78c310b8e0cac1ed92130b7a15b45b3821703a202740e4816b20e515b63a8854f1862171c19583db242623a4109902b07f2480c1bf85b920fe108483b856ca427072c2c5809d08f6112c4e88eb30a4230b23e0c4710e8f019c0e4472f8c3e11c22e3cc311852164c2de85c70ffe20cc3e087fd107a1d1c3a8854f11aa484c3978b6703a207c40b581c900ce162c21e853123a7189c2374803867a0cfc779472f8b2616f42e388070f621cbc3ff88330f82200c402882323a5484e3a8854f11d223b40e381cb0b1605ac0c5819100ba07c401180a703a243645b352118f361d4a8d9c2551cf944ee0e381cb03164552864c47d0b1535661f9837e9a9f124406584e48fc71b3c241847d1ab2353a3eac6b30fa91d4661785491866235461885bd0b1a1d4452d817921921ff441e87470fc6442c2b08c210d663044784915918313de61fa837e9e1316f41c88f0890771aa43684751985e1d44618913b02d6071c41d86a90ab61b4490782130392274424184850a6e3de241dc751186216f46198c2f0b1a171c89d816b038e201c3d8872f0ffa20f441d91b3241f085c8fec09d039146ce0b588e911da084c0e489d1012e022c29b91b301fe406437483f70db2308289dcc310b1a16f42e38803100a208c3fe883d0fc61d1c2a4856122161aa461086d10c3e42fc5b39145042644a44e886790a6e1a5a85fc1d103e11d463a88c2ea1531acc85447d3908620143e947d58a9242fa3a8cc290b1e2354618875102f201dc31391ff0a6244ea3a8cc311852163c61988d50c4e47fc29887fd0ffe20f4419874710761f043a883d91842075c36c81f10dd61ba40b581830ab619843548c1108e211a46158075087e0d8c4e88c2d0ec214ec7dd4751986630a46188a5b0b1e47fc40387b10e5e1ffc41987c11006201441187fb108e1d4446a87d50d6630448ac8c192416474c8fe47d5986630a46188a5b0b1e47fc3fe883d1076201c3d8872f0ffe20cc3e08803100a208c3f187470ff6211c3ea87510a6223542de85490ac215740c18413082a304461586e322b2306490586e90dda167c2cd865703e6032c27191d316ce085c0d681fb0a760f7461686f7087e19e427651d38426474c4e8520d8bfe18da905d14523f9))) (q (ReplayFast.packedGroup 6 0x2f6c22f8d7b037202140d381a318322d9c85590d9184245cc8b78c1088bf10b46188a5b0b2a2f3491e9247185e388c57381b324421fec0958067249a2d9c3ff91e90ffa423469885bd0156442c61090ab18320e2c60886c720ea30a422f85671d86117492787ec88bf1b1c83a8c292222104c9168c290d8e117c5e48ec50c6248a2928c31102d12f36055842d14b648f40da816b1af6027c0489247185e30cc5738fd502ee16e46088c2b0d8e271421b86031799491e6189251248e296c2ca842d015623a44768d7b0b8a388c04280910ffe2f6c0dc81a7034630645b390d90046058c929c3f9041549469238c310a92296c2ca85bd247a10b40558067036617143fd87fd02564234807855f0826436c614845d0fda2b9c9268b67249f442c61090ab07ee30641b88ebea49b07443f881f9019603fc0aa524b89361412924c43f09e5491e52d817915cd491624984eea487167427752418b8a48fe8088560a47b10b475247e18fda1f8291dc61904d948e61ee8210a46f1c143e452358bfa10da919c39f07b148c60a28091203148be12f8382a457198434852258df21cca8e4c04d0c160942805c49309d939961a5828d070110b6618900b02a205242168e6515ce296c2ca9221042a1ff43ff908d23d22f6c91291c9037148960558a5b02d605dc7ea8c110b721b1c4e2841320ea30a481a84710c3e0a72805d00b186144ce187837ca0172b9c2168a5b0b2a488410a87fb0ffa1ffc81d908d17b6402c0dc858322664722805ca5b15ce399491087ff23d2165421680ab02d605dc7ea8c110b4a1b1c4e2841320ea30a4235843d087e364461681450a0d10b66188ae71cca402c10a842d14b648843fe8c2b2186480c368861f24421ff46158801103e42349125229a222448c0ca8436a4071aa48898c32a393480c52d442d95ce3994216900b14b6165491087ff17b647a43fe908d0ff640ec10a81490b7214fc29d8c29185a10fc9158c19034e06ec8e49228a45b43fc234522ba43a30848b7922998221b1c913d1110da2104c30f8468a017296c0b581771faa30442dc86c71862271491084130ffa1f1c8618c2b18661984706c4b71043166c375442d94b630c42ca842c89732084888442d885a296c25c81b31c1920860258436897310b452d922120161ffc5ed81bb015639940338a5b24421ff43e38821185210b410a900b1856489c21e845d087e30b408f850702ae124406584b8a44f39945738a5b24421ff4400881f211a1fec81d82151856472460886c70da2187c912cc332216198461086910cf244a2410c635104230ca805ca5b036a38366198c2b0cea19847d8442d9cca019c0558a5b201630a42cb8c3114b602ac7328067201630a4037806d15ce16e47ea84a9025e23ac4739221042a1fec81d8bc9085a06cc0d381a1183244cc90e8e0d1842075c3f880b1243720c406e442d815639948058c2915ce08545e48a5b24421ffc5ed91e90ffa42343fd903b0b723f540dd91c918221b1c8888413085947261c5916f18323084899921c885b402c6148bc908d2187c81d85b9085a472488880ed0d8e4856361825105392f2621e843f179230b2216c42d085e402c61484690c3e0a7412891db8d8e1b428e4d13302ad402e21090da9fab05ac0bb8fd5224539966188e6515ce296c61781790b22488410a87fb0ffa1ffc81d908d17b606e42c181a7183244cc8ed4e6595ce296c61785911cca402c6158a5b185e05e42c880ab0ffa403c2af8561082a1aa483a8c289ccb2b9c52d8c2f1cca14fc29d8c31042a30a4616843f2391480e0d38c1923b748748ecd10b184147260bc92210ffa42343fd903b2381130626085b6a383442c61091290cf213b42ce81f09ccb30c40338ae714b630bc0bc85910a9202ac2de9221042a1fec3fe87ff201e2f6c2af841321b630a422e91c1019603b40a087f103ae308490e8c19034e452c3f6837107ee3fcc0cc8e64a3832b9c52d81790b2248843fe900f0abe02ac033841321b630a423284e30cae296c91091af9002456e40f8698a26703fc08f8c2d220b1a0427950db8c6a123a418c25d0e3d20260898808815720c44e880ab0a6e30c241bc44b090d02ae88288d514b620c44e8807115ce1d449018d770156436c41b51198d9e121a882c83104353f9e02c805d0a0d3f6e0b58bd497af0e447ed483197ae20c47f38c28a1b730c45ed90a18ffe4882805c5c518613f9e46a86270a1e296c5738c3124421ffc8f48bdb23b13f563638c1097af20c46148bd715ce20c446a8a5b185201dc7f387511faa1b3c80580a9007a01044e2500b8a9e41e27eac8d5106230a43138ae718661d4480585b9185619d43308fd4a01723544188c290c4e402c618509d807a01042b7507980ba162a805ca5b0b2e235403b8ae70ea248843ff91e91f7e11c41ed84130d8e44427f3cc291b222f5e2988c30906710b488848319866296c418850f0a7a14fc6168c2b186219849108801103e1a0434a483190662b9c4188a5a906f4634892816b0d8e476c0db48318ea230c461992070ffa20043e3881f10623a3c29591af185604fc41b4bcd8cc23b1a418cc31106214ac28f8c2b185a1084423c44b091120c646a8d7b1042486c418483395ce30cc3a88a5b1066143c29e853f185a30ac61884930cc248843fe908d0f8e430c25b84130dd6) (q (ReplayFast.packedGroup 6 0x49b427952e7871642ba972c38b0375427e0d1909e882310442db52e380ce123a970c11303f14b7e03a813aa5bb201c8cd813aa5b72f2c7f052d9820a04ea96bc6b321d14b561f8909ea5a7194c06382b2a5a30774967c3ef03f94b360228250a597190c2f252c98f921eec20d52c7861e4b1637183ca9fab041c7ea84f0a587041c0fc52c183ba0fbc8fa52bf80e22f5a95ec7bd0ec94aee34286830bc94ae63018436a56b078c0908208a52707440fd521588ae162a901ce1f1ce20ce474f51c18db21e8a619c6b30306398a618c059024d30b694981f8985704140fe4c29874e1e863d08844984342fc80491fe96cf02dc0794ae78dc61bda4e8c44b0a0923b686c913a91d31ff43a8d08d218647022b6c59b097502ae61880ab0ea223a40c98ae707b615b44768c290b861ff48468ae702d6153c0f8910b0b16073c0e88c2116ce1b8c1fb912904220f3430b8503203d23b60c881930c6a028490a907491d302ac0e38c3118662b9c95a8c290b86200440f87ff23d21ff486187c70a62164c3a888e9185619849019123138a1b442d284130c3e12f425b84690d22035c249843d0cf22744616850d02921412474cc3118662b9c95a8c290b861ff486180ab0ada1d442a788e911da16e45ea86a921d2308495c8217225207942c5861710194ae605592b78136072295ac0ab0ada30c43a8918d20ea30ac29592032567210c958d10f0b914abe04481c8a55b124c3d152ab808e10d2954c5b309c94a9e21f900aa5471634292841510114a8608e80229afb35f42b052858872180c272520b80be09b287bc10909dd18ee31d87a2985f11842328d9098332f2c2e24c11813607323a8cc31250a30a42e187fd211a1d440558c1116ce2b9c0e3816b221645146104c1198624a146148751186630bc2e187fb0ffa1634846812b15ce07448548c1121ee05ac8858c2122b2482c60c50f7838e02aa475c09b0395239e18d86a68ea330bc6189285185214c42c685c50ffa403c3a8816b0ac22b9c400881f211a20ec885861f184242fc5b3908b22511d46573875118624a146148531185e16342e2880723361ff484687fb0b7a02ac47588e911ce23b461992a100ce026c04a808913a2085c95190f720320f7409d813d0202040c06983f701ae30843cc85490db2075c88583a90f4605cc15292a58e020012951cc3118664a146148531185e16342e287ff23d21ff486187fb207623a4476843f08de187c41d90e918420fdc89490190cf203fc27952a1839202aa94fc12f042d4a7631885e4a537126c2865299887e441294bc60b209d4a563ed8800a527160c27752918a26402a947c61f24254a166188c2f15ce4a143a8528d8c3e1a043485285815602842c691ff0ffa403c0e4816b0ac249ae3549074a4b70fb40ee9222a30710f49354fd58b3a07e26d9c44b0a85296e34b83dd085b19e437b40ab94b610b44e88c310a6e30cc6d99183185201cc0558c2f0b7248843fe85951faa4a142099110a307296c61892210ffa02ac61791251fab1aa4861908d15ce296c7ea91c09b6730cc21689d115ce496c61580f91b6502ae5738a5b02f230c421689d10a6e48843fe908d2306296c618859515ce05e421689d10a6e48843fe900f0ac21aa4403919b0ffe2f6c92d80ab185201cc0dc81a316ce43dc10440aba0ea02aa945c6110d0d42e620a90b90abd4a260238436a50f427414e5285986217143ff86d123d21cba89cc47108de156c89c528382fa1acc2b0528187f20dfa93fc583037d49f62d884e6a4f7098430e44278d86109c88852798196139a93bc3f90ded49d625d92738f961d2a938c6350c6210da937c013032d49b63ed8756a33f1aa48cf526b8826187c2455269808200ec2715267808603ca932c49d0bc9498e18986a6a4c30c3c90e83cb078e1b9c83843c5878a16da92fc03d014949760609028a4b710b410d52598b0611aa92bc6570d29495620984e2a3db1aa48f6524f8c961404253524d8896141a923c49f09c148f63008670a45b12742db5229834607440fc5011a0221572913d1ff03a248663fd812b03f110b6618842d015614c428f8c29185a476604f863524253f560bc8c2f0b723f52762c55f1afb403c698c7fd23fd2f3607f84f09013157c80787fd0b891c36276869108bf1c34411442d98622f345738a5b24421ff4846842d1a6230c45e68809185e2b9c52d859508be48843ff91e90ffa430c846842d015635f45b38ec5185647648858c2103ca150408f83f70419476690190749d8b3b143548c33238346543744ec58a7e30a429d8c2d087e388e2dc92269afb2b9c52d845f2442200440f87fb025607440fd81f905ea044c616853b186630ac6bdc6610d29202652d92210ffa2b9c846842d101234c60d381a318322d9c85591d8901302ac52d859508be48843fe900f15ce1584354855f20ea30a420a8c2b0a7630b421f908d0ff640ec095880916ce30b421f91c0979b117c0558a5b11d223b40b58ae702f205dc6178c111faa1b1c2d285a90b7227145e680850122027c0a3814d206a0d8c1af83d9076e0c540648022979b296c0bc8c2f1faa16e45e681b5085a30ac61986750cc235f25e6ca5b085a2b9c0bc8c2f1faa16e4615921918652f2641f86e888bf2f342168e23248e30bc52d8c310b2a02ac47488ed15ce48843fe87ff211a) (ReplayFast.packedGroup 6 0x424608283e9212207faa26c56d0dd5512e11c8292a893199434a544781ca03ac011544583160712a21c31502d151061158227070150fe7b18f6d287b156c7244f6f8ab63dbaa1dc48d0912227e2fe904e910b14bc29585151425220e3cd83a68103226c44f802280ff22144418022800301fc0008080a38307748e0543986c60d643518328a86f22c44598022a49b14f49265435892610fc38653b38da610b2986d01d1ead42be35990aea58f069c98650b98b1e42e285bc6b3216d44761f4911c99e7147c6794377867a0dda34fc3f5276515361fa92c682c315340b0454b8a961a7a24cc40b09311c2620587088e03102c38043a58c0e0e92941c0c1055d08ce2c89282843b087411954338bba176434386a50ded20262c68808a65b0d5c9965431862e293aa17c2ff07560a7c16f834505b950b60c1941ca8271d640fe536f8a161424229936ea35f170c29891ae84830c3c120823f282550ae2a7858aa853146421f84ec89fb13f4343457f8256170436c90c103ba15fc3d1524f8b6e030c9275427814240023e6c4930f9920d62498834a84b42a42cf87d4a8470794104542180e604eaa0fc213039643648aa541d8b1a308298fc09b0c6d42ee35990ba9cb74c7c4214e339c56396c1968e32877f0efc2db541ba4021612a0cc551081e162aa0bc183211150567d283691e61504e1be825f04c2417c80d83caa8230f4c11c835aa81f046425185069af714bc6bd43a58ad610e21d1c3a50b3e0e8a94ec62d253943be2c890eea81b198c34a540b8142502631a829ca80f17245e581fca80b167c3ad443b808e180c21d45299406337c2948cd6a807133481a540186960f2a9ffc2af056200249ff42cf81760b3a9ffc5d104994ff605d82aea7f717fc9fcc04504994fde8c58fe0a7eb185413353f38bfe0a449f8c03f049909ae30c826a8e7b0e4439e53ef8c32099a9f6c05f04c94fae02d8268a7d3016c13253e780b64f9630a826880f7014c03d4297a43e0a5a9f1c59319a90c2e34e875d0f060c2a00bc0170bc94f8622c84370ba20ada9efc61904d14f7602a821ea7b704bc09453d980b204b207ac12f01e94f5e33585e4a7ab03047fb53d383a207ba9e8c5370b894e9e36393a68b0b16342e2422f8c324112018c031045d0dde19c8f0086eb0ddc2c28374a79f018c02f8506a79b190c30c8b4ea797120481a53c982ee0e5c3fc53c78d02147c2785389807604fc9c453c58bf6184432786bf0bc94f0e19c832f1db933be2958cee99e7145428d8cf299df147c2988ceea783190c33747c58f8a20942378697087a19e428653bf890617f40208438a74f064c5ea93a713894ef60b180bf00454eee1798f16a773164c2e253b7951e449454853b580be4e029d9c3d3258d4ec62bb85830b8a2f2c0fd53af811e06440e253ad9b9e3b841608f68a7570ac415b80bb05c54ea631886d0a74f1b440e493a5808217f42418436a74705e4784537f856e0b627a3c81f10013b6e9bf88009bc70d8c0b283289b93378c76d8dc9057a36da76dc2bf1db5378e6f18eff05763d1a9d0c0f505c14e7e004801903314e760038013033149062c69240a737466c403539981ae04f29cbc60904953b6e1608edaa72b01141245201a01207ca7c7c64f05613bc6975916e9ddb095473d4e5583a242fc90087449ca300640ce4e2b9ca23954778833d1c55395619d83391ca939467c78e51067e3bb29c9c60504954e46021819ca4171864905538f8a5617129c6c1230242008a9c5c047271302dc07a53878d5244929c2c049009a15ba9c1c5d10d0d4e0613686190ded4dfe40f8694a64b4c943fe5379a2224de4891537da20e442a9bdd123222205949bcc04b032d4dde22584fb09194dd6809826ca6e715148c68542a6e3084480c85b308a6141a9b7c4a300454db62d98210a6d7010c023856ea40b4d64902820ea6d302440428022a6cf02dc09352f3a5e610729b2c5d306454d8e0e892f11fc14d860f2820ca6bf04ac8fd535d8a7e123a96dd2db24454d6e229811d0a0d4d660f0820aa6af1acc85952bda57a106a9aac1e102d14c3e0d1930e8fe3036c3f853538ffa481a9a8c1a7261d4d3e0f085b6a69b13ec2a1534b834e1fe29a4c513268f124c27850af82fa42ba9a2c1e706491cf60bc859103a21cf29a1c1a703462ae28a8c5bf22a14d060e891f4a67f1984375533d8cc21b6437552e782fa4b9a974c11325d208022d0c5a110851cf60d6873d244542ee85d8560a6771b8437b5339855e4cc299bc5910d664a0c3f2883f21d14cd633386eaa6670b6481182e2a6633b8479a82bb1b9d4cbe15e8f68a65b0124995c60904a14ca623c858aa64f184c2c550b98a4e42e2992c7c709754b8e97181bca647047c10441bb834e06ea990c4150abd4c7e88785c4859f0b3c0e0531d8556179298dc1d703e54c6629b85c8a62f0f9c98ac7f708014c4e05081caa6230e2c8ba530f82ee1fe2986c17725c94b560d692d4a17b1d343cf419fa11a42f20cdc19f0016066a985c1790ff14c2694a84f2a5cf069c35992e6a60f18541365305a11a442a981d0e92603430c3a952ff86360c3c36452fd8f7a001297dc04501e54be60608022a5ef202c38452f58cb248da31fc63f0cfe1f22979c5cd0f654bc690087faa0b3192482c52ef82f20744976d099240d4bae8049206a5d3)))) (q (q (ReplayFast.packedGroup 6 0x4b545e5cbcb0b91577621c84e2abb73f8c0dc55d9875e0e0aaebc6010d91575618c837eaba716749e355d18dca1b9cae7d29d0da1098e18d8262ab9b15542a98324ab97188491b51898a7e4622ae4c58d2b7d45062ff828d2281571e35490b2ab8b16541c79316ab874a5427755c188a2141aa38c49b28e156fe28f8113183207fa89fd22f227e56eaadec113180155de2989576ab774a7414e55a38cc6568aadac0712b694afe29b92beab7301dc5eb406f80de05ec0dc55b7887a1432adac391037d56ce87c93a88f931aac35787c8a48740ec095810703fe07f42c19242ab63068c0ff55af8d561abc91b55ad82564b3aad5c6db246d51a629e94689423147c50855a98a3e31b2ad3c49f0191569632b95a38a3e1a52208c551082156860e1829aab3f14c429b89faab3b185c343559b89ce138c24d8544ab33181c2734169863205a2a30c22b28c1565e04581c8ab2b14ecac9c49b0a11564636c958fa3fe401e80386eaab1b1cdc3dc558b8db2562633186eaa977198ca5d4c2da07604ac2cf859b18595606217856ea53703fc33c843d2535132626a84c90a093f56ac08fd4ab0f1ed44084fd58a423f52ac1c1072b05561636a87c8a4af126c29c957909ca19e492b55839faa56062c184f2aaff0414a10557d87de1d6a967c1dd259d55ee03a846eaaf3126c29c89d0a5e3124c0838c2ca59f04149674f338b3650a2781d2f10b89368e6d18f0304e63ccaabbc51f19a555d638f80dcaae711442c5557180961222ab7d009217d55b60bc8560aad70fbc63b556987de46aaab3ccaf07da322aab2c00d003e065aab1c5310fdd1e0617d8781100d558624d935aaabf14c42958cd08be3180c827402b805617c411a555d82ca556e024819caab317c41185557893655563798508aaa7511c0a943a580960e92aa8c2c11d25553e3d6910f2771552e09585312a9555363058438aa971fec9dc5549a0764a42a21c1892885551e0d683e703fd42760c8909caa8b468489155438456089c1c255418f4e54fe8469194aa7b3d1c34b553b8de63afaa9cc0ff1ffd54de1158229078d538e29f94e2a9a3068ca68553580ce05ac0e65533a6b6417aa98c3f515ce0e1490f83d0a88b5114011552f835a0fc48be552d8c0618048884791835a0fc43c88fdeaa57146ca94c43f022653caa93c043033153ae1fa94eaaa4b08e41715523aa4653f4939856caa47199ca7e9521a2c61baaa8fcfdf190d54761f6875aaa374bac98d5519959616daa8bc5d70ce132d6298851f196933d6298851f19e91e860ee86d907de0a8433183a90f421baaa8ac5df0ce1544e34082faaa2314fc21084e0aa1f01842c55211a4220ea2a86c0590045542e29f848caa13100ca83d1bf03e554160158234aa072d2c59c8415168152e665d94b91985510e0f39442a50b4a142705501812a063c0e654ff835a2f3aa7ec0db03e552d6a5a81fc8e6b1cd406e473982be1ce2a7dc491285153e617f835ea9ef126c29d84e4a97752ec3fe54f58f5e100a8d2d1a500451ce639c8786a9e71a0422f54f181aa07caa77c59b0dd1095e12b8704a6d7198c376509d885242749b59385009d51363ac81faa54f1d2c3a787cb108a5132288c511254d53b61f48113282553ae187854d078e08a482f54e9a086138a9aec421013a4d72a73c51b0d2d5396210840f010e1222a71c0ef02b553863f98402a1cb1b6487251a5a0be469222fc69708be13caa6fcae729bb13dc2c554db87d2100aa6cd16303e5535e40f8840a9ab41042c5511d83a24472a69c3e9080953460e894cf87d207ea93ac0d724ea470a922c51324891fae2b0813923361faaa66c2390539129e25385b6a997154c2c554c98c3e36caa63c3f515cd10ce3018432a877112c29e943aa98b02840e454c3a2ee1002253c6e328c60f3432984a6a9830c3ca0854bf853e0ea2a5ec67915cd42463d48406a0cf068c848440f881e419aa5dd0c30dd952e620a8ccca96f187c14c54b59b1e04e2a59c17d217552c6354835ca92f08e4a4b54af88022f3ca56c7a70b3e2f627fec53d1ff952ae28a8113268d080628a8113040249b49a354a9813e1232a53c7db0fcd15f6249903b0f4615f48054c29985243a2a52c26d08a2186428654878b9e521aa51c29320ba0a721d6c04d252d088e024824e8443088411183aca94308e41b14de39bc60d6aa4fc165064d52763448fa0818f031c15b549b889e50aaa4cc6490569525e042825f05255256112822905b1098e115831904c5456e8ad8840a927523c30185b70dce19ba91ac47f246952460b283caa91f180c323866ea91b1814127548b8a4e32e2a44c6490cdd521e2eb866ea90b192415b5483852a016c14e54818ba617743374d7b8cf235ea8e0c5c1238151fe3549240a8fb144c2e2547b8c0a094207bc0bb01ed4a8608c92a0a8f30aa41e654778cae0b7aa3ac261053551ce304824ea8e3114c286546f889650aa971c4130ab64b8aa36d00721d136ce2458db3091d51ae07f850ca8d3112ca0750118a4a105480885c4a8cf1804a32d3c1267619baa31c6e3204e0f3202dc05b04d951861128358a8bf0a841d4545d9fc6481aa2dd09d038951661f0868107fe1a5c40f87aaa8af077488e545587fe45dc37654538d024d1c22f8694a8a314bc340934708be35ea9a3c681268d513e00380090249) (q (ReplayFast.packedGroup 6 0x17d62fa95049f93162c325959c9f8f0fcc8674fc19f923f1c7df86891f813f267e18fc90d1e3f2a997cee1265e3cd27d3c1e304113b4613e82771da1200e4018e569ddf3e9c198833b1ddd3e9e77983351f19200e4018fa6ad7b022c04b94798046417ca3c56bb870e424ab5cc1c90706020c04e963aab07148cac156b78a0604a2b5ac2132289561e2f2901b0d8255f618b86a6a0730e6c81c938aa8bf00a42f484650ab61074ac38628969f0edc1934a198a56172250bc1c7039600f40ce4a118b9e185436486d094030e24a974837906e2802503c43f25d127d63cc898e93bb0774abe49d3833a07224dfc17725d9269e0eb945e931f1b64a2f484f8db23fd241bca17143220dc4f3884f07ca27d4505898f13a626fc0d689a693a7285c1fb914508061eb488785c31422281c5a7907313ba35841e989d2941716541c7885123fd20de50c8a0b13ea0fd48678836ad670fa4b104837942e277441b898f2d631654b57c3952cf3462c8ff4a0b942e0f8487a911f0f4e1eb409590c3221e43a499e91ff0b8628443548a0b0af6281c8608fff2af241d44df86ef0de659e2b56d0e902d60bfc354835ead5708e494e8294934f58844d356a9a45a1792b53c2df06a20b72b52c7af21e95a160318268a11f0f941fe908f2d05213e4f383df142e213c20149cb853e0b72427c7a70f5a430c88790e923fe1aa42c98a0720ea213c1c689ca9abb16543fb9684969f0cac5a7883713cd2d3e50b8a01070e213c428c8070f5e4532427c5c91422170c2958a07141641ccabc83e50de6357241bc9dd1402214442788370da2285c5a796a50b9228442e1852b140e282c83995790aa64aeab52c61f142e2144427880710021ebc40f96a3139618b4565840314b641d42988a06ad470e4c2034b4f8da24ea431789cb140e0e4c8c585c2906f269c50c86a92d46173c2e885fb0c02181c50b88370ffa423486190e90dd21bb44fa859f232a1984a6381f302d6282c06581c709c6085c5a7921c906f172450885c30a1e20dc50356a38d52280450c86c90d460dfc1ee83f521ca27d2614c6d918515a8636c830118515a7e04581caad3b1bcc6a649d38a9e28644e98d4aa9ff0e1ca7f49d38a9e274c3318d5507b2085c8948643247a584c338569b81d203c401151b98a2617148dc87faad331bdc1178384ad2f54dc37183cd245e417a964c40925915a5670f8ebb067a3a7a824c5f32091582eb0586f6ad2717f421c50498ab6419482486bcad2302ccb47c63d054d1c2e38586b8806b0cfc01a568d9d2a37b41798e78ad17004400480a6ad13057c0c2538b8d3a0c323b3c3690ecd4e269c5938909115a1e37b85b504215a161c7914883770e3c0dd5683822606b40ff514f8b2e453ab40c40f0046022c244567f8cc2514ab3ec1cb283e051cb3dc1e1041159e693b83830d0a4112978d03b0256074497856778426046c1044707813a16e4210918d0a7e4274244818b081e039c92346bb82be156c34e81850e0e1aeaac6c1852b1a107a6d9cdb30a8d59d61a78fd8ace71284286567180260064093566d801259b2b37d10d038948660e892190b9159b606095e0acd7074496d5669844a089c14953d3a7a6599e84696658ffa1722b31d043049e17fc245540783a2501a992c4930a26198499285c8ac7b58d49eed39b02711e0eb1e8e6a8ecf1d9c3c193dd0b960c32b30d48d05be0922b2fc09700455976421910f0b09596e0e581c700b200f49de5659807e595e2ff824eacab15542a7819ca8b70644a2d56538d460c8a111c357044559469998049291a093c16f85d12c9f030415b564d8a421722b25c009024d129e1fb81e50dc6129ab24c57b0b0611baa00c1e50dc644a492e83cca76b0d44a004f99a76a08420d9c5970b0606cc23742b58ca20ad2780cf991e020cb47d356478ff61e6489883a6a15f0e54857546da8da3f82b22c25505f9590e3248645079959062b786c8ac7f02c406e4e2d9c5a0cdc77c563d9d2209fc743563ba0264852b1cc651056158de0bb87f4a4873ffc07f9242ac6b14b42e452ada562208a8dcc5bf2559145e8dc8516ac67058c0cb56318a9e154c36454218a6a5082b17c533284158b61f09314ac571484ac187fb0b9158a6232841aac4f0b24a3d562586420c8c00985d904d9588e097959f0a6a335a897c3e7225d58860e8944ca2ff45fc0f0941eac3f462c98c561d8c9241c2b0dd05f22d5586604a8022ac2f05e43fa561583ba0f8c0fe56138bf21b42b08d4411219583e3599240ac1b0e1c1fe560b8c5e18ac565560983fe581e2bd85c4ab0740ec0959582ac0b1d5c60c87db0aee13cab01c7fd2186562a419c6c3106545e61ca9178a68f14549a3548f8b1a15820b4c1e702d115762c6855ca6431314a4746538b1e4c82063c653018d44e62cb91388483089412053c584524f1231fc40b0c7d4c460d39310ac03203489255ff893a1952afed46d23fd57ee31a848aabf30d3492bc6a30d91490e09c80cb24ad28462e48fe114213f560838521248617241ee87fb0dee04ac81d86791fa957de9df80410872181c36852438a42172492187faabeb1fdc20155f38c56113424355f1870e4c5aaf7c51f0b9157b635490feabd72f3c20095e98b3e482690487a6abcf182436455e58b862a3aaf1c627235d578616f948d05b142ee2c690baabbf) (ReplayFast.packedGroup 6 0x491c2878539187a44ac2775247a48e5a02b94cc432c524c644ea500981ae58d480481f481f358a46208af32e520f6cb938c3513aa463461d80f901ae373ab94cc432c5227545799727186a064c8c681c91876019c296963527364e62b93d62913aa310c3e788070f5e02acb3acc432c5259d487a8c26ae47064c4e2572182d63082b14c0ab2c522bcab8ac105244d58a6b1496b516da5c54b89c80729eb0fa4a7a5629984e5c4c6218c152c525c545b687fd100e084c84687af22165a8c0b58c1111a95c5662188ef1fc247fc2e48c410b2630d43839714ae27310cb8987fb1fc247fc2e48c410b26064c61a918d2e2b14ac61d571391e223bc8bf8b6d188658a4579812b1fda456460f567595e62754b3a9145223a2db2b3ac8ef042e59d4b88cfc707b640aab3ac9d5183e59d460a9683870e587ab3acc1f07ca27548688fe12c6a310461d963b83265bcab14cc272b6b07741f194e0ab1b531c1fa86e311de079490e90a3a056497485183d08b43168499e554da49e2b9aa5ac39502fa46a289bc597226d51ae1f49616a8bf0e1c84753e7a09a58ea9cbc255071a3c3a409c1d1020a204a9a7c1d121dd4a5e0e890bf210a07ea8f1c555269d45d680491c287930f241e85107851e4f9a873c6a32ce939fe2d386549cd339fc13f8e68a0df0d4c9cb4ee59eae3b941388f16a0a71284a355049a20e06e27f4c78d1fd1411e2ec8fd7864e0dfa781c0b71fad3a360e88f02905700b4b14481381ae52d2408c09b042d1ee62c785608f1f3b446c1476787e25a0a38bc53f09c91c4603b91e28e070fc4b1b46bd9e22380c1738f348d77165496346b58b2a18a60d395b48c1f4a849b745ef8f1e0dd22e5d09b24b5107685681bc876b0f7c873407d83a2068c8ba407b87660ed48374055899e48d2000d727000239aa01bc5fd2511000601b8e8d1d123a0415f82b90c1601343b0905304a25c4c137832b068a36ac7438e971c323a142f6869d02be0004747868f1d220a441468d771cf206d4014876700aa1c44399807d030a11642ab954c8003013415c860b04a20cac3b0826f099e40d494b93cb2e3611642ab8d77025e1ae40da80010e2e20b201bd7271cd600dc748807b1d123a0415f8dab057217fc829802d0bde0114966971306560d147438e191d2e3a140da855b02be1aec333958c80f700dc03d8d7705724fcc748407bae4e39aa01bce8908263a0415f9727057201ec2328461006e39ac024932d06a236ac6bb8e8f029a03e407984d3003244440ce40379c325c9c735807b08c211942f78e81057e195c01b97111d2e156c6d58d771d1e3a1c0a6833d2e2a12a482a87b91056198c35e40379d120d4c74b8e871d120d142ad803700f6118423285ef1d020afc32b8dab1aee3a3c742814d0e065c54254841e80f73a2474082bf2e4e0ae403d8e6b1b560114823971306560d4474b90491c3101ee740972700f600b415f8e6b1aee0a2cb9482e71cf101ee7448e81057e5c9c15c807b0b96183c7358dab1cf2011414597131d0e35dc74b86b506560cf41988e191d0a0594b91407b84de3a242f78e81057e5c9c15c807b1cd636acb9480451aee5c4c74b945f0c5238644088351083901ee2f78e8105ce5c8440888130f6a1c5c20d84a904de5c9c7358e792e360a2c097807b1aed5c861379720ae530ae47358dab1bda00fcb9457218bde18a2824c0370cc6412235ac5ef005a5c843dc882b0cc61ad2832c03720c91d9e0af8766a0f72f5481a441d8f6a107239dc0550c1e09ec10f441d805a119420e96290aae12a40ce801920f51c2e385873aae5304fc5b35727857a3a02b92c01101e55c8e0e58196ae230ae430492cd2e2236aa38cc7bd0e3201f2b90c66508355c7e1dc8166ae3b1774364571bae2a5c6615c8674ae2f0ae407c40a588b20292b8ac2b92e2203e46d5571386a64caab88ce93057e3a02b87d1bf21e95c363d491e917b659248a74c2b83a230aab85c1d129c15c263b089c4a2c7458c885520183ae035490085c8ac8f075cb23570780be049ab82d2530b6a49dab81d171042d5c0621f851d09e5553eaa784049a8f35246a383691a755bfe06a93dcadfb05e42af56fb889614f424447d38fa61baab7cd4fd0b3e4cd21e2c34707a10f0e1e183c497931f942cf8bc8adef1e9c2035191880e46440db47b3819a1be43d9841eadeb05acb79c6c717a95bbe0b596ee83df05e40f756f18c6a1232b77c6a917a95bb68b99122add70794109820aadd3084ca11515fa2be1432b73c09503915b963638570adc74c9c31b53dda7ba1722b70c0ff21e20842b6fc7fd2db64a4a615c3e918555b7635486ecadb715ec8ff54e5adb216cc2d4853f231a544438381632c66039ca729172adb316cc2d4853f084a5b5e07684e08447182411156298bd658a276ac1e50dc60fdc1e64da3adae3b5413d8da2adaf08b41408da28a2f124c28b84eeadab4fbc37b56d38bf219bab68c5b90842137a81cc33120711a96ae68fd90d4a16dab67c68105f95b360c481c6ad974cc416c80aaad9343549034f438a8644942a24e0b9c163d0c1738f24ad8f0f8c87156c5a7020a62b61c22b04520f42b60c553064d53ce08494f28187030c09356bf9b5604c46bb559d87d20f941f08b80aa0b54147354ed9857e3b62a8bc5cf2a2d541674082bb1b553f2e23d805d08ad))) (q (ReplayFast.packedGroup 6 0x4b1c2bc88f08ff31b8c36f83231e7e5db41eb87f9076a5dc453f8395194e1654b1657718dc61b7c19183b50426329c4f583e11f223e74197910b211a1ff498c47f98dc63cfc64187f90426333cb4189f88ff31b8c64183872eda2a340bb86e319062a340d387f9199d3cfe2da86f10415381e17982e91c0e593c79f576f8f321e922e5c5cb0f3d5db637183d70dc62c8c1f0976b8de23d82bb4c2f305d2383cb278f44ad831554b60576787263d4abb2c3e321c95d8e9f38382aec3081c0a48216aebf16ac2a785a3075a40cc23f84e4aebb4ea42f2575b87a602aabacc54f0b1217c4219804109195d5e14593eaaeab081c10a575388b218daba8c5530a9e18241a986c8aa1b0a4436852cb8a9e1554aad5285a7e61b422a8c6110aa615442fc92caa2a7190c34340438086595221ac5ab0a9e168c94284349cc7439c36840b7807615442aa80b72a19344668d81b51a210afe7b48dcf057e3cd2717c6012c61363e6c792d89bbf0ddc1d78e2a9bbb163c8a9480383a2504a27fc58909fe16da1e0cddd0782377a1bbc80306ee38bc19d8e629bb7336420a8cea878312bc6ed43bf87820efaba7c16503315c1e80385c4a58b079496256fd816e050c27d9706a8030fdca00566d816e59b2763c0391d8d35f62c68d7c8bef1644b7e441f8bee107a82cc2c920b15c7e321911aaadb1644ab650658be64192419c5b9106541c682285d720e14b8e2c892e2aa631b8ca9854df87ea537a2bec5bf0af9514e28a9452a8a30424a28406f8b2201baa31c1e928c554462dc9510ae3b0d440248196883f00e420f57098d2e3d1c2c256e1a606496ab1ed04d04d95486296963ca4eb49d42ce859b2a42470a93ac0d7097649d43e5859f10821baaac0c7270e5a04ac4009608a57b0744a78506fa75e48127fcc03b16cd239e37288e69dcf00ec05d814d01e53b3683797089d8f17dc95e821c9b275c7c3254d8b8b725602579caf31ff23c3c579caf31b1609ec7ac4af384f209dc6c9427f84fe2bcc76f82791dcd09fe7668f0f04fe3c62579c27515e53b0e2e8971c9d333b1c25a8ec29d273a5464ece930d123a42649c3331d31279e22c8456922f328c645891718fe324c4f396b51235324e64583dd194a328c98c88070f5e200440f919b0ffa430c846853715ce19e434b861f0da21aa43748b11232a05ac1f48b8b03ca5b8484a491b87d22e2a48bcb11030b5d2c0c289e70e6f43d437ec7ad221e4c620c2ca7b03ae245c48d8c9317160f8c3f98401193a1fec3fe812b211a4304b0a910b03e606a40d580b102d600bc37e8737030a0e4c95b8bec993b32742e44c9384260f848ab8c932e9b164cafa574ba2d2481a64ec1d70a6e147c295853113ce327464b8c9309363ffc46b80ff07c2504c5c5574981ba01b441857478162043c90d47d58b1a1f526bec1791af95d16b819360ae8707440fe574180023a4a848c38f03762f6c84850d38b2a3104869938eae7f074489e57318b265cc28ddc627237558a6206800f004216e488896292e7b16e42b752e183460744970573b80e204eab9cd33d0b42210c2ba910f271d5cde0b586a922c55cd61099156ae670f7ca845163a2c643a2975d2eb23e55cc69c792950a21168636c85bf09261682b97c6d92c8f0f84b23572d82264b42503c681140d5cae1fc9686ae53086c1075011821204ea719c58d202138b636391249c5738cc7158331066a38b2780ceef1e01306660c92929d330ce474c487b83ba075c43d5727842623aab91c3e32d031d6486056758d522712b2ed65d0f5a43d2b2ed10f0e9a47cc7f088a6acb345a48ff564b8732101ab14c6c7032d57e635490e89df31b1cb914e339c5638cc19783331df156b61489658ab1b05ac0e3548f8b1e42a29e9c5ad0b154e6e9cd962ea6cb40f488d530780920d4412448e9a40e05dc47452f78c1257e2978c3832ca54b5eb2e92d6a5cb069c97252018a6e4802220c43f08824bda961c19d000e592a923c6b3291d479e3cc884ea36b05dc70e519da36a46728c8d365049d437ea198324a1474c9c3684c4385264c1c14e4c41871e453261ac2090b66235a613c1a7184d204e2978812984f01cc2cb838f23cd30560bb919096db12342478425081d2bce1388f5881f303e46214a5fa43a0794a6386e3214503e657980f914be30545b691ab183f0fa40554c15982a309c61a958d183d305607c8a5f15e6481c3fe908d073e45bc60a83d923e6442c620816b0a9e1b1c4e296f306c6162c3688c3d88ea40d261dc38f10a130d662180f914be282c05549d58d8e2712478c1a70602437a07cc0ab01f2310c7f088070f5e59d2477c31b06fd03e6b1489d5188603e45b688ef187614b4b1a87fb11e230f49788af291e33104b93946f186923be07c8b6d18825c9c61a918d15e605ac47795ad184d23be07c8b6d18825c9c61a8af303a2310c8c6818b032205ac2dc84212c52275447888ef2d0217249e987fb019604ac9238539187a58ac9618679035a531c60f5681ac52275429b8c42ab5b58a44ea84efa17e56b43a240f9988658a44ea8c4115e603e461381d709de30ec8bad1752c6913beb938c35231a05ac8ef972881f302ac621962913aa31045799727186a153c47888ef03ca03e40b581910316402461d84210b725ca43fd87fd100e40ec84687af03ea07c406596e10b3a) (q (ReplayFast.packedGroup 6 0xfb45b9400f80424a9c0078c4711ee23ec53286e307ae3e5479f81d70dbe1b8463185951c86066c630817921de45ec70f86a90e924234a8e90750fca1ff494e8c5b0abe16142308e609c87003c0108c6314ca3e542e58f3f03ae42ea007cf950b963cfc0eb8021001e2a5c1d08a950dc216c48f687fd0b92170c28785370a562a3c4c596c915210e862c690a8801f3e542e58f3f03ae008489e800f0e921d3c3f2884504663bc43698ce910664cfc66f400f80423e5479f85cb0dc60f5c953817707421b7c37085a703ae003c2f28e43191a4d4c10a951d07f252ce1308382a6a7075c89e8745025616d492992c1174d390e7ca8ef11e7d003e4ac800f0b2a42a44aa43a1845608a448695651c86387c72983a1042a0fe472e52a79e7e4a9c18086e30dbe0d9419183d70de23e461f58f90a54f3e542e58f3f03ae00845328c632146318485dd1ed26a5428e0cf917a9ff7060c0bb8a948b8f59dc2e34fc1a386198406b92a69e7f00843718c511f2a172c0108f3f0dc607442d886ef196250b465791ed0ffa170c2e48ca90a1e147c4e88cac9e7f3cfc01086e319613cfe2e580210dbe1b8437186d30b5a24a44968b911e7e3f0410989ed0a6e17243fe90c30dd21bac35486b30cc232bc6558833214617927e0c5cb1f2a008437186d30b4e2a040bb88e9240e42ec35487ff195e2f6c9bd86bb250231da7cac0211f2a2b4ca598a2915f21b8c58b8891111a0f5c37786f11f820dfc584830107123e327e0c6e307ae1b7c37085ad06463feca4f9779070648242c58013001607248098213014e11f42f2847b2c5a3f027cac021296628a457c88910dc62c5c44683d70b961b7c370929d0da21aa437786f1165a43a4421910f0b862c940508f95293e07227cac37f16120c047ca8f970d1a1722a8ec6e307ae008437085b5042a086c1fc837f04223fec0a0964f00165984b6554b38042547437183d70b962c5c5968595112222340d886df0dc21b4c2d395fd29661aa459586d122224dec94e90431ddd5e0655990c7159d5da629895b8acbb03bc273551d80422be2978c17d165525860ee951c8b97172c0108b2e8b975e2c2e5965d00421b7c37086e30b6a16b42d383d7196625744b081d70de2082c1098a0519da14dc2e487fd211a07c48d891c302d633ac670912310665e042f2901325e21b8c659837f2ed1172e2e5802117515e462c985311d19172e37880210da659743718cb30b96323cbbc978baf1659740108ced0dc64d4c846916f19655e361f59146af17008454c45cb87da172c8a35779aef24822bbac1091c055da61f58c8ead935444b68912501de48f29cdd39b0f9d59760108c648dfb1bf420150e38d16217e87186ea80431b8c01083d710be23ccb2e83fb1ec1597637188f30dde1b842da85ad0de23ee410897691e5a017c9ba48fd871e5b22479c3e107ca311239cd647240d057e0af802f0e724e2a42fc6e300425dd41ee978b0b4e550cbc6885f11e6003cb2e88fcaf1b0084371978d2f1f0fa41f08b70af1b0f741c1978b0b6a494c108821b023e051436f86e10b5a404c9f385e5208a41d430495baaf171b8c1eb86df0b6a16b4904837f07065de43fc81c91ff6404c109821100161bbcbc594c520895e2ea0c86df0dc251042d690130b16018c0538457253a13e4bc4cf671eca5e1e3468f6aaeeb1bc43719774aed7404cb1e40218dc60f5c010976aaf070cf47ce57819f3a0ce41978efb1f22089430492f12832404c2f250bda21642f44275777a2aa07122b7c6f12411008637183d70b6a15bcbbb802124a60fa41f08a3f1faf0e5474f4021aeee15bc1ee86e307ae1b7c37085b51fae5e04108954307060dfc1308ffb293e0084565929d043658b40a486ef1f81578630b84569faf5ddc1ee86e307ae1b847eb97831ff6006400582151fe6086c15b81412cc25784998978587c22b92bc1c56f2eff0f741bf4fd787d23f5cbbf5781aeee0852bbfc3dd0ade1b8c1eb86df06fe527c7244fd7aeee15bc1ee86e307ae1b7c37085b502ee5dfc108821b2c9e05047eb96612bc24cc41f08a58aeff1b8cbbec3e1147d5dde37186df07ba15bcbbb87f92a860f5c37085b50b5a5064bbc858b07060dfc0e482130422404c7fd85e52c5a5dec2fd86ef2ce213e47e0577b8da256b41bb57798dc61b7c3fc85ad0706072410b901301364faabbbc3dd0ade482636f86e3038e1fe6a4f837e8adf0f843fc400f8042003c20681970add462e36193a89213482420347f987ca1b8c1ee83e917021b8c1eb87f9121229c41ca8c812316481a484c6e3120a242436f83230dc216d436985a70416084c64089e3216e31fc9e99777224606443688f01253a595abbbc90512121aa436186e90bca210c226910f0f9e31e28f6c6d30b4e423486181f123da1ba2b20d0430c1259023fcc6f10dc61fe4bb6977587ae3d82bb6c3e907c22e72babcf1105e63daa3fcc6e307ae1b7c37085b51e7e1fe41fc82112c9e5d5c10d814128325dccbb696611faf002c7eb576d8dbe1b84371976caee70b6499880f8aedb550c1c1837f04c2527c2f2962d05be0afc07c57578dc61b843fc83f90b6a0844b27954307ae1b7cbb9838306fe09847fd949f00421794b1681c92eae5db2bb9c5ad07065dc602f901304d15db616d932f01f158b6302860106ed1fe637887f891e3) (ReplayFast.packedGroup 6 0x25ae90388070f5e322c4b4d28718951ce639c8bb7235a337239cccdd0e72325c61b8b3c8e732cf4aa68cbf07f2340c36c8d010e72587c41b9647240e170c551973519e11ce6aa68cbf07f2340c36c896b12d230246338739154645fcbdd88368e731ce468057bb9a021b64b2393189813553465f8d01072a0e4c5518c092e4e1cdc41b554d9a02079437183f72a9a2a8cb5a9171167a337441b8c37192e531c2dd934d249e14dc6a8554d967a34042ca8cdd23fe30dc4038c970f5e3f1c6339287872a101a3d9c3f70dc607942c4954d22e1068620387ab0e5a1ea45ed8073250e453c0db813d24fe18940d081a502ea1eca7f4c38707be4c548a4857b0af23fa43d24c37986e32fc1ef97c2986f340461b8c67070e5ef4b0f8836986f46b45db81e51a021b8c1fb91291a0616ecbdd88372e8a14dc07f934d249e5bfc61b8d64af87340468197bb2f831bf441b57bd9a065eee68091ad176e5eec6338b3d2f7a481c5518213228a32fcbdfc6d920715ef659e8387235a2edc3ff880717b61ebc35d960d22922a8c1ee96eb197d5eee68091ad176e25ac4b4917f14162a8abdcc7af188130de1e98c36ae1b027490951ad9a020fa4b858b3c82bf075c42790e922164c6c8d6815ea5e3575450b528780e65c3420351bba70a4a1a27fc59700ee46ea061c0610b1216dc27f80c291ab4cc416c88d49ff73fec9788a28af6f5edc1ca838714a15ede5f4838b14a55ed625983c0af674d6c24d80faaf6316a41e740fb800e004407d57af8b4a16a406457ad862a416abd5c17718e15ea62928c18aaa33d4c724832f1e99178e2f18023063a1a9a9e1d6550b153f4e009800703393e6e0c1817715113cde2938415097936ae73595511b553b660628208857b3e6c7d483311fa50aee15d82bd05823b6215ecdb5057a370a771cf371dc538a671493c31c8e0ccc7a553c386720cb47224e299dbe4f0c71453c983464f2279bcf75057a3cda728c0091ca148460e1803d032d39deb1985b69cd30774908925a849300fc124427584ea39a473d427584ea3a9c1388e7684eb09d413c8e6eaf4f0414a0357a58346165460c57a38a6e4b62bd0c53725ba3f72133c26706f95e7e89994c7061e099e30c8266af3b0e0cb4ad705045e083ab33c5370d31445e80993ea9fcf126c7f34e719ce2599c88b90772405599eb338e719d3e3a6c1968331065e3aec73882231c3d099e1bf82669d3b39d4752832d1d39599ebcd9695205e002cb33579b8092527c2e9824eaf33075c61457818b724442b65c1c90296071a7fac16b16a3067c885488391062d7c5aa8ab316a63fd451b86d916ae40e45a8968116b658ec5ae91691fc15a0699e90898a564aca81cc3df228e5dbcb064ff59aba2d5a441c1f7110642240d690391fea2fe460294b19fda04ac3d290f49feb07447fa875924b604ac3fd875321860fb40e8933d0b864b6c8748bff17fa4e1c601508997de2f9cada8be8a0732b4456983ed2d012f761f68fed0ea61e6c42782ff218642240b58bdc9feb2fcc1f390891fda05ac09592db0ff62fdc2e496f30a562fd25eed4b121d1220e4418bdf17ba2f843acd25b07da1d62441c8832f325e02441cbef2f025e645f38be90db23bc41f196cb223e220c3cc857b03523fd481c95fcaf035e045685799ad76431c5f95797886e2712bcad05f1ba94b0eb3892c28fa714bc33087d282ab16cc2d480ed0a76047c270804102a948ae295922aaf2746543754ee9a9e2100cb7f81cf1dd118ee36b863b0dd5581e892918d24731aa40b587509dd303fc91c47278e4e1cb409588012c0e07e26eac6e307a10aee7748f3d05763752bc6c52f01ae19843e991c2af174f9c1c057798a6a1a5aa83d50707f955ae0cd974f06b53baeace8eeb07d60fc45c84eebaad62e0a76ec2b128c60aca6ebd7791bae3d441968eea9baf0cec1988edc9b9b37341988dd6aef33d7c76f83351e955b2e0ee83e30fe61002b64d70f23e549fe2cb91e917b649fc23552c587ee4b12b3bc05909f6051cb205667869a51ca7a7c36d06d23d3ab20c0c1024d347e2958a329a3b347c2598d1cac5b1a0451751b58b7245aa782c5b91e093a661ca91b49b633a646d8551dacce07d23e9c59d0b3e1f4c25d54d98f320eaa441c1d725264a5c3a9832f11054d4eb6d81faa4df05ac3fa520983ae53648744f9596ce001c9b34f918752032c4e545ef87120c042f74f3f800e49ba2f7c3eb04aa17ba4fac7992f191fe61f790bc8b970fac427456f8a56396c99e4021ab1627d441c400f9e7e1b7c37183d70ade1bc4007836506020c8c7c8400f8de215bc00786e307ae3e542e58f3f03ae008436f86e10b5a58449a994190b164824bbc87f90706084c0e4861b2ef62b2c35486c321d2210c887874d236233a498c8836a6a71b4c64687d5191616c48f687fd0b92170c28785370a5632144f296c9190d3f062c995fc9cc3088cb20456f8042003c37183d71f2a172c79f8c630ade39846238c6303ae1bc47e08b7324b60fb496d875323da31827e0cc630b6a16c436985ad0b4e084c10889db0b1614dc7e085c918ba1ff484690c303e61bac065865709ce139423992a789f21512730c0211e7e1b8c1eb800f0ade1b7c2da86f12ef21fe410982110392276c07f80670a6e390e96e85c88adf390c2b78c469c8716d4378820b1d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4459583e5123a5f025aed0d10b9124765888b2b07ca5ad45628b5d123a2b6a5aecb1116ba2c0404d8c230b262cd429f863520ea5bc480a81c906ae0a62611cb1116d30f94afa4b5d870e534c98b908f0f4a04ac2c98b432a8e54e459a4935958a084c855491983ee42fc10b958c885b1a5c565842c918b2314014873912322e646578b5d19ea31fc1fc85c91002207c403919b0f5e1ff48468935126606c45b4837f106e3ba461186fd2c3e340c1958cb704de08e41cd87950ebe44fc07f8139212a00c483b83471a723bf483a92a70b1544fe1fc922f2032398e04a8cc5831e072265bc83717ee32dc09d909504fa0d1c1a58ee0996f03fc08482f50422331434b85a92486189c65b4d0387f20dfc00786f70cf21a5c30f86d1205e41dc7f980ff212933d62e488070f5e312e1f2840296d324d4499917f2e4e084c62a8bf707263a1a5aec5370a62147c41b8cb72286331248cc1d11a0232ba463c11325312316014873919ea23148ac88c7215648746ac8213063220dc48bd4c70cf203fc29b931927ba201c40080cb2336207c84a8695033a4b0c32b804b09f6138a463d441178a531c1fa837f07060c6418d8619142e274c10b809b039239449c8819d0092012c46387fd0b8617245d7850f21b5231e0b588c7211a430c8ca95890dd62da432b913f05560b72462cb5d1896245cb5a8919118a231c1f284030f5a443c2e185c9175e147c04e8d031779312e4a88955174a45fc1fb883715ce5d1429b867901fe17249ee8807100203548cd881f015604ec34b83d300ce187c9628e6303912f8e1f2891d84aa0e348b291b69233247448c917f17152d768d68b5d17c6245e41b8bed122e1bf25f6ce4d106d2f8eb938b8b16f60f94b0687ad221e170c2e48baf0a3e47645de4b5d96ba4514b5a83f722525c0c41b867901fe4c643fd877b17da312c5f183e52c892d765c58b7b23522d728d6cba519d64514b5a83f72e0620dc89480ff0a6e19e42e487fd100e20048cd881f02761a5c033861f039248e436851a987ca0e1cb06825522cb1e943d6878d221e463c8ff4bed97da587a776c38d1dd92fb61c9838717d939361f286fc99eb00a467a87389a134ac43d64cfb82d6072267accf522b233d44288e4c986f07443f981f7194a30dc8db812b181a1fec2e493190b86147c41b8cfb23b23422726c95112aa322c8fd812b0ff617242e185370a3e335441b8ce3013a340e90995790c2218bc341958699eb33d40e881f7298e0fd41bf83830632186450b821713a6026c0e4816b033a012468181f103a21d14846812b0ffa47fc2bd94ce9a0742fc84687fd0b860a7431a8cd493a709a49f5800713a534061f494e099eb33d44288c6099eb33d41f8891699eb07443f9840303a2322c9118755025643743fd91ff0b92170c2bc85370a3e3354500883719c647646014c9780c204b24b5c25d0eee5a3a439d08d218607cc37580cb28ed00a60148873163e2cac518859523fe201c3d7896b1f8e4a1c580496b94622cac2ca91ff100e1ebca6d8ac490e725ac43980290e72325c67a8595195e33348ff8801103e201c8cd87af0ffa42343fd903b07f2101c1cc8bf71a0220dc10d853724a6083c0e780ff22ca07c2680c3f907060984917837f062624cc49a8d012462340c662853b023e564c34195b32575340e28f86812b461a5c611861f299934061fc89351266494cb82820f240a19e407f811f2db2331465b8cb5249133d6439859512d632bc8ff87fb025653445cc4c9790e625ac657819b18aa0f5c0bb83951cad25ae439802912d642ac90e8fc7043603fc0a2811f0292066c64b9207100e1ebc7e396b12b52364420381b51c9933764038cbf8f5e4a1a64bd2070ffa42343fd903b18c2338cae9913c92d700a48ac8873240e1fec3fe8807025642343d7896b29a24a1c5bd496b98c25cfc5d2487380521ce44398a89152a2abc4b581e5215648741f9821b01fe047c0a48aa914be1a7c0cd8a6b153e147c3fd87fd100e393481d90c30f5e4f1c203859b067a1ba24b5ca95149221461f4970a80531ce4428896b005231fc5058cae80531ce40148b11240e200440f88070f5e1fec0958c8b12322474a688b8b03ca1b8c1fb8f99080e0e645f69129197e325c033829a997f19e465f4c979622481c64587fb025653445c58c971fd645c40a28d891b1a0f4c92e4c97906e5d1407f97a0830f039c8e24029941600a40c383f703ca1b8c7cc8c97240e200440f91290cf2337441b97450a6e03fca0686972f4202ac30f806719e308e414c4cdda25225544a881e519ba024404f9205028a05440a58ff326e24da424f80c92bee0aa4327901f09c6173c3384cdd8cf225544a8829b197f187c36786310c6a50c495d8cf50d2d325e6018c67872247aa604c2f901fe45c20c3ca0b19d500a60d385950656302444c889d16562b148ff838f07ce51743fd91a9037e1d6c095802903b2076caa3818700a6489261bcbc51fda33aa604d2070ff604ac8fd8a0b17492edea78859f2b112cf626782e292d729ec54a896b07ca1bf420188370f5a443c54f496b94622a5452483e72e152146428859512d62c04588838b2cf22caa4b5c85112d6481c3ff8bdb0d76282c6304aa3a6be1fea428c739146229ec5358a952d760e1c524961f106e214454fc5c90b86147c54f91431551) (q (ReplayFast.packedGroup 6 0x854a358179025e59e49038d7d0ffa201c846900f21861ebc8f985f70be645645ce91952b12101c0f881f516ca0e640ea803316aa037411c871f1cd608dc11a5679a2b254e2b23d0f911ce5d72aefc52b0d2d2f062958694895f12bc5e095df178e591c5254741871e1d040dd485f8cc2217ab23c591284a05e45be86612c8e07c40fa9195039e036c3758b6b10861a7c3a181bb1719591e0bc85910e9242345ed87e50f4e06ecab6865308062e343548bb107ba41d4bcf55df978212bca3595a9ab522ac2ae9c3e921c3423487055a987d244bcb108a7d0af60fd4867942514d956363549112aa9b19843494bc1895e2f04a9c8a3f28762932a9cd539211a1e9c87a8b9aaa7347cc5cd4bc1a8d62ac41f4840322ee234e99e8a8a895f16348ff87fb0ffa1ffc403903b211a403c5ed87af2a9a536c469956d0bee05e425786a9082a144cab38bb30d0241d49488b610b060e648a548d38a5654e2257c58d23fe1ffc5ed87fd2186403c846956d0bee05e43548413082a06ec46991952ace12bc37548d397822ecc5c788d111a614f42258487298e239c31792baaacf46540fa84b52e0d54e62c691ff0ffa423452686612a72555686187c70cc2444c2ad8e0caa9b16348ff88070f5e43d42c691ff0ffa42344288a3f173a14ac0bc86612a734654b8352b5a56a048c0115521909e5ab4885491b87ca246aa83c0d72a0d53ce12c825b246d538e34081092e015386b63933ca9a7046c03254d183ae5ccaa67c3f72e8918ce1fa94c701360dfc18d92bb0c66484a912d225267931b690387fb20764d24b588c6c9a9f05c491b46b983ae1b641ef914920721e943d3878d0f32430c42783a921d21bac184863d0cba1ae441485cd0d9a096c1bd4c7f8d02148c084869509e204e432b8d4e830b31fc0c28ca290431a5440d881d2076430c41084f09d9354ec76454cda1ea333244ed08d0f3622720d0c535034151760d196b285870bac161543ba67a4c7eb528844a603128432a52b1813a50ea953c61f2e1949d62c98e8ca47303fca90481387e2204a912c8390d0215f28e2c0d72a4146b6330852f24e945962d885b30795441e861908d2df1423e29586611a713ba65578ef118e539a618893689c23075ca7e4d3985ea1a52692c1091c2132de0eb8020986f10fca794c23853e51da5f6c6d92e0d2a7e1ef830117ba0ffa3acc5372bbd0c1e117821082bf0274a7140298052057c3ac83070e6620dc39b8a9e97bb5dbc1d3473387f2550ca0c8732977b51045d7d41922fd2a7e4aa895119d60fe4399883726321ff484690c3221643a40b586a911c71b440e4910707051cce1fc8213240a023c0e54307805206143ac815f060e0f7c7f48bed00521d640af87390426238c3994735a23e1e641d387350751238e10994192e4e45fc0e585d50bb6089c11288e3123a09d2399c39f07ae1ccc757849b0a76047caaa4a6b8de63ae2399d5a91a1243d2183c1850362075c4a7895314d620dc98c87fb0ffa1dec3cc908d218633ac0f981f10db21bac06980cd0cba196436c83eb109e451c18483072d121ccc2e686f90cfe096c08182fc8b33166436e9237035e111c3f64a6b830a075c67586d912aa25448bf972718c217bc60149a781aa54224c7c9cb07511d6639c802902be1d644c781b1134e2f141f086d906ca075c2de911f118a1e648ff85c92632170c42785750a1e147c41b8baf05fe1e8c5de8381092255e49ad91d90d0a09a24d3c15f0eb200a4ada898f99d62e941b283ef036223148ff85c90b8615ec29b8cd5252e20dc4bbc16b23f91d66014815f0362075c1cf81850eb20ae41ec897707be3fa44c789a7178a100c36c91772b11269e0c283df17ba30da4c7d4e116f525de5d28ceb24b61b6498095888eb306144bb832b131e0f7c3ac8bc52f821b640eb911f0f320ea4427812f0e6b075c87a82a32a121e9c846910b005e1cd4b4447598eb206124c7c18512ee0cac0eb839f174a33acab3925b035a1b643a9812b252e39a4846879b0ff607cc42785c9005e02ccb4485370e6925de4bb8fe90eb22dea4bbcba518c2431c67549758b4e16c4270496b8a76138a46acee511a924d64ba897722fd247604e931e83b750bc1af415f8052076c0af9207100e1ebc3fe90c3211a1fec3cc812b1de2075c96090f5174a318467581f30db21bacac586570156032c36c83f903ae50bc1bf42f787460bdc17f82530709057e1b28a9507c243d43d287a70f324234861815f155d245e1f788c58ff61ff43cc908d113b430c0af482d81fe40620edc7390052061444e92070ffa430c84687fb0f321ffc0d3859503b60cac0eb85bd07d623f44a7895319d61b64885931b0dd2562c375884f075205d40b685ed0cb20c2415186b9105220b42e686f90e42183412d86cd00a2112406e826d0b0e04bc10d8d24913b075c54a83eb21ea1bf43d687f3106e443c54f8a489133263cbb790f483b7076c7788d5d18c1076e5358fe9152907661f589a6830b061464540298e7200a44628b1f165624740ec88370a6e076c562921d1f8e356418c891683b707dc1f48105042e56048e7813a83b32c7c48e8935163e2474595889d11320fa45a594c707ea45641bf867907060c64129861913a6100c04d81c90f4a1e9c3f9819d0ef6430c2cf81d903b6009417e82f72b121bac086896a923b) (ReplayFast.packedGroup 6 0x430c40f867d030629b410f8a5d0e4b198c38dc6930dff57b4376467da18642341fb91950ea256243598a5d14da087e1e98f60822b15cc2c88179022a069490387fd0ffe42345ed91f30376320c6be92070ffa403c2fb85f3082605e42c887ff17b606ec84691f31206241c86187fb207604bc355919522f607d437595890b3a075406580330cae198432c8c7b01ba138c38f853b0a7e202c63e8c790cfa50a20d2c7e92d92320208ac1790b2215cc89486790e92481c6be87ff10021aa45ed881f037604540d28c9b21fe577a0d2c115240e1ff480785f7082605e42c887ff17b606ec400881f225219e41fb91711fd6047c0a081491942569427141159afa481c3fe900f0bee17cc0bc85910ffe2f6c0dd8801103e47a4861908d0ff640ec3bd91290cf20e7c0fb812f232a45ec0fa95890dd616740ea80330cc2037438f871b0dfe1edc3ba872508363f94b47942910ca44e40dc86270c42069410f811505f1219623286968e9305e42c8857310ce219489483f70dc615cc3a4493d8d52207c431d0ff0d251fa62c8817921211d262c894250cf207940bc855722e23fac07f811f241605040a28149283224f44318c4d193e1d240f891950b3a1fa432b8663183a0f4c17193b51c911fa637588211072210c420851b20761fa440f8c9509ea17dc8c186928e931644a128863189a5b0c3a4908d0fca1e9cab685f7080e1aa420983992afa138c5f78643253a0a6a431c1790b2206ec431873f0cae403c27184130bed24f664c85bb249e0f946a6486582f216442b9886510cf42446534865a25219e40bc866110ca46540fa86eb108621043f4881f0bee12c434a48658e921d2c3f2881f2ada57b4aa6486382f216440dd873f0c83423486197928ae70fe42b98641127a29a462c858d23fe201c3d797030b1a47fc40387af21ea32ec0c081730b1a50948ff8801103e1ff4861908d0ff640ec431886514c6219c07f811f150e147c34093c709e6166c24b8495088a111cad786e890cf0fe41c1972b042219e430c81cf0b5e078c0f98ff70196219c826826890cf08444339543245e4064b6c823f150614c4a06869514b2332632b82dc997b189c34b4cbb8b1a47fc3fe90c3201e42341fc81f10abe46540fa81cf082652e43754c5987f215cc3208ab1151630be1bf82ff17f70f8487a976f109d2d3eb87910a94d32a945538a850b1a5cbc8ff493d8c8215cc49e858d23fe201c3d787fd0a5629a4aaa970294d316348ff87fd201e4234885855f2ace2a3249ec6410ae6234e5588a8b263e234a320c57307f2550c2ab8fc703ca45c47f5912914be344c07f8141023e046c08b81490cf2060ca0c953114d229b453783190636147c011967f1eca20845338b4f0cae422a2b9c55702f219046898cbd0ae624f249fd28718b115cead492070ffa42348f988070f5e15ccb258bfa8ae70fe449f92070ffa403c2fb8801103e35f43549543245e41d465d85311992169c2d4857324ee08449188679029230bc34b4cc98a6224fc90387fd201e17dc2098801103e42343fd903b1a32332434094290d2a1674248865724f207baad4d2070ffa403c2fb8413218642340bc83f9232a45ec0fa86eb039e52e6065865724a60844a29c14909c524f6b6481790b220fe4aa1893d199e509462b838306fe0c44189945303e207d40e780cb24a6084408f811b028a045c0a48cc700461a04b2e823f2b520a74a5c86350b464f9ab2ec22f17f20e647ae55a9847e56eaa5cc6e1093a49dc32184e4a8a70fe466783832a861d143a4874b211a40ec3f2881f0f4e55b42fb84070d52104c1cc8bf9245e098483a8cb928a6169c2d4857324ee08440a0811f02921a1c32184e2a8a724f468c8cc70d02146c21f940d0d2a13b461286570922597268cc11f0a76126cb6b901889ff146c27f4cbd87f244c40bc8d19240e1fec3fe903b211a47cc0f881cf0b3a084407f811f278e32f268ccd0519820f8485e4d1387f2550c7e381e50dc645c47f5912914be066c0a0811f0236045c0a494192a620c640118d191a263474343901f0c86422e16e804d09c5347630c83829a2716ec927464182f2155c25485bb082212a40bc859107f2550c2ab8641240e35f429587fd10021aa4404908d103e47ccab3893f29721b4430f908b2c151906b64817907f2333c33084af2e56084433c81cf21de07c4354874b103e43fcaa644af81fe047ca298cc6882312a41fc95431f8e079437191711fd644a452f819b0822050408d8145022e052492785551a26347401194650c865b4cbac8247009d08d625782350c8256a45258a3d2e1716345b455a990a2216e8978a7c8c8312bc11a8641149a292c2c691ff284a201c4008a3b0f5e207c42d90f5147d216e42e885b07ea531c89986790c325e7cb2386830c9e291c87695a307a628e2320d5a910a21902b81d0f5151919060e88549156221dc43a8a8b07c61b64b7c81730302438498d94ed21ea200c3d280b1021a1e648e080050752190438056f987c6074487081f0ab5356a4b63c58d2d5b5c4c8ff4235a8d608d40bc859116ca481c3fd87fd0ffe40ec846900f21862f6c2fb81bb08262e3c5c3919503e207d4375859d0196195c271853f0a765a965c28b892cf31a04a144b6582f216448488b8c846b08540bc8557046a066c70c4237978e50945be42358656))) (q (ReplayFast.packedGroup 6 0x5a8c5c683dd16be531c83a837f070618cc30c86a327061b22067c115019e2394097878503a22484530976d199e25e44be94ed289a100ca0995091a1615ec2c181a903561e943d387a901fe042c3bd8799211a47a4885816b03024adc0e381c923fa0974607806702a233f438f862708da105468280dd2b260a8433c86f305ed29860e885c1025e1524528816b02e6060495b81c923fa019c1f494ed100658842019509021604342bd85830f4a1e9c3d490c323d218ec110893b126e2fe465c825d0c4e11b438f855b082a295e9b580dc84431e640e885490db253848e0822108164a92528c1d112cb574c0f8492183a2240cace8c81123e248c6538cb710065884a8494e12df2042c08681a90302486a472d72728321ccc8bf97350baa176c113892111ca259431b838d04aa189c7944785865604bc51c88c9119a2e6c5e390f503ae0f8401086d921ca1e943d3950910be1e64846884f0752442c15181730302037438f878527160d942244a39ae4e084ca0c917f2e6a17542ed8227044a239431b8274819f04bc8ac9443019e074448183e9282654242018921123e248c4928ca72c4203fc089810b021a1e9c3d487ab2ba615ec2c181a9193e430c8f4881f03e205ac0c081c7256e07248fe825d17de019c0478151192a1c7c9b7862708de19e423684b10e4a0372067d6b522b22e341f28bc718961e9c86180cf0d521b3c3768bc70cc62dac1e98a391ece19ee3448f6a819f5ad4067423184aa3c8a067c6d10c3e45645c68c4b0f56207c3d390c3211a1eb41f28bc7119a232451c82310e4a198cac491070d0219fc33d86ed0d32167c36a919517722efc357850f2a1205ac0b981812496564c0679237087a072407f81af04b2019c02b4231919a23241958b6b07a63d4c7b68f6b071a1abc355867f0cf62d7c40782390eca08c47704a398f56207c3d390c3178e19e437987251ec20f4c5b549af870e2a7a481c3e7035a513231fcbc717365efc5be42a785fe4782120cb8d16de2e3c0d9c18326ad0696a6b8694822b04540d281b3054e18fc2c691ff0ff604ac4818c2b0b1a47fc40387af0ffa430c846885d149a43d4a128bb7147e28ec51c83f5061e5e7c34f83d30482073c8d08358920721444c1463f9322447452542a7854e16348ff87fb100e04ac3d7863f1856312c51e4775ac161b4231fc9871fda260a153c85b149506ce0d28115043606cc31f836507f25c1492990ab041e19e40e780ff2f3a0e0c13782530b1a47fc40387af0ffa430c84687fb0b7a101c8d8839b0f261dd487a81f30ef6152454689890c7653c417c80cd054d18fe0d9821b0b1a47fc40387af1206079437183f722524d847cc867901fe16348ff8801103e201c8cd87af080e312c4c38a7f0a6e5bfca12813b0d2e295c53080670506187c6788a508367086c0d983f921562a2c1f08e8a881346c48df960c836729f40d98a8b07be075c4c8887504361524a6884031562033406b87a70db2439486186eb0d5e1aac32c84090de634a474a87310d0217ce24c863e88130f7c74541b394fa086c1fb83e51d15069608a8a63034a05e410d8a69240e35f497787fd0ffe1aa4846900f218647a45ed91f30bee10242f989af173a26d445a86ab232a1bac32c85372c3e07c40fa839903a607540198b5520ea2e4c9cd91370206572c0d949afa98e19e49038801103e1ff4861908d1afa1aa497781790b2207c48ca81cf135e14dc88049af93865094ac489b10d3e26ba534ca6928d654e2534c59128d6531c1fa88cb138208dc46791332f3e1864b23868302522efc0848dec94c706940bc85910436155c53192071afa4bbc3fe87ff100e1aa484690c317b61ebc0dd88b311622e3c4d99425176e100cb0f81f116de2d8c1ee8399039e2d4c53491f3170129a611c90750dc655f41e983cd1c3e0aac9ce925f253a5b12531d46b16c9297689b85350365069610d8907034a0fe4b829253041e42042d7820d14b3140c2c5420d824e017c1c141a582f216440d292071afa1ff43ff88070d5242345ed919b23e645ec0dd81cf13c61bf4b0f83dd073208345f380ff2c5e41d463c49f382124f1a483c21b22891c3e28f89f28c1b32d465c8cb50a36331a2b9c5dd0d0d08d63158686822b08d42b981150c1a16348ff88070f5e1c3c481cc4b10c343d4538480b87be5482387c58d23fe200440f88070f5e1ff438781830f2e19f61fb86e303ca3e6489486792d86312c4308a61080e202c33e83d3258a3b5418b82ab2d562944432852b0a62147c53b8a75228629e2432c697050609e46c18e7d02a23cba405d5a3281a441c53c853114ee047c7ff8a748e1f44a433c858d23fe201c3d7870f0f2f312c53f470fa16616348ff87fd201e157c2f98801103e201c3d790c3211a04bc9ab919503ea07c4ac486eb0066075433080dd0e3e1e5c3db841b1fca312c20386970c4e0e6a33ecc4b14ad183611a81150ae619f45588a7d151621dc43a812f10ce11244324559823e5652224c18102e60f7c65b86d903ae152462594d121ca1e943d685590d561abc3cc83a9054a0a8c06e871f04ba202c02881af04b2183436684490cfe09b43878d3f0de6350a433c6d907be217a432ca7d15161fa61ef90e1221519f633e82348e930f94625954110bd19f608a857314fa0f941fb8ab1225219e462587a70f56) (q (ReplayFast.packedGroup 6 0x1b2c9628dd507b60a7c1628789189a329c0c194250d66163c3a88c950f4e5a8c5f7863505291e261f28c4b0f0b0bec3bf87aa8d9757342c585032ce2437a31cc9c113be505c4f44625871a0e1c5f24409999e31d465381d707be10222a5cf531ec20db478843c593ee277cbdf89e880af02bc08a8057042e0f148ac81c702d629445a78b9a878b015c10b83c507f656747454449a3aa39e21e2c3c5088727a488e8b8c878b0f1450d911d178d0f1610b912f1382312c3d3908d21862edc5b583d31d11015e02b834387f20c361c1822d05fb0a1c93b972b0b5a5dc2143c3f90c3208bc134821100c6095e2d7858a845b0fe41c194412832098411692770dc256cc565422da882506489f83f906fe0c4c1c19159045a1b141a49077257653146a593e6845b0dfc4719075068e41046a5858a80af0cac1a1805713d2320448f8923194e075c87a83e10db243944d395090f4a1e9c3d486a90d56307406980cd0f324234861876f0da20e9ca90910b0c3e08b411c816b02e62fbc0e4830d00ce1e1c12b828680af0d0c02b82fd07be100c3d287a70f324234861910b02d607249f483c5221605ac0e483df21ca202c42786a909d20bfc3688d470fc65b8a17ecbf90f120e346a491d480af0bf41a184492832110c1ef94d10806034c06680d70f4a1e9c3d487ab0f5a1ebc3cc908d21861cb4885816b02e60724a6280670f0a25ec4bc897d1a0a33f42c7853500ae04ec07f81091a16126c3e2850d0c3e189431084510da243e43548639246e1b2c36d83090a951e161ef90e510161aa4a86444385fa0d0c2248557127624dc66783e518961e9c3d687af211a430cbc68bb71982110c35487510dda1ba40b581730302195c32e86590b3e1b4c36a81c9038e5314a8486f700ce57dc1038cb901960334271959b0b1e14d402b85450b4a48dc31087c48887309411c8ccf2f1a330449c94190da241d49d4861f0c5a32e4565858f0a6a1bdc61b8cc70886081ca8096cd2569110e24d87c528e206be0338c4280af06bc12c810300d2110c02b42fd86861124a0c8785199e0f9487a87e903ae1e943d5816b134e1dec396881f01f20bf49f783c5a72e303a17ec97b0cf25064a62823919fa0bf429a8d0b0d2e1a0c34283c48f0b11243c293ef0f120f7c20187a50f32213c37982ff1e2621967a78f548f134e5c5fc47858aae1e141ef840321ca1e943d386a90f32423486190751016442c37990331edd1e1633c893907ca312c3d287a70f561dec84690c30e5a207c5db8c2504720bf466386830d0a43e436890750c3e5de465c42fd8212148c17e813b0d2e094c03394b68893286c4fb885710a61b641f087e910be11221e2d0f921fd0d0ea0c81e50dc60fdc894974528865b0c33c920b068627a46538789078a18fc02c9618878b27a41fb86e303ca5b0ca21912928322fbc1e280592cbe1e123c4c0ff0242030464f8ed50a4620841e9866318391e1602c8bef13d2482c64a968b014e14d4093803f09f63b921e2d12924160fdc37181e52d8650640e48af30d9e1844a1887850c5e179432783c51da91e168208c950b1601d4687463f87ee1b8c0f281c9276a0a4a1a1c3f72e8a03fc89486790dc607941f28c4b0f4a1dec17d829f1daa0f441a3834903921b446a68e4b0fc65352182c16b2609033ea0c8342815f0454067858d23fe201c3d783050c7e02bc201976d284a5e3a057c58d23fe201c3d790f50f0a50643fe90c3201e42340978403080e0f741f4976d06fe22d445c8311015e1e24354834f0aba444c37681c703925b2c2098b950cae0544271478987061b44471861502d609a42af81f1232a07d402881d303aa5624375803304ba1984aba40afa8820d94195812f036209bc04d81c9245e0e6c0b5818f00461e542af919503ea02bc38e95890dd600cc33080dc8f0b16348ff88070f5e5674201463f860a16348ff87fd211a50641a187330b8316348ff88070f5e43d42018c4b11e606cc641456382d6571a1a1c2132e4e45fc0e381cb0baa176c113822502d6247413a910b11b10c1637196b50aae0c14120944128320fd4a63837f07060c6418d8a1113a6026c0e4816b033a4e4485980490d5241d436893a9253a4aec327864327ce0b742d783db079909062c691ff100e1ebc62594db04810c16b5a858d23fe200440f88070f5e1ff48619159060a1b3c36286c106861b8c6258403080e0f741f48ae72daa22cc5c788b116a619e495d872517122d8c28f83d310c90d0e2c691ff060a1aa4859816b22b2201c3d7809b255e1b8c20183dd06834e0414d4305a2b25ad42c691ff1002207c40387af0da250c411bc61f189608dc201862f07ba0fa457388b3116219e495d86970a3e2e2211bcc4b08060f741f48ae723e22e12110c5af0411033e08a80cf046e152418285c103a20fa4a76944d0806504c0d481ab0f4a1e9c085908d218646c40f88c7518ae060431d8220860b0c143998b7d17362f1c1f086b321c90c161eb82f70c7e2e3217bc2131d1100e635983e5070e0ffca2a87a50f4e198432e86590f1a1e248078341068615843dc8563060a00e48c7825b259108de11b81d112060bdc1fa94c706fe0c640e8855707061864319c9d3013607240b5896485ef0744ae991b1189908deb5a855716fa232c4678bc7046e060c359858f0ea22ec43d38c4b0806) (ReplayFast.packedGroup 6 0x7c40dd8c79190624142cf85310dd65624b25951d0cae305c5f380cb0da25a9c31680c72a313aee0b5896312cd3a561fc863f0422047c9f34967969e32024b1d0910b2e32e44b38cfd12c61ae2734c039005225cc4b88d130d3e332c87a83e10d721e940c2879907f244c44274e4ba7ce18fa35cc039071e069c35c4d43a07a19c227ac1e5095200e41fb91291ad213d434f854f1c951a7e0148aac89eb0fdc6b480391a861a7c27a4d138052343234fc3f71ad250640f286e32d8644a4254869f2a620c6468985b926f234744064d1380525eac68944f589ea39a41fb84a90052328c62583e50f4e423489e821f18e13a460778117093e0aa480644f587ee35a40f291291cd213d2543c751150d13d62ce8679095200a46838ca318960f943d2903b042203fc27a969d225539a62a7912907ee35a40f28e4b8b723f226c1c6170b1535a608f91709a870fdc0f286e32d86297c8948679095200e46b480291a1a350c6518663127b312c1f2838f0f5624f4a2a4d69a2521b8c0f2854f0b7216dc32592d30d0e3b54204861107b6359e1a486d09a8700a461f4d3f8a4243da1acc35906b5204640881c89a7b035ca844d2987620edc1bf4d19a56e085c0e34d0f953e0e0a0dbc077036d2d4e1e98b5299e35d045b546258c4a2fbc1c98c4c90e7075c3cd94bf10e532ee6a6858a996b168c2d584e6994316bc1084c59871a09547924c33872a4d42615c83b1af93096a1e8f62983b047cb744be584aa35248ea8f0e94c7084ca0f8a6303c24c8a5e4ca9f07012ef60488c42976f020c0e54b658a5651225b1c7a721e1297630f8a5c8847259427184e508464992395c52f0b1e01d4313841527321cac2384b53847250441acd19f06b12a7e2c590132d092a368778bc92ad927660c189d8950f1e9c6254a7987be1bf2534c3df236d298e5de81c7142e5cd42aa81652f152986853865294b3433c97849d98d661d424e9c6f32d71273e36c885e938f475478949a7847225ee3a98443a11a1e6c22149658cda4f5a490d2a70d31246629680d7283523ce2c695f4918f146c46348e5a11a430c5db48d987d23a2a45cd54306fe39a414e48b5a29642b42fb480b8a62553a3dac11f26da235a31fc3f90705170670f8eb10ab63aea2c3c3d31da915ce701912d1e69116ebab8e028837050416e440987ee07941e8427b9cf23a4413d8d7687373fdc9ea8ed886df130c26985b686db004c90a4241a0fa4eb2116ca6d070e29f20edc417246d04562ec8572815f05ac06580578cae076a01cc039015e045402b821706da08b42ab8241038e285c0b2836f06fd08b610b8557048208b450b83f52ba90dbe1ee86fc86db16348ff88070f5e1ff4846836d06de1bf41ee959d06fe071c1a38e8886df246487a89b486db16348ff88070f5e4564186970b0a6e45642c691ff1002207c403919b0dfa0f7457386790d2e187c36886a90d8a1b04859816b039a019c09d911d116622c495d810917110c3662588511365015e01c80af022a015c186822d0a6e16348ff8801103e201c8cd8d030b8108b62c691ff100e1ebc87a822c861b16348ff8801103e201c8cd83f722525d1433c80ff0c7e16348ff88070f5e312c18683f7001e0794b618a5f2252155c143430d93ae06cc4f5422d93b206cc4fc4057822a00e405780570b1a47fc3fe90c3100e1ebc186836d0a6e5064400881f2336587c37e83dd045a0bf487a8c83120a2f9c1b786f70da616d437482110d5203fc3ba92df18f10dbe33c93ef0d2e187c13c86d104fe0d4c788422d822a02bc01c858d23fe201c3d78057061a1bf41ee961f06da0caca0c81b104de08b41cd87950f6a43d429b858d23fe1ff4861908d19062414bc6836f0dee1b4c37086df08121ba21b7c9050b1a47fc400881f0ffa430c80787fb207619e434a86970cba187c36886a90d8a1b04859855d0dd24aec0c0841b08b6166c2768c7c86db16348ff87ff0a920d942de961f0dfa0d9c1b8836f06da0f742c3843d27a6162c2aa85530b5e0ca47cc8d3c861b312c20183dd061a1e2217ec2fd07051e261f089e280af16348ff8801103e201c8cd87af0ffa430c3fd877b07ee44a4ba2867901fe015c31fc5370c731a5c09d85638c3e019c36885630391015ea0c83f70dc63f1c0f2974501fe44a433c96c3189627ac392871b080e273c32b83d31daa0a7c32782f900ae271c6a582710b163b8430b84e92b0d015e8948ed50c9e4b1418b83f70dc63f1c0f28f992d865d14a0c80570c7e4a742c596770d95110e861952088134a7441d405783ca1b8c89497451f324104050863e807302bc08a855700ae102410b8039142e071c0b2837f07ea0f5c7444039881218e4221911d16fa2f1c0c188c90071102620483f906fe1e241eb800f0dee155c7b0880b03063924728907702ca06749c88ff71eda0124359977290170f8462b478988120fe400786f72882155cba2828714bd1b2e6b28d670d1e35a2143c3f906fe0c6c18c914507060a1c917944128321b2c1db878911c60724a6292ff25ee410430082dd0f8b02dc2c547899ca2070c0ce8ff1047656ea365ced51a96296490f44098d9610246408c4d03062d3a204c6cb07ae10241f28c4b0f4a1e643c48f4d1a963d4c1b4976b1e211e2617f910d2ca6213c6198c568d97003c0f283f722525d147cc867901fe)))) (q (q (ReplayFast.packedGroup 6 0x104c37b84b70cf2197c805857d0aee160422286db0b31103e36386610e4a1e9cb25840f1902327c5f781d70a2a16849d4907528ca15046b7440f871e103c2134725a11a1f1c8618641267a14546634427a3ba45245fc440fa75241d4a3285411f523ec41ef860c84b332646608d0512de25b435c40f9843e06ecb5a80f9081e096411684270d6314ac2e487fd100e42343e390c30f5e1e5c33ed1130d52190633089350dd5109eb5a840f14ee109c53383e518961afc52783872bea1e9417f857b0af22f4a116ca6d156208b453e887710ea2a9433083e50e92453442f945502e205fc3d287a70b3e1b5436b86b1066e1e3484681f306ea0344a79440f8dc607941fb96c32252153c855921d14be34742c58117023e0504343901f208254c432182dd0632103c11d8411953e18fa12cc259240e1ff486183790c821aa488984108c83481c3fe90c30f8e42342ca89690823481c40387af14164a1c6274379a40e201c3d78a0b250e312212cc3f704b2329c1f2838f1ea9096612c866106f231340bb8395080e19043d3437984b20fdc8b880ff023e29c4637830382ee1d2212ccc69193234144b7896d070e05dc0d383e51896305440287a50f4e15e43c6908d21861d441bd8379227a07d48ca86ad0d62096c12c830303aa009c97a86ea81f344a437181e507ee0cac7e386c7286210447cc8725084e03e4b5a852b0b921ff440388010f5e207c33e8a7f23ba295207cc679124a1b4430f852b255a03e2213c6e303ca0fdcb6191292d6a29dc43883e52bea100c2c987ad1536443c2e4851f1542047c92692bb0b4a109a492d3a928ca2492392c3f7225219e47e386c70dc607947cc87251266481c40387af0ffa430c3e3908d0b2a592c4b48c4b17e125a629586612e0e24d67069195107b104c41e49338e4a481c400881f27521b44a32861f124a03e6295922b289203e2392c725240e201c3d7964b18962faa392d0752752519449287251416326a492c3d304723a24149814b05c51c969038801103e282c6488c1b0a625032288cedb0b91104636396b507ee44a433c8fc70dc607947cc87252d8614442088a7d0cc2312c3d387ab0e37430c40f871a8a2350c46538c4b07ca1e9481d85112302303a288c97f0cf241d49d48cfd257614446854411ad6a0fdc89486791f8e1b8c0f287252d8624947e38411080e1eac40f87a7218644a433c86610e352496a18867920ea4ea436894650c3e24cc4929005192a4aec2939435193d24ce1c7866107ca3ea2392caa5193234141c78c4b07ca1e9c3d590c3103e3e7439283d3187110461c7839917dd087e0dd80390e72087c2088933126a1ccc1fc8969240e1ff440090c3103e29d47748ccc926b0f5c0c289352e4e084c69691d51cfa29ec7f4968118e529ee12a8bf6926b25a46ae83691f363152499cc711a1a332c99e86d9108640e43a6818522de1ccc55644118072087c39c8411126624d41fc8969240e1ff4403880121861ebc40f94cd14eb198429586eb27661a524b4c969155d24d639c821f126606145058a749267506449a9681126645fa4b4d6811511104601c8d0d2876332a10fc7392d6a44a433c821f082225a490e80ff023e31b45548aaf14e31454b3f49698822087cb5a873914ea481c40387af141625a2208d6b5043e16ec39c8c711a1a2ab40bb84110e92328a10fd1290cf25ad439c8fc7043e29c465290d3155d29c65388a7594f614ac67a4a71a40e200440f8a6f8cc22f0210fcfc707ee5ad46868aad19460e3c8a683e50f4e441c10f8c3e92034634b9b912489eb40bc9bd4369871e4d2a0ddc0390376084cb9384a92d6a1ccc27a854f2c762a7c1eb8e7d1ce229bc0e3816b221a442c74d908d0f4e24041b4914894df311412a8bde89eb1cccb5a80291a26332c0c28a390db240e463841bb89ea12a4734854f2c5220cc0dd8963182e003c53783f92a861bdc2c58a710d7e395c95d8e4a94e316e4892937920823fca537ce390d521afc72b8a6f14fe29c47e08a7494df2a0c1ef8fe921ca29ba72bc5b9106658a42a7918d08423b64ab285e529ca48b271cc5b9224644940b58b4f150629c260bd6290a9e5bcc363816b224a2d3c5418a71182e078c74a4a8395062f9e2c98b6892c72a2c55883e1169e23feb7790e4837712a473485b92c522f9c47f92070ffa201c84687af0376073c0f081f126f240bc0bb8a0b2502240687a8c448377003c2dc854f22d616dc248849d1c72481c3ff8bdb0ffa430c84687fb2076165448086a9037605dc5058c4f21d231120ddd08d221606ec3a88c82920316542dc9123224a05ac88581bb18f259e463e48ff895239a4b148be70b7224040f09379205e4a041eb896311fe259c1c78e5692c705acb1989672db2258a729c66b26fd24062548e692c522f9c00785b90a9e45ac2db849d120238e61fc86f71a3a1a1a480c4a91cd216e42a7962917ce003c8b58ebb231a2f549f38e3911ff05dc6268c5711fe240435c8c749c73594c1eb8e391ca6259c1b48e569d7712a473485b90a9e58a45f3800f0b6e1274419816b2aca259c75d86bf0ad617944b18ed98a7e57ca75dd12512c52f9e2dc88330a9e5bcc363816b224a2f9c0e781e3182e4bb475d4c178a9e0fe4aa1863f22e6097c54f4be782d63a5475d8595240e1ff43ff8807211a430c5ed87af2216) (q (ReplayFast.packedGroup 6 0x40640c888e28687059c32542e9841a29f44b382e902ee3132174c79719325bd44b342598612153c06782590b164e9c1eb8343199e31d41ef8301070e58343d287a70f1a1e648468375228e0e8c12a919505d20b9c607816b298a3e948208e0886874e9c1a183df0db246b43f490e5207205ac3548bd518d10d0e9d3800f07ae153c2c58c57235a312c1f2838719821e9c8468f9d0de60d0c35486cf28aa52747d243438b72153c892857d197245ac0618535198e3d0c6924259861209646678ab103ae0f7c1c781a707fa1e943d387a90f1a42345ed91c3081e453c6828c751c5a33f212cc365007246b41a183df21ca100c35487a7211a442c0b58bd504b22a921a1d1ad127624dc6608a8b071e101c0d087a72c0e32e2184c0cf13ee286c18489e907f208341a183d713be0f845a7978321c908362a7858b07f2086cb82820f2102140c1064309819e286c1b280cf10ae214c4fb86b9078a4e9c4c84185850e00e40678837030a00a406b96350ffa423498d81f30fa633320c2c03919963434184818507f230ba184c039019e20dc0eb83df06122ab432f838f2a0d0c2601c80cf106e06c41ef80391a1a1b6481c90e529a2100c06987a50f4e1e6484690c3109e442c37583092d121974385465f80721a7c01c8d0d007225c44b986b88cb701842819640850f00e4067865f050d117e8098566850f117c14345678a9e20cc2dc8517a0365aa222fc54f299e44a407f867908be145c2b390ab0b16086c28190410fbe18fc8048a9f02d653122b3c52b0b921ff4403908d0f8e430c8cd867d1fde27aa28bc45f225219e437181e507ee5b0ca6780ff0a9e241c8a294190b1610f428190410c2e152c927865b263214dc40388012336207c84a86970386159ca64445fa252533c07f854f0a2e117a3cbc9e9235a329a22fd1290cf21b8c0f283f72d86533c07f854f120e50642c5843d0a06410430b854b19324d345068cff0a4618fc22f8a9f0c3e12bca6280a12345197e01c80cf050e197c2a780cf299e44a407f86790f2e162c28191c50fbd06ee28981bb26911f7e29585c90ff61ff481d908d0f8e430c9a4867d14291e5e06794cf01fe44a42a785178b1610f428187970a5e46b428b8d0a8f2f153c2c5850301fe286c50988852cfd197e32f82868e6b153c2ce849123da16da32fc54f03ca533c1fb86e3225203fcb6186790cbe50642c5843d0a06185c820901f0a96393467f8d050a4613cc3eb87df11ca1ebc61c84070b0e0e1c6344725871e587a356c4291389197e894867907ee079437196c3299e03fc2a794190b1610f428186172082152c506865b9412189628f93090b91152e2dc9600850f152c41b862521560fcc10d954314be48748948fc7050d18966528ca30c3746b4014454b906e152c39c80d7235a343491c94ce8a9712a40148d13299e44a42a58d070a06162c1f2969c8a9744a433c94cf01fe20dc4b889730a46208432e86590cc630fc2a58c71070e101c3d287a70f5640ec846872d09e213cc09c859d0b3602d4222844701a607c448481710d5a48da2a5d4cf06ca44a490583f707a6152a2d0d08d0afb16a40e79544895f153c83a976288af153ca96903e884f1eb48878a18881f0f7c4784303a32e463a116c5252b71087ea209419227506ee94a85c881f314ac2e487fd211a1f1c861867c81b3441cb7b40cf8376087c07c80cf01b21ccc1fc822d0606103c29585c90ffa201c84687c721861ebc33e9702881f481c40387af0ffa430c3e3908d0b2a103c87a893e86070c0c5338a85154e2d3c1f0911f21ca0cdc8f34303a40e201c3d790f5250e314a116c2f711a60c0c667822d18e90c0ea1d866118ae0e5420384af0f4e084484681cf22790bde5528c69198208b60bb8b4e81b303e40dd821f019e0f5c01c80d9045a0c0c17b86b086070c0c6618c9b1fd231aa181c3d70a9e0c0c48a891314ee31ec10983e10db241bc46286f30b92438c75c4303825e0c0c7f485e686072a14b93821323aa46cc5fa422d87ae08b4b9382130c4a3a7a06cc0d90606481c2ca87fd0afa42343e390c3081d0c0e1818ccf194e31d40bb87e8860716641c784270606315a207d58d12d1036612c80d918923bc463d40d9a40e1ffc5ed86bb1aba314a067c54f0d8e033c1fc94192a86162c31f837f0da2186c0318a9f062641d43188acb08ae4aec37b40cf8b4200e406c840f0d62033a2d0c21323ed033e195812f0b4243d42f387a7154e423406745e787c2075c44c86d90e6916864978a85126245fa207ca3915162ac453e88671549036636380d90222103c2bed207100e1ebc86990f51905103e90387fd21861f1c846859512d1044690388070f5e282c87a8c7a81b3096436380d9199e25e44be8ca703ae43d43f4838f0f4a1e9c3d494d102d605d40b687c701a2448c4e285a508260444685811f249a33f481a852724fe019c03b8c0f2752310c0038436822340ec24985150d024d1ca2c84b7201615f408885e70cb61114ad540d98d8e16641c780d9023e103a06cc6c701b21c941ee87a708011666a1d8c80881f0e3c2078427a67a45dc8a4440f8e92312c0b587a7224642343e390c30b4a1904926948a81b31b1c2078ccf12f225f46538d0b03ae0f7c1c785bf0926145420087a50f4e40ec84687c72636442c06880d902d605b489189c50b4e) (ReplayFast.packedGroup 6 0x1eac40f87a707ca026c7aa86910d521cde67d87508d23233c4658b7d001e41d49d486d11762187c31686f306f22efc3488f53075e0ec45278dd70bca0b4c980469187b63d4a1bcc68129cd0da6348870d103a166c5ec42f7819e0f1406c82f710a20bdc1b48a4d2d622dfa1b4c36907ae003c31986a90d7e1cd451f96812bfa0de45224735a40e23a43fe8b71218643a2319c00f042a18cc51f9681148a2f54358c16b169d18ce2a78595240e1ff484687c7218615f44b486330b722f54892978122d616dc0b584bf221618347594633972a3bc45bb4369801e0da41fa94c70cf21ac435486bf0d8618ccaa1873510ba291495d8e57148e290c2e187fb0ffa40ec86194ef28511cd633c800f240e23a43fd87fd115e2ddc81d90c32576395c3748b791e662dd2358c7970d62103c52246b18b2a481c3fe8807211a1f1c86187af12d24a1c5bb4369801e0da435486bf0e6a1ac451e83e5148a57d41bcce5706f11cd690388e9100e5ee45b7436986d21ac451e83e5148a57d489283798b26290a1b4c54f0b2a481c3fd87fd207642343e390c30afa25a41bc85b917aa44948b5873502d60da4b5242f7842a1cdc3e982f71562333c8bc8c7485ef0f5c3ef82f70fd31aa4bb242f78db20f8c3f4885f05ed1fa64b1926f17a91f7e62b8fd715151f4e39b87df15621f4c63a47df8e6e085432f94c707ea1fa435f86c32a862084a3387df0cc22012410c1d12c524aeca7696b303462aaa3f4d4c70cf20fd43cb87df0cc21fa4431480587d23b023f4d4f510491f7e6348aa50fa70fa4b1b47978b721e269bd837e8e6f08545be8a4b072a1cdc1eb8e9e8e6f2df4525839502ee2f1c39b86a90ea25bda39bc70f171a531c1fa8b7d14960e540bb8bc7119e232c47384070f4e4234861857d232a1bac3308bb91a3a159a387cb7d149605dc5e3870f0d522a1a387cb7d149605dc0d3870f0e922ee2387ca4b16fa44945d88597100903661e293a701b11c2e83a903505251ae629585c90ffa42343e390c30c8103661e280cf01b2214410a85f50d722934ba58b9c8d731b1c34f8a3f2d02291489296f3148605ac8ef85c28d3f481c400881f100e1ebc36386d10c3e1a7c9d490750c5a43d445d88b71726100c565853114b51a7e90388070f5e1ff486187c7211a165436389692c962d6c5aa96f5221517d68ac86c728621b4434f93f50bea28f47768a368d3f1b4483a85f5147a2f9c52145f5a40e200440f88070f5e08da147c51f1a12477206cc3c5019e03649d3821503a20a3c2fa8ab1199e068c1f1944c8beb0a3c185d45d1516258c36c83e310be2a92147c6c706560e7c32f83650da20c3c1fa94c706fa099c137828f051a35dc7358e971d0a0c2c2fa465fa8ba216a06cc3c5274e033c5e383c50d8e085452585a101b22e6c36c83e1169e217c0b585e797aa2ee206cc6c7119e232c1fa80d9298e44cc1cc861916be591ca6086430c9e33c22d0c0cf149608545e388c9119a2e3435c838f173603665e386c70a9e1b4474f83d316d60364331840717723aa43d385b90b424d92288c16b084f42fc94b908d0af634c21e2c039084e033c2888029078a00a42f3865f178a31cc29585c90ffa201c84687af217e5a8c0b592b71819197e17e80290c6714ac2e487fd1002430c40f91130d521b4430f94c70cf248aa2f3c85100522f145bd8a490a5619842ca920702ee5c1ca9f87fc8a2300e4067842705fa2f0c63885110bce0f5c66596f902d6072404d97671815179e0e883f506fe0e0c18c831b142218ca288cc71042a2ab40cd8e98884f00e406784270a2200a41e2c851078a2f12288c039084e033c5e18d0d1996144455696f902d634648fe81c9038e5b2c6058cf902a20514afb862729c25d94a9587390d52341c27186d121d6564a288c3e303465882213c039019e456417e43c5ad022e62184cbc51a1a344c652852b17963fb217ec2fd1236100c3d6910f06122e2c4288ca2861344bc50c8bc285fb00a45e1912f19450bce014869f1786328c1c79092850f59c47f9425985e63e92106c6c72dd906160388399037d033e1438185019e00e412c8309041a0bf439b93a7001e153c2c5843d28320f1429b9319100e20048cd881f1a050f1664189050dfa14dc98c91ad07ba1fec3fe880118f61bdc81d90c3103e20cc33c86970c3e1b4435486bf0dd24aec2cd8d3f18f90bf69d3800f283214442f383f906fe1bdc17f863f05fa097c1e28bfb141e109c87a45e783ae1e244f589d721ca100c5a786d9066e2f72288d41913c627e41fc837f0dee19e431f82fd04be0f144f8840f8cc214ac2884309841a4e9c0d88e4d06123fa44f096810bcd0c261f28c4b2bea1eb42c9910f13de1724a37870e841b08341848111881e4c6440387af10c243d498c88070f5e1ffc5ed91e9190646b42038111072a311436396f3224a1b440b58a5d18f1103e3c4898707fb1654afa4309841a0ba672682e91aba3fa418486c713090c261748d5d1c721ac44c642e99416262212cc0cf0612096417493a7001e153c2c5941907fa075c20783f906fe1bdc17f863f00c60f145fd8d0507c234f21e2c54f0b16185caa193a70789103e653879712ce32641f088fe87fb4e9c007854f0b1650646408939199e0fe41bf86f70c2e18fc8d6806319820f1641985b906861a1c2f285030d7e))) (q (q (ReplayFast.packedGroup 6 0xbf645789f325762de207cc54f01f226ec17e81c7039605ac83c8309169e26d217ec9b1130623a477886a9136a0fd43cb41a185e600e406780170342447417e430983225064a2083f5298e417c18542fd8072033c00b811105e6068417e854f042e216442a8309038e072c0b5818b032241e4b7c802313ee07a41fa94c706170dfc68e831b0d210c26a2e89908343003c17e854f042e2df44e088cb178e233c8d68bb90b72068452581c70396179ca2d818b20f246920d0d1ad17722324466839502ee101c0d087a717624e1c3a842fd906e44745e142f38222033c00b803905e6214417e428f851e20da17ec2fd274e0bde17b8bc485fb0bf44e186fd22b25db217ec2f722b20bf434f977d0df90bf68ac869f13050bde30d883685e70bcc08880cf002e085c01c82f7274e071c8ac816b2df2332a17bc2f30072005c088911d106e286c8ac830a85e7044400b80cf00722f0c4e08bc722b22e6c8d68bb90d625bca174d08d21861ba4b7790be822300e4067801702220ba417e82f310a20444067801700720ba417e82f3225e44744f442f385e6003c17b88b3171e22c44d986fd263214dc07c83dd0ff61ff44008b870dee40ec861881f106619e434b861f0da21aa435f86e92576166c4f98b8885ef0bcc726800f05e6270c4d880f91fd226ec4da82f7100e1ebc18642f78b722124425854f0b92170c28f89b9137a526c84e961a85e7085c4e08b7d171a2f1c1c391ad001e101c5dc87a50f4e1eac81d908d21861cb440f83e505e61aa437686cf1d423a9c37986891d550bce2dc89c10a9e15f48b58f4318fe2efa174c2fd05d20744680865f05d30ba417982f7147a2dbc1ca961e85ef1c94b418a3a85e7260c4d98c3313610ba63878b8c851f45d40144111819e005c10b8039022247dc17e41118222214432f4111819e005c01c828f0b42085c2fa82e902210a3e41b8309235a0bca12cc6552bfe169411bc4b9224503662c98c20802f033c1e280d905ee09644288016834b06b42c985311831005e00780172832510419a83d7034a2e7487a976d0f4e57d48468593221625dc5d941a5a882506419a854f034a2a7c1c1838107ba0bfc20195f50f4a1eb42c98799221e213c2e48b930a561c1c5ca41a5a882506419a809b039205ac0d286a920ee1d445b1837e834b026c0e48191031605aca209419066a153c2c590750d720694950823707ba1bccafa936f0b2614ec5d5423788a61bdc27b81571eca061c2988baa834b1b4430f90750a9e12bc9f383dd07020bfc85e8b970c1a2e4c9568378802f005c4688b8f18960f943d695f5221e164c2e48bb30a561c1c5dd40178b32005c1eb83fb2b3a3e74ace838717022d3c19e90e4802f16640078017046e19040d2809d0a7a1b3c86241a5834a0f7420195f50f4a15ec2bc85930f1a2d645c2839322f9069636186bf0d522b9c36786790cfa0694147467d8a76506495d88b11156230c1c385310c4e3eba320c6b90c822e1c8d48b5a8c83153c2dc853b09362f548b5935b031606440f4857d0fa650dc84688ab0f4e4772147cbab17ce2e1a11bc017046e1aa4320867d07ba100c3d390c30ea2444c0b5918d051d19f63548ae70d9e19e49ae828f034b198429581a52225190600b82370d7e1aa4007854f0c820f74573867d0b7239846c1870a8e6f06446c5470b8d0e407c32187df06820f6a33ec28f19de4acc889434181de0b7211bc6b9051e4494368864107ba2b9c3088236802f026c38586a90cfa1d2400b83dd08061cdc3d340178d861afc57386cf0d061a143ee8017068119f604d85990c6a4d74a4d834107ba1fa480a848d0a1e17243fe8807211a1f1c86187af0cfa58345c347e981360a6a1a0c00f06811f7e1e3934507991d2638586cf0a9e026c9f3829a8e17166435c90750da218b411b809b2cd21b4431690750136003c3a48bd5138a4abc136870a8e9306443a487d38a9e16e429d849b2f0245ac9ad840d20bd1d265c38bab07ca0e1c40542378a9e0db411b8ae707ba190620195f50f5a164c88795ef175908de3798687203e17741928dd50afa1d2c846881f0f4e08da147cb87176a0a3c5ad4599915a2dbc62583e50f5a57d488785930b922dd4295870716ed0cd62a787d284b3033c1e280d905ee0cd40e8854f0c820f5c2cc874918ea333c1f190f50f4e504c84687df181e2a7c1c983830de6096479147dfa56e05ac885474985ee033c1e280d9066a19041eb874914a205ac95b81c9011e5deca3990fa8e930f5c0e88c5707c61b6487a80210f4e21cc609459981b20f143ef87492d763204b7c816b0b3232643f48bd48e933134a588c568c83153c32094190b1651043a4464183a204bc3ef83e9100a5aec48f892329da574cb598c9f03e207cc0d581a90806200ca37816b02fe1e9c0858c950f8e430c12e871f0c821aa48898a568c832f5464c85270c8120168978c4c8fbf31d4b5d8ca6866b0cd42f3cbc717361b641f08b4f21ca217c0b586a90bcd0cd646788cb0a9e0cd43e9c58b0e930fd4a63837f0706347418d8063153e026c0e4819120be1a46348856910191a461c1854f153e4ea495d84ae866b2f1c4658b7d171a0e1c62583e50f4a1e9c3d4878d21861dbc3488b5f04aa0dd43a48bb90e0e2ec43138285066a0ccc3a847498e920cdc8894691971a2f1c5be83871896) (ReplayFast.packedGroup 6 0x4c6c88580af0dd52d6e90395e483ab0ae44958a81124e31dc2ca9207034e1ff43ff908d201e430c8f48bdb16b632bc6be917b02f217dc354859f03a607540dc81f5005a41d43758ca9096a44dcba44b5b98ee069c2ca82390a9e1b1c5acd0750da232a430f862d0a6258f441e8067052520f6238883d03712d567fb82dc969f29dc1f78b2f23562a625a3d4c52b2e2a7c13485ad0c3249da562ca2107a6289a48bc91714812ac66768aaf802e2d32556c5330a5a3342554d6ad1571199eac5851f1cb515b633380db0b8a1ff43e390c30ada4cd2553caf3180927deb178b188ef327dc56042c381b60744a7e87450e9604ac3bc9341058648a2472d31911ca1ff2552d603240d2a6e12a8f1a9517063c04b81c89513421495e487383a221ca543c6d903ae1e8a542d2731e6d2a0e6038391191d29fe53f8a23070e289253fc38f072a2bd24b6c557002e05e44b64a7d83ba2c5a53dcb47002e339a53bcba9002e2b2253ac8c724da4b42538c0730b2e47942034a6d86a64a12533c5150db2075c9124a5f990e0e445ff4a5d8b2245ec0bc904894b740ec4634863802e218a4a3c4df05ae138244ac947002e225252bcba5002e2b1252ac017157526764f680171339264e4db8017132529465cf8017157d26864fd80171341293641c86ec9497061c2714a4987e2585a523d77f2e852916a5f80c8948703c48c24a3f8b2205e4824910a947b07445c84a3b87625d0251ccde70d1e3792424c849153128de54884fd151d286e0d181d1142b05e4884914a942705e49be914a9423531c90e8679179927e600b8aef13f22b12507c3e713f306b44f549f789fa2afa4f8c017158250ec55d49ef868e0dfa4f5c663080652b4a2649e3834627861f4885f0b3e51324efc41313af1f1c8618e0c9387094c1c149c1826e36924dec52b13f926d60d18595244d24de49b89b4937713542a349b39366228a4bbd46121f11bd637a8976936b3efc6cc84651f7526ce00b89569363005c672432180160c8221ac483008218dc21a932693230b1c9fe498da7de15ca4c4cf671ea60a0c6c642819dc236341408f66925f24bc6c649879fa64aba4c2d04d27c9260e003972492ff0ae4159497d81760b1c97d49798b265ea24bbc5b7077e03147fb492f925e3d924b9c4590a8d25c601f947281e70ae4079496f8b4e49f24b6cffb14c925a62d492a88003085c00044c7898e41a24b3c54528e2151a4b1c4852d1524fe2ff904a927734446ad478f86763f12139cde3064509c6138878f1e4509c613882731da23bca138cd7f04e2365249cc49b279d24de49c8fbd08ce365a175c2eb126d24e623084631b350bae1758df905ca37fa175c2ef05d63c2a49bce0f1e5a0b9c7a242c18582378249ac64f251524c64988ade9267112c9c4493184aa2c523f4c7e91b9d24be09a8e02924b193c80f9469056d0ac615c82b0924733b46468c6325ce33a2071c1a3215d037e14a86192905000e06f800301c5247e83c80a6923735b46b1855b1a3510de22c8436922b3d1c9c749138c064a22484c615241924166468255180923fe2c894b491e313ec80f441599be33a420a8cd691a7234c58b83eb1611234e1f083e5160d1946328964e91a333cc67b852719fd233e4678105022627fa467c9b702122e8a466c10502262692465c1a32e45232632480c701fa0ada461c8b319d922ee5d08661175122e60639056916f2d343308b3e9167198466f48b18ba61774338485580e6165c8f48bdb10a9035e00b89b701ae2e82457c1972c665242000c0011d6d22b621f8368915716e49bc489d8a76126ca99916a913305949c848778cc619946704875acb6083a439d087245121c62dc94f690cf189ca944863a35a32aa430c6610e7121763598e4e90b7126cb68470fa0361c3a42cc0cb1845215e003823b1779215692c913688bf153c22f48538b225092428d65326f5212e065925490931984548482d82f23972412cff705bd0f2624d853b26b60f22410c89d0ea52016ac185232379200e0c4831126a91fa66c681311c051f7e117809720311f76416813a8fa711cc2c546dda75e5112152c6dd054a0ea23cbc4fb0a6e3aca3a4d22f11720a7491890d88e6b53149f3472d92ca138a392d5e908051c3e98e83cc8e17084c83746b9a8324dba358c6c527511a7e1fc979c8d2305045b3467da60e3b32204c6e30811197e1a5979a8c8304fc7fc4055808e0152220d5372d79102e20584408c671764508461b87ea5a5a306d6692b7517d6109967c8bcf14d4abf45a180ce368a2ccd081024d15f6b5f8dec89fb46341aa91248973192c27e44af832a362a1e4c18702ad05a60c58168878b4d54185430d89f2162a185c21321b25dda184d1f70646594cb37910d0ba602745ea979685fb093c17042f787ce53fa179c25f0701068680d83c90bc9044682f856681f303bc0ab40cf813e436a01cd2a11ff9005e08880cf002e00e417981a110a2085c17b80f916fe270c37e961f07ba0e541c98a4d16c2071c91783092ed903e62a7800f042e03e417e81c70396162c0c5907906120f5c37e853707ba3acc37b904709ee3f2a17ec2fd07ae4c6431987fd0d52430c39a90e9147d0bf6a63867907ea4c6429b961f0ff61ff4400903b2186207caa186970c3e1b4435486bf0d861ba42cd82fd072a217495d89f3148d)) (q (ReplayFast.packedGroup 6 0x267c3e4880f01de14fc390876525c6000c2af8a39006a1bcc6dc8dbb0d1a36f23b9c0770b86189c1448773100d040602b810110522a0454c8a7314a60f4c89480ab2e3e198c9fa8a9a9053040430f805710522a0c6478cb3165e4d2c1e99129240e05ac0bc80ab0cf22004675881f2de621dc34948298202015c4148a5d16122b4c58b839107a644a4055971f0cc63d6a52ed2070ffa42348618a4907a602ac883802902f24654ac44a4998ee2fcc9d18cae9053040430f8057240e200440f8a4909fa20a4413ccab0a56209a524d2071002207c314882987a644a40558679035d18a663b8bf32ed232a2080c1011452015c5298a7310d22a6430f8629152a15242c6856f15224fd412a83eb0be62a3c35b8a930936235c10d8e788d6f147c34097088be7075c36c85bd0a62170c8d787fb0ffa200432e86590f322a1c861881f109e0ea487483790d2e1a7415185f28c532a6430f86c70c52116427e93b710924cf4295915a8c531b1c2a7861f151e164c29885c3235e1ffc42491e92256388a0bac1752e724eda0bac51f0b26170c21f856f0ffe2a448f48e2282030e7c1ec805706561654080895f1506301c4ad8c8f165e3c240d381d7240e05ac0bc817502da1ff43ff8ceb211a2f6c36396f3224627140f98629037e33842d28a0500d601dc29580d10df2336441488d708fe29ec7d98d5f23721b6c35b4101820201bc5848ad30722269e12a898fa7ea3c3a037c595240e1ff4846806e82034fd40808b0918ce2b4a080c6c70db2075c90390bb0ffa4234861910b0dd605ac32b96f3224627142d2840d0bfa040441d83dd0de6110c1a282c5206a293c32a862b0bc920ee2fe854f0dee40848254101845608941af406f8ade02ba02bc057020201bc5d38a9723b633a4596883b269d0406037805723b604044c78a8115322a541e98fe101561ff4368866321865b724c7d1db0b2a23441e980ab0da21aa44c78b71165d263e9038d7d0ffa33ac883802891a332bc58b92ef172104061cf83d90472040454c8a2914820fbc22187532dbd04062ca8101115b47fc421c7fd21861f9641d90e880df015c0378d6725011d3680c8023022e086c8404371965e4bac67540afa3e600a202bc61f00ae18b431a80af06e1106e360926286e32e9c66b8a9712b2255c676806f165a0dc41ec952b298e3394341964686e30f4c11c8cb107de25ec96042c3996632a433191ae80af02bc037821500ae0c3c1e983f5298e02acb8f837d051a5d0483e8daa80af02bc31a83d90472015c5408a99145229045ad83ef16c5015e31a861f0b2a015c58b8ca9172247fc29881a3243246ac40082f5230d015e11c863500ae0402153d2c115790406597956914ed015e02b8b252ac62af2057c06f25020c4c31f828d07f2550ca598fc70c6a18c4a0c8acb253a49dc32186830c9e4f9c2d7925304220f6420d821a80df01bc6468a9719da2cb40578ba702020a9c35486c7269e33a2153c3d30156198c1538a4919d10a9e1e980ab07e20b0c3fa8fdb19bd040659680f999da32c41ec925b07da269a057c06f19da2cb454b80af0d521b1c1a98ce92ada1f9441f90e916de32c2057c06f19da25644ab907519ae02bc1e99129286202ac33c86630da2187c31892bb19ca146c45640af80de02bc674907519ae2cb46468a9719da32c41ec81d702f2069c52e8a610202019c0398cdf19ca280c08f853b01f104060eb86d902f215242cb81a71426442c3a2879922a20dac1b883a6815f01bc83a8cd719da25644ab86b10da2187c31680af07a6079489494310156159c33c92bb0cc6339446888ac815f01bc6768b2d20ea335c54b8c8d034e32c41ec83eb0472110c39f80af1072210c3cc874d109e0a9c88540af83ae1b6499e86eb19be195c5ea816b221644dc3a28a030f3203bc4c7406f80de02ac08080af153232cc59792070ffa42348078b7517522d8435486c72ada33aa5b0ca99240e200440f907516c214c466c4b7583a242fc8bd94fd02d633acb798ce096c3440c89440af820201bc0558b61150229cc51480af0d8e0d4c54a8b6f26c62902057ca2920ea02bc54793b90ff62004095881f16ea47ec5204b75a25219e4a064b618b2a01bc0558b610d522dc6a5d91fe96df44a436780de96c301bc1ec80ab20ea16548ff87fd1002430c40f8b6121fe198c0d786eb0cf22b9c1ee9405235e29425b0c59523fe200440f91290cf21b4430f81af8cc61a4a080c06f246502be83a8531151d015e36c81d7240e1fec3fe8799211a430c885931b21d21bac0b580cb0d52015a037c3d3015e2cbc58b88d314522d845958b09034e165436c888f111647fc3fd87fd0ffe201c3cc90c323d22f6c8cd90e90dd61aa435786ab0cae41d4592806f0ade14c432c8b27035e267c89b8073284205bc2ad84710202040cae541af847203bc16e829f07460bfc1af816b273a06bc0dc4b619612258455e85950d8e41d43688b250c3e170c2b785310ffe2c9c8f49781082611c42348073087a10fc4cf9127165102be11c83d3015e2a64659920703ae1ff484681f122f605ac67596f30a9e1b1c36889c50c5a4e94b1e8292815f08e41e981d5015e2d845398a9507d62dae7f08b6388861ff25b0c1d7240e1ff4846844322f60fac64540af87a6075436390750472075c36c8b5b0ff61ff43cc908d2186) (ReplayFast.packedGroup 6 0x96e002803528324e9c0de858d073e0f6445693f503b6096c5848ad311a6460212dcff5006a096c2c688ad03923f843fe908d0fc6442a236c58d115a16143fe908d221605ac0e4848508fa10b66a8858a84b7075c2c688ad0db216f42a493a72b3e1614a0d87fb0ffa1ffc0658799150e42348f4910b17da05ac32b84ad039250bc03393bf2bfa05ac30f86a90ab60d7c238893f19a225bc37b41dba2fe5cd42ea85db0c6d001601a9419274e06f42de8549073e0f6415c81b1065609bc11c97270d62398c21683dd08da257c4ad8c8f165e28140eb853712321614a0d8ce10ff61ff440380cd01a61e64846919b054a07c40b581730392071ca6292af00ce081c66c84390276040c08486f9000a339c3ae87930e02126ca528031073a1e8c7678ef50db6096c0ed446d87ba0e7c1ec823904de163401a81b1065622b430f86352b3e2fb432b85851002207c36c858d073e0f6415c846d1116223cafe86970cba1964355867f0b9a1d743c99559073a3b7a236c5850ff61e640eb8f91283510b601a8e632e4e50649d381bd085a25745978a0503ae14dc2c287fd100e42348cd81f102d6072495780670fb910b601a86b12e4e50649d381bd0b1a0e7c1ec88ad0c3e18b431a959f0b0a200440f846d111a10b2236c1d70db2398cb9382390b1a502cacf858528361fec3fe80cb0f324234885816b255e2fb432b82dd285e4d54224c22925f24062153c2cb059a1514aee41bd99d22cac4a881d722fe0a3a02bc663200e3f8201ac1bd006a0a9c6584035806a015c1b842a7837a2a5c67682a7174e0fbc59680a3a682585c3fa8753014633a2153c1bd19da1b641cf8035152e015c31f92810d3e2cb41ec821b03ae01c4674917b0e8a1d3c3cc8845267a1bac66f865701de50ba0dec1bd006a015c153837115010a9e01a81bd00ae0a9c224837111a111262ca91db0c3e11245978b1723fe0f4ca638801015619e440f81ae8893476c30f92070ffa2004846881f06e22e4485f816b19665bcc413437187ea5e7a153c3f90c7e3f1c9409543162e2fcc4968349240e1ff43ff908d23d22f6c0388caf22f635f40e78101042232a41178774837b06f45a78057037a16f401a82a710d228a45298a4103ae0dc454a85490b1a51b47f0856f0d521abc35587fb0ffa1ffc09591c1211a430c8f4849122164c6c31d855b016a102c54786d10c3e4b3c96886b7131603fc9268a92881714c4313840b08d10dc61b285570d8e245c2e185c90a564eda153c057037a0dc42ca91ff00de1fec09582a686e316542a786c723b647fc3fd87fd02564234153910b02d62714183d0210bfa5b8a0dec39f07b200d402b83f90c7e5a5410d928106920d1403881bd06e22a620dec07125020bfc36c81bd14522a540eb858d1fc215bc3fd87fd15221e6486180ef07561bac14f8cc8837b165436c83f92a8647fc03787fd0ffe22445698b2b218647a45ed856f0dd643a4593865701de0404592853f0da225a4183960a820301dc2988627227101c62a78a9e806b015c01a8071174e323454b8c0507222cb410a8a1b19d2153c4828448814705ac86196f3267a337a038c057006a2a5c0388cb10dc60fdc0f28c8d180a0e444828f991e1d01c601a8c8d152e015c6028391034e33b459681d7020206f4501821b00e228fc8fc8ce902d6153c36386ad015a028c6bb41bd82022cb46468a97180a0e440d381bd12b2255c2a784fd015a337c1448a6719c90a2646b94690b4a08320deca1319d104065968a9719ae301431380770b2e32341c881a7120a0fac144876d0ee21e343a187c306f606f42c0816b02f211b4674841313a900d602b803502022a645398a291482294c0e881ad0be62a041e980ab0cc6578c547869d152228dc014858d1fc24b6c913880107ba03fc40f8ae71ffe19e4ad18a928d3b198c06d852b2a4517ce0e881ad24b60fb43a9929725b6430c0b58a95267a5bcc5484101806a04046478b2f14ee481c8d587fd07da42346598b752eb5040601a859523fe1ff486187fb0256015c0808b09157a25842f983d30156198c375859f1fbd040601a859523fe1ff4861908d0ff604ac02b81010be629741e980ab220e56242cf919502d65bcca8f8ba0820316548ff87fd2186423436c910b00de1bac0b596f30b2a22ec2b78961190d00d608080350d3a2a0454c8a2907a644a4055867911ca262c8ed8a950ee614ac35a8a908ee716147a3940c8d6b14c428f8773151d1a7601a80570d3a301c6478cb3165e3c241e99129240e05ac0bc80ab0cf22004675881f2de62d94670469d8b2a00d408080570be60f4c89480ab0cf2210c5848ad323fe1ffc4008bdb103e1ad4a06899f0a6214ac28f8b250d3a2c9a421c05723b629722f9cb1718ee2fcc9038a4907224d2c31487fd0d8e05ac27e89c51956104c295866113ad00d601a8a291532015c539810123b62a542c6856f152217cc4218829a63217144c5851f0ee7450c54945f38b1a15bc2a48a5310d22a3c31383eb0be500d61cf83d90202015c01a8c07191e2cbc784817923b633aa01ac595073e476c0378b0916562b4c1c8856f164e234c12a8773164a1b441a980351fba17144cf851f0d3b450c59440358b2a15bc5938391034e223c44586d905721fec3fe87ff0f1a403c8618bdb06ea0dec87486eb0d6a1a7436685ed0cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d40d28245264e2b2a0d2d4f9034902d60b58471081602d2238cb17084e2e42205c1dd076305ac0c9842708e24b6c595439d991e2cbc6598a7724b6074409592db0ff633ac2e4963b0a5633820d2c36718ee2c5c5c881a519510d9e36c80f903ba0e9c3cf910f21364d4a07ccabd173e110c29887fd277102d636985bd117a2e9455e8b9f0a9216347f081d70a622fb42b795fd0ff61ffca0d86570bda22ec32c86ab0f4647a406580b512de104c2054031806200d40028ba7191a2cb40e880f907a602ac1f8836714062a24911436781360fc40e892230ea6423467d81f0854f5b7436840f980622cb40028ba701f2323203dc3ed054d00c601a803100f6089c112895d12520f4c055888d0cc62394426809b0532187c31a91af128501ee01a800500f61034488889111823be40e883f1043b4b6c4aa407b806a08741ec80ab000a0d9c10b84c900f6037ca418ae72a2e28ea03dc03509921ac405580050c6a567c1ce85cd07625c6cba095052e3e01ea264c35114da073203dc07b0b1213222e6cae70d9e50c495d439d8a8a233c0948df486cf00d41b386d106aa4ada1b3c03501360d9c1a881c886cf08741ec836707620ebc1ee80350156001437986350dc6510c367943106be4a740b5818f087611c42e68657073a143c30795768b9b10ec32a95ff094233bc43b839c88e32e0c2138b0888772cbc2138a76873b17243fd87fd0256423486186eb0b3e46549118abc86cf00d404d821d07b21b8c1b386d106aa0d4c95796c486cf08741ec8ae7006a1b3ca18929d0c9e0d9c1a88345047e4abcbca4367843a0f6457386cf28624a74327864d006a1ac495d971f11d602ac31a809b05760a4c621814f01f603b4b1d969327ce168c26f421d806200d400283d3047231dc58b8b9128165e446544031873e00141fd8367073e00d4137800503620cac1ec8217057208e48fb8eeb1d4239cc1ce87950ebe00c410e95591b5e3af421d8ec086cf00d4358839f000a026c1ec8239053a0a4cb34940b0c5a506495b8acb06aa0d1c37b8a4f25764f9c7758d4c854f25ec92d4005806a001406ad28106920fe44f788e2800b00d400280d519620f4c1fb912922e202ac12dd25d08120d1c1a4834503921b44320971f0575035601a9419000a06f48bf80d5274e096c1fb8c7717e632bc4ce825505da16347f085370c3e4fd43ff91d71a7647a4994858b195210f4abd425b806a506400281bd22fe035415386d106aa0d240e493e905da0d9c6038ad304b62722153c00501aa4fd4153834706ce0f4c894917124ba10221b3cc7717e609547898f0f06ce3c32153c0d5000a00d49d381c9277e11c41e9912922e20a9c055447198ee2fcc65782551c6a3c54367855b1e3d0a9e92e971f14da190415d40d5800a00d4b938e63054e32c45968a0307a61b8c1fb81e5225245148b880ab0d2249747cc80d51b8637441728dbe854f00d400297271cc61ac40de93a7283211c4368835506920d4c0e481c7298a4abc9aa80672b3e008c0f185cd07ee081c1ec8b171966267443180e9093e032415394a5052917360de9019089203fc2048e43133911c601a80052e4e398c35881bd274e506430f862d0c6a2b2cacf847107ee0f6458b8cb31256249c657899d195217242c68863186e1ff43ff8801235e32b484691e9103e195c32e865909361a5c33c867f0d9e12ac0b583470312547492081f1149e033406986ab03a64a7491b865500a20ab401144ab8392071c03382072b6e11ba238c1bd0d6250643168acb0c3e4e9c37b86cf08e20d1c527929d2576193c2048caf0d6e32b2238c6350c5a398c35881c9255e0a4423841bd845608a40de4471a8322b2c80c86f72082162c2aa80b70aa2112416e82bb0155096e1e988e5015506f62048928800b00d4a0c839f000a255c646917f07d606f4602825b05db1b441aa835303924fa413f425b920a301450193f51e2634ec73c9327040e37dc0848ce520e6335cb11863700ea475c37985d11b02258c15b82ec837b00d4731839f07b208e4a0c895722fe280c59681d719da1b649d381bd04b611c436886a906aa0d248d690e92412071c957935519be20e40658207040a008c3cc849f148911c601a8ced0c6a588c31a8cd712ae1ac43168acb0c3e075c36c91ad088630dc66f881d19ca1a6434b849b0cae19e4367847102d60d1c8858a4f0e8a4a743cc94bf0ca911c622187bf0b1e075c0e4835f00ce0bfc2388c290ab642f212dce630d62506412d86d106aa110c0e494c5255e1ca403396230fb9096e30f862d0c6a2b2cb1186f7088619e440e8696800b00d4a0c93a7037a1634002825b095625746038c8f165e45fc12a81d7140a14dc2c287fd0ffe201c84691e9233607c40b581c900ce4fa48088d3b19ce162c839843d23a63362255d3a7037a1634456861f27ea076c2558b0915a6267c12a8fe10a6e3c5c69d87ff0b164ca48f4843d2af62c92255c3dd0b1a15241cf83d90b9a11b4255835116d512ae28788ad27ea16f41cf83d9274e07249df847d0b16168c2d5894723fe0e7c2aa85530652075c3fd87fd150e42340f984ab1a8e321a2e6c1d70b1a22b436c83dd2b3e1614a0d87fb0ffa032c3cc908d0752442c5f6829f02d6195c16e81c9038e090c49f8207123e029c4b38d5084b7001412d8c07191e09541f58d4d138d) (q (ReplayFast.packedGroup 6 0x6c436c823907c200d45a4859100f62c4c1fc863f250248bc87a885f04c20bfc18883130e9a1e9459f80f10f3225944e583a280f708e436c8017034e0e3c3a0840102d61e943d38799218643a499e86eb0d522cfc32b907506be2cdc17f8a71074626a414f8340806b005c45388a30a9e1b1c83a86d10d622cdc3168acb0b2e00d4589863f24ee106c95d93e6806b005c1c78741080205ac3d396f321864cf459f4031806200d4002801700f60f648ac80b515922c541f384030f5a1fdc887858d0b922d2c295963b168102d68ac80b507d2005cafa84030af616343f989eb15de167cb1d885f15d502d600b8ab907ca312cafa87ad0b1a164c88789f914321de203dc005002e00c401a83d300f62b24ada8b2280f74e9c1e9801700f602d4b638b1e816b0f4cada807b802e2aec1f089f12c7623cc52b4031800a005c01a8031159201ec51a4031800a00c41ec803522b20e7c00b80b50b2a47fc40387af18822aa205ac017143a2b145078a2480630f4c0028017006a00c45648b23119628d2018c3d3002e00c455d8a2700f71654b564031802e1b64ba58a1d07c600c201ac005002e00d4a0c93a7016a01ec1ec83f7225245c407f925d08120d1c1a4834503921b4403386412e3e0aec4cb8aef1fc214dc96e407b806a035400283d3274e506400b88d300f602d6b93917f042621f40ed8227044a09d203dd5f50b1a5f0201ac005006a0f647e383f7225201ec05a821b2e8a482c92e8e791d020b94745407b802e28d458a8595034e0e3c20391930f5a05ac8878fe1271e01ea05ad1290cf20e7c00b80b5158a28941f28c4b2bea1eac2c68593103e28c4515940d09fa069668f8a2c816b005c2ca91ff100e20043d7881f18822b8ca0695a3016a14c458791d9161502d600b859523fe201c3d78407071e0e645674035800a005c15c83d3006a086c0d2899d158a16548ff8807233602d41fc92810d3e083c1a4907501fe27da05ac59523fe201c3d780b4834b001401a821b034a0fe494097050d3e494c107834920ea410412b41a587a6005c0d28d5d1336234c37e41a5802e260453c8a24806b0f4c15c8005002e00d44438889158a16548ff88070f5e592c5688239016a0fe4a4b94b325021d24188834920ea187c31894470e9a2c648d78acb0012195c5aa9276816b005c46990f3160d00d60028017006a5d2c51a407b96965bcc5a04035800a1b641f083fd0063005c42f95f5145a16342c98a3109fa28aa002c07b19da00c401a9159196200145d38b2d07b202d41f781a513de0d541a383510da20e045e486f30c2a094c2c485ab208a14342218ce50efa044cb6741a5980a07240e38217013a023c0418151028a335c31381a527ca354c54f41a5a8820e0c1c08311068a3b94379851b0d72339205acb2d274e33a45d39159196207744ac94411cc634640b58355068e062427790750da2293c1798a0319ae18b494e944700460ab4b53896514c2337a03dc00500f62ea401a803122b232cc05a81a507de08740b5843a843b301c0e481c7042e0274041815119b24f942988381068a3b9205ac00500f62ea401a803122b232cc68c816b07de10ea03dc035006245641ec800500f602d40d2c031006a00143688355069207240e3837f1792085c37985890b5602740a881450a1a55dc6a840b580f64e9c8ac861f016a05ac4f7834706a20f741c08bc9048a1bcc30a90450b1216ac213850d16561adc59440b58392071c10b809d010605449f2838307020f7417f834506ce2fcc65485311dc901ee9d394192882456411c8e631a3205ac4f78355068e06241ee90750da2293c17980230de61bc494e84a5055a195432b80f9048a109c58b8b250a622fb2018c0b500f600d40188c0505da00c403d83d3015633b4331890527ea3c6c33a95170bf25c7c31b8f1d2af21a0467240b580f633b45968005006232346588ba707da496c3a98c0508860d4c368825507f64fd4789407b816a2cbc0028a7703a201ec1e98031180e323c01a82ed04aa0fc49fa8f1325b61b3c1d7821d19d502d603d83d3015600d40188005016a069436886a90d8e0bb456981d10cc61a7437690b500510696367803127ea187c01a800500f60f4c05a80ab034a2b9c33c971f073a0ec45848ad308170fc48c043b183a2198c34e80291fc2200440f8692873b0f4c055963b0cfa08741db8ee30576032c1ce83f116110e760e881f30e8a1d2c095881f2456547a0d2c3d301560f741d7821d073a2c2459581a500ad0e760e883b106be29b40e4421d832619f41af40b581562d5c33195e314a20bb45ab840b27ea3c6c33a971f2af23c743408ba280f7001405a8225121a257445f892900f6223205ac035000a087405a821707f63bac745424597222af45b58ba4843b1034488892d10f6230477c83ed043902d601a8031000a02d436886a90d8a1b1c1a9824511060fec1ce93ef04fd0e7637b85ad0da62b2c8ea90a50c3a113407c41a58b3e4b6a07cc58d27c502d600283fb000a3bac05a803500621b3c1ce888327de03e41a891fd127d03e677580f9013a0694205847104aa31da238c1dd076247f2205c255170506967928ed304fa361207cc1a502d603e41d8842714f903e607c8b90848b323c6598a7707da0e7205ac3d9006a00c400283fb1dd61bdcb0586cf0b4e16b41ce96e51106) (ReplayFast.packedGroup 6 0x2f6c8f4859503aa153c363828904722d62144c6c70a9e005c63b8929125a18a45f99125015a4afc655899d14de0a2424cc6811959075600b81d514910f5e0ba819507ae008421d92070ffa42340eb86c70a9e001400b81f102d60f4c6478c0723aa47ba21dc017191e069c90387ff17b616546758d7d02f24c2c35481b91506019c11c8363273a310a1ebc1d7240e1ff486187fb0f32165401080050db2546c87480350dd6032c354806f02d6195c8f689c507ae0bfc42783ab07ba0a7c170823910761b421ebc595006a05ac90387fd218643a4354835c85eb084437b811710490ace2568a86832b05d400b82b31966075c0ca90a319d507be29f8ed912ca07ba159c175002e0acc1fc819505ea32ba12dc0ef04b50bd690387fd201e05e42ca855f082642348ca90c3002e428c0fa81cf0dd6032c25a820b0422195c65594530435065631f819500e10ace90387fd21861654874803500de1aa40b591db285627141b196f3187905d6002817504363a220bac01705662a6454086d90b7a05d44248a910dd615bc53388390aea164c5498a87151e124446b4175802e2a0453983eb0db2075c01080ef0d6a05d414f80c707521e7c88785c30b0a2a3ca888a9482eb008407784a90db2075c00b82f5152a1b1c2dc93b70b861ff486186eb0cae53dc0ba8a9285eb005c35a802101de1b6400285850ffa430ca3b86ea8567005c540801715321b64161800507f218fc94082ff0566086c4c5869f2e0a083c840853704be049c27d8eb285872a644248a9121121baa159c0170042001435a85c90ff61ff43cc908d218610ea018c5c300610876363854f0b7220cca18851680af0fcc10e40218042015c00b8fc7073e00149628ed5225206f432782b3003a09d436392f716dd008600b80ab00ae008490387fd211a005c17a86c720ea1b4430f82c303ae384455281f12dea338217ac2f507ad065694083110c7e097c1fc94412832476c363874d051a06541b143d7802e33ac5528cae85eb481c3fe90c3211a005c0bc91f3232a56246594021802e2a0415081d705ea29cc1f5802115310bd694082ff1532562c36c94d9107109ce4c686bc80af015c00b80ab093209cc60383f9191e2a0c17a83f7196509ce24c805707ee0fe40028017015616548ff87fd220e09cc1eb42f5834e005c0eb8a151e12481c675816b0ffa5bcc8468e1119c108760f2800524c1015e24c8017000a015c60382f5094a08746478a8323d512961d3921d20e244ca17ac017015632cc1508f3505ea3e3c7b540578932005c00280ab0b2a47fc3fe910700ae0f5c139940122e109ce2ca91ff0ffa430c00b80ab26d61aa425282730da10f5e055887714be19d47d14273800a20cc89284af0c6e09341eb85d904e5129600b806f1491015e00b90cf070601c40378caf00ae167c8514499802e02ac0028a9914a62394331898b2bc63da454786750a7e1ad47b2431386260dfa238c23f06c507be807908d03de212c2fb445d8a5a4e62221c6a902d60bfc1ae42f585ea4a0c79a42f59ec20bd4701443b83ae4c6c36c86eb10b20eaa206c6a902d60d8a19ad41906690ff60028d9287db00146f143e3800a50e21edc00529d50f66a0c937087af00148ce43d5802e29fa1e9c00529410ec6bd98982874f0014876439d800a15321b0c00506c10d76002835c86c700141b1435b800a0d6a1bdc00507b50de600283d486cf00141eb435f89b6244a1acc0051c5d010e002804286ab0014a304107820e5d1a12cc5d104b10d4e042923086a30cacbbd4335a8820cd21a4c00506b10d1ea208a62868b15541b64343807a4f0a1a0d6c106850bb629a8c36859717842f142a3865639c213ad4312b9d096e4b282e284af401c2e14245813e502210ed3ed22e1055624d853b26b645ac0f181e102aa008a06dc0db1c22199454241df822629d20edc58d0b2a28c20dfc1092a2506de2a481790bee1fb422e81b880634e3c018417b90ea082a0b7cc8d002e2c4a06ac9d70ff902d6494892d22fd01ee5d38017158d01ae2d49166806b477c8ff4031952220a45474005806200d45578004806b01ec0028017006200d40358b21158e45645078b1280f700d403d8005002e00c403582b9164228ccb5a83f72252096cba2407b800a005c018803500d60ae44518b212e22198c8948b130cf224f2035cb2107a62bc201ac0350062001400b832b158e01ac1b281dd07c61b64b91941321ca100c42f94ed0352042c3d287990afe0e9c15284990f0e4e2a035c017158e07744818b12806b00d41cf8031000a005c51983d901aa2c4c0358add071a29a43d390c321d21aa44d386d080d71ac411c826f002e4e9c5a488a7114645fc4d480d516260f7c15c88a511421b6419590e508061aa435586af0f4a1e9c3d487ab20ea1b443cc900f218647a440f8b370c3e18b499e86eb0b1e14d434b8acb167e195c32c86790dee0de433f8b450f92203c24d87210eca12acaac816b068e157c5278419253a57fc14f82cb075236d40ef80e0806b0e7c018800507b21b6400b803515ba0e64b2587a50f4e1ea43c6879921862f6c99e8b3f00f62d2487486eb0d561abc32c83e100d62c4c1fc8f5480d716441cc8017114a22840d38741037e05bc0bd806b04aa0dec36692370546077c1d4407bade613f40b581b7166d00d600b88a71146))) (q (ReplayFast.packedGroup 6 0xc042e5419f8042075c9d3836b033e018c0eb8021274e0a3cacb94c50392001400b8265054a001401080170a6e11b464791ef180d0a962c68a05115a57f42418c24833f00849d381d706d6005cacf8021274e03e42e287fd2186018c1cf81c900ce0bd435490e9191e005cacf80f90b8a1ff486190e9140a480466c895f12b6201c8cd900f211a1fec3cc81d7033e0a3c0f98173030215242ae84171bb603342de83eb054a04ec084810304ba205438486690e6246bc36d95ca85eb07241b186d105220bd2031c02128320e7c1fc837f288218fc207800f2d821bdc2c58063085241cc21d9433293d10eea6287df039110a601083f906fe0e7c20796c10b16003c37b81d7002e567c82085c91fe61ff4817908d2342238a207c0210c7e075c9d3840f06d62d1a207c02103ae005cacf85c90ffa201c84690c3233646840e4806707f20c4ca209419002e238c35486c521d2281409d80ff02125cac95d8ce686f308ac112835a86d705ac0cfc1f1033e0a3a17ac1c906c60d7401f80a700260ca42a990788513170c29886272a79092608f8c3480630084109873311d601bc1cf8367002e00c446e91ef2c2100c601082130e6623ac0379419073e45fc1b380210426005cb9a81cb038e507c2fa81e10412047c09f95772ca24a0c0184221a1324c620dbc6891efd01be9f6822123a900c61bc824911a900860108595036e01bc0188017240e1ffc5ed92c713ca323c4298289191500860188017131606dc010806f0436451400b8a731502075c036830122ea2a5454885b906ce214474d41b78042003c037803104360fe493b90ab24a6083c0e789bf01fe0d9c33c80170436262c3cb81b68513165490387ff17b64b1c0bb801711d246b43548c872f0244942098289190901be018821b228a01ba161cff3064d0a262998854850f153c8da421d850e437a0dcc7fb0ef60be20b0c071070501b60c18b50806305840368021001e005c018859502ee481c77887fb0ffa1ffc81d908d21862f6c9638c7703ca44a4647867911d2214c89e91950d52322c2ce86eb0a9e198464385b9224a45ac6429429191100c60b0806d002e29cc018811f153206e454081ef87ee45c20dcc01703ae1b641f585ef228e294c3cf91d9221e5792018c01710da21a40368021001e2a4c0188a990a3e06e40f283f7225219e495685c90ff61ff481d908d218607bc548884905864c94915900b13ae1bb436b86d5232a00cc06885e9088e11146a741ef8a9e16e42db8491087613c20dcc01702c22a6454086d900da29cc549851f0b9227d43fd403180da005c7fd8a950b1a2a64359923f006105860b0921d023e506485581450282046c0a480ff03ca008400792770cf20fe4aa1806d2a625c4418c831b0e9a06dc0dc942b1a3a4104343901f0852190c76a82dd091e5c7436789c48373481c3fe900f283219e400b81b9037600a442985f719c2104c2718d1d12c906e600b8ce710a6338a0dbc01715262a6428f85c90ff61ff481d89d909e62a5421e942a82c30fe4010800f00da005c1b3816102ee481c77887fd196642348619195227a07d4ac486eb039e032c055865705e905861fc806d0042005c54c8a810db21f5454a8161023e08447f9837f0b5213d20b0c01700da2a6436c87d5152a153c0eb8a932e722a444808e4a80db005c0108a65240e200440f806f2252319433c806d14de3172036c021002e07bc623806f225219e463283f703ca003c0368d6918bd01b600b8a65240e1fec81d851f00da31842a785b90b6e1244a1484ed18b610f429f912508424462036c01714ca069c90387ff17b61ff480787fb2076201c2ca88f511f216f44b68d7d261617dc35786ab1e1206e4354802d17c241d462d81b7285201b4366836b0b3a125424b8161246d07be03791290cf2008400b83f703ca299490387fb20761ff447b88fb2e22487407f811b023e317ca9881bb0a3e4f1c18c831b18ba13cc2ce874d087a10fca158c5b18c210940f7406f802e0084532801718a2481c3fe90c3211a3194874910b267a01bc354816b17aa31720bac51f0a622a72080c52b0a3e2a82010c175120e05d401080051daa0aac14f92c5062e1b8c7e381e507ee3e641cf8017037a0a2490387fb0ef644a433c8101081e129410e84ad180d1296a0c96aa843b07941cf8017037a0fdc0028ed5053e44a433c84af0d8e481c400881f11c208742528bfe895f481c3fd877b095b095417c843b81fe0842207c02102ea0a241cf8017037a3f1c37181e507ee3e6400292c5062e3b5415591290cf204049038801103e10ec2078a6f0051103e0d392070ffe2f6c2ca81791e1206e4033944b240e4c2c6be86a90cf2200440f8017081e297c252d0ff2455103e00b88e1240e1ff480785f7082603bc61586110d0e25944b54101a40e200440f87ff17b647a43fe900f002e244464796ab17d229bc64380ef043a322c6be85f70202104c6428ed90a7e1cb2144c175120e05d400b886f10d6008454c8289043a2a448948679081d0876363854f03ca3a445ea821d22e60f5e22a858a8513005c54a8fe1002e05d47e38a7310de21ac0f28021000a0fdc37192c51daa44a47cc8317053e0aac33c96ab14a61fec3bd8255181107560029524832b051410d417582ea005c0ca83d71966008400b8c77034e481c400881f0ffe) (q (ReplayFast.packedGroup 6 0x2ac4cb887f15e2148468490f518962b94b888ae28d9b43d457244079a12101a35ac4770b151abe90781c68d5b030c05f80610249067e0cf86ab8d3a145434fc9b116891a7666f8017167d067e28f819f0a561a4e00b8b3a8d2332c41f78ba68cff255c33ec021111919d647b8017110119a646e801710f91976114931c8cb32d5c00b8ab2836f06dc7bd8f830d163e120dbc1b70d1e1a347c441b7836e3df22d0c5a11b2112ce6db8eff09663bf209cc1391c391956a0c9368888f0d34223424184824cba0bac5950b2628aa080c101231a05d2319d319240e2602314ce3316810eae07785b90755189630c822f27d6054a310c52b1635183e35f88e68beb1aa471140cf884214fc06745f3a3aa09fa2f7c4211db117b636397808bd305941c045e39ca60b8a188c55506222f2201cd4190071178631694748bb704140848ac28b9b08f411d82628b97410c9c294732221171e4cd802113d115fe29c885a8aeb041429b958109e9158e6c792d4881b377420692a28ac30a5431994828a9b22e415b44459e0244341bb43c7a2ca11141e343cba036417c01183cb063e1c3a28bc089039514060c186b30f7113f61b1816506b513d629b813a895b12b431f44f19ffe4f54abc44c98706353454f44af9fa60722256d4c7045e4872255d0c92dc50c861909190893316cc2d484e105aa137a24bc255157112562668b3c892316442b0446f807a22ba00ec01d0022002400c846e89074dec82d937888e31a3c7b3446faa6e51e2236c5950346576c9034447869641ec4e2444589be0b3c27044418a564ab4915443b8dda1aa40b589df138910a61f78426882f39b41978e6e881f16540d19714878b00d4b7795fc875710848928ed90a7e1afc2114349aa7a47fa1a3d3d30ded07360c782f503990c2600297ac85eb00fc01e8362846b3ffc95841bdae9e0d8a09cc33b1c2902d60b2838100d318cc1344031831e11c2010c06903ca02d40978031002e0084a0c94cf037a44a4a1580ff0cf210f482085030c2e152c00b853726321fec81d84f319ce46b466d4021804202d40978069299e00c400b81bd03da44a433c80ff0a6e4c6440388012336207c11a85030a0213ec2c585a3027204ec8e286950196019c014865709ca07246708c5d02d64d5a11ac0b500d24c64403919b0a6e008409794cf0062005c0de81ed01fe4b0c84a41eda25250640029443258a3b54a00831703da4e3495d818f048607d6362836283db407cb20861100b21b441a781c880d300c400b802100d232bc9d3800f016a32cc98c88630ff61ff481d9607125224b4a158737046a074e1438453202d01a60188017196602d40108537263206cc403880118a2466c40f806903a632b4225907305ea16ac7ff850d1af632aa0e9c5372022158c35b4069816a005c01893190ff640ec65981b318a223940558367025e0084654823506122fcc73182390d6201a42d285ab0b66031c24d84a3207e4e82034c017004200c405a85370366314498c880723360bd42c687fd201e2394055830917e608e41a48801103e1ffc8f4908d1256249c0f6816b069e42cc40486d10832187cb3386970cb219e433f81f503e214343e480cd03a610f4382806908dd07b600b8021006202d429b81b318a24c64403919b05ea0c245f986b111ca02ac11c8e630ffe47a43fe90c3201e1fec2c68549125a24ac49389290b7a07241b192af00ce1aa43609019027a04ec920855d257612ac06980cd020605cc0f684170c421c14852863b2b090bd649480ff05ea04ec0c4874686134c64403919b0ffe47a429b858d0062005c03a872b0c4e0a2409d8cab253611ba11acca929c632b205ac021006202d411a80172d6a533c894942b01fe19e4281843d0c4a27fa11ac54f002e24a449689ed042643649d7870b043e5c9c03783090b1631dc5f983c506ce09540c580230de6114c24c8f30816b00840188017016a50641fb96b5299e1b8c0de9129068e20dc50281b313b60014a2192c51daa500422082ab0392063c1a7938d046a1b421a3c01701f2008401880b528325ad4a6781bd225220dc50289fb2b3e03fc33c904123fe50942c587fb13b615542a9903b249227fc95d938d09d21b140c78362846319b49348a42816b005c49689ed06ce084c1a380b52e4e01bc63b8c5117e60e24118436b83064a8a17ec2130b8d05a6a0c921d07e605a409181210706008c03881912dcd0bd649680ff02460484011818f21290a965a3863e8443064c3638ef92c7640d41b1419f8a56147c4a5870719b501b629b89bc80c75a7428640318062075c0cf82a505ea018c0b5822080c70a940cf806303ae0e7c00b836705ea45d4036828f231a51bc9b98c5d19c2321c36c830124024c6429b80ab0ff61ff47c98799211a0c8cb2983ab03e6174ca4090750d5a0a7c06582fc80db067c15282f5073e0d9c00b858d00da319429b95fd0d52352ca1f87d31ec90bd60eb801713b62814036828f120251bc4fe973913fd0a960cf806303ae005cacf85c90ffa42348d080172b3e17243fd879903ae0a948ba839f06ce17243ff91e90ffa430c01080170392019c17a942b087a0dac35490e919b233842c9846b08265cf21b5cbd506a2317217ac5c90ffa42340eb81f10ffe47a400b80f9051e060c6328c5b2bfa22b42ad872e854b005c4ed89e5140a) (ReplayFast.packedGroup 6 0x506408841a1a8320682185d41906151f4ea0c95528f9350644b2420da83208322b3d4190acd061ea0c818686a750641a947c3a8324a823dfd41929c91eaea0c960a8c37506430d47a9a832561a3d3d4192ba11836a0c860c87b750641ed4263a832098a3d1d419288d1e7ea0c929c8f2f50649de4795a8324f123c9d41920bd1e3ea0c92048f0f506495d477da83243e23bcd41922a91dd6a0c880c8ee75064565476da832406a3b2d41920311796a0c85e480475064011467d95fa00845bb46559582149c55f445f8baa545222ad4191495105e37196d487671e3c77e432d991e198464342d7af6e0e241c9839714e50b365d08017158109ae45b80171185079eabb8cd70a363392027c1e70c02013c135837b05a60d9c00282cd27825cf400782d7077238a2166c26b06f60b4c1b382cd075e38a216bc54f20a21594a4942cd95ce0d9a0f3c04f04d60dec16983671bbe2f544e2860328c9013e135837b059a0d9c002801f009e079c1fb84092d6a0eccba281c90da244a42a890c929a9079e0278005001e09ac1bd82d306ce079c1d783b30da21bdc16b821707ad0b5e30885f9123a07220f3d419009e09ac1bd82d3059a0d9c002801f0272085c16b8dd503d2079c8aa81c885af0dec169826b1c560d6400295d7290212a4367845482730b5c6498416809f09ac1bd82d3009e04e471442d79c3638741968e1482730dec16980050766115a027d41904d60dec16982cd06ce001400f840907661b4489485f90c22190c2f288e7009e0b5c1ea8ead1cde0cfc09c42d79ff604e2027c37b059a0d9c2048005001e0b4c16b801f04360fdc89494190c86079436885f90c225b4c2a885e520a23a44473831f08be18dc05680230126013a22fc1e50caa0a4c82e821088af08541ebc1391cd60cfc19c8eac827304e471343b38c02495a135d419000a0ecc7e9867d02d60dec16982cd06ce007c00786d10d520d6430095d724ae520420484a908aa1bdc6ea837f20be00f414e826b04fe0f5c56d90b315b911561b3800507ba0fd42b085f307ae1dc456d8ad321ae2b721ebc0170eca30121d9c67d2832153c1bd82d306ce001400f86d10d7e15a422b800f12ca1db41d983f50de60fdc2db916b093e0f5c22f829487af153c00291d50c3a1154096877507ae062c3b9477583221dce10a968c8edb0014007854f1b061bda1bec37d04c2099a22bd4670766115a2f9c26f0be50f5ea0c801f07ae008a33ed4190cfa1844002801f0bf2190c2f293c106ce406c2a8837b05a61b3c4738a4f0772059482897811fa6067401e876c8ee31dc4569838916111dc61c98387159d1db682886110bf20454621916b0c6e134442346e5ab3e588c501467d8d9e19f41b386e5149e0ebc37b467d86f60b4c002867d1fb21b3c6eb4765802e00a4a168b568cfb531c1b343b5a6b242ac1928408832f22140cb851f0a4628320cbc885141214dc67f407d807a55c200fc9b3076a19f4435859511ee089400f800d045622340cb802102ee22fc10a8e151c360cb403e467d8cfa0ed447b89b3111a5844112822b004222fc0d681d107e21d647ef9297109a04ac0b587fb1c56170c367970d128519f61da96111366252c28f867d117e06b44468113243101fe00f800d00360054a20807e8ebf005c443475d9fc23f8c47f47458226177e3a28402876b26cc1da85df0ebd19d64f5857b2be9177e00b82290456221c2ef840910f1177e00b83e91a025ab420181cf0b3e16343a2885f0dc6226c08988950a9e46d444b43b58eba0e7c00b85df003e003400d82270456005433a838506ce01fc1da83010de63e5c7038f208ebb26ccada875c8ebf005c454475d802e21e21c2c22704560fe41c2474d84520894a4a933100ad0b6e16d932f00ad1d2e83c81ca8e8f173c9c147458f4a1eb4095910f2db607fa3a1c64b04b11d06a0c822925f11cc6229811d00c91cbe6c38f2b04fa3b5a396cc63002e2c0a369c3e70b1a1b4a395c91514dd1c960d689788e4311846d0470b8b225aba15fc2bf05bf0b7c02b47098d6638ca382c01707d22ada170c2e11b92015a380c3e72bd51b363928d00880f1b142748362846b142428584a108a243e413a40ab8226043408592a480af015c00b80aa80c70e2c9874057846a02ac02b83e91569015e055823500ae0f9457140578156018c5108af10e02015c57083950d9a101a380c0ab2f0a08d2031c23500c6307c55a46f98a3e101a031c23507ba018cb758ae507c202aa11acaf1046a143c28f8aed0a5614c45758ae909362744b4e90728da71fdc8db46cd80c6147c295853115da2bac8a18ae8846b2d7405541ed951608d2031c6cd15c6265c578806315d214cc43f86d315ca02ac3e783e5184e1be43fd8a2115c204ac96a8ab503da533a37cc3872a9d1b4e578806315d2265c05591690f9d1b363698ab500c62ba44cb8af101561f3c40387af10fe5c4436646d380c62ba44cb8af101561f3c3fd812b03ee4b3c10b86d280c7265c05586f90ff604ac0318ab5042e4b549678ae30da71b6c572406381561b4c225858b0b56349c3808ae307ca353410380628e032bc437c88072336200440f86d30896162c4cb85a30a6e490c6a885af27a649dc9a683f904211be65789319132d1b6e1fa88d88dab49a45b646d395da265c57886d3156a1a04b1546d395da)))) (q (q (ReplayFast.packedGroup 6 0x24522c3c15f0de6161c11282b9101a0afc7f988b907921d1a2c3c225007e1e3c1a9814b049a181415f4455a9a6008a1c5c11711ed057e379815e85bf0084b93817482bf057c11d830b004208943c7821312260e2c16f84550a76047c1ec4455abea2ca216fc38b044a057c11d878f042608e4185802109d60b7c17e8f5485bf045407782de87170c2c1c5851f071608940af823b0f1e084c11c830b00421154a598383245e0a343b2811f022a2ca45178aff0f920e5480e445591a60794108811f16520f94587438b844a0c2c010815f04761e3c1098913047211541c5878f0426008491787650b8a047c4038b29145e32fc57f445582be08ec077822509d6045422a82dfa9664a04917901f0f921d9416f811706ce0c640114455844a0c2c010815f04761e3c10982390717234c17e81e5042205247ab42fd87aa28a457c838b16110b4e1ea93f682bf03bc0af83f705fa0b4c271853b0b0e0b1422a91708b0f14ec08a83f70b0e0ed40a4917085a70b4c1648ed485fb0fdc37181e5009a410c10883090b0e046c3a0415f81de0c2c0108679044a0d9c0af82df0c9e0adc06380090032078c17e88a70c4a0a2459289250e2e168c90b46b587324c52312c225061600841b380ef02be0b7c32782b703c6002400c82fd114e0c2c112802106ce03bc16f864f056e078c004801905fa244c06393d50cf20a24312853f0e2e138c0ab85a30d691896b2c8b1882bf0c2c01080ef0cf2195c48b82130e66057c312892315be2b4456a82578db2095a491c367051247bc5854917861600844538657061619e411289170042289c90388010512207c58c86950a3e450c58e49178042244cac88b2f146a0f841cc84050f5a443c2e18fe116720eac5a54913922605d2453cad3143e5d2c568430b844a0c2c002800f06f60d9c07782c505a607941fb88a71baa45c408d811f022a0ed40a484e3009a008c2aa83191f32162caf09021122d24764918a96922f245c48e868f1e323cec1728f72923b3dc478b82e51e71245e7ba8f1b05ca3cf2470cf8b1f021a3c7c343eb87ca0fac658430b8de6245c08b830b109a0ae4406c80d105b050415f480d844a203415f430b8dde1bcc48b88e1022a1154112891d0092013411d800b04860c9c18596992e7a20b248ec1171fee03bc379878f028a0afc3e486110c32347448a801705362a9a22ac11702361bcc1128ed520b2407c30b845512334734011445582360894005804d08aa05247f549178de6245c008821122e216bc7fb904d05d5245e3798ff311c204541128187122e008c48c824304764f7c48e92c5243a0c9248ecff705d5246642682eb0c321a1c32182be922f089437980090ec920b60b78915002e32c46748a9707d620b248ac8d31ec1238629d811f09364d6c37786f3042216a40f188e08573181415c49138756076a488c4e309c2181424e867092072bec3138acc91ff23fc5a2851b166d23fe298851f166523ee34c8f470b8923de07381e32b4d23ce022803f02ad23b600b802119d923868f182250046061c02684e091bb104c2aed0b10ab9236613b8f1091ab0fa408285de91a313a4362835a85730ae4830445f8572117a465c2b92729215e15c933880af215c02b45cd8b9a015a32ec65d00ad057e0af80568847108c02b43ab8756015a2f1c5e300ad090615c824087970f2c02b44998932015a461d33300ad08c611880568fc71f8c02b4495892a015a00ec01d00ad07560ea805684b7096c02b48c18572545a45ec2b927e122e615c93f88ce70ae433948b1857222c2456c2b924cd1c3e387805687a70f4c02b47d38fa6015a453ce9100ad1f263e48056914b0ae46a141c1857207022c3c58700ad0ec615c83b081f70ae407d48a385724bea320c2b90c81228615c8edc913b0ae488d489785723e52448c2b92931222615c8ee6910f0ae489a488585725872441c2b92e3d220615c91c890ff0ae496644a5894a015a43ec2b928010ad615c82b490f70ae4b1c4879acda015a43ac2b925a521be15c932a90db0ae491e486b857251ea3d8c2b90f6103de15c80f690d3512c02b47a38f46015a431d42f00ad217e15c93f290b70ae49fd485985724ffa42ac2b91f1d214615c925c909b0ae4814484b85722d9a424c2b92725211e15c928290870ae4996483b857240aa414c2b920f91d8615c8760904f0ae48164677857219da335c66b00ad0b4e169805685ab0b5402b423b8476015a121c24300ad094615c825085a30b4402b42c7858e015a078c0f100ad0b261648056858b0b1402b42ab8556015a156c2ad00ad03a60748056847308e402b424b8572092a126c2b904990abe15c82ae85c70b8c02b42dd85ba015a336c66d00ad08f611e8056848f091c02b42d985b2015a338c2b90ce10dee15c837a81cb039402b40eb81d6015a154c2a900ad20965a9805681df03bc02b481d9f4e008a40acb2106022c4a407c30f06b52036076878e9013273401089948feb193c2f24235a83208d22e6d4190b991976a0c865c8847506421143aba8320eaa3f6d41911d90f2ea0c83ca83a750640e942fda8320bf23f1d4192d351f7ea0c938c8a9750642a54449a83211220aad41902a909d6a0c827484b7506412d417ba83205ea3eed41912ed1f56a0c889c8e9350643a4470fa8321c3a36ed4190db90f26a0c83c88223) (q (ReplayFast.packedGroup 6 0xf5448a8177152e29cc5208a9302020fc40d693b125d124565148b2d16522c2455e859526860fc4adf43d5800a0f5474348ff82da24547fd8e188ac30014b1983671baa1bcc74941a18d9e23e4002801f02da04e42b088ff1e7e153c35f86c30ad20d9c14a91bb2c664dd41fa94c706fa06822b0c16d11f204e4002801f0a2e4c4c47587891d3a151c2a285610936010c3f184d302c6003c2db456191f205b409c86cf009e00141d2959b09c6168c2b483670a8a537c2b0491582da005c0718ac7143a433452b49138b12071c1a181ca91ff05b4002819b027123e63678217042a23e404d8005053a18241b3833507ea495c1bf48f9842e085404d80050d9e0a6c14e86092c625daa47bcf590d123d72054c459015122e63b986f6826b22e4094857c826704cc6b94131826a04c247ac9c11c0922e645c89ac8e4b1d9c471801716ae2fa45ff8bfd07e21c923c4c6e501c61e2403d48e39566038c56948b981c62722027c04f02d908660b6821907ad1ef649c826c8ab700cc82a855b0f7a1c8c07088b7802e00a4674433b9d963a9419d8e748983134426048a7914e38c4783833d1ded229e19f8e670676396219fc339067e3eca413c5ad2b9a0f42036c82700da1b92413c52b0a5e280a036c8270eba55e4036482799be55e43ae47f39652038c56147898a6e14c44dc47018a56147c34987008ecf2d7c0718c048ebb1d74672852314051d7629b851f13fd1d160b6942d00511cb60f3801711fd1c6e35f91248e0314ac28f8cda8df32e9c28f8ba28d9b2efc0718ce4833f2ee466f80e381c60e7c1b340e381c6067c1b3830b06f6067c1b380e307d219dc12f8d2903ee05b4002801f009e0fd41bf83191d16085c19a87a3256e556c16e4677abb20e02257c03f09d20942185c00507ea531c1c1861902c24fac25793de85a70e0c368816111c63f4c9f2419f87d2067c1b38017162a1b8c0b7816d05a62b3c3b896a321ae1be4afa87f316222c3c2bd81cf050e52bc3308b0c85a7067c00b8b15033e05bc16986a90d990b4e00b90751616164cb5640e38616038c00b867705a628c233bc0e3002e05b43ae8a35216e167c68040e3802e05b45198b4901c62d32185c30b0cee067c0b7867703ee005c10a8a3307ea0fa40b683951d4119de33b82d387d20b4a33bc017146a067c00b8005144a531c1fa86790cee005c002801f0d7e1b0c3c38a2f0cfb0fa43a246778f121b442dc861f088228b2185c3e9002e0c2a319c017160d0c2e1858a2705a705b42ca8395262906960c58022833f05b41c381ad07ce005c0cf8b4d295e22dc00b819f02da0f9c1c381ad169a2f3c38086b3169210043d2812b039e001400782870ece2d120cfc3e702da0e1c1bd81ad08021eb488787a50f1a2f3c0e78017000a007cae295f10b920b4c0cf81a5122618ca0cfc00502da57c42bc8593001e005c98c852b0a3e067c47f82871661067e002800f06f605b41c38017003e19dc4d283ab033d19de14389a323b254bc56b42d387ce05b41c384010f4a57c42c987ad221e172486b812b2a8e03fc00b8b350a56147c39c8fff168505b6002872d05a600140b689db0e3619dc08285370b92201c8cd84f500ce2be410b89b5039629920b6c67d004219dc169800502da229c623416d8cfa00840b682150cee0d9c1698005298e0fd419a8c6107063f8430c87fd211a42fc0b592b727d607220b6c67d004219dc0e8836705a600140b68c611172311c1fa8a59104d22e633e80210cee001416988a782da4d8c630416d8cfa008433b82d3000a05b46238e5502d619f4002816d06f60b4c6328c47004219dc1b388a718ba14ac21d9664914f153c371801f075616e46c587d518b655dc93a416d8a9e0d9c371867d004219dc0e8800505a623d447c801f066a31941bd8a65136a481c3fe908d217e07cc0b5802f02da10ec62e81070b72362c3ea8c5e8877430c29586610875209e8518a64901b2204273471b804219f616988268c731ff438d880085a7005c002880d15f618e40fb82d30a9e0d9c0f2801f07ee2b9c453867d242e152a453c005002e18e41b381f7160a0b4c4068afb28de2bfc1fb8ae70cf2005ca28872b13321654b5a8a22901b001400b863903ee2c14169836703ca164c2e187fb2076003c1fb8ae70cf220343958afc901b153c2dc82870b6e53ec57f4639802e0014582837b0cee007c46a89990c7215ec2c6859316022bec1d5871793c22bf231cd6ad0ced0b4e1b386770e2e2034010800515f20fdc31c96eb05a518e600283f715ce19e40108999299e03fc31c9144904f001457c480d8042001458047178cee00840028b01000a19dc0108af921563f8440387af243a03fc1f994c70cf218e44cc96eb023e05145118aff2c9606ec35b8acd0cfa187c0af829c8c733f84400881f100e466c09785370c72086a33bc00516e6005c55b46258aee552440d458795ee005c62841319c0a04c46e9438b99620c2e00b8b2085971814338415f8de6057c3128717114e0ae44068ff30b0e0c2cb938ed507161bbc01088b9104e19dc193922f022a0b2c29d88f291733b5494088d305fa3e72453c37b02bd1c5e428917110a9189637986ef02be089400286250c9e25fc42a81e3258a4ed41a686d1080e18443d4462582be0ae411286f3000a161c11f8ed5061600844068765245e) (ReplayFast.packedGroup 6 0x29ec28d8132922f2794502899f11f226dc0e88a03074220dc48b816b140628148fd8753025610ec3fd89fd0b8646344fd491791f226dc72a899e9207087420448d9800a2472000c97d000116962d28e7e85833edc1608efa919b002412648cb922e3012294caad0a5122a635f8786910f363446c8f5290ff21d4495487b8e72149c66a48758c9e190c16d486b9152005c4ae4849919e005c46647bf9316005c4c045cf8112008a274cad7164e0e3458644df945a005c54840c98192137c49f904289bf137c2a780c9075a08946a5800511020b4402784e92ebe0a6a274c5ab0aaa168c240808d0fc6139226fc0c9051a0a2c02684df039259541ab86d089bf153c06483ad051a137c10d8d2689bf162429f94a8819324fc06444af99c2115600b8b4081931154257822509be115401f85892b5a121c27482c510ea35140279751259616bc2d685ab0aa615541b3886b049e173c424808b004603243df976107a20c9482286768f7f013c3df48758b5e16ac2aa8087028e0324011486b8142027c424c21b0f7d13a622a803f10920284274824e9093162422a95ad090e34b40a8821a88ab2124965845509be21ac02782c51a8a1efc2c4848b0bfe58c2435c58909161b3c9658455038a21aa424c5891092122a22ac58909161b3c96581c908aa21ae2a7891b127620aa22ac589091617fc24492cb09be21241628455049e001c0b685890912122c2d781c9042a086c0a4821110d6352416b93e5070121ae1d796c088ab08942d785ab0aaa162411d828d0392085410d845502920322424c635110d1efe68a8d351a5e12d448144df808a162426f848b0c6a598a26fc5892b5a121c0a684df2e2e21d226fc58909be14fc43d893f1092232c43f85ff0916028410d87be909324fc43d85ab0b12168c273886b109200fcafd493f800a352a481c54f1a2a34bc69b8d170166156a43dc5ab0b4621d4273804f1a9521d61688d4a89bf16ac2c485a309be1384244848710be0b52415ca95002e28c2406c15514c91efe1bd8d2c8e33229426e97188d5b16e4ac986ad24951c5e37b8ae710f500b6232882b005a1c62356c1d30d591c462aa816320a11c161a5949e838321d40e0880c8dbb1814024824c855f21d41df80fd90ea21ec07e82ae8bdf055457c40f3825e03ca2efc4d52e2d07060e080092c4d16ce289907e8a970e6438843d5871e43520dcc4930a260fa408983d503fe58242c195c282ab152c2ef94c707ea005c0dc899902aa2adc08287051606085c2d945df802e06e44cc8155156e2bd496a812b0ff64c6458145b38a6e3afc8ae8df08a97005c0dc899902aa2adca2b85868373005c58181550e0a005c0dc90d1003e3f842e18a1916022bec57e87bf0bde152a0dcc01702aa2adc38281b901fe177c58141b9802e2c0c00b81550e0a2adc58295b515ee531c57a81ad0e2e06e457d85932b7e565457f41b9803e3ff42b38aff2b922c020aac01703722bd40aa8a23160616542d98c3b0b8916ce29585370a62147c57e85b31331055600b8b03002e251c4cc81550a5614c428f8afd0b672bec8a18afe82ab005c00789471332084c86c801f12aa2bfc49f811f04921ff440082092cf62bec807881f0b5216bc2d987791206055433c8afd0a1a0714229816b0dba194c5804955802e251c4cc82132e6a1a0457d890312a3208c88785c292071a5c4758902928f005c58181b91c9a2bd249fc0170426092458185c315f506e649f921d01fe005c4a3899902da003c93b8ed50cf20a7c58185370c7e172412981b8928f003c93b816d127e487476a811f243e18fa49fc3f90b0e05b41f08f6086a702441a9878e927b48740ca90aa8f4f0de43d343b587ee0ed2222c32b088924e62919010925b5984351492ba7560b6a3f6c09d2a15091e10987ec8463091c11849278a364a6241dc38510751fd611487f48e63020c39842bb85760b72351d33105b10de61bc801e86ab0d5400f422b84561a8c2f2483dac9220f2492c26f153d1c3ea9b870e8fbb00143ee443388660eb495582e3a75a0b8a3b6c76d21061792491c5a72f611b56669801716650b9e79c82e71e2d0036004800d00161b5247ac0f111e904ce59c801719b104c60988d91026635d247ac23b05c504c609888f491232244164491780422b4a1e7c793079d2456458973d2bad23fe10a88fe8feb18443fa45678bde1c6c3df8566922732340108b0891f3280c010899e8fb721d42724561910a055a21ac5fd08690f5609587fb0eae1f6ca3e857724890c2e08981ba85e707444df816c83430d9c1858101809e001400f88f90342145c0808367075e0edc1dd82f30396071c18c838314b2244c04a856900460a2c05e82dc85e7439c0e341a182da068400b80e300f65ac450e41a18d52001400f816d06ce040435183af15ce06845148b2d165e2af42ca90cd240e068c8528b2b0ff6167c361812b0f0e07e408987f283431aa4002801f02da068403d8a9719da4d3c0bb8ce90ea21b0c3a9878725c21b320d0c6a9000a007c0b681a114822a64a168a950d861e1c549851f0226172490c87fb0af630b485241a182da23a40bb92072ade29da080c6cf11f2013c0d082c50476040428b8e93000a007c1b386f30f263752080c6090d52001400f816d0ac223fc35f83671c32327474987870de637540e7879305e6))) (q (ReplayFast.packedGroup 6 0x267c29b82412252533c33c80ff0b921fec3fe903b201e08dc8208b250b1650acb8085550aa62cac59486b3248e377427d87870fbe05ac1188b26846f2cb44cf8537165e0d9c001837b04821724400881f100e466c3fe90c30ff640eca679129046e1b4435484570dd202842cd937713e62ca211bc367299e03fc894867907ee07944cf8005001e2cb4597837b02da13d45378067164e4ddc10e81150e8e102411b82c50d924b0c7154241965a2af40d08759161106860d086d0846f16e4061942a83a70f841c541a581d61e3a09fc15f0ded03ee52880e31649037e2ee82b0810b0014042823f0472037c42a80fb034a081c09f41a5844a1e3c15c882c81bf089400292c51daa0d343278274810b0014042887503a608a40d28fc7258a037c18b879e834b593c0d241d3800a3b5416c81a5028204fa042c00510ea090445888c1113a117c3069153052a0214048811f0431069607d800510fe0694002887527825b4ca4385d50de61d24a4141a581f6001443a972701de1d3435185e30022002400c82190c7e0a5425283e3126a1b7c9cf81d3224d03ee11c823f000a21540af81a5044a086407d9719057d086691d83f90ec9069611c8855000a1bcc175413f834a4f54905813f044a08fc379878e827f0014149813f0d4506961c283f925021e3c1b3935906a6083c08f9433064e08fc43a860c833f14dc58b83e5033e16542c68593144e2c7c58c8d09162e10148db838715a2509c2f7419f962e0f9486893d0832f28a40108a9682cf232c482802112b105960b281d71479059653e8abc826b06440d240d9808a17fc12840518432410a021c167056d009e028816c804b058c9c84003804a009c31a862d0d9e000c06c8005003e0d9c1bd804f076e0ebc4a3804322e241042c585532b9a1e1c91780b326ce0aea021c367128e013c31a8005003e04d402185a302ca239c33b878727cd05962d181352ed60d9c1db804f000a0aec44c906b0b7205b414981c301361e242a3833a80870ee431680050086573435284b90b15010e1db8005003e239c3cf83fd00860aea09acd190645009636780030049009e1b386cf000605b401389471bad009e367800301b21bcc013845720960794002837b0c2204d441380ad009e05942878409000a007c16e819f0f461f8cba28933032d067e00f8019063e3fcc2f280b31fe105960f28005104e10240b682dd033e059499488a6833f001400f816d0f461f8cba2934d1e06229a09ac65d076e293a059c11f203e045416e81410769009e37980d9009e0dec3678003004d01e603d852b0599009e002802711ce1fd416e82d300f2099a013d04b000a05b4013821707ae375c7ec95cd0165009e8258005004a573401380b3a0e6045203cd06b0645009e0028fd923fa0c8a012cdd702d9000e00295ad004e595c02481c900f2009410a8005004e410cb2b800b000656b406c80b306420c941d785d90c6e5beca1940b3804e115a012c6cf000a009c82196570092271403c812f004a0dec16882c5009e05b409a8e1d1d0636b47548ea31d5a02cc2ad41359d2e0cf46d48e171c4a3884059863d096a037438f87230f6e205c3b54079800a009cb2b80492086000c1bd82d12b5a036400f816d0c3e086c36789c506ce251c74382d7095a0c6c3c3944f026a067c2be83971315009e1bd828d00060b4400295ad01b2009c30886f30c6a0d9c03c82372b9a0964a6e811484b3573400f878706da0c9211bc28d0705067e00b80e3158e1fcc35b8a5680f305b400286772b9a162c820917102ae04c4028c99301c6245a013c003128e0d9a001c005033e0124b2b8367051a03641bd82d1009e0b14ad6801f0d9e18b431a87a70d4e0e043cf80030b52169437983d080071024002801f0f4e1a9c1cf826f2caa05ac027816d065e06c412c86f30f0e1934325872d068a1e4c0ce80510a2e08dc10b84a909ca04bc0a48003204a009ca8e816f00f61b341f881131b4d009e01380790e261c7406e963f016637f470083311bf5000e027816d057a0b94001871f0e2a362403cc02700f10b961728dc51b8e0cc46e542e59b9a0b946e042bd857a382c19b85d31bd20cc46ec45d3800640dcb4843379e820cc47a4425984b24c041a2819c865f5954b1987430335086631a9032833f1b3c0cf8e47065e05b20cfc16d065e3d7c0b683371e95036610c85fd0bf617e42ff861f0c6218bc0cf816b0caa005c22b836710f6174c49d8bfd01b22d5a43dc2191ef20d9a32ac36708ae238c0b68dd70ba70ebc1db83830576010c492419f833e115c0b68323038e072410b81510296229c271865501c6557c596419f938a05b400b84570646071c0e4821700ce05440a588a709c621ecaaf819f030642e466b4457895a0d9a161d21d05850c8e22b816c843305b42fd85ff000a174c10c8fd91bad08662e985ff0bf62554002816d1c560c8cae68325043217e41db82bb0bfa2714b65816d1c560edc15d80052b9a0dec0b680ef08ae16ec3d9858a843317fc2fd800b15ce18c4317891f0392162c10c90412e51256612a8b08892f005c071849692ab05b40028ddf064638aa2adc4b50ab50cbe4aa833d065e3d424aace4f066239124a3c3af15cd24fe062902686b316acb1883592b3124ee602801715b924ae16c88c905c52476112822905b5246e26a97188267) (q (ReplayFast.packedGroup 6 0x42ac76a912901fe266c14f867907ca1e1462041a180063d920bfd2170ef905f60018eb482e32e9c66b8ce503be32c20b6c003042e3a2206fc00301be216415f40df80060afc06f80030bfe0afc3fa828d00060afc423845a82d341442f840c5af020672021c0c50085043e004810e8253085490140f7899e011c07b410f9d8625fa083c6490ce1040683985ab249903ee07d8d9f1f9a11947e840fb81f636742338fce81f7118c39040f9862a008a071cd551aa61a246ab40d588e23d92068d63d20f20a6a05bc34b2ab902ce324886c809f000c74440278dc60ad2002c5170269000e1bd8005004e000c080400d856e3fdc99d4005816e02cc013800d0006001410a804f0f0625c40388af2816f02cc3548027001a00140cd88fe8167000c368406988e61502030cbf314a627745ab404f8cb224ec47180e305e6294a019c3c109625ed47d64027804e07bc1b34027804e0034001816d000a0d9c1bd81e522524514027821b0292051408f81150e8e00cc030819b0d9201a40598a350e162d2a059c1db23fe201c3d7816d016620ac35988e081674a1c0b64069969a28cc5a4817d10b90186001854f1f92535424785650da100ce89491450436047c33c80ff032e2cbc5968b290b2a06ec8ff8b270ffa057c80780b30466185ca158b2a804f0034001816d002e23b40108367032e0fdc894802719ae165c01990412856214c674403382da005c0cb817711da0d9c0108005243a3fcc48992e52622236439f859f21861d4437586a9115622ca013c36707ee45c41b391290cf2008400b819706f623b4002801f02da009c08f8ce5228a05240a28853091a123c674843d08260eac41a869c804f241c1b3400d800a007c001816d0066005c1b3800d11da00848a296b507ee280ca6780ff15ce46b433c869d004e33a40c194250d6627642bb858f0fae335c030907326ee168c05b83590386348a030cce50eba13ca013c54f28561cdca6a844d00c21c6c088400d86f6000c0d0803306f6005c0018101001a1d9c646816d07122f92006c00300660dec0808017000a003c0068027042e013c00f816d0a6e4c643fd87fd0256423403481d1285a3f5485f828f22ea05ac068951f1d2620cc4548bd481a305b46448c0126e60e247524069842e005c53b8659235a06cc16680290e6e01a446780c3825237b2034c54f0afe475448f827a801b01a4019801702da0034676942d19d60dec00180c30a62035407d40c3802e05a46474069806600340e8837b06ce005c001816d020201a406181f10a3e17243fd87fd211a42fc0f9817f02e2034421d821d17fe237c46d82e9020e30b2068c16d211a42fc0b8817f2186147ca168017129e254c3a28c8b0cc203440d680f913ae1bb490c845920ca043c97e421d806617243fe908d217e1fec0958017000a0744001854f0876547c2dc85cb0be507c60b6942d002e338c64480fb02d32a8c2e440fb800a007c39683ab0e01030e0b6942d06f6013c00b970d01f6013c60180c30e4903ee0e8801701f632148fd838902561e443fd857923fd03ee00b85310b26578c746832d1916030e077887080d304040e8801702da32343b3838900d21b34b868cd7120a189c1f891fb0ea61d54846876f21ba07c4142833306e901a608081d1002e01a464683dd244624143ab81130efe5b3a034c01702021d9c6468417081500360198017174e05b453b81b314ae153c1bd8b83009e000c00281010cb200345d1970d14a2475431382551e31003632c851f0b92200440f868114de0a24166800d14a100ce001816d0066038c1bd8069158e068455c83870202587c471899302da038c55c8387158e125c1f283ff0f4a1eb43c6910f231e170c2e280fb0a3e5c343f9406986ce0fdc118803306ce01a40618b4502de0f940b68387000a5bac4d484010f4a08743bd81bf053e1022061c16f07ca07940b68005183a58343d2877b001e0fdca6786f701fe19e428182fb0b160a7c413406984620dec0278367000a007c00186d10e660fcc90e837f063234a433b89a90776017c06192ff25ee01a430381690fbe02540e4939115ce4ddc27d8503166e138c2c5853504d635c2118c2370462001400f8246846308dc1188367000a003c1fb94cf0dee50ac32d8503120508de1188367006605b411b972704824fdc1c38b150b8e1acc8598fe102d6201ca67919b212d0906019816d16225a0c41b4237846200cc0b6877127ee2b6c5f18b108463000c36883671ab2001400f87330cee0eec06192ff0c0e4bdc90e805f06320fcc69486a906f6013c03481690fbe02540e4816b113242cc5738b4b106e19e427d93190c72138c430416980be4d9c16e40c3a43a0fcc0f2854f2856058406181690ad21cd207cc51f01f233542e28a5b0ff50356b868cd880672cb4597837b009e222c44783670006001411896b5157a0684584810111c608dc3f9851f04822c9404e800d164e198424980d50d024a443e6870d0fae40ec2f586230f8e430c3fd84bb0dd61bb42c280330dae1a6c97940d5887a15dc24585c508260352006c09d01de1fb48c4853f20c6003412785a08483147c4334237ad6a238c55e8b2d009e05b4b8680fb0a62164c2e187fb0ffe1e348f48a010c4e578c2c0866108d22c9c20980ef12d5040608086d0846300145968b2f06f60d9c00f800302da) (ReplayFast.packedGroup 6 0x5d8a15ac2b50a8a0f3472542b5802e1ccc5158b3719ba4882030c061002e24ec33482cf0afe0f9415a8659035a23f450f835f0b1a164c56d8ad515be27ac3ac899507562b5c2958a190cc206e44008ad9103e24821afc06112760b3c5b4857e856b0184167857f07ca005c49d82b506be282c50f435fa25216940f283f72d6a084432d8cba856b0184167857f07ca005c49d8669056a0d7c50f8adf0db21bf44048213175e2b34b0689af0f4a073c2ce903b041203fc08f93c715b10d7e167857f00c2357449d42cf80c20b3c1fc835f056a0f84264435f895a0b3e0308017059e2b441fa865907d21322167c65900c256d449d4061859e15fc56988cb16ae074449d8061180616341af83ef17e6301c8ac90a917c10d7e465893b00c2300c7f087fd218642343fd87990b1a0b3c2bf8ad316ae074460390a917c2456415a910b21d20586221884e80c3018452982cf0afe2b4c4658b5703a2153c9d3816117922f8460383dd07ea0bfc15a90bd18520d460b586a906a20722167c06114a62b4c4658b5703a224ec3348fdf07e24b6c0958c030ff617248ff859317fa286429b8bff0e0e2722030c06117fe232c5ab8ad31276481c8d589b51002207c8478c0680c30b3c569893b11962d5c4da80ff1ffe2ff40d881d1137e2f84030979106e215fa167cad311962d5c49d95bd1369050e0a189bb0dca06820a1c64b06be0b940a181a583420cc423184a482870b3c26a814f02860ba414286f30ce6089c0d2464b86be0b9436589bb029e050c16782e90de6083a304c03b007e0b8a2fdc8ed165d177617d85d7a3aa059c1ac45798af2325a2bfcacf002e2fa2160cb2700421a72126c3632f021752125cbb7004508fe0e9869083e706240e4410faabe14ac29881f281fb1b4431686b123b208840189443286209d43e196730d721624229853b00461e4c2dd876c81a326cc0f280d104ea17442eb85dd03be17ea068c9b3175e03440f282111f8e4fb40b386e30b4a1bdc32d8d3b0b1503460f282111f8e05bc4d983e501a224ec9f68c5881a307941088baf288600c43ef82750ba2175c2ee86e70afe17ec1bd884b2c820b049da92ae816702cc30480d1049609343b088bd069a03f4367810f06e21694325816d1222013c0a48272821f001c15f88c104d22bcc32b81f1056903f607e80b38ab602cc17140d190861824087834d047e03f415f886d05721b8436786f7057e230417d863d0db619ec1fc935501a2008cbd78207009d1b6e15f88c105f618f4452867b07f24d540f180d1004519ee0278811042915ce10a804e81fb19ec17d82af01fa15cc42687168cf7043c1a690590d9e1b6c25c86f320b219ea36dc8550cf709440e0c67b05e5043e42188810db6043c2dc81c0821f210c44086db021e21ba36dc915057d1b5e2a081490a1912d66768a992f4a2ea21e0cfab1f6212d41e0445ba03e0aea001c00308b51b3600197888d97000c49b40d580060352094c003025119ee001867a8003000c00046bd80062472352c0032f0d1a8e001892a8d37000c43f46778006221a32ac00310e9194600188f48583000c1604433800610ca326c003125d192e0018922879f000c1e74645800629aa1d9c003076518f6001874c8c73000c42b44b3800612ca2f1c0030bc509c60018270888b000c22243cb80060f2a1e3c003078d18de00188c288df000c23744838006120a24ac00309290076001801c84e7000c139425b8006096a318c00313110a06001828085d7000c175462380061fa230dc003287d183600188ae8b83000c2e045fb80061c3a2f9c0030d9517ae00197668bb3000caa845d5800655aa2e9c00311410a8e00182a28b9f000c49645cb80065dd215fc003057d0d4600183508b8f000c96245a580063b522d0c0031ddd1606001861a894f000c253457f8006590a2bcc00310f10b8e00182e28aef000ca9b45738006518a2b4c0032829156e00186a28977000c41d44b980064582258c0031e5912960018f62892f000c7584471800635aa22fc0031f85115e0018f6a882f000c7dc440980063ae2200c0031f2d0ff60018f3085b7000c16d43eb8006387a1ebc0031c910f460018f60879b000c6b243bb80063ed21dcc0031f190ede0018eae876b000c72f43af800634aa1d2c0031a590e5e0018d5a8713000c6b042d980060b621bdc00307990dde0018f4c86db000c7d0436780063db21acc0031e210d4e0018ee08697000c7904345800635e219dc0031f3d0cde0018e9e8667000c6e7433180063632197c0031c250c9e0018dee864b000c7a9432380063652165c003059619143238d4b0b6d0c86331825085f7000c6a542f380063d9a174c0030ae50b9666b802116490b8600b802119c90b7604d829885af18ac83642d389365702168c0031d650b1e00186a309aa0b6a162c3f511dd0af60018376856b2fcc00b8ad08563000c5e842a182461e1ca3842938bde05540108c62851f234c00b802107d6244a142c0030d7909ee371865084cf510c2e74259ad6e162a128c0031ed1093e001804501e2214416d424780061864b7e88f105c1090600b8b36846f16dc371854c8467011c425423188b20e9210ec85b058d07ce00b8b3083e3000c1508f350f623da20efc00307ee21f48b841db8f7e086c4cf89a903b6264cae286db1335076e0018017299e))))) (q (q (q (ReplayFast.packedGroup 6 0x114448986d103b21b043e48246843317ec33082c10cc608e432b81d301a20e7c15b86f3042216bc0f18ff705760bac0788227209a086215bc5fb0cc20b0413d81d32e5610b437280eb0a8a0f5213dc5fb056e0944331827a856f03441cf81d3010a5cac14782b70ab21cb40758681082e11c422f86f109a2232417442b7a90e5c64a40823907da1b3ca41427b8cae19840ea80ef0581094e8af850a83a7074c08f86e503420bec18642478a8e0682115d0070f9d074e07f80d10bf61b64055872d01d6249c3eb903b0f36430c3fd93b9165a075c533958921d21bac16086a90cae074c47c90ff05d9074e1cf811701de178c15f815f053e09ec93b828f0751034602f80d10bf503ae1708b2881a303ac1c581d301d6017c05594cf225241044839129165a1694a6780c107ee15dc2e3858b2856154c674858f284a318c7e380d10d8a439c3c38c310391074e07581d300be5ad41fb86e301562cb40cb86f703de03fc08f904119ca249c3eb87d9201e47a427f8c05010a318c280942b19d1074e1c580eb8042074c075805f01560fdc57385c31002207c29886790b261caca0686950582195c077815f05c5074e05585930042074c1fb85a50b8e2b9ca67829f0cf2193c82080ff00be567c2e287fb10021dec81d881f05f2492434b82531652187c342858b0c7e1b44ae686c50455074e01080eb962e017e075872d048e02ac0e9805f0b26171440387af002e115c34090f51639017e075872d0156074c2c985c51002207c123805f0cf21a5432b869b0342057c2a041d3848e074c00b80eb168a1a04190845681d7017c08f824701d65cac17480c70a1a1624bb5800281d7091c02f80eb0d060d7c08f83f90422083c0f182b70342053c29d82bf0ab6181433740eb80be047c123850f07a20e141fc972b04220f6434181e311e60adc34d855b01da5c6407543d1848e143c02f811f07a2142406382e887a3091c1afc01711a60c8637983d085b30b6415f823d02be19ba123c3f7048e45c218bd7190641091e02f811f0e5a0fdc7f581490341017e00b80ab06be017c4d485930a6217143fd877b048e1694a6794c7053e03fc33c82f904a618fa123c0ab002e017c4d485310b26171440387af21ea267202fc35f048e017c10d804e80bf0fe41c2863f07be200c18b805f08861bdc2d686e127ce404c3be87df006209a2221c63f062e4104213c2fb0b150c5e1fc838504225cac2d793e7209a0c5c73193de87bf18fc1fc837f0156003cb6086f70a6a162c9f384f70341091e1af83f901561b8c2d285c7299e12eca63801d0c9e410429a858b0c7e12b42e683cd279a091a1ddc3e50f010d7e00b80ab07be26a44cd853106be26741fb83ba86bf005c1af89a883b7005c4d487bf03b635744ce43df802e02ac2138b1307be0fdc29a83bb87ca0eea1efc017084e2c4c055838b07be14d41dd81a10a8a151c379842d040e0e94186442d893651c4a52800287770e241dd854529ba0c34b43442781561f3c40387af084e005c4698402884f02ac3e78801103e201c3d787fb207614cc2c9801707ee533c57380ff0cf25c046258b0f06921a5427d861f0cae17cca6a43d58d02117a1a5c30106950f26340828886bf0d7c05543ab88920024006435f87c25d3218bc6f329aa53741ec42f7802e28d41c7880a85cb0f5491042df87d2427a120c66104a105d64f0857b2d5902ae16f89a1048202ac00b81751c9a2c2a0bac0ab05ca29440ba801705be268412085370b92201c3d790f51632533c894904109f610b2172c2df1342090429b80ab002e07dc10b85c90ff604ac08283e90aea56c403381cb14550b7e055801705be0b94b5a8a5104822ce444983e90cea0d7c58581ad05ee17bca218221166a16347f086d32b7e1ff403086d5201e026c4758239104a1ac44348c4329460c5cbb5845307921e1c2d586d70a0d0bde055801705be0b94b5a8a5106be2c2c0d686e316720904af882f728be27842c681cf0daa2cc41438b3486bf02ac00b82df05ca5ad45288241066a5b1c59a42e58156005c16f86e3048228ac90388070f5e3104b588b0b0bde531c1fa841b061e0e741d3837d06e207a442686b10cb90b7e055801704822c6416f974b14550b7e0558017163209041f095b52bea294416f82130e66018403791c716150b3e11c829c83034c0c96740ab85ca294459280ab190a0fc416740ab86ca02ac0c08a8e859f09044a182cf23562a3a0c0cb2505ca29440e8824112860604a6386e3136a26fc0898c5b0daa0c3c20d88d10f0d06061728a51164a0904ab48ca88157090459282e514a232140d880ab19aa153c110800f19b2060465483ef0f42231421385c902d61b940878d1917aa16e439b80ef28e61a8a0c0c241164a0b9452880ab19aa153ca63833504b227ec10b8105064d02ae2de8fe10ff61ff484690c30156316c0d98cd8815704ac2a481d1128a25048ac8cd91952442c99e92d1150e18ec0b9818101550b3e167812b05ca2c948fd8a50859f1fec12082e514a23f8498c85c919aa26840f3810f0a9e08842dc873719b2316c8638ca9001e1f52120c24119ad0ad6a61933c82eb005c59c8017166e1cb444986d5056a05547e38b19059e2ebc5158175244215bcac88667100e2cc432b87af01de0754b258060859f005c59b872d1342151437e83cd07ba) (q (ReplayFast.packedGroup 6 0x2aa0ffcb4d03fe393459741ff965e0f940af886b0142084c53b81ad0cfa29ec12d82810156170caa787fb071a0e1c09580610bde44840ff8221164603fc5a5837701fa08d4354853b0c510a06597836502be5c348ec853d27ea0184498838d1e4d096e597886b0a6214ac0558b410e0e47645a586d300c1057e5978a3502be2c541f28b4d042a086c02f90d305ca2d0428f914314f5057e1408215043624f490e81490002487408f8a7b023603fc1f98b4d10d6531c00185c70b4a19e418d8319089206ec5a0815f084a096c315848e8503085410d8b4d164628d4597800307f21ed453d827d87c2165428f90d10b8909e618e838084cf0c9413c82f2849f164420e855e830b06148cc973a8497224446682c8846715dc1e5420d853a0a04030413f8a121ae4250877d09f904ce06c86cf00460d8c2ea8453285503ee55c8017170503de0e080171439039eb66824a81b31b3c27e40b9852a04fa04ac0fb048d011604a8266805315a420040278b5a10b2000c027000200a426d9718806f122c055402b8e021aaa014c02b004e0324000891b21b600a2015c027014200ac3268253000217e417d804f0e32080c10b402b8002177c01340018002009c0158045006e212a000c02700560bec06c803701ce134c4518001017202f4076c6f10421039e01b9717004d00ae16d80271052115c128841104fa036401380372e2e0cc416d80bb115a0f5c254825106a603dc2528325067200ac3b187bb083e1b3c30d40d9806e0284013864d01b25c5c425824f2af2225a06cc0ab006e028432680270466069202ac535034100de128802700aa0e5c10e80d5006e03b407382af2d26136409980d905c104ce12886630d7a08341d8813303410abe1cb82ae806f0e5c02a8036872f01541288027019218d406a41c1832e290201bc0ab004e0cc40d081a508ce00dc179405580aa09440e08027029e20a4ba0405584a2198c3328455004e015429f82af804e00a40a7804e805306940554027855e118c1cb8251004e198c232853b01665e0453d8ab1055e09443318461000629dc33280ab072e164c33e8b2f0bf629dc0148c2102d6186a232c2af04a21994331845588aa21da230c2af004e11940ab82bf08c20942232c2af04a2199433180270a7e12ba1cbc2af04a20b8c15f80270ec20e5c231853d08fe070490f829a88c70abc15f8251004e055c230c85104390e5e15782e3206a40cc2dc8881016615c4027800304290abe157855b072e118ca01846301561184199446388c60e5a230c39708c2118e013853f2e3111861cb802708c205240274461855e156c8a08284872f0abc2ad802702ae056cb8c84611102135c1cb90330596080c1108572872f118415783970ab618d43b04461855e0e5cb8c802702b6055c2ad81a50156220c4ba90db0dee1b740e49754885b16d44524397855e156c15c86cc855f009c2b09719026f0bec32484d1055d009e0508027026e188c442855b0c0a013c31e82b911821dccbb086f6804f02843118137009e5d840508623057e214406080270ded05f61a2817d08ca125a199c331085a0bca09bc331034204dc19942af855e174a138c1c9072e2a7c5e4865f04e111163e180a088870b8c811855a82a7054c2be80a0843b068434584568193110c027814b00c218c410e8141050a110c027814b00c218c448480c9153d110e0278061029609f6192833104fa0d4a13cc27906b110b623284a4882f068417984610949104634482f287ff59ec40e43ed891a02aa1efc2e32912156a1e0c08d01550eee2ca86b4855b112c05541db908e0034156964e814302840b64155a6260182050c8f9002e26a4050899d299e1b8c1fb85a501fe0a7c0aa899b0dee19e432d83bb0781055614f80ff298e19e432d83c10ff61dec4e182f8814323e400b80030142086c0ed83a5133602b41fc90730b325ca2050c003073e23e400b89a913560f7c83a80a103921aa40b5907721d242cc940883f106e266c3c593a70fa205521efc8f900c2005c00182fb242e41cc4d283df07f21bccb1e91cb13350f7e47c83e10d020c847bb43d58b4a407c89443d18a1e149c0a143c19fc250ac41b42ab9ffe02aa131c2ab0552098a1d1cba3002e2b0a1c2d72d19650dde341868506bf1df413a403380660f0200cc64912fe221400480190d710bb60c585b9026a1f8c81842e190520b6a16cc54f019240ca161c6810e56189453742b7813a02aa13dc531015509de3be86d084e709dc78b42538d96091e24780aa84572c7400b8cac844f028405542198ca6377419e83fe83b30744b0281f90af6160c98485c483a7126c0a1c9d1015504fe13f806081a3195c15f405ba97a29ba021c549034e1f842fb400380be000c17d84110bb9000e0ec80430cae17ec33186610582194400f81d301a2000c1fc922f0ec9000e149839f12260a3c180832106ee5894001404384a2003c0e980d1073e010c47c86e50b96068417d80eb0a8e134446494dd05d1010e068839f03e2094414981d30bf6010c489828f0602016c14f9059074611143cc86a91499016e1748273050a190c16c861900b6050a021c00f07f24a0410882c300865204077813f0ab507660e980d10bf61b64055827b11f21b9410c8251045626cc59686eb107221043cc903b103e538c34a869901d619e430f82532e56) (ReplayFast.packedGroup 6 0x5bc02f8441190e06a407f8fff04f60d220d4d1ff1002207c3fd812b019a028400b805f03b2322448681f7136a5d0c53983dd1dd62b9c33c86850352143c298852b0156321c04e844b28d25c34ab084890c3e10942fe81af079506a633c80d3a3fe200440f801714de50341a48695190e187c32b80ef0a765c342718f0520660b8a066c01700be242c48781d103ee041429b931911ca4f74a03872724321fec40080cd01a60f741f78eeb25b215ec0d581a90ef6207c37d825d15ce1da43bb867906921a5439d969105f1076628f86810226076206ac0d504a1096e47b8f5a826304c4124c1570141087e15883b4837b06f41ad410f821e156a0fcc4cd0be1077610182050ec9068e3498cda831b147c28a8cde82ab2c9c2968b2c821f217c00040db8156043c293869c80e3068c0fb92292b6207e42f783e907e205948ac8b0880c74b040d181f702ca32ac3ad908f03f1017e02f80170bf629dc0e88ced00c602ac2c991ff0ff604ac7ef8c8f1002207c81d80db001e31944358531118e29ec03883dd07de1bdc6598679197a018400b82c50f0e4ea435486c3219633aa038c05f002e33b403180ab0b2647fc3fd85fb14ee036c29881d102563f7c6478c6503fa12d408280a100e20cd4a168cea80e3017c00b85fb14ee33b403180ab0b2647fc3fd812b03a207f408280a101b614c425a8801103e1ff48468c651966442ca16816b19d6071c68c81c900c201c40a893bb1979018e02f80170bf629dc676806307ba46ac54c85110d5d018e02f801701b631942fd8a7719da018c54c93c902ee26d4030846d020a044c31a80670142484c53d406380be005c4358ced0bf629dc06d8c6500c6323c00786f70706055410b93132d3e4f7a0aac05f002e21ac67685fb14ee1abc0b5956f002e3f8450c8ceb0e0e3382031c1d1002e018c1f88fdf0eb22a6496d812b014233ac3fd870703b9036e02f8017043e323c2fd8a7719da21ac06d8a9923560f741f7818d1965036e02f8017043e323c8ac8cb301b617ec53b8ced274e33ac7f087fb025605541c292d1014229ec110c0ff0201087e06d805f002e17ec53b81d119da0fc47ef91ab25b604ac54c8ceb0ff6064c8c681dd943233820aac017259e456465940db80be005c67680ab0b2647fc3fd812b0bf629dc29880db02aa323c0ee83dd07ea501c1c280ff020a29ec050853b2aad077602f80170156036c0aa8c8f19da164c8ff87fb025617ec53b886b031a32cc1c292cf25a229ec05080ff036b14ec1c182d32b26558418982690d621e1a0c6d4c7061e0e9c327837d06be0dc20aac05f002e33b429885930bf63a3453b40db80be005c67680ab0a62164c2fd8a7719c2036c7468c8e81b7017c00b8ced015614c42c991ff0ffa42342fd8a7703a221ac06d815502be085454c84b507ba48bc36381b502d61fc40c641b5a9fa0f4a0c6c9b501fe07440b5818d08da45b4033817f8fa602820afc1931a3105560558061274e189c02f801719da14c42c991ff0ffe2f6c8f48a9900ee1b1c41e40db80be005c67680ab0a62164c8ff87ff23d21ff48078ceb1bb64a8c2fb816b153245642068cb301b608e403086270f81017e59781dd14ee017c0bf8a7b036a0284291815f169a087c58a83e51a120b948db81551469087e02f81ffa4a60fe42d781e3041e02b409341dd82fe29ec597867d169906d6597817f14f62d340da867d14ed06d65a68b2f02fe29ec0af81b5162a1ccc8558a3504fa2c8a0dacb2f07ca2cbc02f817f14f62d3428f815f03ba2d0429f81b483bb2cbc5a68a19100e1ebc8db80612e4e434c51a41b58d023b220bfcb4d165e05fc050815f03fe29dc1f481b50156170c298954f0ff61ffc4038801025647a43d7881f03ba2c548ee82f711d601820eecb2f07d2077451a90fd23ea0e5459181cf073a17ba0eecb2f02be072c475806700c232f431386792c92531c0ee41b58a7a06d42d5907283ff057c597824900bd06d659781b514ee235c02f41b5965e057c1f481b5162a07fc07f81190442087ca378a350156552cad8422182be2cbc5a58fe10ff604acb0a95b1164628d41fa8a5883ff493428480ab0a6254ea0dacb2f02be088447e812b146a551c12d80ff2a7614220bfcb4d02fe02ac3e788072336000c53b853702be4b642f38067039628d20bfc53702be05fc29c82d082ff112c29b8b2f10d62d040bf8a3503fe0e3c1cc8395162a01842f790750c6a1ac48ed86a90d822d2c920878702d606d493d87dd20a65e820ffca351432201c3d78b2f080a07fc8698b1483ff28d40af8b2f20ce0f8453b90ab164505fe0bf8b4083bb4304591417f9432201c8cd87af0a6e057c0bf8a77239e4b620bfc15f165e451487a8b2282bf057c597886b03fe2c540ee8a7707f2017c0fd92770f5616b4370800f02fe1b420fdc05f03db18fc30c83f906fe0a940e181ed20e6154c2d78787042218bc9bb41ed822a0f548a987050d35077659781f703fe2c540af8b4d042e077419a96c7169507765978b4d0cfa29ec0fb821707d2077403091d92e9a02aa0eecb2303ee085c5a68b2f03ba17ac2f741dd83ba2cbc33e8a7b07d2057c9d38b4b0b1a3f843fd87ff100204ac8f4881f03f64b442c180ff03da02ac2988cbd0c4e11a433c95952a05088659787a50ff646dc7f08a190b8601845a58b41019e))) (q (ReplayFast.packedGroup 6 0xeb42fb87e70f96400c25b80cb0cae0b8a014c0310042005c54b8ce902f21a7c340802927de09948ea939d1a4100a6018801700421a7c160816700520e2c021ca6700bd00a6894826b0b761d1c9e08d41094d001e0188021002e2a5c6748179019a069c02b869f0d02000c0038029180a059c1c88043131e123424380670826093a021c01702ce008454b8ce902f2418c71b974f0b8e0a3c25886f307f900a606680310042015c34f8681000e005c54b8ce902f216440d385bf0006027c31a96f121b60b5c21e90150826010c014807906e622d2014c19b2e9e021401440799c7a390471d868f22a638fa003c021002e2a5c674817900ae1a7c001867f0012002c0498079087a001c31a90db16da104c160802b0bee529c8054007800e000c16b826d0016008400b8a9719d205e46028167072238dca9380490e5e01f68a9845a80f3001c16b826d00421a7c00b96f100fa12240b38e3b084a063202bc003023e0402018c0cd002e01e41f8803100ae5e440ec966b015647ec09587fb1432336ca37873880af033403c81d1002e015c0d683f10062337c100869f1026028406d80fd18c6005c4828c0512ae0fc40928a97042a1cf41c88ce90a9e475473d4125a8d20274b86800127ea07cc39880230d9e063c121836281fb033403c81ad03a20fc4018801719be080434f80db1026028402b89050e062a5cb8693f506b1036e018826b002e015c6028079019a02ac06d86270d324d7c40d4057819a01e40d681d107e200c400b8cdf04021a7c40980a112ae03f454b91fb0ea61d548ec908d17b602ac2cb92c718c653f4b0b823900ae33a436386d10d620f7c072813281fb00c400b8cdf00f203344ab8813014206b40e883f104021a7c8fd87532186017c99e838b0136000413580fd23b2015c0928c630d6207cc0f3823906ee0f7c3e1862d029e04fa092c0ab23f61d4c861801703a2523c6748e5504a21bb40b592b92ce903f60b68c108063005c066807907e212a409288b72cd6255c02f81ad23f61d4c3ab90c313b21dfc63181d50356073407e853b2ac200c4482826506b100c629d956100be026c0f9818703ce1b3c01887c302ad079e04d86d10d524dac16741cd87e214fc04e81e7039a018483a86352de240540e4835705b9073612a81cc83cf03fc0898fff0d3d0736b2296cf0cf255e434f41ab819a01e400b83f10952049445b966b03aa085c0d586a9039a5a7c9898c0504ca471a0e6c0a1002e47ec3a9900f01561b943dc95350ac506ae10b80a1019a01e400b83f10952049445b966b00be47ec3a989d918c6075436881cd0c3e06ac34f81e720ea55e460293ef0de6102a0f3d69302da17020ead66b002e585c54b412580be0fc400b81d50d521b1c00f800f024a1d64bc891ab014202acb7087070ace2a02092c6c7003e1aa42dc854f07e206b40e8801718c61c0cb508a970716469c0f380a1042e04143a58125064d079e39b85b90a9e1c1c3ea80fc83ab2f540b6c16b1ca903f605581d1002e1a7c0f38a0680f301e403d80cd02da03f40308255035e07549f6835883ab01ec00b91d70a620aac37c41af8a7614fc1d183c9015503f602f80fd02da01e403d857301fe005c45f809b0002015ca518239001e2dcc0d98a570a9e033c2dc80ab0b26170c1e287fb172240ec3ea8927074503f60b680790952005c03d804f042a026c02f800101de03f40ab85b909a222dc0ea81b316e503f604d801701de015c0ab850f0a7614fc2e483a301561fec3408951087e40ec276859b01ae2dccb1d823903aa07e414e861f1031035e2e487ff23d2164c0d990a50bea295a069c0ef02b101e606680d3042e01e403091c71a4e475203cc07b002e034c1668a19100e466c050845d00ce035c10b87fd0f8e01e474785470c6a36cc20988bb0979034e03d82cd002e28643ff8bdb0ffa430c8078079117e03340698a410d762dcc02f88bb267a441c5c880fd00c208e41668057048a02ac0d4840d0746295c36386b106ee13f413a83df0f861e8c229967281fb16541168bd7058602ac03388fb251e0e8a069c07b01a606bc33c807b059a005c05581a9074622ec07e81f7abc6018207ec0ab002e0b3403d8a190ffa430c02f933d172222ec84688bf054e1b3c07e8b7306d6295c375843b232906be1668a190ffa430c00b805f11761bfc22041a98d025cc2069c07b00f2027406983a301f71a04166807b002e28643fd903b252210f43fe87c701f6187c2458413117616ca07dc44100bd034e1668a191002207c00b970d0c3e22ec34c40cd802e244c07d80cd0352034c07d8017035e29cc0b781d9191207dc3fd812b04425d0a0fbc90d1fc228646458707190d06be8d5816e835303ec069816f0156164c0d480ff002e076464491ab14e606bc0fb86792b2a02ac298859300be005c643832d0ada23ecaf1861f00c24adc475809b2b420a74bb58239259507de00b80fb02de034c8d58a730156170c400881f0a62164c0d78cbd00c25c8495b41af81f6033605080cd02dd06ae340880481a7005c07d8eeb07ba017c0b78ae703b2033433c8c89014206ac342861f01a608545399207136a2004177881f14de321c29d87bd1cf1034e06680a1002e0764644805f2e1a02ac2c9853101a506ae33c805f002e24340b78441190e06ac2c9858d0156159c64541ab802e) (q (ReplayFast.packedGroup 6 0x2f2495b816b22c61aa42d0828d0da1016e02b8079001600e401e8007066a08fc1c5805f2f320d443fc403d802e015c01c805f005e51bc2a7895700f2028410b805b020a003c1938259289e0c34356852905a100e601c801700ae0744674803d18c642a402f403d807a017c02dc0a100ae001c8ac838b259e1d4c3cd908d00f208fc0c08161221500f600b805719d2001c4ab800b005e016c0e381cb11d62edc8ab816b00ce00f403080ab0c4e42e466f853b00c65b3407387c30d72503c2c4806c80c7071c05a8a1680b7005c02b8ce90072001c4ab800b005e01e402f942518c6456411f805b20e6162cab9845300c601b40518145023233140f9802280db55cc34186f300d9028e4ab85092b26128445982772da60942031c53b08661054252405b8b1216ac1c486f30a0a052404e4039802e015c005802f00f200e40318ce90b1e02ac22590730d5e0d0cb2a805b0395018e003800b00ae01e40318335047e015c005800700c60cd41c5855700be15ec0d8836510424a4a031c02f002e51bc2a780790142085c372810505a20c34193403980ae01e400b800b000e456411f838b12ae00bc9d38ce90b1e02ac83986af151615541c4816b0de613bc01c40578016015c055859300f25c840e381c9042e054429881a080af00bc00590730aaa51bc22580790d5e015c0ce8343142e016e02596fb042d015e005800722b200bca378079002e1abc0b5941d085232ba01cc0390141002e0038079002e015c54b805f001645641c5823f0145002e00b8a9712ae01e410a8c63001e05dcb1b83eb10e60f7411f860d1e7e11bc07f8105001600040bf405780be001c01781d1002e016c02b9207235626d44df840f0ff620041ee83ef01fe3144050812b103e24a40da806280db09dc68783130f3d015e02d8079042a00bc00b8a8107de015c33c80ad014201b4bd340ad874a41cc05585930a6215bc168853b09bd016e0038079042a00bc0e883f5298e45642bb867900b620341d0882b0c1e1e1c41986c309be43fc220405b800e531c33c83f5005e074400b9207136a26fc207880101fe028440f805b18ba14ec7ff80ab0a625034069402f83a2010c00380170d3e00bc54991ab137e0fbc62f9159045500be05687fb025600ba056c043002e1a7c4a593191fc217240508ce30e021c1c396402f8086005c34f805f000e06c44a4894d03a201e41b287fd100e4234861919b015a04bc061810d021602bc11583ef2636442c65b88c5267a00bc06e8173106102be0218017000e017c34f9159015d030e0038043002e1a7c02f81d125a2291c115830f015f0cd462f83a119c502b605082171092473c27a4003a0e6000a04ec58923a1023600183f9089641cc29c853d27a632849a6927680f30084021869f00060bec83940438086001c00b80790436085c33f800307f202341bf82a5069e1b440f687aa811b010c03c8217000e000c00b867f0436003c0f6927680f301e402184eb000e07fc00140798086028408484eb0185010e27580170d0201e4010851f03b2010c3a3808d059a06ec956809d278222ec69c86f31d81027603c802103b2023416681a90156085404e80fa811b13ac021800700f2076428f80210d02005c2e487fd211a430c0468215015a02bc5c8910b079a05ac4e940af80be008400b9159066a2dcc0d98a56815b008410a851f00be17243fd903b002e14fc0a880ab039210fc2c9942902d6166c01a80d7172245645b9408d8042005c02f86ef0de602345c8915916e606cc52b83350b72070424186a911d10236254801721d2442c354816b17aa071c05781c08087010c00b807903b2008400394c71722147c34085c90ffa423420482152216117c0b581af256e0182021c0790042005c00394c703b22e4402182cc80f3005c4ab800700f20234855838b00be299c66f800307f2494cb6c878e811b017c046838b03ae005c5338cdf0db201e40038733032e255c00183f90a7e24046749337151a45ec63186a90e9e0e0c3689075108a0c4c3158985019256242d18422811b001c03c873309d6487449e8149298e000c2d282d7203d01e600384eb002e2e9c0e8811300f20e2c046805f22b2531c1fa8335058a318c3a3838319d21acc3648619291e1b441979045013718d4055408d802e2e9c08981d1000e2a5c914875322b2423489e8c6280f31a0400b8ba707de015c1cf811309d64b440b88753013a0c140e44057842a19141db4031802e0b04166402981360282003c0310042005c0018007014200a402b828f00be46b4160808d0de61bbc03c8389015a4e02046c0032af2021634f868108ad01e60188003000e02840148057051e017c03c80cd0de60bac1c484b120e659c408a832910c901e6010838b0db2075c00b829f07521e743cc877f107206fc99e80eb09e20b0202bc003002e19fca6781e503be0fdc2e385a522521b8c7cc865b00ae57342c540578c6a0ddc11c9641011a0a62014c031002e1772003c0310006008400b867f019a001c1099145013a5c9c5d7806f071659bc0b3834b0525001e0188017000e153c2eb805f0062008402b869f0006005c04f8635019e0b04533838b03ca0fdc3718f990535001e0188021002e2a5c02b869f0d02000c67480070a1e14fc1608029013e18d403c848b087a402c3eb900f24d655b203cc4930826) (ReplayFast.packedGroup 6 0x5ec1fc800f03f61bda0bdc15300720fe40bd41a782a6019c01c80330b1a06ac8ff88072336069c29b813b01fe0fe410781fb2e55069e019858d23fe201c8cd804300ce5e8a0a9c15300ad05d683c858b014e035a0a0c3ad03ea413a089c1ab0226005c0a0822b071600cc02d854f0b2a000c0d34017963e005c657414180be0e2c019805b0b2a0504031947d1002207c28986c70cc24a34368415380de06aa0a0c03300b60e2c2ca80010bda104c0758519087e05048f490a0828311a4235861f00ee0b3c030411383560e2c027806f00ae00cc10a85572502044c36892f70419044e1fc861f0d6e08ac08f8ca1000500ce00380330226400458f8007162e0e2c019858d0396059c0d341138b0e001c58b806f00ae00cc0898061072609c2089c587000e2c5c019838b0282044c58f817500c6072c0b3804307d206e411581a91fc209243fd80ff02a506a628785850ffa201c80787af043203720bac007162e0e2c019817502da08ac33e804302ce072a0bac007162e0e2c0198249014203fc0b38fe100861fec1f48153825607f42cf90b700bd044e0a080330002044c11d8007162e0e2c01c81c90396062c0b3804302a6018c0b2867d045505960b684450491054e0198007162e072c0b38043071605d402f4141806600040898007162e01bc02b838b007203bc07289910c42054c58f81650396097c0a0814f05ce38120a9c033000203bc0038113047608f458b806f00ae155c8278153051a07242f4939082a700cc0a9825282cb04d40e4411380660004106811301de001c1c586210342054e0a781ca8227187c0038b17006600041c5863705c6054c124865702ce143c021867d11f608ac2c980dc806700a40d48587006605441514033806606a42c3802907160a8c0b8808f0052052c0e18113291a53a2089c531043d00ce1c580630352161c014806102e214940b28393035a06bc04780290386173c10f8113208600ca0d7c0630a4a0b420d6c17100c614940a582d082cb05c42c980630a4a17143fe908d162e00840b2911500c606a42c38171162e0dac65780210086164c29285c50ffa430c014808f035a06bc32b948d03661aa44e283b30316484475241b38dda017a0d7c0291b62070c1718971138906b62928593086e410c303860309660cfc61041ab800e2c5a0d4c38b005201840b8804f02a2070c2988627032f35447bd840709550646303810a831b02b42c5406f835606a41c5806f031a059c0cb80390a9e067c03091b70f5a443c2e18171038a162c0c880ad07fe045c09a41ab80b6282c1c541a98716010c0c6838b2b8a016c0d683e700de017c33a81a9262e57aca5785930d52198403180eb2f0106a61b2838d070e01842c380290472064c0f983e280df005c1c58b1f0b1a01bc0d3d6ad008501be1c5818d06ca0e2c505805b02ce067c037939700c1067e01481ca832f0d94092418d802e067a0c3c6c50efa0d343b986550ded060e15680aa8303028c055417f855a0fb20bcc3ed113e0402097c2ad0a0d029609780a4814f04bc0534177825e25ca086c12f021905ce0978542824f04bc093415b825e086a050c15b014105660ac80a081bf037c05040dd81ba0282049c0930141027e04f80a0810f021c0504171856e0282077c0ef014105b629d80a082930524050414f829e02820a0c1410141051e0a380a082a30544050414d829a0282048c0910141046e08d80a0823b0474050411f823e028208bc1170141039607280a08297052c0504083810602820b3c2130141023e04780a0823304640504145828a02820b0c3bd04c5057e1f082b482af0a2c88b40198452006209fc015054104ce2c68ec4804f169c0134125851e3baa089c6050495029e22c80a6821b11642a2410b88b210e2055c4870155040624480aa81fb14e405540fb88fe02aa07bc481015503ae21080aa81cf109405540df8a7e02aa06ec53d0155024e04980aa81b711ec05540d788ee02aa069c4750155033e23980aa813f027c0554099813202aa066c42b0155032631580aa818711f405540b588f202aa057c4850155021e04380aa8117022c0554097812e02aa056c44f0155028e22680aa80f3007c2f2406d990e005c58640639956005c58d405b9502005c51340578c6631da021ca55172100f66448017161d00e63af89288063165c41e402f8c72178a005c4b9078d001e003802f002e002c03c80311722183c2a78043074622fc1fa80352316343a018c02f001601e400b8ba700be153c02183a320e602ac2c9856f078a00c2017c017001601e40178b7314ae060c5d3935700bd00d63c394c6805f002c03c803514ae153c02f8017174e00bc07b92070ffa42343fd8595042a16f400386c723b600e45c883c50db24c6c018958f075e0aca01cc30f101e0d747328bc8806b005c03c800b174e00bc07b8595000e155c6be81790d5200d45c8830f101e0d749ce804907b500be03c8017000e45640b2800b17222e9c9d38a570b1a3f843fd87fd0f324234861805f0db200d498d90e92b1e05ac06586a90cae1b441ae836301be218a005c079000e005c017800b00ae255c01c854f28de00f402d91f70326057c18881c900c22a7c5e48779028a054422384a3050a099c284879506c5016e00b805718c6015c003800b0072017c01e854f066a0e2c02d82ff0702)))) (q (q (ReplayFast.packedGroup 6 0x1e602181750352410c026860b044a067408582310b721afc95781ed00f203bc3f181c703924a7c1489355036e04441a0419d8086410c0ba81a9009a0b6407582270136579c0bf86a1039206740b184c7036e407c15f41ed8352139424e807882eb010c821860b009a10dc113809b0da220bc0e4404380860eb4363860b009a10dc16c80d281f3056c19b40d787ee005a02ec5c7002d010e026823901ae017403082d900860b6454f81ed15e5035e11c80f9009e017410a817501be03bc06b824882eb013416c82250236045c011817501a5035e02682d90b16010c06b41ed85b20c1a0f1c2bf0736153426585b901424efc0db417584460d349aa40f9809e056c02ec04d00ba03e40b8823905b205d202ec23900ba088c0e4405d80ba03e430582250da203243b940d38b16034c368405d8472089402e80ef03e607b43f1405d81f2017402682d9031a08940f98023093e16dc05f81e303ea4a7c2be41f581be092207cc60b009a58ec085407783ba4a7a02ec60b009a16e408584d709b2132c02e807701f205c40e7c2bf018204c207cc1a10a6e148c34f8033055a0484925823f064101de305804d0b72042c02e82d9044a01dc0c4818d004501de2dc84d7099607249df80771fee06da03bc4d709b20afa02ec0f9044a0134a2182d90dc6073c011823900ba01dc112804d00460b6483c41ed85b201de03b818c83d314d43138f7a839f07a407482a903e903e60c2805c80ef018403a833080bb03e43718239009a182c16c806100ba037c26584bf02da07b408585b703ca400410a834500ee06f40e7828880bb03bc02e824883f3169410a40f9809a0b6411280f903f2543c3c941f98dc6510c02680ef05b2414415f950f0e8103e607c8149009d03e602e80ef01f207940fc40f980ba03bc07c811b03f3085405041f5a0a20afa07cc2d90dc6414402e80ef009a0afc077874101425d54184405d80ba021e0a2804e80bb0b64371823901de07b40fa9051086a0134112805d010e0aa40db80230de60c22043c3cf2b4e03e202ec04d0c16021c02e942b021507d6077804d044a07943c98083042a05620f6c151009d079e29b85230d3d077e1fa801682ab006c0934007800e05520ecc00709d1075e003881483ab001c17e407f800e01fa0e8c0070bb5073e003962c8103001c04041cd800e2232070c00701c107160038b288383001c5a441bf800e226a0dec007146506ee0038b088373001c59541b5800e28a20d9c007111d06be003888a835b001c55e41ab8c0619c20d4c17b0c220352082c51d0209069e29a819582b60b420c3c9e70b1506160ad804e8303028c9e94153812e054a0bdc21d04a1054e0458022825f026c36841138106072a084c25f0c7d0416299869e81eb028c1f640d1899a10da05dc6112ea502a60038b2c812709540b7407382e2072a038c2db09b6156a037c007164d018e00385ee80b7531c00b4057817603d2021d079015100e615680dd020100c6064818080431e1c282401781a20e2c010805b0b861ff480781ab00de015c29887ff23d22f6c04980730062005c09786a9092205ac71980630d8a1b0419587fb0256042401c81050122044c021867d07d21d6c038822b039e03fc3c3816d24a21ae2089c3f9250252cc0c3410583560e2c02d85c30ff6024c09786c50d8201cc403919b025601bc02b803900425e8449c82df01fe08ac02187872e5503461c5802100b6170c0d5806f00ae14c404980731002207c0d881132f42364407f810501a2010a097c021035601bc02b805b071614c42e187ff23d22f6c02f809300e600c40848801103e201c3d787fb025606c40a981131b22056c16f810d025e010a0a9c2f5037a08e4145940d08060bc41ac4031a3b61b1c30f803080e7024c02d802100ce01cc089410980420e2c0d5805b00c201dc2e185310c4e1ffc8f48bdb2c92152a049c58703560e2cb58802080b706ac0378057071600840d8809302a6010c0bd822b0a3e1a04956869707f2187c0c2838b02f608ac28f868103564ab434a8657004248843fd903b02a6010c037805707f2024c01c843d015a402c279806301fe042402d82111fe600043f18968830b162c1f68ca1032a34ca0bdc2ad02a6010c049838b0b1616ac6a885070a6e047a0a9c093035600841c585950cfa0fa411587f7080a0eec156839500c2161c04d86d123b602ac35488dd002d024e0d5838b0042143c91087fb0256024c02182df0cfa037411540938a1e0e2c01092211002207c0d5806f00ae06c404980ff01a3143c1fc972b041e084433c815b029e078c34a800d01a1024e01081ab00de015c0d88093045603740ad812f87f25c1427d820e812706ac03780570716008428792210ff640ec2ca81b109d61a049a384f300c60fe42c180df030a056c0309081041e48bc093405b835601bc02b803907f2024c04387648067126c09740218716016c019802102a64a7c0e54153800e2c5c0378057007205ec21e858902a6000c115417b87f24f4c2c592770b5e07ec1054153806614840848153002e3f843fd903b2209054e0038b1700de015c01080330a9e40042c5800f087a2354021800324ee08ac33c85212c9a0424984402180ce00cc0d38017274e161c0108043253e0a8c11385330f9e201c8cd92d9006500860a981a7002e4e9c01c8021162e) (q (ReplayFast.packedGroup 6 0x660978031003201ec0288249011e002e03b866d0dc62b9c04f800b016e1264164837a816f156c10680bb0fea0c6ca51409f8dc618f403b866d15ce135c26280070ab608342a887f507861b3c353408f8c6e001c0d24051825e01ec03b866d003200c4028855b000e25d437b80f9082d01460978031003201ec03b866d20b201440ac81db00b2030457393d90d0a08cc047857280a3085401481c300c2014431386cf05e501ee00c812f006201c60008027804e138c171807124d2182c2dc810a804f01e42ad86050572009c37b40798c9222740d58416803304bc01886f300f201ec00086cd02f6217c00c855a80f70684298851b0d3d01e637980790d9a04bc03b86570062187c8d7869f2a5601ea03cc12f00ee1bcc378863d2b26492c22887c900f2416481183bd298e1a9c3de86cf017101e609780770c7a492c22887c90b12564c08c811d0ab6001c24c828700f2028410a86cd0d9e1a9c05b81c880f300fc0ab802304f20fec18f83ce80e30afc3ed8076806301e409780770cda18f401885ad0ee6028c2c54031825e01e403b8031098a135c0038071013e19b433586f701ce032407540e7877e2322018c0e7013604bc4ba809f0dee04bc03c80770c7a039c335866d0212027c4ba80f70d9e5e0401885e503a6045408784ab0253092410380a0821f15cc1fd810f02e2072420d8e50822b00c431e83f70ae61ea40b881290af20922087c573025a05c412440e78d9a027e03c812f00ee19b431e809f0066126c156811d023e04642b9817102520fb4003807101ce135c30885510c6e1bd4119409f80f204bc07d810f013e091c003829700e1043e097807900c2043c00384e30062454a087c12f00f203ec2ad921f04fd03d6308915280fb03d403e40fb8e8e045430887f522a603ec2714079825e043c366812f021e01e446091530572190c019855b023225fa03cc12f09c60b8c15f81b70ec2214403c410f80be198c12885f9020e043a097c0ef009e052c000412982e20402084c5a30b561382082c5d500a101de03b84e281f7001c15d40f98c220a44ba940f7a0f2543c12440eb9aa2354c3468d568193154c36780c906f21792072c69d019f074c34f4079813e0922034d129002d015e34081c4809750ac0dc4047a156005a01ec03d000e03ec07b820c807b001c023804b029e125401e404b80d2012c08585fd03221b42025c04b00ae011c0e4815a80d301a4217817680d305dc0348057008e001c26784cb097e0aec114854f02b64a7c03c80cf01ca0444800800e81cb4a7c0088ff701a1033e1df917080f3153c94f80c1040608da02bc04100ad014615e836300c5011e0038051008e01a416d404780a2001c023855a80a3001c24a8051008e001c01ec2e30c0600f2028c0eb0452033c03c800700a2008c07294230236048c08640e5800e01e408280e500c5014607c8051062a018c082c1c70251014609c806300a20d8207ccfeb077a4d52075c0eb008e033c003948505c503ae0678007092a4f82068c177021a048ca3840cf800e002403480d1019d0396028836281a3002402bc06900ad033e07282e280f301e40bb804b00f248d4034800705c605341064079800e125202bc007092a015a03bc00705c501a630180d080af0b8c16d804700ad0146363819080870164093403d886e011c1ef4007809a182c034800700ee010c82180510d9e00f407581d5261a0b54164818503f20282028c04d0c16010c821800f00d201dc3689271013601442dc8bd5034e4de49bd80ef0e22293c0f6403d8086182c8218069000e01dc11286cf0ae6003c01e965324ae40bc31f826124ee15940f08774807b005c031928103aa0c8c19d836d0772119c18081d702fe147c01e406985b2010c821800700d201e4367976b053501e602680770086410c16c800f0da249c404d84cb097e39dc026860b086e2f540854069808601dc003904305b2033c001807900d2162a075c58102c23de2067c0770ae501e60c280df02da17840848186800f010c03b904305b20a4414580072796133426784cb097e0afc03c81d50c7e15ca03cc079042a0cda03cc0f902a2051c10786f504b5001e0219043051601dc00380790c7e075419d4079842a0b42003c0432086018c03b8079000e027c29880a9072a06f2003c0790086018c03b80cf000e0e540de852d09bd033e03b8043009a410c14886d1019e04147f380a4819f010c031807701d6066c97b85d880f301dc07c860b0086410c148804d044a027c21b810b0a62146c80e86d10d3e131435f802108a21f2203bc043208605d403b8079009e033c06f802904620722067d043097e132c02682d9025e08c4067858a825f0894957800f02234a7c0ee85b680f3010c821817500ee12fc26584cf099a013430582d9044a1b4431680512b5a0afc5ea818b001e24fc2db800500f2059c0b281eb0cba0efc08a8ae680f34a7c101862280ef01dc0219043025e010c821817500f201dc305804d044a042c5ea82ed01120b64a8781310c9a03ba03cc07702ea010c305804d20860b6411282d509ae1314097810b17aa1b44ad681312a1e003c3cb85b680ef182c026804320860b64112807905aa01dc08589872bce089c350813103921e5c0b4407782ea01e426284d7009a010c82182d9044a15ac957800f0b6e07240148077009d) (ReplayFast.packedGroup 6 0x66002801101aa006400280090022136c129803b09ba0bec0d082f30d4a1bbc00f402380220014055401f817a03ca00cc0110031005654f8272802300140d080090022001425485370a4614d40f380e5013600cc117867700c1004600880c3084d0046004800500a9003e94f804e801b002c00485350a4614dc00280ce80170684002c009000a018400a810d001602bc006400b801200140308015021a00d400580370b122a7c579400b801e002400a810d0016004426a86bd01d2036c8e68152802b002c0088009000a018407880fd00ea0cc405382fb20f1003e0c28008800b005401a800f0bda007cbc086bf10660114005801101d200240c58135000a484494f8065027e043200ac00b002200d400785ed0a9e01140789633009a002a007c045001600440788025001e066c9ce81990472008c004929f04de03f400a40238012002c008929f01e200d405280d902f9003e004800b0022009494f804502d6134c07880e90a1e145c01185550312058c0e58227021a003c8b54023804602044d9947f06f10096022816b00be143c01281cd015206e4b07802d00c50096022800b002203c40249655004a0136007836e809301140b5850f009226cc1bc947f037d0126004800b0196143c02485c927ba201c07f87af21ea0132016c00b0022032c287800927ba1724403919b027a014c0338801103e08e4022816b04de03c40748035095204cc92086a9049a13f40d88023005a019434b867901a10126005801101e203a411c8009008a135406580350a1e070402c802303320224032810d01a21f7c024804c80cb026c056803680b305ac0c481e109fa056c0de82090d52164407f87ea808b002c008805f09a6032c07880e90a1e0024027815b253e0d540e492af00ce089c01181dd021a15548b5813d0e52430c00783d32bf2011201ac0110079005e01a801680a30ddc00b4045808a005a026c1ef002d01261cf869a808708d400b404191de005a01fca11002d00c63d98016805f3f1c00b401da846005a009d159002d0036004833100ea02d4213400b8022004c005866d05c608f42ff800c8017004c07e87470022002c009866d003a1744b2782be803b03f4005800922524f6a005c011002619b4171800900260044005866d007a32d4086862301b6162a005c011002608f403085ff001603f2009c013009d0056008803d001212a49ed81d11bd63b1c6f94013802a004c004929f003a16d4076401d8012043494f8011007a00742d7806b040a162c33586f701461a1a00ec009021a4a7c0ad82110de60fe401781c306aa0072017c6230011007600880db015e089c9f4858b0c3a154c3e480e280270054004929f02b6004428784a901fa00741ee86f30de20fdc10283f928e2027414384c1002e017c3118067038600bc00986d10d5243940d781b3015206e43e792d70aba10644038063233608e427a813d07c602c408180e102ba20c2017c609014d0076004929f194208442da94dd0ded0056bb0801509f213ec1a34015aec20024008803d021a0054371801d005d0056004810d002a5d8401881db057e00fc9e68382805f002400a8127005e02b41a34015802a0552018c009021a4a7c1019761006200fe37b8181117100c609286ef27aa0afc1c484c0805f00240938043015a063401b85a30b5615442734027870e0c92009c29105c500460008013007e0894004801310be013c94f801901e6134c261864100220bec08886f10ec9006605986d080270b1c444813705c50036030800b8c4e0bca004c04f001a002401e815100160ccc06f400d80120544000400b801205b400586570c3e143c06f80f50d32208c88793b90109002e0068009001600f4077896f02da037c17182bf0bfe24d400982392ea6184c367835d0dee0ef400c4013801a018c36783d7064a0cf41b3400d801a009c024965725960024005803d02da037c31686cf018a004c0c34027801205b400580ef001a0afc49a80490bfe089406f82392ea618543098009007a03bc15f8019055244a42b994430046020c089814900c9006606384e70b46162a006c00b01de0b8a005c61f001205b406f850f00be198c34c8823221e4ee434f843f0d020da2004c12f003218f4006800902b2028408d81170082008c2aa81e1228a078c22184d70596001a004c12f0032003402f803100120fdc09482050016198c02c400b80821bc40054009825e006400680310012009c03880070ab618dc0178ff300220eaa013c6e315ce07942d2800b00f2213401381ce801701dc33690510a9e042a004c12f001a00c40048041009a10c4017824905c6156c083800a801b04bc271803100a2156c03c866d12ea01ec00c808f001200340488087001502462ad8009001a1bdc124921d01225b5405d80b8811f04bc31e84e3006201442ad807912ea01ec37b8019011e076c1ec80fb243e02e2047c07b025e00c427180510ab601e400c8feb03de0514005407b8de604bc00c803100a20fdc017800909c6156c03c863702b2059c08489750d4616e436686cf02090146097810909c61814028812f003204a437986cd052212aa02cc1f1002d0146097807b09c6416400c863d00a200fc02c821080f716a4488849880b301640a2811726b2008a028c0190b4a04bc4ba84e30492000408f86f722a603ec68e81250129))) (q (q (ReplayFast.packedGroup 5 0x40ec00881c500ae4a42008c0090152286400582ad0b2600440048679002b1cac02f401180121ff4861806b00d1003e861806a801700240548a190ffa430c3fd812b035a06ec7ef859f267e017a004c05f0016002400a80452b6a00ea004c015009e085400c8015008a014c00583e9006a013c01d867d002200240308049236e003c1819314801300040048029004e018c358823900a20134a51814f008500660058015008a0fa4190805a802b002c000804f02ce00ec00c9207100e1ebc00a8c412d62014c0178062802b002c000804f02ce0064ba5803a801f0954029400da9560712002c6032642008c0a14001864a007c030800f0a6e001430f8283001a00046c8400d803e018400282830c4e187c027815b0726018c1c6807f253e003c29b81c3012e022c006805901b61724403919b027603fc3b2858b0de60272006d3a70da2172403286a90ffa02ac02f800d218643a40184005809e056c00f80610726018c0078537002a070c0cb80670a6e016400280db0b92201c400919b103e04ec34b80ff0cf200f200ac04f02b6007c030839300c60e3403f929f001e14dc0e481f3031e064c2e48801103e1a5c33c801500b2001415687df007b02742c5401580c2364403a80550b12005200fc00f003e14dc0d0401f809e056c002801e801f01740074001800a000401e405d807614bc02e806d032a023402c406d80da018403785eb00c501be02e802f07c20fe4264405d807605bc1f2806f00c24774049838d0f4a1e341ba82ff00ba057c02f406f809e056c036c03b0a5e007c00281a0803f026c11381c9000200f41f682470b12007c069403d80b200f4156803680d74cf402f4005800a05da032c00502810166002817280ab00140bc4053800a01b2026c00507bd00ae002802a809300140ec4045800a0b3201dc0050d3900d60028894806300140184033800a519a016c0052da500960029464804700149e0401f800a20ba00dc0050cdd006600284de802300140d1400d800a16ea005c00500dd00260028316800f1bdc2d88142800b0034004800b003e01840c2800501164f7c0034005802200140f48008800f002c0308019000a009403b866b000e185c1568686800f00640088023000e09fa005c0250c7a001400c80770dde007c004800b03ce14d401982ad07820264011801b1231007e01a801f000a002401681c9034d00b601a802500220014016403580320044002800704a5007e0128011000a007c016c17f00f9007e0168011000a007a016c0110da1006e00c866d003602fc3c3855320a100960058011000a002429a853703ce0ab4019817f13661f1200fc23104a5) (ReplayFast.packedGroup 4 0x6b400181c500ae0c2a001c009000e06b4054852b0006002c006805b0fde06d4004805b07de072c02f80670cc215d40cf81f700e5003633c800d001202a4295800309ee0b42006d42b0372017c00480a90b1a1caa003c0090152000c00581cd008e0fe4b82820f001e19e407f9349038a140c00a40038012000c00581cd01522864400881f00be001c009805b03be010403186790e1248acb9881b90c3e071436886c3002d001e00180a900be095c004866100bd000e004805f039a02a450c87fb0ffa200481d90c3103e000c0d6929f042a0034156942b0021000e054800b039a0fe400e8003055a023400c8006803b0024295800b038a007c24987e5007d006600a8ca0802305c415680dd0072162ca658055019a16ac010400b8012002c054852b0022006402f8027003a16140254027801200640e280a900ae5cc200ec0090cc2071405487fd0f8e16cc2098801103e430c00f86d1015600dc35490e900b2051c0a8801c803f002430f80572455006600f80190022002c2c586f31941007e00c80110079006600880a90016073400c80158012047c09181210a5619e427d8195002a162c48c8553012e1e1c0668100802b00242c980148033002c00880090152017c034942b037216342b7400f8012003c3eb4011801210f40548a190ff6)) (q (ReplayFast.packedGroup 2 0xe00081a10012000433082510a4e000c002802a8007002400185270a2a14ac2978001000e094c0c18171177e278c555400180060004004866104a2002c00d86490046013c0a482e88017002433082510c02584a003c0030012001c00583dd139e035a005c0250066584a003c2410011000e00480a9000e) (ReplayFast.packedGroup 0 0xbe00243308251000600b432385f9004600040d083d10055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42989 : (runProg 6 (evenMask 217) (s42989,get4 s42989 0) p42989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h46 h56 h64 h75 h78 h87 h88 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s42989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,(R Z4862 u96 96),Z750,Z750⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5375 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z7105,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z167,(R Z4138 u78 78),Z167,Z167⟩,⟨Z1005,(R Z5002 u96 96),Z1005,Z1005⟩,⟨Z1876,(R Z5658 u112 112),Z1876,Z1876⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4451 u112 112),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1255,(R Z5121 u78 78),Z1255,Z1255⟩,⟨Z2038,(R Z5823 u112 112),Z2038,Z2038⟩,⟨Z3323,(R Z7459 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z477,(R Z4733 u78 78),Z477,Z477⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),Z5247,(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,⟨(R u43 Z2222 43),(R (R Z6794 u24 24) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3543,(R (R Z7676 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,(R Z5454 u96 96),Z1768,Z1768⟩,⟨(R u56 Z2634 56),(R Z7181 u16 16),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z187,(R (R Z4169 u78 78) u112 112),Z187,Z187⟩,⟨(R u23 Z1044 23),Z5029,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1930 109),(R Z5691 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2924 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z341,(R Z4494 u112 112),Z341,Z341⟩,⟨Z1301,(R (R Z5143 u78 78) u112 112),Z1301,Z1301⟩,⟨Z2058,Z6222,Z2058,Z2058⟩,⟨Z3378,(R Z7513 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R u43 Z516 43),(R Z4759 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,(R Z5269 u96 96),Z1477,Z1477⟩,⟨(R (R u45 Z2312 45) u46 46),Z6858,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3596,(R (R Z7736 u30 30) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R Z4927 u96 96),Z924,Z924⟩,⟨(R u43 Z1792 43),(R Z5497 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2700 49),Z7212,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4216 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5065 u78 78),Z1114,Z1114⟩,⟨Z1972,(R Z5727 u112 112),Z1972,Z1972⟩,⟨(R u124 Z2976 124),(R Z7373 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z381,(R Z4553 u96 96),Z381,Z381⟩,⟨(R Z1330 u30 30),(R (R Z5170 u78 78) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6386,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3434,Z7580,Z3434,Z3434⟩⟩,⟨⟨(R Z591 u16 16),(R Z4779 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(R Z5296 u126 126),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6949 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3654,(R Z7783 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z971,Z4979,Z971,Z971⟩,⟨Z1849,(R Z5611 u96 96),Z1849,Z1849⟩,⟨(R u56 Z2748 56),(R Z7260 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z272,(R Z4276 u96 96),Z272,Z272⟩,⟨Z1146,(R Z5089 u78 78),Z1146,Z1146⟩,⟨Z1991,(R (R Z5766 u96 96) u126 126),Z1991,Z1991⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R (R Z7425 u24 24) u30 30) u88 88),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z429,(R (R Z4584 u96 96) u126 126),Z429,Z429⟩,⟨Z1358,(R Z5206 u126 126),Z1358,Z1358⟩,⟨(R Z2178 u46 46),(R Z6570 u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z3491,(R (R (R Z7652 u24 24) u30 30) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u109 Z657 109),(R Z4836 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1574 23),(R Z5342 u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2518 113),(R Z7001 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z772 u75 75) u111 111),Z4876,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5391,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z175,(R Z4148 u78 78),Z175,Z175⟩,⟨(R Z1014 u24 24),Z5006,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1885 u108 108),(R Z5665 u96 96),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u56 Z2841 56),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u23 Z310 23),Z4472,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1267,(R (R Z5128 u78 78) u96 96),Z1267,Z1267⟩,⟨(R Z2046 u111 111),(R Z5841 u126 126),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3327,(R (R Z7489 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z488,Z4740,Z488,Z488⟩,⟨Z1415,Z5251,Z1415,Z1415⟩,⟨(R u107 Z2232 107),(R (R Z6806 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3564,(R (R Z7682 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4911 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,(R Z5464 u96 96),Z1772,Z1772⟩,⟨(R Z2652 u60 60),(R (R Z7190 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z191,(R (R Z4182 u78 78) u126 126),Z191,Z191⟩,⟨Z1076,Z5036,Z1076,Z1076⟩,⟨Z1943,(R Z5708 u96 96),Z1943,Z1943⟩,⟨Z2946,(R (R Z7358 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z350 u87 87),(R Z4514 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1306,(R (R Z5150 u78 78) u96 96),Z1306,Z1306⟩,⟨Z2062,(R (R (R Z6247 u16 16) u24 24) u88 88),Z2062,Z2062⟩,⟨Z3393,(R Z7526 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4763 u78 78) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1490 u30 30),(R (R Z5275 u96 96) u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),(R Z6901 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3616,(R Z7744 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,Z4931,Z930,Z930⟩,⟨(R u43 Z1804 43),Z5590,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2714 113),(R (R (R Z7229 u24 24) u30 30) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R Z4233 u112 112),Z244,Z244⟩,⟨Z1128,(R (R Z5071 u78 78) u126 126),Z1128,Z1128⟩,⟨Z1979,(R Z5736 u126 126),Z1979,Z1979⟩,⟨(R Z2997 u126 126),(R Z7385 u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z388,(R Z4561 u96 96),Z388,Z388⟩,⟨Z1340,(R (R Z5178 u78 78) u112 112),Z1340,Z1340⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3454,Z7610,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R Z4789 u96 96),(R (R (R Z615 u75 75) u92 92) u108 108),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨Z1514,Z5314,Z1514,Z1514⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6962 u30 30),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3668,(R Z7788 u30 30),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z148,(R Z4081 u96 96),Z148,Z148⟩,⟨(R Z985 u87 87),Z4984,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1858,(R Z5627 u112 112),Z1858,Z1858⟩,⟨Z2759,(R Z7293 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z283,(R Z4330 u96 96),Z283,Z283⟩,⟨(R u23 Z1161 23),(R Z5093 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1995,(R (R Z5774 u96 96) u112 112),Z1995,Z1995⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7430 u24 24) u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z455 u75 75),Z4626,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1362,Z5216,Z1362,Z1362⟩,⟨Z2200,(R Z6586 u30 30),Z2200,Z2200⟩,⟨Z3500,(R (R (R Z7656 u24 24) u30 30) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u109 Z664 109),(R Z4844 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1580 23),(R Z5353 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2524 49),Z7014,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z776 u75 75) u111 111),Z4883,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5433 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7139 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z179,(R (R Z4152 u78 78) u96 96),Z179,Z179⟩,⟨Z1031,(R Z5013 u96 96),Z1031,Z1031⟩,⟨Z1890,Z5672,Z1890,Z1890⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7338 u16 16) u24 24) u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u23 Z319 23),(R Z4476 u96 96),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1283,(R Z5132 u78 78),Z1283,Z1283⟩,⟨Z2050,(R Z5994 u30 30),Z2050,Z2050⟩,⟨Z3351,(R (R (R Z7503 u24 24) u30 30) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z500,(R Z4746 u112 112),Z500,Z500⟩,⟨Z1421,(R Z5258 u96 96),Z1421,Z1421⟩,⟨(R u43 Z2246 43),(R (R Z6823 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3575,(R Z7697 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,(R Z4915 u78 78),Z905,Z905⟩,⟨Z1776,(R (R Z5468 u96 96) u112 112),Z1776,Z1776⟩,⟨(R u124 Z2669 124),Z7196,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4206,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),(R (R Z5049 u112 112) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1956,(R (R Z5712 u96 96) u112 112),Z1956,Z1956⟩,⟨Z2964,(R (R Z7363 u16 16) u30 30),Z2964,Z2964⟩⟩,⟨⟨Z354,Z4524,Z354,Z354⟩,⟨Z1311,(R Z5157 u78 78),Z1311,Z1311⟩,⟨(R u56 Z2066 56),(R Z6269 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3410,(R Z7536 u30 30),Z3410,Z3410⟩⟩,⟨⟨Z565,Z4771,Z565,Z565⟩,⟨Z1494,(R Z5280 u112 112),Z1494,Z1494⟩,⟨(R u109 Z2325 109),(R Z6926 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3620,(R Z7755 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,⟨Z934,Z4940,Z934,Z934⟩,⟨(R u107 Z1827 107),(R Z5598 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),(R Z7238 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z256,(R Z4246 u126 126),Z256,Z256⟩,⟨Z1138,(R Z5077 u78 78),Z1138,Z1138⟩,⟨Z1983,(R Z5753 u96 96),Z1983,Z1983⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z7402 u30 30),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨Z397,(R Z4566 u96 96),Z397,Z397⟩,⟨Z1350,Z5195,Z1350,Z1350⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6470 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3460,(R (R Z7641 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u45 Z622 45),(R Z4803 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1518,Z5318,Z1518,Z1518⟩,⟨(R u113 Z2507 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3675,Z7803,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,⟨Z991,Z4991,Z991,Z991⟩,⟨Z1863,(R Z5638 u112 112),Z1863,Z1863⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7298 u16 16) u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z292,(R Z4364 u126 126),Z292,Z292⟩,⟨(R u23 Z1166 23),(R (R Z5097 u78 78) u112 112),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2020,Z5790,Z2020,Z2020⟩,⟨(R u128 (R u127 Z3241 127) 128),Z7442,(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨Z465,(R Z4673 u112 112),Z465,Z465⟩,⟨Z1367,Z5236,Z1367,Z1367⟩,⟨(R Z2204 u108 108),Z6658,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z3514,(R (R Z7661 u24 24) u88 88),Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4851,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u23 Z1589 23),(R Z5361 u126 126),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2529 49),(R Z7060 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4892 u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1746,(R Z5444 u96 96),Z1746,Z1746⟩,⟨(R u113 Z2614 113),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,(R Z4165 u78 78),Z183,Z183⟩,⟨(R Z1039 u92 92),(R (R Z5019 u96 96) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1913,(R Z5682 u112 112),Z1913,Z1913⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7343 u16 16) u92 92),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z330,Z4490,Z330,Z330⟩,⟨Z1292,(R Z5139 u78 78),Z1292,Z1292⟩,⟨Z2054,(R (R Z6186 u24 24) u88 88),Z2054,Z2054⟩,⟨Z3359,(R (R Z7507 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z507 u78 78),(R Z4755 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨(R u45 Z2307 45),(R Z6850 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3589,(R Z7703 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨Z1781,(R Z5483 u112 112),Z1781,Z1781⟩,⟨Z2681,(R Z7206 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z4211,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R Z5061 u78 78),Z1095,Z1095⟩,⟨(R Z1965 u46 46),(R Z5720 u112 112),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R Z2970 u60 60),(R (R Z7367 u16 16) u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4534 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1321,(R (R Z5163 u78 78) u126 126),Z1321,Z1321⟩,⟨Z2076,(R Z6314 u30 30),Z2076,Z2076⟩,⟨Z3418,(R (R Z7572 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u16 16),Z4775,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1498,(R Z5287 u112 112),Z1498,Z1498⟩,⟨(R u109 Z2360 109),Z6940,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3637,(R Z7773 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z953 23),Z4955,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1837,(R Z5606 u126 126),Z1837,Z1837⟩,⟨(R u56 Z2736 56),(R Z7251 u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z265,Z4270,Z265,Z265⟩,⟨(R Z1142 u88 88),(R Z5081 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R (R Z5759 u96 96) u126 126),Z1987,Z1987⟩,⟨(R u45 Z3115 45),(R (R Z7411 u24 24) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4572 u96 96) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1354 u92 92),Z5199,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2171,(R (R Z6486 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3465,(R (R (R Z7647 u24 24) u88 88) u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u45 Z631 45),Z4827,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5322 u112 112),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2512 113),Z6984,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3683⟩⟩,⟨⟨⟨Z162,(R Z4122 u78 78),Z162,Z162⟩,⟨Z998,Z4995,Z998,Z998⟩,⟨Z1869,Z5654,Z1869,Z1869⟩,⟨Z2787,(R (R (R Z7308 u16 16) u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z297 u78 78),(R Z4431 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z5117 u78 78) u96 96),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2029,(R Z5802 u112 112),Z2029,Z2029⟩,⟨Z3317,(R Z7451 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z472,(R (R Z4701 u112 112) u126 126),Z472,Z472⟩,⟨Z1383,Z5240,Z1383,Z1383⟩,⟨(R u43 Z2213 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3531,(R (R Z7667 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z746 u16 16),(R Z4857 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1617 127),(R Z5368 u112 112),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2549 113),(R Z7086 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R (R Z4863 u96 96) u112 112),Z752,Z752⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5376 u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z172,(R Z4142 u78 78),Z172,Z172⟩,⟨Z1009,Z5003,Z1009,Z1009⟩,⟨Z1879,(R Z5661 u126 126),Z1879,Z1879⟩,⟨(R u127 Z2827 127),(R (R Z7322 u16 16) u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u23 Z306 23),Z4469,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1257,(R (R Z5122 u78 78) u112 112),Z1257,Z1257⟩,⟨Z2041,(R Z5826 u126 126),Z2041,Z2041⟩,⟨Z3324,Z7474,Z3324,Z3324⟩⟩,⟨⟨Z478,Z4734,Z478,Z478⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z5248 u96 96),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,⟨(R u43 Z2223 43),(R Z6797 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3553,(R (R Z7678 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,Z5458,Z1769,Z1769⟩,⟨(R u56 Z2635 56),(R Z7182 u16 16),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z188,(R (R Z4170 u78 78) u112 112),Z188,Z188⟩,⟨(R u23 Z1056 23),Z5030,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u109 Z1931 109),(R Z5693 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2928 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z344,(R Z4495 u112 112),Z344,Z344⟩,⟨Z1302,(R (R Z5146 u78 78) u126 126),Z1302,Z1302⟩,⟨(R u56 Z2059 56),Z6226,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3380,(R (R Z7522 u30 30) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u43 Z519 43),(R Z4760 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1487 u30 30),(R Z5270 u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2314 109),Z6869,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3613,(R (R Z7737 u30 30) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4928,Z926,Z926⟩,⟨(R u43 Z1793 43),(R (R Z5501 u112 112) u126 126),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2708 113),(R Z7218 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4218,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5066 u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1973,(R Z5730 u126 126),Z1973,Z1973⟩,⟨(R u124 Z2986 124),(R Z7377 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z383,(R Z4554 u96 96),Z383,Z383⟩,⟨(R Z1333 u30 30),(R Z5172 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6391,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3437,(R Z7589 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z602,(R Z4782 u126 126),Z602,Z602⟩,⟨Z1509,(R Z5298 u112 112),Z1509,Z1509⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6959 u24 24) u88 88),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3658,(R Z7784 u30 30),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z982,Z4980,Z982,Z982⟩,⟨Z1850,(R (R Z5612 u96 96) u112 112),Z1850,Z1850⟩,⟨(R u56 Z2749 56),(R Z7263 u30 30),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z273,Z4290,Z273,Z273⟩,⟨(R Z1147 u88 88),(R Z5090 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1992,(R Z5768 u96 96),Z1992,Z1992⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7426 u24 24) u88 88),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4601 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u92 92),Z5210,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2180 u46 46),(R Z6574 u30 30),(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨Z3495,(R (R (R Z7653 u24 24) u30 30) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u109 Z659 109),Z4838,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z5346,Z1575,Z1575⟩,⟨(R u113 Z2519 113),(R Z7005 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z773 u75 75) u111 111),Z4877,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5403 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7129 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,(R (R Z4149 u78 78) u96 96),Z176,Z176⟩,⟨Z1018,(R Z5007 u112 112),Z1018,Z1018⟩,⟨(R Z1887 u108 108),(R Z5666 u96 96),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u56 Z2843 56),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4473 u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1276,(R Z5129 u78 78),Z1276,Z1276⟩,⟨(R Z2047 u111 111),(R (R Z5845 u112 112) u126 126),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3328,(R Z7492 u30 30),Z3328,Z3328⟩⟩,⟨⟨Z489,(R Z4741 u96 96),Z489,Z489⟩,⟨Z1416,Z5252,Z1416,Z1416⟩,⟨(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),(R (R (R Z6819 u24 24) u88 88) u92 92),(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123),(R (R (R (R u107 (R Z2241 u75 75) 107) u108 108) u111 111) u123 123)⟩,⟨Z3566,(R (R Z7683 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1773,(R Z5465 u96 96),Z1773,Z1773⟩,⟨(R u124 Z2662 124),Z7191,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z192,Z4190,Z192,Z192⟩,⟨Z1077,(R Z5037 u112 112),Z1077,Z1077⟩,⟨Z1947,(R Z5709 u96 96),Z1947,Z1947⟩,⟨Z2952,(R (R Z7359 u16 16) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z351 u87 87),(R Z4515 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1307,(R (R Z5151 u78 78) u96 96),Z1307,Z1307⟩,⟨(R u56 Z2063 56),(R (R Z6257 u16 16) u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3394,(R Z7528 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4766 u78 78) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1491 u30 30),Z5277,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2322 109),(R (R (R Z6920 u16 16) u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3617,(R Z7748 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,(R Z4932 u112 112),Z931,Z931⟩,⟨(R u107 Z1815 107),Z5592,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2718 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,(R Z4234 u112 112),Z247,Z247⟩,⟨Z1129,(R Z5073 u78 78),Z1129,Z1129⟩,⟨Z1980,(R Z5738 u112 112),Z1980,Z1980⟩,⟨(R u43 Z3015 43),(R Z7386 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z390,(R Z4562 u96 96),Z390,Z390⟩,⟨Z1341,(R (R Z5181 u78 78) u126 126),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3455,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z4793,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨Z1515,Z5315,Z1515,Z1515⟩,⟨(R u49 Z2496 49),Z6969,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3670,(R Z7791 u30 30),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z149,(R Z4082 u96 96),Z149,Z149⟩,⟨Z986,Z4985,Z986,Z986⟩,⟨Z1859,(R Z5630 u126 126),Z1859,Z1859⟩,⟨Z2770,(R (R (R Z7295 u16 16) u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z285,(R Z4331 u96 96),Z285,Z285⟩,⟨(R u23 Z1162 23),(R Z5094 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1996,(R (R Z5777 u96 96) u126 126),Z1996,Z1996⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7432 u24 24) u88 88),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨Z1364,(R Z5217 u112 112),Z1364,Z1364⟩,⟨Z2201,(R Z6590 u30 30),Z2201,Z2201⟩,⟨Z3501,(R (R (R Z7657 u24 24) u30 30) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z665 u78 78),(R Z4847 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1583 23),Z5355,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2525 49),(R Z7053 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z4884 u112 112),Z808,Z808⟩,⟨Z1731,(R Z5438 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z7143 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,(R Z4154 u78 78),Z180,Z180⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5014 u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1892 45),Z5674,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z7339 u16 16) u24 24) u88 88),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u23 Z320 23),Z4482,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1284,(R (R Z5133 u78 78) u112 112),Z1284,Z1284⟩,⟨Z2051,Z6034,Z2051,Z2051⟩,⟨Z3352,(R (R Z7504 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z501,(R Z4751 u78 78),Z501,Z501⟩,⟨Z1424,Z5259,Z1424,Z1424⟩,⟨(R u43 Z2247 43),(R (R Z6824 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3581,(R Z7699 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,(R (R Z4916 u78 78) u112 112),Z906,Z906⟩,⟨Z1778,(R (R Z5471 u96 96) u126 126),Z1778,Z1778⟩,⟨Z2670,Z7200,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),Z4208,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),(R Z5057 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,(R (R Z5715 u96 96) u126 126),Z1959,Z1959⟩,⟨Z2965,(R (R Z7364 u16 16) u30 30),Z2965,Z2965⟩⟩,⟨⟨Z357,Z4530,Z357,Z357⟩,⟨Z1315,(R Z5158 u78 78),Z1315,Z1315⟩,⟨Z2067,(R Z6270 u16 16),Z2067,Z2067⟩,⟨Z3412,Z7552,Z3412,Z3412⟩⟩,⟨⟨Z573,Z4772,Z573,Z573⟩,⟨Z1495,(R Z5283 u126 126),Z1495,Z1495⟩,⟨(R u109 Z2326 109),(R Z6928 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3632,(R Z7757 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4029 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R Z4942 u96 96),Z936,Z936⟩,⟨(R u107 Z1828 107),Z5600,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),(R Z7239 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z258,(R Z4248 u126 126),Z258,Z258⟩,⟨Z1139,(R (R Z5078 u78 78) u96 96),Z1139,Z1139⟩,⟨Z1984,(R Z5754 u96 96),Z1984,Z1984⟩,⟨Z3105,Z7403,Z3105,Z3105⟩⟩,⟨⟨(R Z400 u88 88),(R Z4567 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1351,Z5196,Z1351,Z1351⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6474 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3462,(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u45 Z625 45),Z4807,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1550,Z5319,Z1550,Z1550⟩,⟨(R u113 Z2508 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3677,Z7813,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,⟨Z992,(R Z4992 u96 96),Z992,Z992⟩,⟨Z1864,(R Z5641 u126 126),Z1864,Z1864⟩,⟨(R Z2783 u120 120),(R Z7299 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4428,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1167 23),(R (R Z5100 u78 78) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2021,(R Z5791 u112 112),Z2021,Z2021⟩,⟨(R u128 (R u127 Z3246 127) 128),(R (R Z7444 u30 30) u92 92),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z466,(R Z4675 u112 112),Z466,Z466⟩,⟨Z1369,(R Z5237 u96 96),Z1369,Z1369⟩,⟨(R Z2205 u108 108),(R (R Z6719 u24 24) u88 88),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3515,(R (R Z7662 u24 24) u88 88),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4852,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1610,(R Z5363 u96 96),Z1610,Z1610⟩,⟨(R u49 Z2530 49),(R Z7061 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z4896 u112 112) u126 126),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1754,Z5446,Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R Z7177 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,(R Z4166 u78 78),Z184,Z184⟩,⟨(R (R Z1040 u88 88) u92 92),Z5021,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1918 109),(R Z5685 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2898 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z331,Z4491,Z331,Z331⟩,⟨Z1293,(R Z5140 u78 78),Z1293,Z1293⟩,⟨(R u56 Z2055 56),(R Z6198 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3372,(R (R Z7508 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z508 u78 78),(R Z4756 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1437 u60 60),(R Z5263 u112 112),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2309 45),(R Z6851 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3591,Z7708,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z4924,Z921,Z921⟩,⟨Z1782,(R Z5486 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2687 49),Z7209,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4212,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1101,(R Z5062 u78 78),Z1101,Z1101⟩,⟨(R Z1967 u46 46),(R Z5723 u126 126),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2971,(R (R Z7368 u16 16) u30 30),Z2971,Z2971⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4535 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1322,(R Z5165 u78 78),Z1322,Z1322⟩,⟨Z2079,(R (R Z6354 u24 24) u88 88),Z2079,Z2079⟩,⟨Z3420,(R (R Z7573 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R Z588 u16 16),Z4776,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1499,(R Z5290 u126 126),Z1499,Z1499⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z6941,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3639,(R Z7776 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z954 23),(R Z4956 u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1840,(R Z5608 u96 96),Z1840,Z1840⟩,⟨(R u56 Z2737 56),(R Z7255 u92 92),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z267,(R Z4273 u96 96),Z267,Z267⟩,⟨(R Z1143 u88 88),(R Z5082 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1988,(R Z5761 u96 96),Z1988,Z1988⟩,⟨(R u45 Z3124 45),(R Z7414 u30 30),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4581 u96 96) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1355 u92 92),Z5200,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2175,(R (R Z6534 u30 30) u92 92),Z2175,Z2175⟩,⟨Z3467,(R (R (R Z7648 u24 24) u88 88) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u45 Z633 45),(R Z4828 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5325 u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2514 113),(R Z6994 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩⟩,⟨⟨⟨Z164,(R Z4124 u78 78),Z164,Z164⟩,⟨Z999,Z4996,Z999,Z999⟩,⟨Z1870,Z5655,Z1870,Z1870⟩,⟨(R u56 (R u23 Z2791 23) 56),(R (R Z7310 u16 16) u92 92),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4432 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5118 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2032,(R Z5805 u126 126),Z2032,Z2032⟩,⟨Z3319,(R Z7453 u30 30),Z3319,Z3319⟩⟩,⟨⟨Z474,(R (R Z4702 u112 112) u126 126),Z474,Z474⟩,⟨Z1385,Z5241,Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z6773 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3536,(R (R Z7673 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z747 u16 16),(R Z4859 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5371 u126 126),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2550 113),Z7096,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z753,(R (R Z4866 u96 96) u126 126),Z753,Z753⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5377 u96 96) u112 112),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z173,(R Z4144 u78 78),Z173,Z173⟩,⟨(R Z1011 u24 24),Z5004,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1882,(R Z5663 u96 96),Z1882,Z1882⟩,⟨(R u127 Z2830 127),(R (R (R Z7332 u16 16) u24 24) u88 88),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u23 Z308 23),Z4470,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1258,(R (R Z5125 u78 78) u126 126),Z1258,Z1258⟩,⟨(R Z2043 u111 111),(R (R Z5830 u112 112) u126 126),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3325,Z7475,Z3325,Z3325⟩⟩,⟨⟨Z483,Z4738,Z483,Z483⟩,⟨(R (R Z1412 u75 75) u123 123),Z5249,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u43 Z2224 43),Z6798,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3557,(R (R Z7679 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5459 u112 112),Z1770,Z1770⟩,⟨(R u56 Z2640 56),(R Z7184 u16 16),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z189,(R (R Z4171 u78 78) u112 112),Z189,Z189⟩,⟨(R u23 Z1057 23),(R Z5031 u112 112),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1936 109),(R Z5696 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2937 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4496 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1304,(R (R Z5148 u78 78) u96 96),Z1304,Z1304⟩,⟨Z2060,(R Z6237 u16 16),Z2060,Z2060⟩,⟨Z3382,(R Z7523 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u43 Z521 43),(R Z4761 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1488 u30 30),(R Z5271 u96 96),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3614,(R (R Z7738 u30 30) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z4929,Z927,Z927⟩,⟨(R u43 Z1801 43),Z5587,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2712 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4230,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1126,(R Z5067 u78 78),Z1126,Z1126⟩,⟨Z1975,Z5732,Z1975,Z1975⟩,⟨(R u124 Z2987 124),(R Z7383 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z384,(R Z4555 u96 96),Z384,Z384⟩,⟨Z1338,(R (R Z5173 u78 78) u112 112),Z1338,Z1338⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z6402 u24 24) u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z3451,(R Z7597 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4784,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,⟨Z1510,(R Z5301 u126 126),Z1510,Z1510⟩,⟨(R (R Z2457 u16 16) u46 46),Z6960,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3660,(R Z7785 u30 30),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4079,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z983 u87 87),(R Z4981 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1853,(R (R Z5615 u96 96) u126 126),Z1853,Z1853⟩,⟨(R u56 Z2750 56),Z7266,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z276,(R Z4294 u112 112),Z276,Z276⟩,⟨(R u23 Z1159 23),(R Z5091 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1993,(R (R Z5769 u96 96) u112 112),Z1993,Z1993⟩,⟨(R u109 Z3150 109),(R (R Z7428 u24 24) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4602 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨Z2198,(R Z6578 u30 30),Z2198,Z2198⟩,⟨Z3496,(R (R (R Z7654 u24 24) u30 30) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u109 Z660 109),(R Z4839 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1577 23),(R Z5347 u112 112),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2521 113),Z7010,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z774 u111 111),(R Z4878 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5406 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z7131 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z177,(R (R Z4150 u78 78) u96 96),Z177,Z177⟩,⟨Z1019,(R Z5010 u126 126),Z1019,Z1019⟩,⟨(R Z1888 u108 108),(R (R Z5667 u96 96) u112 112),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u56 Z2846 56),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4474 u96 96),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1278,(R Z5130 u78 78),Z1278,Z1278⟩,⟨(R Z2048 u111 111),(R (R Z5855 u112 112) u126 126),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3337,(R (R Z7501 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z495,Z4743,Z495,Z495⟩,⟨Z1418,(R Z5253 u112 112),Z1418,Z1418⟩,⟨(R u43 Z2243 43),(R (R (R Z6820 u24 24) u30 30) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3572,(R (R Z7688 u30 30) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R Z4913 u78 78),Z883,Z883⟩,⟨Z1774,(R Z5466 u96 96),Z1774,Z1774⟩,⟨(R u124 Z2663 124),(R Z7192 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z193,Z4202,Z193,Z193⟩,⟨Z1078,(R Z5042 u112 112),Z1078,Z1078⟩,⟨Z1953,(R Z5710 u96 96),Z1953,Z1953⟩,⟨Z2953,(R (R Z7360 u16 16) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R Z352 u87 87),(R Z4516 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1309,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1309,Z1309⟩,⟨Z2064,(R (R Z6258 u16 16) u30 30),Z2064,Z2064⟩,⟨Z3395,(R Z7531 u30 30),Z3395,Z3395⟩⟩,⟨⟨(R u43 Z531 43),Z4768,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1492,Z5278,Z1492,Z1492⟩,⟨(R u109 Z2323 109),(R (R Z6922 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3618,(R Z7750 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R Z4935 u126 126),Z932,Z932⟩,⟨(R u107 Z1818 107),(R Z5593 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z249,(R Z4235 u112 112),Z249,Z249⟩,⟨Z1130,(R Z5075 u78 78),Z1130,Z1130⟩,⟨Z1981,(R Z5741 u126 126),Z1981,Z1981⟩,⟨(R u43 Z3019 43),(R (R Z7399 u24 24) u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z392,(R Z4563 u96 96),Z392,Z392⟩,⟨Z1342,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6462 u24 24) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3456,(R (R (R Z7634 u24 24) u30 30) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4794 u112 112),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1516,Z5316,Z1516,Z1516⟩,⟨(R u49 Z2505 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3671,Z7797,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z150,(R Z4083 u96 96),Z150,Z150⟩,⟨(R Z988 u87 87),(R Z4986 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1861,Z5632,Z1861,Z1861⟩,⟨Z2779,(R Z7296 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z286,(R Z4332 u96 96),Z286,Z286⟩,⟨(R u23 Z1164 23),(R Z5095 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2017,(R (R (R Z5781 u96 96) u112 112) u126 126),Z2017,Z2017⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7434 u92 92),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z460,(R Z4629 u112 112),Z460,Z460⟩,⟨Z1365,(R Z5220 u126 126),Z1365,Z1365⟩,⟨(R Z2202 u108 108),(R Z6594 u30 30),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z3508,(R (R (R Z7658 u24 24) u30 30) u88 88),Z3508,Z3508⟩⟩,⟨⟨Z676,(R Z4849 u96 96),Z676,Z676⟩,⟨Z1584,Z5357,Z1584,Z1584⟩,⟨(R u49 Z2527 49),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4887 u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1742,(R Z5441 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z7173 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,(R Z4158 u78 78),Z181,Z181⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5015 u96 96),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z1904 45),(R Z5675 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7340 u16 16) u24 24) u88 88),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z322,Z4484,Z322,Z322⟩,⟨Z1286,(R (R Z5136 u78 78) u126 126),Z1286,Z1286⟩,⟨(R u56 Z2052 56),(R Z6038 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3353,(R (R Z7505 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z505,(R Z4752 u78 78),Z505,Z505⟩,⟨Z1425,Z5260,Z1425,Z1425⟩,⟨(R u43 Z2249 43),(R (R Z6839 u30 30) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3582,(R Z7700 u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R Z4919 u78 78) u126 126),Z907,Z907⟩,⟨Z1779,(R Z5479 u126 126),Z1779,Z1779⟩,⟨(R u124 Z2674 124),(R (R Z7203 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4209,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1093,(R Z5058 u78 78),Z1093,Z1093⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R Z2968 u60 60),(R (R Z7365 u16 16) u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z360,Z4532,Z360,Z360⟩,⟨Z1316,(R Z5159 u78 78),Z1316,Z1316⟩,⟨(R u56 Z2068 56),(R Z6278 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3415,(R (R (R Z7569 u24 24) u30 30) u88 88),Z3415,Z3415⟩⟩,⟨⟨Z579,Z4773,Z579,Z579⟩,⟨Z1496,Z5285,Z1496,Z1496⟩,⟨(R u109 Z2327 109),(R (R Z6934 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3633,(R Z7770 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z941 23),(R Z4950 u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1830 107),Z5602,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2731,Z7246,Z2731,Z2731⟩⟩,⟨⟨Z261,Z4254,Z261,Z261⟩,⟨Z1140,(R Z5079 u78 78),Z1140,Z1140⟩,⟨Z1985,(R Z5755 u96 96),Z1985,Z1985⟩,⟨(R u45 Z3111 45),Z7405,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z401,(R Z4568 u96 96),Z401,Z401⟩,⟨Z1352,Z5197,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6478 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3463,(R (R (R Z7644 u24 24) u88 88) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u45 Z627 45),(R Z4811 u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1566 u78 78) u96 96),Z5320,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2510 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3680,Z7833,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,(R Z4101 u112 112),Z160,Z160⟩,⟨Z993,Z4993,Z993,Z993⟩,⟨Z1866,(R (R Z5645 u112 112) u126 126),Z1866,Z1866⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7301 u16 16),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4429 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1168 23),(R Z5115 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2022,Z5796,Z2022,Z2022⟩,⟨(R u127 Z3252 127),(R Z7446 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z470,(R Z4686 u126 126),Z470,Z470⟩,⟨Z1381,Z5238,Z1381,Z1381⟩,⟨(R u43 Z2210 43),(R (R Z6736 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3517,(R (R Z7663 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z4853,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u127 Z1611 127),Z5365,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2531 49),(R Z7062 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z5449 u112 112),Z1755,Z1755⟩,⟨(R Z2626 u123 123),(R (R Z7178 u16 16) u92 92),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z185,(R Z4167 u78 78),Z185,Z185⟩,⟨(R (R Z1041 u88 88) u92 92),Z5022,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1924 109),Z5687,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2902 49),(R Z7347 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z333,Z4492,Z333,Z333⟩,⟨Z1296,(R Z5141 u78 78),Z1296,Z1296⟩,⟨Z2056,Z6210,Z2056,Z2056⟩,⟨Z3373,(R (R Z7509 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z510 u78 78),(R Z4757 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1439 u60 60),(R Z5266 u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2310 45),Z6856,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3594,(R (R Z7733 u30 30) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4925,Z922,Z922⟩,⟨Z1784,(R Z5492 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z7210,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4213 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1102,(R (R Z5063 u78 78) u96 96),Z1102,Z1102⟩,⟨(R Z1969 u46 46),Z5725,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R Z2972 u60 60),(R Z7370 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4536 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1323,(R Z5166 u78 78),Z1323,Z1323⟩,⟨Z2082,Z6358,Z2082,Z2082⟩,⟨Z3432,(R (R Z7574 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z589,Z4777,Z589,Z589⟩,⟨Z1503,Z5292,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6943,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3641,(R Z7777 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z4961 u112 112),Z960,Z960⟩,⟨Z1841,(R Z5609 u96 96),Z1841,Z1841⟩,⟨(R u56 Z2745 56),(R Z7257 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z270,(R Z4274 u96 96),Z270,Z270⟩,⟨(R Z1144 u88 88),(R (R Z5083 u78 78) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1989,(R Z5762 u96 96),Z1989,Z1989⟩,⟨(R u45 Z3125 45),(R (R Z7423 u24 24) u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z406,(R (R Z4582 u96 96) u126 126),Z406,Z406⟩,⟨(R Z1356 u92 92),Z5202,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2176 u46 46),(R Z6538 u92 92),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3488,(R (R (R Z7649 u24 24) u88 88) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u45 Z634 45),Z4832,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z5340,Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R Z6995 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3686⟩⟩,⟨⟨⟨Z165,(R Z4126 u78 78),Z165,Z165⟩,⟨Z1003,(R Z4997 u112 112),Z1003,Z1003⟩,⟨Z1873,Z5656,Z1873,Z1873⟩,⟨(R u56 Z2793 56),(R (R Z7311 u16 16) u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4448,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5119 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2034,(R (R Z5809 u112 112) u126 126),Z2034,Z2034⟩,⟨Z3321,(R Z7455 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z475,(R (R Z4703 u112 112) u126 126),Z475,Z475⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5242 u112 112),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u43 Z2216 43),(R Z6775 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3538,(R (R Z7674 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R Z748 u16 16),(R Z4860 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5373 u96 96),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2551 113),(R Z7097 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z4870,Z758,Z758⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5380 u96 96) u126 126),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7119 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,(R Z4146 u78 78),Z174,Z174⟩,⟨(R Z1012 u24 24),Z5005,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R Z1884 u108 108),(R Z5664 u96 96),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z309,Z4471,Z309,Z309⟩,⟨Z1266,(R Z5127 u78 78),Z1266,Z1266⟩,⟨(R Z2044 u111 111),(R Z5838 u112 112),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3326,Z7477,Z3326,Z3326⟩⟩,⟨⟨Z484,Z4739,Z484,Z484⟩,⟨Z1414,Z5250,Z1414,Z1414⟩,⟨(R u43 Z2225 43),Z6803,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3560,(R (R Z7680 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R Z5462 u126 126),Z1771,Z1771⟩,⟨(R u56 Z2647 56),(R Z7186 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z190,(R (R Z4172 u78 78) u112 112),Z190,Z190⟩,⟨Z1067,(R Z5034 u126 126),Z1067,Z1067⟩,⟨Z1939,(R (R Z5700 u112 112) u126 126),Z1939,Z1939⟩,⟨(R Z2942 u123 123),(R (R Z7357 u16 16) u92 92),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4513 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1305,(R (R Z5149 u78 78) u96 96),Z1305,Z1305⟩,⟨(R u56 Z2061 56),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3392,(R Z7525 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u43 Z522 43),(R Z4762 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1489 u30 30),(R (R Z5272 u96 96) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),Z6893,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3615,(R (R Z7739 u30 30) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z4930,Z928,Z928⟩,⟨(R u43 Z1802 43),(R Z5588 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2713 113),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R (R Z5068 u78 78) u112 112),Z1127,Z1127⟩,⟨Z1976,(R Z5733 u112 112),Z1976,Z1976⟩,⟨(R u124 Z2988 124),(R Z7384 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z386,(R Z4558 u96 96),Z386,Z386⟩,⟨Z1339,(R (R Z5176 u78 78) u126 126),Z1339,Z1339⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z6450 u24 24) u88 88),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z3452,(R Z7601 u30 30),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z4787,(R (R (R Z614 u75 75) u92 92) u108 108),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨Z1513,(R (R Z5305 u112 112) u126 126),Z1513,Z1513⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6961 u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3665,(R Z7787 u30 30),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨(R Z984 u87 87),Z4983,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1856,Z5626,Z1856,Z1856⟩,⟨Z2754,Z7281,Z2754,Z2754⟩⟩,⟨⟨Z277,(R Z4329 u96 96),Z277,Z277⟩,⟨(R u23 Z1160 23),(R (R Z5092 u78 78) u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1994,(R (R Z5772 u96 96) u126 126),Z1994,Z1994⟩,⟨(R u109 Z3151 109),(R (R Z7429 u24 24) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4603 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1361,(R Z5212 u96 96),Z1361,Z1361⟩,⟨Z2199,(R Z6582 u30 30),Z2199,Z2199⟩,⟨Z3498,(R (R (R Z7655 u24 24) u30 30) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u109 Z663 109),Z4843,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z5352,Z1578,Z1578⟩,⟨(R u49 Z2523 49),Z7011,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z775 u75 75) u111 111),(R Z4881 u126 126),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5410 u112 112) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7137 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,(R (R Z4151 u78 78) u96 96),Z178,Z178⟩,⟨Z1025,(R Z5012 u96 96),Z1025,Z1025⟩,⟨(R Z1889 u108 108),(R (R Z5670 u96 96) u126 126),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u56 Z2852 56),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z318,(R Z4475 u96 96),Z318,Z318⟩,⟨Z1281,(R Z5131 u78 78),Z1281,Z1281⟩,⟨Z2049,(R (R Z5982 u24 24) u88 88),Z2049,Z2049⟩,⟨Z3347,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3347,Z3347⟩⟩,⟨⟨Z499,Z4745,Z499,Z499⟩,⟨Z1419,(R Z5256 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R (R Z6821 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3574,(R Z7695 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,(R Z4914 u78 78),Z904,Z904⟩,⟨Z1775,(R Z5467 u96 96),Z1775,Z1775⟩,⟨(R u124 Z2668 124),(R Z7193 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z194,Z4204,Z194,Z194⟩,⟨(R Z1089 u87 87),(R Z5045 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1955,(R Z5711 u96 96),Z1955,Z1955⟩,⟨Z2963,(R (R Z7362 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨Z353,Z4522,Z353,Z353⟩,⟨Z1310,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1310,Z1310⟩,⟨(R u56 Z2065 56),(R Z6266 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3399,(R Z7533 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z532 43),Z4769,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1493,Z5279,Z1493,Z1493⟩,⟨(R u109 Z2324 109),(R Z6924 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3619,(R Z7754 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,⟨Z933,Z4937,Z933,Z933⟩,⟨(R u107 Z1819 107),(R Z5596 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z255,(R Z4236 u112 112),Z255,Z255⟩,⟨Z1131,(R Z5076 u78 78),Z1131,Z1131⟩,⟨Z1982,(R (R Z5745 u112 112) u126 126),Z1982,Z1982⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7401 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z394,(R Z4565 u96 96),Z394,Z394⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6466 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3458,(R (R Z7635 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨Z1517,(R Z5317 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2506 113),(R (R (R Z6973 u24 24) u30 30) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3672,Z7798,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z156,(R Z4084 u96 96),Z156,Z156⟩,⟨Z989,(R Z4989 u126 126),Z989,Z989⟩,⟨Z1862,(R Z5633 u112 112),Z1862,Z1862⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7297 u16 16) u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z289,(R Z4362 u126 126),Z289,Z289⟩,⟨(R u23 Z1165 23),(R Z5096 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2018,Z5789,Z2018,Z2018⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7435 u30 30),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨Z463,(R Z4631 u112 112),Z463,Z463⟩,⟨Z1366,Z5235,Z1366,Z1366⟩,⟨(R Z2203 u108 108),Z6657,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3510,(R (R Z7660 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4850,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u23 Z1586 23),(R Z5358 u112 112),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2528 49),(R (R Z7059 u16 16) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4889 u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1745,Z5443,Z1745,Z1745⟩,⟨(R u113 Z2613 113),(R Z7175 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,(R Z4162 u78 78),Z182,Z182⟩,⟨(R Z1038 u88 88),(R (R Z5016 u96 96) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1905 45),Z5681,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7341 u16 16) u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z328,Z4489,Z328,Z328⟩,⟨Z1287,(R (R Z5138 u78 78) u96 96),Z1287,Z1287⟩,⟨Z2053,(R Z6170 u16 16),Z2053,Z2053⟩,⟨Z3357,(R (R Z7506 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z506 u78 78),(R Z4753 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1427,Z5261,Z1427,Z1427⟩,⟨(R u43 Z2251 43),(R Z6849 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3583,(R Z7702 u30 30),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z4921,Z908,Z908⟩,⟨Z1780,Z5482,Z1780,Z1780⟩,⟨(R Z2677 u120 120),(R Z7205 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4210,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1094 u87 87),(R Z5060 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1964 u46 46),Z5719,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R Z2969 u60 60),(R (R Z7366 u16 16) u30 30),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z366,(R Z4533 u112 112),Z366,Z366⟩,⟨Z1317,(R (R Z5160 u78 78) u112 112),Z1317,Z1317⟩,⟨(R u56 Z2069 56),(R Z6286 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3417,(R (R Z7570 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z586 u16 16),(R Z4774 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1497,Z5286,Z1497,Z1497⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6937 u30 30),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3635,(R Z7772 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z113,(R Z4031 u112 112),Z113,Z113⟩,⟨(R u23 Z942 23),Z4954,(R u23 Z942 23),(R u23 Z942 23)⟩,⟨Z1833,(R Z5603 u112 112),Z1833,Z1833⟩,⟨Z2734,(R (R Z7248 u30 30) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z262,Z4256,Z262,Z262⟩,⟨Z1141,(R Z5080 u78 78),Z1141,Z1141⟩,⟨Z1986,(R (R Z5756 u96 96) u112 112),Z1986,Z1986⟩,⟨(R u45 Z3113 45),Z7408,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4570 u96 96) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1353,(R Z5198 u96 96),Z1353,Z1353⟩,⟨Z2155,(R (R Z6482 u24 24) u88 88),Z2155,Z2155⟩,⟨Z3464,(R (R (R Z7646 u24 24) u88 88) u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u45 Z628 45),Z4826,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5321,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2511 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3682⟩⟩,⟨⟨⟨Z161,(R Z4103 u112 112),Z161,Z161⟩,⟨Z997,Z4994,Z997,Z997⟩,⟨Z1867,(R Z5653 u96 96),Z1867,Z1867⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7302 u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z296,(R Z4430 u96 96),Z296,Z296⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5116 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2028,(R Z5797 u112 112),Z2028,Z2028⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z7447 u92 92),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨Z471,(R Z4688 u126 126),Z471,Z471⟩,⟨Z1382,Z5239,Z1382,Z1382⟩,⟨(R u43 Z2212 43),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3521,(R (R Z7664 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z724,(R Z4854 u112 112),Z724,Z724⟩,⟨(R u127 Z1614 127),Z5367,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2532 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z5452 u126 126),Z1756,Z1756⟩,⟨Z2628,(R (R Z7179 u16 16) u30 30),Z2628,Z2628⟩⟩,⟨⟨Z186,(R Z4168 u78 78),Z186,Z186⟩,⟨Z1042,Z5023,Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R Z5688 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2916,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2916,Z2916⟩⟩,⟨⟨Z335,(R Z4493 u112 112),Z335,Z335⟩,⟨Z1299,(R Z5142 u78 78),Z1299,Z1299⟩,⟨(R u56 Z2057 56),Z6218,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z3375,(R (R Z7510 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4758 u78 78) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1466,(R Z5268 u96 96),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z6857,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3595,(R (R Z7735 u30 30) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,Z4926,Z923,Z923⟩,⟨(R u43 Z1789 43),(R Z5494 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2693 49),Z7211,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4214 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1105,(R Z5064 u78 78),Z1105,Z1105⟩,⟨Z1970,Z5726,Z1970,Z1970⟩,⟨(R u124 Z2975 124),(R Z7371 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z380,(R Z4548 u126 126),Z380,Z380⟩,⟨Z1327,(R (R Z5167 u78 78) u112 112),Z1327,Z1327⟩,⟨Z2088,Z6371,Z2088,Z2088⟩,⟨Z3433,(R Z7579 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R Z590 u16 16),Z4778,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,(R Z5293 u112 112),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6947 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3653,(R Z7782 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,(R Z4964 u126 126),Z970,Z970⟩,⟨Z1847,(R Z5610 u96 96),Z1847,Z1847⟩,⟨(R u56 Z2746 56),(R Z7259 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z271,(R Z4275 u96 96),Z271,Z271⟩,⟨(R Z1145 u88 88),(R (R Z5086 u78 78) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,(R (R Z5763 u96 96) u112 112),Z1990,Z1990⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4583 u96 96) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1357 u92 92),(R Z5203 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2177 u46 46),(R Z6545 u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z3489,(R (R (R Z7650 u24 24) u88 88) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u45 Z638 45),(R Z4833 u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1573,Z5341,Z1573,Z1573⟩,⟨(R u113 Z2517 113),(R Z6997 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3688⟩⟩,⟨⟨⟨Z166,(R Z4130 u78 78),Z166,Z166⟩,⟨Z1004,(R Z5000 u126 126),Z1004,Z1004⟩,⟨Z1875,Z5657,Z1875,Z1875⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7315 u16 16),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z300,(R Z4449 u112 112),Z300,Z300⟩,⟨Z1254,(R Z5120 u78 78),Z1254,Z1254⟩,⟨Z2035,(R Z5818 u112 112),Z2035,Z2035⟩,⟨Z3322,(R Z7457 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z476,(R (R Z4704 u112 112) u126 126),Z476,Z476⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z5245 u126 126),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,⟨(R u43 Z2218 43),(R Z6784 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3540,(R (R Z7675 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z749 u16 16),(R Z4861 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5374 u96 96),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7098 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42989 ok42989)
