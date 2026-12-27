import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 1269787) (lf 98966985769012) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 123155906297886) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 7674674275065304383502) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 6641512492847125954576) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485877768) (lf 9298113875234985246772) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 101166076067876) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 6641584554839210524696) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 123158724870216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 107764890763326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944596496389) (lf 89619861864464) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 954862082686615580) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996333166321254422) (lf 7231754255613330292744) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 206715971371064))) (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 10478164980977407000588) (lf 13087752250) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 11274813480) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 101165002326036) (lf 2089183) (lf 2089183))) (node (node (lf 6198790635083801870468) (lf 3506487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 9297870661063897497616) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 109963645616186) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 93469628776486) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 1958031) (lf 102264782405656) (lf 1958031) (lf 1958031)) (node (lf 44535523123217) (lf 123159530176596) (lf 44535523123217) (lf 44535523123217)) (node (lf 1648386740300070990) (lf 130857453863016) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 117110136316053) (lf 900827138058944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 138546787123228) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 93467615510536) (lf 5973385289) (lf 5973385289)) (lf 16980598971))) (node (node (node (lf 11074084997) (lf 3277077) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 138549404860480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 109962706092076) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 11141382182) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 12416524453) (lf 102264245534736) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162629) (lf 9372080998813587701818) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542568) (lf 7674674290458467172394) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1225023080250851336) (lf 3252619) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 63225878437907) (lf 9298086838244058185752) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709085524113) (lf 14161133582) (lf 123709085524113) (lf 123709085524113)) (lf 2007157)) (node (node (lf 10268893331) (lf 109962102112284) (lf 10268893331) (lf 10268893331)) (node (lf 101716973658265) (lf 1135030259721961500) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 78074720927756) (lf 761931) (lf 761931)) (lf 139104664527069))) (node (node (node (lf 11208302727) (lf 3408159) (lf 11208302727) (lf 11208302727)) (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 8264979113515059462196) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 16375873652) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 9371954874934276915216) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 13825065024) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 134152364916786) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940553) (lf 3539325) (lf 14026940553) (lf 14026940553)) (node (lf 31339638464533) (lf 954849988058529820) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 14161526846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525)) (node (node (lf 101715631349911) (lf 138551552344092) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 102265185058846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 104463000387596) (lf 1826971) (lf 1826971)) (lf 141304358887615)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 2080595979) (lf 12080021539) (lf 2080595979) (lf 2080595979)) (node (lf 17114325179) (lf 139648580960286) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 127552879132686) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325703) (lf 3326251) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 83572547584016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147913) (lf 138550545711156) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 104464611000356) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794827) (lf 3514795) (lf 43432789794827) (lf 43432789794827)) (node (lf 15906218125) (lf 94568200896536) (lf 15906218125) (lf 15906218125)) (node (lf 131405666967695) (lf 9372081006510169096264) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 134153170223166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509573) (lf 9663963152) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 1144013269854748700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 81372987424776) (lf 2023641) (lf 2023641)) (lf 8523849851))) (node (node (node (lf 872488965) (lf 3293453) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777399830) (lf 112161125400640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 113260972589096) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 114359142055956) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399558) (lf 3440955) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999397) (lf 6641602564839673528336) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 9298077849736501100602) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 8560118003799113007142) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3309933) (lf 13892706443) (lf 13892706443)) (node (lf 16040386703) (lf 918817891968090136) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 139652204838996) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 134156257230956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087250813074) (lf 10201096216) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825541145) (lf 927853678659469340) (lf 3825541145) (lf 3825541145)) (node (lf 794713) (lf 1153022668803866632) (lf 794713) (lf 794713)) (lf 16846315707))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 927851487487967304) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 113261241024556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1062942981286101034) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 918813493921579024) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947140) (lf 1008916274136809536) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108407095464) (lf 114360618450986) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9731956873) (lf 3449251) (lf 9731956873) (lf 9731956873)) (node (lf 837768498751226002) (lf 9298113859841822457880) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008921229322190992) (lf 1728672) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 64329148440629)) (node (node (lf 10671546503) (lf 112163272884252) (lf 10671546503) (lf 10671546503)) (node (lf 12416516248) (lf 756691603112132638) (lf 12416516248) (lf 12416516248)) (node (lf 1007699) (lf 10738565132) (lf 1007699) (lf 1007699)) (lf 1153060609606910172))) (node (node (node (lf 11208417415) (lf 3522847) (lf 11208417415) (lf 11208417415)) (node (lf 55528357437477) (lf 1144030866671910996) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 918833285130879028) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1098992669026058320) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3473749) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772115115) (lf 837753097467166744) (lf 15772115115) (lf 15772115115)) (node (lf 121509793800333) (lf 14227767360) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 114361557975096) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 1144001175226662940) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 134705007206549) (lf 14966980688) (lf 134705007206549) (lf 134705007206549)) (lf 1135041812513980628)) (node (node (lf 119307817394325) (lf 1008913529518686238) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078618) (lf 954849988058808350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056395) (lf 129751768203276) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 12550660251) (lf 102265520652346) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028280) (lf 837761893963087912) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353229) (lf 17181032462) (lf 16980353229) (lf 16980353229))) (node (node (lf 92918464454789) (lf 3277107) (lf 92918464454789) (lf 92918464454789)) (node (lf 10847144904496058220550) (lf 756683904920027152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 918836583665762362) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 129753378816036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593097067773902854) (lf 3228003) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564843) (lf 98966247473176) (lf 1564843) (lf 1564843)) (node (lf 8781650092566125297806) (lf 9298167931624653324364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930401964) (lf 129755526299716) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840614172431630340) (lf 1134996725959720976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228325415) (lf 12482723868) (lf 4228325415) (lf 4228325415)) (node (lf 1728663) (lf 6789140484234552836104) (lf 1728663) (lf 1728663)) (lf 8523833459))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282395) (lf 116553870237760) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 8264952087519248678956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 17181081620) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885804043) (lf 3408193) (lf 2885804043) (lf 2885804043)) (node (lf 101716168335525) (lf 9371720687753653223440) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 8265096210403906191418) (lf 15772262603) (lf 15772262603)) (node (lf 7047274537) (lf 127554489745446) (lf 7047274537) (lf 7047274537))) (node (node (lf 7600770206283894702214) (lf 3244399) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1384593) (lf 10201071640) (lf 1384593) (lf 1384593)) (node (lf 123709085573325) (lf 9372081019704308629600) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 1153035866567475262) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 89620801110044) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 1135019264605519900) (lf 4362543157) (lf 4362543157)) (node (lf 729113) (lf 127552476479496) (lf 729113) (lf 729113)) (lf 1711436586065756252))) (node (node (node (lf 7231862348606289805445) (lf 3522841) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008894837821472912) (lf 1144024269602144328) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630279) (lf 9371900847131911159852) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1062950677867495480) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559941) (lf 3391821) (lf 15944059559941) (lf 15944059559941)) (node (lf 15637749897) (lf 1134986279256588304) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114897932) (lf 927853678659469376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 134151828045866) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 1089973376418857106) (lf 9372080980121890029592) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942163) (lf 14161330214) (lf 942163) (lf 942163)) (lf 7852564565)) (node (node (lf 10330428896601853558792) (lf 116561319460892) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11584834533905444192282) (lf 9297933719155262193694) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1007643) (lf 140748226920460) (lf 1007643) (lf 1007643)) (lf 1720444884832075870))) (node (node (node (lf 40134925950983) (lf 3260709) (lf 40134925950983) (lf 40134925950983)) (node (lf 88255274414891845003001860) (lf 1144037459110920259) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 12080119860) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 140753864228980) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964965) (lf 1008889885857382424) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 1135030259721961536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 134152767569976) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 139651063988259) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1008898681950502940) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 15973638254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298262528114529304756)) (node (node (lf 119309428072601) (lf 13087522846) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 1144001175226941470) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1153035863212032012) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 1279038238836817932) (lf 1008908577555374138) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475369016) (lf 918826688061112360) (lf 21475369016) (lf 21475369016)) (node (lf 1040479) (lf 91269397528596) (lf 1040479) (lf 1040479))) (node (node (lf 92919001391241) (lf 3506485) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 927820693310242832) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 12482773050) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 7674728330355460833316) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 1368207) (lf 7379535382582227583000) (lf 1368207) (lf 1368207)) (node (lf 44535523156041) (lf 116562057658446) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 129756331606096) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 107212584484888) (lf 117108257235091) (lf 117108257235091)) (node (lf 1396146674166186006) (lf 113254932676636) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 2023575) (lf 1153011673687425032) (lf 2023575) (lf 2023575)) (lf 8255266875))) (node (node (node (lf 4630683653) (lf 3457297) (lf 4630683653) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 524323) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342661) (lf 8264979109117012951084) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 11007164452) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 11342766217) (lf 8264952072126085890064) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 9298167921729048674362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 17181229094) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898505) (lf 3359091) (lf 44531361898505) (lf 44531361898505)) (node (lf 3959857203) (lf 109961363914776) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 87970326142988) (lf 123709085573265) (lf 123709085573265)) (lf 16443662515)) (node (node (lf 204823) (lf 102258473984028) (lf 204823) (lf 204823)) (node (lf 35737953443865) (lf 14227767324) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 17180983304) (lf 15101272265) (lf 15101272265)) (lf 141304224768237))) (node (node (node (lf 2617368583) (lf 3473693) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 1144026468625399884) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 139649520484396) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 13959954512) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888517) (lf 3440975) (lf 24740957888517) (lf 24740957888517)) (node (lf 10994736881380184383522) (lf 112159850332176) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871749) (lf 1135019264605519936) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 104465550524466) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817677) (lf 3416479) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864371) (lf 837756396002066460) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 14161428530) (lf 1728659) (lf 1728659)) (lf 112434676543674628493180980)) (node (node (lf 10330573028832560971784) (lf 1335324) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124557991190806554) (lf 9371756724247253647390) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810635) (lf 93467883945996) (lf 1810635) (lf 1810635)) (lf 141304358985967))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229469349) (lf 17046986878) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 112162266251316) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234469) (lf 711652308303462424) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898083468) (lf 1144052852273938496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 8560226100085774745656) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 15944596496403) (lf 878296495001272336) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573461) (lf 11543085084) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 2097247) (lf 729111) (lf 729111)) (lf 139654554599654)) (node (node (lf 7969822190145161576596) (lf 1008913530458210348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362592287) (lf 113260301500446) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 90169483231246) (lf 6510321693) (lf 6510321693)) (lf 141304291885280))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 2080612379) (lf 98960543318068) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 9298167906335885885470) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 104463134605326) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432583) (lf 3195179) (lf 84122371432583) (lf 84122371432583)) (node (lf 6641602578041397330052) (lf 6862873421732043227152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485861384) (lf 123157382692916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 7674674287159932289060) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 3440993) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125901) (lf 756688304577249304) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 9298167929425630068808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 127556100358206) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004497941) (lf 107212047908880) (lf 29139004497941) (lf 29139004497941)) (node (lf 828761849185206420) (lf 1008905279020367900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777875) (lf 7674476113383164837896) (lf 1777875) (lf 1777875)) (lf 206715166064696))) (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 1279072873654419468) (lf 1135009369000722467) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630403) (lf 1134999473396121640) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 9002839851673342902292) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3522871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 9371657637358869921808) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 9298059835337991585850) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 97867675353126) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 11476983951) (lf 9297996766251510611992) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 9298167936022699835476) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584176538450182222) (lf 134155988795496) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136283269) (lf 1008913529116033048) (lf 117110136283269) (lf 117110136283269)) (node (lf 466997) (lf 918844280247222300) (lf 466997) (lf 466997)) (node (lf 729173) (lf 97865662087176) (lf 729173) (lf 729173)) (lf 17114816755))) (node (node (node (lf 13221568645) (lf 3293461) (lf 13221568645) (lf 13221568645)) (node (lf 88521357598865) (lf 138551552344128) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 7822338316140471222316) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 882796797167697958) (lf 876645) (lf 876645))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 11342749833) (lf 9297996761853464100880) (lf 11342749833) (lf 11342749833)) (node (lf 44535388872717) (lf 918844280247222336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 1153022671085568042) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 9371873814539030609944) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322191048) (lf 14161182740) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389566579)) (node (node (lf 10671562903) (lf 109964249595932) (lf 10671562903) (lf 10671562903)) (node (lf 101716906541208) (lf 1144037459110920220) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007709) (lf 81373255860236) (lf 1007709) (lf 1007709)) (lf 9445872513900345131228))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 14227767363) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 102266661453876) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 2097312) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136398098442) (lf 3375445) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15772000427) (lf 138548129792016) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 1135020364117164096) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 17181327410) (lf 16846250155) (lf 16846250155))) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (node (lf 64325255864357) (lf 1008893184392282140) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 12751462462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461493)) (node (node (lf 101715094462601) (lf 139648916504604) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 9297996769550045495326) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 107761535320076) (lf 1728715) (lf 1728715)) (lf 140204578889967)))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 1138821) (lf 1138821)) (node (lf 3959676955) (lf 12080930868) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866527) (lf 9372080983420424912926) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 129751902421006) (lf 16980386013) (lf 16980386013))) (node (node (lf 110511187370119) (lf 3506477) (lf 110511187370119) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 9297843639466133225488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 139650057355316) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 3539297) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739076749) (lf 9371720692151699734552) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 113263388508236) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598604) (lf 17181425726) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801187861) (lf 10939924496) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 102258876825628) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777815) (lf 828750301493657608) (lf 1777815) (lf 1777815)) (lf 8389615731))) (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 112163272884288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042054213) (lf 116559507521576) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348688) (lf 127553281785876) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 6862963493724590800912) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181279307) (lf 8265069188806141919290) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 104464745218086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 3342701) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176328683662) (lf 927825091357048856) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750363153) (lf 9372081013107238862932) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 17181802604) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230218758660702340) (lf 13087473688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466985) (lf 954875276826345500) (lf 466985) (lf 466985)) (node (lf 6510288921) (lf 104462731952136) (lf 6510288921) (lf 6510288921)) (lf 16846250171))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 88521290481808) (lf 954873085252239432) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 9371873825534146887724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 11946688562) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3424585) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447385737) (lf 927820693310537744) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 13422362688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 127554758180906) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 3473785) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376486105250) (lf 123155503644696) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1008921229322158224) (lf 17181179987) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8389566565)) (node (node (lf 1253401) (lf 116553869975580) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 92369580261406) (lf 101716906541208) (lf 101716906541208)) (node (lf 679963) (lf 855771899526365196) (lf 679963) (lf 679963)) (lf 1139548161054703836))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 15033983072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 927840484519837748) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 140751448309840) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3490133) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633913990596238000266) (lf 83567178907672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 1135023662652096576) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 127555697705016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 92363272028188) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 15570985064) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980596)) (node (node (lf 101715094446217) (lf 10603487262) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 1008893184392560670) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1663131) (lf 130851279847436) (lf 1663131) (lf 1663131)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1138823) (lf 1138823)) (node (lf 12550627475) (lf 107214866481210) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028280) (lf 8264979106917989695528) (lf 175926223028280) (lf 175926223028280)) (node (lf 1135030266232471756) (lf 10738630676) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 92919001325701) (lf 3309875) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766215) (lf 837748699420655632) (lf 11342766215) (lf 11342766215)) (node (lf 128107668971721) (lf 927843783054721082) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 130852890460196) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3260771) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400975) (lf 9297969744653746339864) (lf 1400975) (lf 1400975)) (node (lf 8781650092566125265038) (lf 138552156323916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413527748780) (lf 130855037943876) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 83418980840616371454885892) (lf 1135014318145765392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228276263) (lf 1135009369000722460) (lf 4228276263) (lf 4228276263)) (node (lf 2023647) (lf 90169080578056) (lf 2023647) (lf 2023647)) (lf 8523833451))) (node (node (node (lf 2483134469) (lf 3293455) (lf 2483134469) (lf 2483134469)) (node (lf 88521357582479) (lf 116561319460928) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943859833552900) (lf 98967589650476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441441) (lf 8560226080294565445652) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5033517067) (lf 3440961) (lf 5033517067) (lf 5033517067)) (node (lf 92919941079177) (lf 6862999522521609830416) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 116560715481146) (lf 13758980235) (lf 13758980235)) (node (lf 7047258185) (lf 129753513033766) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 11611218065) (lf 1134990677303099416) (lf 11611218065) (lf 11611218065)) (node (lf 114912858316945) (lf 139654889193596) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 8707800059272789360708) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910035) (lf 92369915805724) (lf 1677910035) (lf 1677910035)) (node (lf 31339638497305) (lf 13825064988) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272277) (lf 129751499767816) (lf 15101272277) (lf 15101272277)) (lf 1711436586065690716))) (node (node (node (lf 1105927) (lf 3375389) (lf 1105927) (lf 1105927)) (node (lf 123156108083344) (lf 927853686511222860) (lf 123156108083344) (lf 123156108083344)) (node (lf 5302198343) (lf 123156845821996) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 140749837697080) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3440973) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160329) (lf 1143993478645547024) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724082885) (lf 954875276826345536) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 17181261866) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 756691601501437980) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 14966636582) (lf 1745107) (lf 1745107)) (lf 7852564533)) (node (node (lf 10330573011789929414664) (lf 123156241842204) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909034) (lf 810734798640676894) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608356753915930) (lf 90169349013516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1720444884831944766))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 1144037463741677664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 1135006070465888308) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 6789149506826970382372) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3424599) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964941) (lf 10200776728) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 1144037459110920256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845590604) (lf 17181376568) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 11274616860) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 16376291444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041811574325428)) (node (node (lf 119309428007049) (lf 918826693899681832) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592315) (lf 109961766567966) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 81373390077966) (lf 6510321749) (lf 6510321749)) (lf 141304359002337)))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 1204363) (lf 1204363)) (node (lf 10478164980977407000588) (lf 12482723875) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 927833887450071080) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 93468420816916) (lf 778271) (lf 778271))) (node (node (lf 110511187435657) (lf 3359031) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174565) (lf 9663905808) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 1135009369000771642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 8560226089090658467876) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3211625) (lf 9731956871) (lf 9731956871)) (node (lf 1958055) (lf 7527109335172172431384) (lf 1958055) (lf 1958055)) (node (lf 53331750412365) (lf 123159127523406) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648386740300103782) (lf 130855843250256) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 117110136283283) (lf 837759151089598488) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396149973103722518) (lf 116553870213148) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9076798002143725928598) (lf 6789149491433807593480) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114833147))) (node (node (node (lf 4630814725) (lf 3522833) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 1335360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 102266124582956) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 1044925284241702948) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 15637749927) (lf 98965710602256) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 8560226090190170095654) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361882121) (lf 3178869) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557187603) (lf 112160387203096) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 14161117196) (lf 123709085556937) (lf 123709085556937)) (lf 16577880243)) (node (node (lf 188435) (lf 102265520603164) (lf 188435) (lf 188435)) (node (lf 4362543145) (lf 1135023662652096540) (lf 4362543145) (lf 4362543145)) (node (lf 15101272217) (lf 7674728314962298044424) (lf 15101272217) (lf 15101272217)) (lf 141304224719085))) (node (node (node (lf 4764852231) (lf 3490077) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 13826023502) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 837768491032854580) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 15570567272) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 3457359) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 113259361976336) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 1144026463994478656) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 107764085456946) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 86865713807388) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 14161477688) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 88520954929301) (lf 548892) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 837756396404949022) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056413) (lf 97865930522636) (lf 2056413) (lf 2056413)) (lf 141304358985919))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413499013) (lf 17047249022) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877828) (lf 9298077846437966217268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 93469494558756) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401546) (lf 3391835) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234445) (lf 86871619387416) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 112163608428616) (lf 1695823) (lf 1695823)) (node (lf 13429788191944442740780) (lf 8707800052675719594040) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 29138736029715) (lf 810737552788455440) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 1144008871808172060) (lf 101716973625493) (lf 101716973625493)) (node (lf 680007) (lf 2097375) (lf 680007) (lf 680007)) (lf 7852597305)) (node (node (lf 7969822186296669536392) (lf 1135014320024813612) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523358271) (lf 9298086841542593069086) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 91268994875406) (lf 6241820749) (lf 6241820749)) (lf 141304291885280))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 90119) (lf 90119)) (node (lf 3959660571) (lf 1008905279020490804) (lf 3959660571) (lf 3959660571)) (node (lf 8523341855) (lf 9371954882630858309662) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 107761669537806) (lf 8389369885) (lf 8389369885))) (node (node (lf 92918464454791) (lf 3244331) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113757855906) (lf 684626312492679184) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 9298167918430513791028) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 8560118002699601379364) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270731) (lf 3473761) (lf 43431850270731) (lf 43431850270731)) (node (lf 11611185293) (lf 92369177608216) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929432590) (lf 138551887888456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 129755123646526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190542357) (lf 918841536031588368) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 12080021532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827033) (lf 1152998479547695112) (lf 1827033) (lf 1827033)) (lf 1693417238545760312))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302559) (lf 109962102112320) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1144006672785080360) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1153022669609173012) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 756683906530738192) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 8265060181606887161914) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3195245) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 9371783742546483036184) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 9371954912317672259668) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 17181769832) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810731505810817156) (lf 10200834072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 954873077803057180) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 101164197019656) (lf 5973385241) (lf 5973385241)) (lf 17114816747))) (node (node (node (lf 10000375941) (lf 3326229) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954585) (lf 139651063988288) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311429) (lf 112161729380396) (lf 125907840311429) (lf 125907840311429)) (node (lf 876647) (lf 1044926383753330726) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 15637749925) (lf 9371783738148436525072) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162573) (lf 927851479636181056) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 104465013653546) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956877) (lf 3408249) (lf 9731956877) (lf 9731956877)) (node (lf 102816485367955) (lf 8265096191712208519192) (lf 102816485367955) (lf 102816485367955)) (node (lf 8265082710607389065360) (lf 14966489108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852679253)) (node (node (lf 10268893319) (lf 112155286593564) (lf 10268893319) (lf 10268893319)) (node (lf 12416614568) (lf 16912449564) (lf 12416614568) (lf 12416614568)) (node (lf 761883) (lf 7231790286609372577804) (lf 761883) (lf 761883)) (lf 1153060609606975724))) (node (node (node (lf 10134610055) (lf 3473695) (lf 10134610055) (lf 10134610055)) (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 9371783757939645825076) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 936853186835775550) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 3391829) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431499) (lf 139647641436176) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323533) (lf 1144027563506122816) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 104465953177656) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674566190327676371080) (lf 3383707) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864341) (lf 10603446300) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974708232082422267924) (lf 14161576004) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664330421)) (node (node (lf 88520954912905) (lf 139651063988252) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 9371783745845017919518) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056403) (lf 114358605185036) (lf 2056403) (lf 2056403)) (lf 140204578889919)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10671579283) (lf 12080144436) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 94569274638376) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 130851414065166) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111943) (lf 3162419) (lf 110512261111943) (lf 110512261111943)) (node (lf 1368103) (lf 9371630615761105649680) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593089371192508422) (lf 3162467) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1062944631225090188) (lf 810731500105793560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 116561923440716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598572) (lf 114362363281476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 9664225296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325427) (lf 954865381221548060) (lf 4228325427) (lf 4228325427)) (node (lf 1728711) (lf 10738532360) (lf 1728711) (lf 1728711)) (lf 8389615723))) (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777367054) (lf 116553870213155) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412128261) (lf 9298167911833444024360) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 129752305074196) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 7822194185559232315408) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 113262180548666) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 107763280150566) (lf 1908841) (lf 1908841))) (node (node (lf 13892706439) (lf 3162479) (lf 13892706439) (lf 13892706439)) (node (lf 1417385) (lf 954846689523925016) (lf 1417385) (lf 1417385)) (node (lf 12396576851988690042896) (lf 138553498501216) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718415) (lf 17181818990) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 1135014318682636312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466969) (lf 1008918473160097820) (lf 466969) (lf 466969)) (node (lf 729161) (lf 107761266884616) (lf 729161) (lf 729161)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3473689) (lf 13221666949) (lf 13221666949)) (node (lf 123156108132504) (lf 13423370312) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670170696942895236) (lf 8265096202707324796972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 12349341752) (lf 1925349) (lf 1925349))) (node (node (lf 24740152582155) (lf 3457353) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416524425) (lf 1008885487811166224) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947084) (lf 1135017065582231616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 129753781469226) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805715087) (lf 3506553) (lf 10805715087) (lf 10805715087)) (node (lf 1089970077883973778) (lf 138548666662936) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1008921229187940496) (lf 14161313828) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389566549)) (node (node (lf 31337759301641) (lf 116559171977244) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 936836692819181580) (lf 1007691) (lf 1007691)) (lf 1153060609204256988))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 1135030264486920288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 954862082686713908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 140753058922600) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 900803493189877784) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1144030862041055296) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792478765) (lf 129754720993336) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 918826688060915740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002018649834406084) (lf 15839420524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513849524)) (node (node (lf 101715631349897) (lf 10940039198) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126002723126591642) (lf 10603724830) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 134149814779916) (lf 2056347) (lf 2056347)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 12550627467) (lf 900827140340645946) (lf 12550627467) (lf 12550627467)) (node (lf 21475369022) (lf 102265856147496) (lf 21475369022) (lf 21475369022)) (node (lf 794719) (lf 1062937482922655764) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3391797) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 79169132396560) (lf 15503515783) (lf 15503515783)) (node (lf 119311039013001) (lf 954865381221597242) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 134151425392676) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3309923) (lf 9731956875) (lf 9731956875)) (node (lf 1958059) (lf 9371756720948718764056) (lf 1958059) (lf 1958059)) (node (lf 8781650092016033906830) (lf 139651667968076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 17181474884) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 1144021517400522768) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1396149973103820838) (lf 1144016568389681180) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2023623) (lf 7231862342004387381256) (lf 2023623) (lf 2023623)) (lf 8523833403))) (node (node (node (lf 4630618117) (lf 3326223) (lf 4630618117) (lf 4630618117)) (node (lf 105014166282391) (lf 123156241842240) (lf 105014166282391) (lf 105014166282391)) (node (lf 117111747322053) (lf 9371756731943835041836) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 747687708834709540) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9597722763) (lf 3473729) (lf 9597722763) (lf 9597722763)) (node (lf 128104447402149) (lf 810727102059282448) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 9298113878533520130106) (lf 15772278987) (lf 15772278987)) (node (lf 7047258153) (lf 130853024677926) (lf 7047258153) (lf 7047258153))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 11544101008) (lf 1143997876692058136) (lf 11544101008) (lf 11544101008)) (node (lf 123709085573321) (lf 14161084424) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651140117478999998514) (lf 9003074065242245660740) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 2080579607) (lf 98966985670684) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 1144027563506122780) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 130851011411976) (lf 14564368585) (lf 14564368585)) (lf 1711436585663037532))) (node (node (node (lf 1006706695) (lf 3391773) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 9371954890327439704108) (lf 6912811079) (lf 6912811079)) (node (lf 1925351) (lf 12751994942) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3457357) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118005452542083208) (lf 109960827043856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323595) (lf 1008918473160097856) (lf 130306155323595) (lf 130306155323595)) (node (lf 7181262891) (lf 101167015591986) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 774706000279355420) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 14161362986) (lf 1728707) (lf 1728707)) (lf 7852433461)) (node (node (lf 10330573028832560988180) (lf 123158389325852) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104751532957909018) (lf 8264952079822667284510) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827037) (lf 7231862344203410636812) (lf 1827037) (lf 1827037)) (lf 1720444884026638398))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413531813) (lf 16912769148) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 1144013269854847028) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 91270471270436) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 3490135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403915789) (lf 6641539518842936737816) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 16912449600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590572) (lf 7674701319752812838968) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 79169333723152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1134999473395925020) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 2097235) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 6789122479188201341064) (lf 1008898681950724136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244511) (lf 9298059819944828796958) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 10738581518) (lf 6510321741) (lf 6510321741)) (lf 141304291885280)))) (node (node (node (node (lf 1335435) (lf 3227913) (lf 1335435) (lf 1335435)) (node (lf 1279072873654468628) (lf 12483584058) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 565315) (lf 954855485616947240) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 6789203541226405904404) (lf 1843423) (lf 1843423))) (node (node (lf 110512261177481) (lf 3408183) (lf 110512261177481) (lf 110512261177481)) (node (lf 22542605918217) (lf 711647910256951312) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1144016568389730362) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 8707800041680603316260) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3228009) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564815) (lf 7822257240352062128152) (lf 1564815) (lf 1564815)) (node (lf 44535523155985) (lf 138552290541646) (lf 44535523155985) (lf 44535523155985)) (node (lf 1648378493627318350) (lf 17181573200) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 99516071190661) (lf 89620398735384) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 123151745286172) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 91268592222216) (lf 1777753) (lf 1777753)) (lf 16980599027))) (node (node (node (lf 9463472261) (lf 3178773) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 548928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 11543248940) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 1062939682751217700) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 101716168335497) (lf 837748699823554576) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 138550948364346) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 97867943788586) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3959840787) (lf 9298077831044803428376) (lf 3959840787) (lf 3959840787)) (node (lf 114912724066449) (lf 14966423564) (lf 114912724066449) (lf 114912724066449)) (lf 16846315699)) (node (node (lf 253975) (lf 10939269148) (lf 253975) (lf 253975)) (node (lf 4362543129) (lf 1144030862041055260) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 8560226073697495678984) (lf 14564270233) (lf 14564270233)) (lf 141304224719069))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9597689991) (lf 9597689991)) (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 7600896326860307644468) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 15839002732) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3539279) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 116557896908816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323589) (lf 954876376337989696) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 127555295051826) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715081) (lf 3473789) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412517) (lf 918821190502694940) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 14966784056) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 101715094462613) (lf 1597468) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 7822257243650597011486) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 101164465455116) (lf 1810587) (lf 1810587)) (lf 141304358953199))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 1144052856904466556) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 8265096207105371308084) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 1153014974101405732) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15906218155) (lf 9297870665461944008728) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 113263120072776) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 1153049060304551992) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 837759150552727568) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 837768490630152220) (lf 134702591025317) (lf 134702591025317)) (node (lf 679959) (lf 720652915320127496) (lf 679959) (lf 679959)) (lf 206715971502168)) (node (node (lf 7969822190145161576584) (lf 837768497676632116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956063) (lf 116558836432926) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 93468018163726) (lf 8389369941) (lf 8389369941)) (lf 17249059040))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080595987) (lf 1008913530995081268) (lf 2080595987) (lf 2080595987)) (node (lf 12819325087) (lf 138549069316126) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 114358739402766) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499207) (lf 3309867) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412490009117514285188) (lf 8264825971336519286800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035271) (lf 9371954894725486215220) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 1153022670682914852) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3490145) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 139651399532616) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307497500845) (lf 130854635290686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801155093) (lf 1008913528579162128) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 1135006070465789980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777863) (lf 78074452492296) (lf 1777863) (lf 1777863)) (lf 2056315))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 10551960965571011592206) (lf 109964249595968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 112161460944936) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 107762072190996) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793297612932) (lf 3391803) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 112162668904506) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 7674674288259443916838) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955787) (lf 3244397) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040419471) (lf 900803493190172696) (lf 16040419471) (lf 16040419471)) (node (lf 44535388905489) (lf 138552693194836) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718443) (lf 130857722298476) (lf 17114718443) (lf 17114718443))) (node (node (lf 954846693886673028) (lf 10939990040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532537) (lf 13422362652) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 8560117987306438590472) (lf 6510288969) (lf 6510288969)) (lf 17114816699))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954577) (lf 918844288233209928) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172896167502018) (lf 9371864818334892130348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 11409817642) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 900799095143661584) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551661581) (lf 954873077803057216) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541313192) (lf 107763548586026) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 88520417992841) (lf 3424633) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 116558433779736) (lf 133603213615283) (lf 133603213615283)) (node (lf 941365585509941392) (lf 97867272970290) (lf 941365585509941392) (lf 941365585509941392)) (lf 7852679221)) (node (node (lf 10671546515) (lf 112161125400604) (lf 10671546515) (lf 10671546515)) (node (lf 12416614552) (lf 17046683676) (lf 12416614552) (lf 12416614552)) (node (lf 680011) (lf 828750301762093068) (lf 680011) (lf 680011)) (lf 1153060609606975708))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 29140078370853) (lf 1135023667417153620) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 900818886352961588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 140750643003460) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 3424597) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550758539) (lf 9372080975723843518480) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 1008922871206674496) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 107764488110136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 1134993975837704220) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 14161674320) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493)) (node (node (lf 101715631349909) (lf 89620801388574) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078634) (lf 927828389891932190) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728667) (lf 127552744914956) (lf 1728667) (lf 1728667)) (lf 140204310388927)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 10671579275) (lf 13087703092) (lf 10671579275) (lf 10671579275)) (node (lf 139650796044446) (lf 810740296198815784) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980353237) (lf 134149948997646) (lf 16980353237) (lf 16980353237))) (node (node (lf 84122371432581) (lf 3195187) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782919) (lf 711647907975233552) (lf 2751782919) (lf 2751782919)) (node (lf 128107668906181) (lf 900822184887844922) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052678) (lf 3195235) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1400999) (lf 7822230218754297856024) (lf 1400999) (lf 1400999)) (node (lf 8191291231262545068174) (lf 123158993305676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1067481769849749676) (lf 127556503011396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980732527781374738436) (lf 13087408144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825623079) (lf 1008908577555300380) (lf 3825623079) (lf 3825623079)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (lf 8389615675))) (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (node (lf 88521357615247) (lf 116559171977280) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 139649252048936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 134150351650836) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 2885787659) (lf 3375425) (lf 2885787659) (lf 2885787659)) (node (lf 11342766245) (lf 94567664025616) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 9298086856935755857978) (lf 13893214411) (lf 13893214411)) (node (lf 7047274569) (lf 114360350015526) (lf 7047274569) (lf 7047274569))) (node (node (lf 13892837519) (lf 3211631) (lf 13892837519) (lf 13892837519)) (node (lf 1417361) (lf 1008889885857677336) (lf 1417361) (lf 1417361)) (node (lf 114912858317001) (lf 139653010145376) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696983758) (lf 17181868148) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813060) (lf 1144021517937393688) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542169) (lf 13690830876) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 114358336749576) (lf 5973286937) (lf 5973286937)) (lf 1711436586065756268))) (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (node (lf 123156108132496) (lf 1135017070347386952) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 116559775957036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1044936279357980728) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3375437) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637881001) (lf 9664200720) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1144024264971190336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8255283307) (lf 130853293113386) (lf 8255283307) (lf 8255283307))) (node (node (lf 114909770817679) (lf 3539321) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061900174174208146) (lf 139648178307096) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 696403) (lf 14966620196) (lf 696403) (lf 696403)) (lf 8389566517)) (node (node (lf 31337759285257) (lf 116553870237724) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 94568603549726) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 1062937482385784844) (lf 614427) (lf 614427)) (lf 2089087))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 1144037459110920227) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1008905279020466228) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 140753327358060) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 918817891967795224) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 15033172032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429645) (lf 130854232637496) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 954855485616750620) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 15839518828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 119307817394313) (lf 10603749406) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227823600260169882) (lf 1134993975837982750) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 17181016076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 837756402512576650) (lf 1008908577555300387) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028280) (lf 900812289283194920) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 90169885884436) (lf 778319) (lf 778319))) (node (node (lf 110512261111941) (lf 3424565) (lf 110512261111941) (lf 110512261111941)) (node (lf 1035920284480454790) (lf 918813493921284112) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035209) (lf 1008908577555349562) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 17181212708) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431691) (lf 3342691) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564839) (lf 837753097870065688) (lf 1564839) (lf 1564839)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 127557308317776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516071190675) (lf 89620398440472) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973103820822) (lf 112155286831132) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1630359) (lf 8560027915313891016712) (lf 1630359) (lf 1630359)) (lf 8255332411))) (node (node (node (lf 2483200005) (lf 3375377) (lf 2483200005) (lf 2483200005)) (node (lf 105014166282383) (lf 123158389325888) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840344261) (lf 7527109346167288709164) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 828752502127525924) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 12416524455) (lf 7527082309176361648144) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 123157785346106) (lf 13893197963) (lf 13893197963)) (node (lf 7047028777) (lf 134151559610406) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 3482023) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 7822320290746845429784) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 14966390792) (lf 114912858284177) (lf 114912858284177)) (lf 16577896691)) (node (node (lf 1677910023) (lf 107214463729692) (lf 1677910023) (lf 1677910023)) (node (lf 3825639449) (lf 1008922871206674460) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 134149546344456) (lf 14564368537) (lf 14564368537)) (lf 141304224768245))) (node (node (node (lf 2617319431) (lf 3440925) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 138550008840236) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 13154648132) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994520700901422022666) (lf 7600977371862391160848) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724082829) (lf 13690830912) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 1153022671622438962) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 810734797835190300) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 14966669354) (lf 1990867) (lf 1990867)) (lf 68727329169461)) (node (node (lf 10330573028832560988168) (lf 286748) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751532957843482) (lf 98966650126366) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810643) (lf 91268860657676) (lf 1810643) (lf 1810643)) (lf 141304358985975))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517145063557) (lf 16913031292) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 7674593222366639472676) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 3539287) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1351139264859242508) (lf 6862900447727854010392) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8707854107422429315212) (lf 17046683712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 1153025970560024632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 756694357259911184) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 1008900880973791260) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 2097363) (lf 729159) (lf 729159)) (lf 17114783975)) (node (node (lf 7969714099905612644488) (lf 11275624488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956091) (lf 112160789856286) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 140748226936846) (lf 8389402717) (lf 8389402717)) (lf 17249059068)))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 1597579) (lf 1597579)) (node (lf 1279072873654468620) (lf 12482797626) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 581699) (lf 1008898681950699560) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 97866467393556) (lf 1827023) (lf 1827023))) (node (node (lf 110512261243017) (lf 3424567) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241189) (lf 86871082516496) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 8265042167208377647162) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1153049058962374692) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 3309929) (lf 10671497359) (lf 10671497359)) (node (lf 1958079) (lf 8264979098121896673304) (lf 1958079) (lf 1958079)) (node (lf 53331750412361) (lf 139651802185806) (lf 53331750412361) (lf 53331750412361)) (node (lf 1648386740300103758) (lf 129757942218856) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 117108257235077) (lf 107212584779800) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 524316) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 8560036922513145774088) (lf 6510288981) (lf 6510288981)) (lf 16980599019))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 1597504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907571875973) (lf 7822320301741961707564) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397715736690848) (lf 828753601639153702) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 8264979093723850162192) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 139650460008506) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108541542600) (lf 101166478721066) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1225023080250851340) (lf 3309941) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7718002739) (lf 113259898847256) (lf 7718002739) (lf 7718002739)) (node (lf 123709085556881) (lf 140751649472524) (lf 123709085556881) (lf 123709085556881)) (lf 9224480056519836713138)) (node (node (lf 188423) (lf 13086752796) (lf 188423) (lf 188423)) (node (lf 3825541145) (lf 15033171996) (lf 3825541145) (lf 3825541145)) (node (lf 761939) (lf 1153049057083326472) (lf 761939) (lf 761939)) (lf 141304224653533))) (node (node (node (lf 10134560903) (lf 3359007) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 14227767331) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 7822257255745224917044) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 15973220462) (lf 1925283) (lf 1925283))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736881380117200906) (lf 123154966773776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 1008919572671742016) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 129754318340146) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817673) (lf 3506557) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412501) (lf 927828389891653660) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 12751364158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706483601589)) (node (node (lf 88520954929289) (lf 138549404860444) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610987) (lf 8264979101420431556638) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 1153022669072302092) (lf 2056415) (lf 2056415)) (lf 141304358953151))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565637) (lf 6346364587667236257808) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527523827993837576) (lf 116560312827956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 97867541135396) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 9371657641756916432920) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 116561655005256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 1153051259327840312) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801122323) (lf 878304191582781456) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025301) (lf 98960341893148) (lf 134702591025301) (lf 134702591025301)) (node (lf 581655) (lf 76974940848136) (lf 581655) (lf 581655)) (lf 206715971502136)) (node (node (lf 7969822190145161560200) (lf 98960341893155) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9298113863140357341214) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 101164599672846) (lf 6241820701) (lf 6241820701)) (lf 17249042656))))))
set_option maxRecDepth 524288 in
private def p37994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12bc27850c9837a41ba863c67d0e1943162a9856ca187242448350c18dae40ba85fc16f069142f68438628a17706e40ea50b9840a087285bc21d216b413c424503f840606d481f8228a1673d7c0ea50b1836a41ba857c39d083102ae1f88414815302a400480aaa15b188420687eaa157182c3e350a9915e1052853c69d214b19f436150a39dc63a5c71883552143079c779509f86723b8a84ec7270e56199284dc18520b3153c82c50998cfe1dc284bc78f0f61425619c8ed8a127185479f88ff12ca217c79e50918c324232847c96511fd422e30c908aa11b18a447f89652117258c3e95089841e044c11c41ff867207fa82fc5a50a9e417a451c8bb1145421e2099061920e242445b48e5a0c22392842c96512c5420e3c490818c320fec3e950658316419283fc619080a1f4a83ec5ab0c5141ee4b1896520f322bc209507784161e3c83ac61b037a0ce41ff83d5114e25644308228a0e7116c251507192b2255a837c61b07ea082c114506d92b6239c2b1506b91d624244af87b0a0d3035403a8d7c919323944ac88c8a0cf1ec47bc8f3e91cf252447350658bfe418e2a7859f0ac63e1c79f506192b2259a82fc56303aa417647289591091416e20487eaa0b3158c473894910ae087282bc69d0fd141563d886291ef33de44ab50538e821ec2433c90910cd41467bd821ca09f256442a504d8f02412e4838909129941261fc8f51208f104c822c85f2087259445750418f121ec281fc21d207b217c4b28852a077070c7a647138c3a1c4a81cc45308f940de107823a84df00ec13750358c1a10d42b74877877a16c40eb46a980fe21dc4a888188d4f1aa4353859a80d7097c354806aa0672534818c909109d40be33e870ea05b051407a43038dba02e418182eaa057030c2f740ff8d0a1f1a07dc0fb001603fa814c67d0d460aec360502384c6408a813c68b0ed5409636990209107016412a888305221904322826d202e4082441c25510ee21e44a8895310d6220c136864320413e6e2c385891f35408e0b783791f81408605882daa03f1a6438d501d908224cc438501b8c0e15c280cc6a10939405e447886aa02b098c1b987390699231647e88c4a0273f7443550118c9e1974387500f81fa403626d84ed0bdd402e22e84a2a01305bc803c04503491be636886f8a00b0bec175500388be0092800c0af01c93ffe20e855d086137561318dd49ffb16d42cd4ffb8cfa1b027fcc67f0d813fde1a983c480d701ac14b491d928224727fac6d70e193fce10a8213004920964a988249fe318443e34fef910a20247da48019002001a7f6c21307d1201640280069fd71a243864fe99282249a227c42109d6113a7f3c41d0cee15742194fe58b6a15c2446c4e709b217ba428c9511119205e40b8850927f1d640c98811902224fa3e6c6cd0d261bd637a86491246254448647c58f8a176c3e64fe380ce166a7f0c421089d3f7e20e84330eb2230c49ec93312793ede25d80f690071b4412c8802910322044a888bc900702bc2638802925709747db48038dee248c401888105b5205640a892a9fbb254443b4fdb84ba013c347828890f71a743604809901221ea48bc649102a245a16cc6d105b13f6636c86db0bdd3f5e39c876a9fab097439c868d051600341a64fd390f222464a98882901b20344484fd1911e208a7e7c421009e1a3c2254fcd8fc21ff2421c421009e1a3c22648119022210a447c951110113e643c8953111d13ce27c85d909e53f2e2de84a29f9303947e3c929105323f44144fc5904e3f0e4a088c09f831ce41a74fbf84ba013c34782869f7b249c437c94110dd3eee33a803704e53ee637280c505d53ede3468739069e003414549119012244432447138c0e16cc31c47118e2219343894fb584b201641484fb3906e3ec64b2885e9f5f1a1c3e14fad8b02218c4a488f29f570ddc3b74fa99f563ea456c851915b53eae56a8cfb0a3a33f27d4c5270a42342a7d3c0570d2e0a427d2c0c50bdd3e8e39c867f0ed13e863c18f9f882e3e764a3894911653e6e30e86330c621fa42f4850c8d931b245f94f9992963e5e49b88cc9f2b18742dc85410c711b2635b8bca8d8f1b2432586c69f27187c7b4448f81720bec07a4485891e12142cd4f918f561ea43324f8f9eb20904252c20f0049127e2528587093d1b863ef87fc8dbf1b8436f85ee9f1b12d42f786df0a293e2e2de81fa9f1316f40fe4f8792023e164ac88e49f0717fc2b0821b1f03239c7bfc94910ad3df62fc821b0c4e3dee42a8f7992b224027bbc4a909953dd625b85149ee70f040d081fa9ee3187c22d84af0a5e143a7b7c7a11edb0b841f54f6b8c3a14d47b4c45b0a253d9e3d387ec9ecb187429d86090c6d3d8e3d087ca9ec30c9c1f54f5f90be25944234f5d8fa6237e433890912d907fe10283d483eb07fc2c581f487cf22fc4a988de87cb0f9c2f683e49eb71a4c369871c9eb3071c10682409eaf19fc35f4f558762104a7a9c6fd0e0619927a8c61b04063d0a7a7c6ff0e0a19927a6c21104753d2e1cf83f31e930ce41cb4f478b2a162404f84a086d70ce41b54f458b620eb43c04f4387f23cf27a0c1f703f202641e24f3f8c2a167c2f986289e7b06f41144f3b8bea14a42654f39816e02ec2f74dd582de0d326cac25504dd36066ca8033005a36026cacdd50052365279bc04501ed) (ReplayFast.packedGroup 6 0xc0a7dcc2611f713d962dc8f649eb3188c7ac5213838207da241c527090509063118240a423089c2e78500a41f116c29b84a2a41b12bc27a520ba2661e02904c03d0141481e3dd84f2a40b14f424e52038cae1b02900c1b90735460e2a987612305415e3bb9056a3ff0d941b38e80a3fb229c43051fb83f207f40cc8082a113188c84451f9884e12728fbc4890b3541b63ab906c9fd31874304853b0c7123067f488c0a3eb181485c51e98eae47a28f9c20321d941b62a7860520d947c6475895ea3df080c10e51ed8d061b0a8e9c7890c0a1ec282ac61520a941b63d8818b20d9416e31087a720b541f6464847a920f185483e8907121225348e951018c2a4402427c079109d044e0898119004945062d886052281474e2d883bf23a547ae24f849d0cfe1a8436051e98c0a41628f3c1c3222918a630a8628a3cb1e3c89b48cda16e0742427c5530b620efc35b917d0f0615fc4a5894d126e2424466884f08fe074421381770add45f62d883bf00f21adc8be81d6a3c709140fc51e18c1214c4277503b8c3a091481d49578f1218143a78781128a25644ab87b0a3bf25143be51dd8b621e0a8edc61b036a08a28ecc5ff030a42e28ebc3bb0831440e12e9102a2f318548bc51d582ee433a8e9c6b70f0547463cf879d0cc93e0629984ee9197252446545618a9e061485c8f810ac1473e45984129177242c85c885d917621728e6c5ff030a074485a90b8a397070c121809b03ed47261018f3ca38f1e0c8458942a223187488851c58c2a1e54314896311fd44163ca9104a12317e43ca8205080642442bc8f5ca3871e5420081fea1a7188c22d853721a546fe31191be89071adc03b84290905443e2db910ea383188c2ee91bf881a08ea7b4c6231ed146f60778024a37716a42fc911a9ed304bc7b451b98a9e15828cac6230c1616ec122863a8adb14a46f8443b8ada433421d870ea31f463c20c484ba32a212a8dbc1830bfe1d5482f51b58bfe46ce0c2905ea363413c458517da2fa213a8acc60322b146be1248f94a35b09741c251ab831608728cfc385233e0e1a82cc18b20b146a63a08570901f001c47e880ea34f17e410190fd8c3643f2887c765221d46960da81d48ae3154c3078570a1af186c88e90d711fd3cf630d84051e7936661568d98a3470eac3c048559202256442a821ea3431adc8ce519f80960a1a8cec3ab0f05466e1e281f4a333165c0fb51978f06251c8cac949230123ae48488ea907722ec41d48d792ca235a0ecc03d01e907460ec857903a1437630e824521b9464e2e885c3043946461af821ca31f07548c6d0ef1165462e29185f90c2a12a48c388371072259449b88d7120a14042bb8626a313153c2d1818b0eaa17fc2b150cd8aa643328c3c0d50a3a04fa81ac5532069120635b85ad00ee114c2908480a30b0fec20950618c2a44748308f54a30710ec2b65181916610628bfc44500a13f962a9860f0eca3f928bec909129a1e0a890c5a52241443e2a9860f221d45ee30a83bb22f344748bbc907121222dc20c517583720e6415281d6a2e7061410e50e58c3643928b8c553221d45463c0906fa2a2255a822c3f5036a104c822906ea2df3d548a69071116145b63028183220e42d40ea516b88063d7630c8f5ca2d30edc0c1874f22ab16c48aa4f7f8c0603544258f7f0435459e2d886050a9e06143a6856322cb44e43c051638f12457a8a0c54f030a45028b0c1a3033600928afc74f226d45761029106a2b7183c3e5515981aa086a8abc4af0bdd41362d48f3f0eaa4132846c6150bee1e24846515583aa40cc3c05153831617fc3aa9058a2a325644a2514f90b624244af514d8f1e452e3a787b09ebb3d7411451498d8e396a8a3c5b703f145162ed85dd07d1450e2a791418e9a158a89fc4af0a99426e30285b10e9a426a821d043082944f60bb821ca277026c7c451399f0a2512041c08f0106009289bc6150b5217dc82a489d872e0f5444e88a792b2229a44dc965113544d6393912ea26742144a1513188a623be4b288ef0b0144be3ba87770cc943261fc9047a08e432283fc5d120fd15c62db8570a25b1d043c0512b88120fa245cc8bb117125ae4b588db926e236a894c1850e9a417a893cf3b0b9e087a892c07503ad448e3b2860f0f8d44860c281d4a1db186c20290ec9e930e8c7a4511f874e412288ec5a90bf218a2882c6192209446e30a87950802423288cc3f3081a395288bc3f3082542f61d383fb0c3216a42fc90bca22b188c2058f4ca2271fcc888c60b0c75443e0d08570a21b032409f510b8d461b0a884c78920fd441e0c1821ca20b10043e951038d060a12876c78921da3cf24b1c96512c64202880c5f920f943fe08f8252a037154c80d50fda0fa06d4485822910d322ec43450fb9c9a39841b18e38a1f3182429f8638a1ef17b43e350f590c60e5c44fc949113d43ce2fc85ab20fa0754878c90321df2524425508b92ca422a876c8df20fd43ae4ac89570f6543a63ca90e2a1cf182c3d087c690bf22bc45b89651212217c48382290b8a18a2872d0470451438e1fd907ba0f64202821d04312c5438631184071e99437e31190dd880e40ea847d08f10bd436e3d287a30cc943662ab87a30e7d435e4b2885f1ea1435631087a708161fc2869c1210a1d43462a9860d0ae1433e2a98570a19b10d42b650cb8a66)) (q (ReplayFast.packedGroup 6 0x41c492352dd8b9a133296dc5890b3207da96cc5eb09e94b5e345844ca5ab041c115511b88a6446a92ac5f30b3e14942149254a4b349642b152d3889a1a1c27a52d184820496092812b00494b3e23b877ca5434a843e552cd8d6e1df2965c29300d9423e8478626a59302640fa52c78b0e165c0fd52c5895e1452961c68f1fc13e8e1c18fa307154b060e181fca57f15fc28052bd87fe082c90b52bb8b9e089a95cc45b0a914ade36b870ea43f01d40dc921ea56b109c3a090c4a567413c10d52b180ea49a2957c5950a294ab648190ef244f06e491352ab8bd21f2a954c049089525ae27f896b0fa14a9e87788d8a54b02d407c52a38b3208ea950c5e909ed4a7e0808240a53b44b4867529b899a4a6646a8858a15b1e6c856529780ba028a94ac0a3002a0692949c40d25231e9c3f5528f91b62192946d1d10bdd4a2e3e487c70bde1a1436d870ea5130edc3c052878d5a1282942c043007a13ca941c4ef00921132940c04501e949fe2588664a4fb3d4c25884eea4f70b9c1f5507f9f62421479ed07f1e7949e61db8755030e4552802c5b3200949de3a090cea28316c493b506b8f1218143a6906b228149de1db8956a4eb0f8c2f748138a9e128c24f8451084e204c7c2855ea4e70844120523f830a0eb491f4fbb803606927abc67f1eae195c3b448d990c623647dd5033a4d240cc7a252718f2a1f4a8eac74123a9142e36f850b097149be1d68782a4db1e6c3fe526b896613c2934c1b9075a075a933c4530a014996342870ca4c712c42f75207a19a10d49035261836a080c113525f8be61d3479f925d9f0e157a92dc5f90c52080c47f8fb1044d40f681e8226a4b33e144808628a4af226c7a45255a3723e14929c9010c4d41f62fd842920fa46e2928c3ad03a9493e0e38024a49b0fc4925c7890fa549262f58514a48f464c3d8446d91e611b48dc52458d16112a921c0c902020592920d1390abd1dce257850c8edb1dcc327876ca47f169491ec74d0bfa48ee8b28562a47312a428052378b9e140291ac66f1b2948ce3138f870ac548c60e381749193232423e522f87e20902916c5751f9e0e2a915c79b0fd9418e3018185224210a48315229901e23e2913c3ad2241489623888eea4471a0422551dd921e4772910c605212d487e2d88185228241740e9521d900220f290dc74d1e8947ee8fd81d6a433013c347828aa3f743bc8fd52118f361faa8fdc9030c5945d62d8862ca23b1e6c3f4511b895213fa883d0c5219e068c22550f3809a112a833c4af0a1d418e82e91b8a0b313542f7503f807e010c2b7406380c6166a810c74102ee15ca802c6070c6d3f7e1d491749f77185c9084fa78b6e47ea21dc55308753e3e2ff90589f1b17dc8334f838c2a43ca42fc61510bd3df630d903e9ee719dc7ef49658c463e3a4acc54f1f05254e30a8f7c8907168424149518be6418a4a4c3a72309251e2d4911a92831814883480385e6200a49cc61f1f1924de1cf836a84df19ec13749358c2a4472499c261200924b612b9020924b0a947d342d984b20b62490c2551f7524562db8f72921309145ad422b8c3608aa316c6150c590d0e12d83428523095c14842db84b20b6a16bc25905ad0b7612c82dc85bf096416f442f883a10ba218c41d086110ce20e84328acb153c2b2426d84aa09b2139c25504e5140630b85008ac7153c2b1455f8a9e157a315c6150c551f4e30c87d2844f186c113422d8c3608b23e8c6190fa1141630b850489ff185c27f45038c2e140a138c25504e109ae12a826a91e32424478485b9212216a403c941100d20764a0881c91ef254c47b480592a6201245fc953117d20fe4a9883e90db254c436491392a6249246ac93711a920e649b883891e72524479490f9292251a44bc949112d23d64ac88f491a32564468489592b2225239ac9650e69174e4b285d2914b259445248ad915a24d247ec8ad1241231e45688c6906723f4419481f91fa207a420c933108123ee4a888fa90032544400490d92a224b2416c95110591cd649c87348c93244c32448fb921a192247cc9150c9123de48786488ba723e42e948f591f6174a2c0c8f70b0123ce479858091e323d42c0481391e21602003c813000d202e4058006900f201c003516b8f2a082c8b55217837a08a630d82288c4f1854313417182e20d32866c5b50c1a433290ac1c304751f5630c87d49e87186c7a151838c1e460a82bc62120ad43e630e90f8a39716f48e550378c4640da85fc263217d444e31091129fcf00e47f3502584b240927e0c2631f8124ae1bb892a9fab0ddc7ea4f678c423d9a7bac61f1ee90a2e12e828a8513097414444478842111a226c42108991cfe2ab873e82eb15640ba428584ba0a12143c25d050d0a0e12e8282852f097c14b463d8c3a18f231dc61d0c7518e630e86388c6f187431b45758aa615d22b7c5530add15ce2a985728973109425c44498842112279bc0b71e6d112e210844a8a1f187c287463f8c3a18fa233c42308cd0bae13082ea8a23187c288450d8c3e1432289c61f0a25145630f85148fe318843f847e98c421fa23f6c6210fd90d3e131834e86a3098c1a8434d84c60d321a4c26306910d2e131834a847f188c11f42398c4608e27a6c6231e9908ee311823a847b188c11e47eb8c421faa3f7c6210fdd3fa62dc8fe8a1b31dd486c430384c2) (q (ReplayFast.packedGroup 6 0xbbc6f25453871605bc1a85431a8a650c46ec82f11ba550c61799430a8a737a474882ef1d9951461798f18a89f069c1c4544d8016006c0d3544b801200540d35449842e17baa23c1e50141511602094438d120a1a6e2c037007600cc6e2544190de09ca919c59f246550fe1e78ed2a87b3c0c1e78ecaa87720ec48554398a6218daa1bcdef05de3b4aa1ac68d050950ce9a086c0a8630bd473d542f808e0a0aa16c31507c9423e8478226a8573ce49404faf8c1e1d847d790c4a4a7212482782189d87413c9294e7d9d860d5473e536ba6d61e0aa14c0890049509e1618282a84b3ce49ef80f4a8471a241425421808a06b2a0fc00f002244ba111c6070b6618ea10cc2190b8a088aa0ec69f0ef1506e2fb94198b5218a2a0bc5f50c4d50562e388f2a8270124a08c0b501ed449e48088d1209e17e4893540f8b5614ac03a862d21e249a2a06c04b009e15baa05c653001e198c0d2876b219d25be0de85a9080a25bc999d3330c51502601591db045a172c1018209040e01544798193083e48729fcc90f21de4fe281ac5b5219a40d43a0817726c9501e12b825b073150162e384fea8070fc490b540184c609841f289fca7ff219446d88630c36041c22988f30b8e14029fec72d1ecd4ace43080d50c064aca9fdc5b103a94fe62d88f4523aa07529fbc5b30c0e4fc439c8dd527e54fd6342876aa7df43149f790cea7e71dac345856ea7e3433c862816f27df01340d253ed8bb617741f5529d8b624af410588632166243c0bb929c91bf101446f91c8a7d73d649f5824112ca17ac231850ea7d7165c0e4850f27d312dc01253e78a2614442cb85eb04814f962da9034a7c71b6c25c53e18caa1afa9efc045009215ba089d3c5022612969e2823f047a072425253dda25e1fba042c091010a00929bac04726e944d63f591350fd94f6e2d58628a7b31ae49ebc8fd10e94f5621485f31eee234492953d3842208f29e8c58b0b2e1282825cf45209644029e7c42f117e20ba08ec463023a143a9e6c68b09414f2e006834ca793392c709835b1c714d8e88288a326c54f1e1938240a78b08340e3823aa4b317cc92c53c3920618a2984d309085d48c61069230a7831e0483787b4a77f17fc69153bd836a4d529ddc61127731c243e4400781a2001a1b5d18903160daa9dbc6b900fe207c48f53b583724d529d9c5090a914ec62548502a75f1d5471753ad8e8245529c7c5a322a54e2e9c5938f25794eae17083e4a75317a43f653a784260d32927c1c9249d4e563049394a74b06142d293a3840642ca9d0c18b0bfe1d549cf51c3a386229c4b39104a73f168c91d4b378b4616b459b539d823e08fa97dd2fb0f054e6e2dc854109454d5e2d89356a263185c89853998e9a45929cbc5b90a8218fa8d9c5ff037246ca9cac53f0c794e4e06a8603043d4ac62d892b09ccf10a47335165a2ca157a9c5c1bd2715417e0c3905ea72312e42f7538f90ce22829c6c74f23c94e2e1ff8f48a71321bc41348998de21eca1b5c89906d545463a79150a70f1d3c3a68c7ca70b012c9c1c68d05152d162d48b44a16706d485991daa70301347f0537f8b8618a25a2c5a30b622d129bec6a10d3e166a9bdc5f30ac54de6346876ea68319fc9a053779e5e3b8c1ae8e96a6cf4d9c73053758d120c2c145537383723d229b8c5fb0eaa48ea9b7c4292371482e3c4920b0fa54db63c0936ba096189a98bc5b1262d417e2fe905ea6d302c416b53679c960d7471c496f8b8a170c7ae48a3914625ba91ec5a324794d960dc9154913323ac44c536388023d229b0c5b90c7544ce7a29133220945468a8914ca6bb4d744a2935f8e9a168c3c0535da0e21d34910535b840a181410f53598b524bba8f7c5f923dd217e1fc81bd10be104a98bc5f70e9e4c5c3145357a1de49a29aac1831f054cd6102821e9f0f060c99a41af9f0e46220d4c1af001a06a2938d08524e14d4e29480d512a54d460c28f82a0bf06e43ab905ea67717fc99d8f3ea69f1d343d8534d98863d9461f534ba44241c44305349a44e3d7c8e4534783064d1a992d32510a54d1e1d08f82800f0354065842f118e001a9a2c04701e902fe05f8024a687023401252ada55a3cfa9a0c67d0f894cfe47d88bc9fd71b747f55051830a17fc828533d830a17fc880933b9202413c8f75051a0a2440282fc3a120bd4ce61db904ca66f43bc0e9533587420752999d07f11fd4cc644d8846a4130184904532f884a17ba996c74d226d4cae3468768a65317cc31348df91be1f52993c74d20654c967d892bca647166412053219e7e0ffc105931f91fe3ec490b531d9142227c4338f3d92d23cf298dc04705151af635d86bd0cc94c664878f44a62f412c7a248f991f2231421753158f4e0fa295dc1072576140a989c107044d4c4683885fd0f61486e79f8903121e486a987c2870d46002414b530d8e9e3d12985c2732613231c43a47298e521c9433253078d0e112a093c025041e049c11c4229840608a2982c4670b354c0e3b68f2ea60306f48b552fda5fa157a97fc56325fb3e148ef52fb91e22532884c1bd22124be64798968a5ef214c7d888d7257f4afc11352f5837a089a979c869129d4bc68f792ef9ef618a2976d0c30c514bae05a80f4a5d3243c3c052e78f4e1fc2972c59509454b8e22d850ca5c302240e281f6a5bf0e8c3c05247a09e) (ReplayFast.packedGroup 6 0x4972ad5cf79212d56a63b68e22ab4f1bc406b84ccab4b146c67052b989424ae424f53818d0e4e02ad1c45b29f5568615c959f80c2029292ec52508524974313559d8d1a1daaacdc72d0fe217a4accc5110a2a116c2a655978c421e9c7d283eaab2b1d343a78c7ea45b48b48675593875a4692916c5b52459564612e838295ab149456a558f87464132ac6c7cb087716d421d558b82ee54caac4c5f527b5561e81f81f6ab0b06d48b5558387f60fcc5f255818826439445885d120e2452aabfc4a9020e089c9478500aafb42743f8556faade3932abbc3fd2aee55d67d890852ae955ee1fc9579877a3bee7cf8f449ca33bec7284f5f9ebe397296ec5c325b955de1de9078a1170ff420b90e5115e174484553438b7214d422d849b0946010c9a1557587fa55ce3e985d123b53d7e79586351e313bfe1fa81b529aa3d7c43b4efb9dfe18d477d55718b620ef43c1556f9dd218d4779516587464592ab6c7f3242131ce639874f0e9a31b2639cc730eaa33aaab5cf051d9a0f3c76f5569884615542cd5567974e1adc5b952138b6e066490952418b464902ab2cffb0cfa5312ab1c31b062e1fc20bac345038205d2ab0c5830b2207e2aafc1c500d9046e08d92cb88be4b2a8ccc5872331557602e803d0149556e3ff905aaab354b43ca833912ce229c1ea49d18a9e17ec47a49cd939a274401255578342554aaaac7510e8a0d0c324c80d0c9149069208784aaa70f04964555187160e0c39c8350aa9f04a47ba554d838a022c0fb51658b5a17ec214875522c9552e20393d2a15b44442c490acaa931e6c3f591350b123ebaaa3c775069955162dc85350c71550e3788bceaa8318042149398aa7f08fc11e858b0bba18e2a9ec1230e5a144aa9dd0cf0f6a1d0421387852a733e6423d55378c32421447785c90fa554d629c86390b0e162c28785eb047154ce2fd936ea8fb0bd4a3e53338bf24cca83ac20b20e93e1e0dc8f86a06716c4819507d8b4241f27c6c7571f19540636e9500852b097c14a553182c2530aa23c03f288d48ce2f99232a9070d94a41525f8b3e497a937c5b124dd49a62d892688e6b154439a43d38d160f4a904c2b9241154be34e8ffaa8731824a1c4d9f8172367aa13c041284d2cde2d88b3684df095413747b58b661ed29c2c3812709460e2da9182aa5b1e541fb87d2aa571e8489150d9868e4362894c605225153ce2d191e8a677062c99d53e98a26144423193e89ffb154c7fe450b8a3e114c27f40c18bde03042854905a9e60e2a268c52909a2241499451e9a3d2174483655298422188c3d086110bdd549e1088238aa4b090c0e181fd2112020aa91c4a928dd54867768f2906c63a42a8fc6590ca21b028f0c421084a4782a8ec5b30c0e4312a8dc425084614e4a8cc1230a1d545e21084230cb219442dc85410936127404e86c0aa2b182431d550b8a7a542aa89c4210cc219442db856f218a06843b5551185860a1aa87c5ed0f915156a2a8ec887bb0f742f7550d8f421f2296ac7a10bdd294e20192d49493294c28d85251491294e529851f148d241646a8904aa171084211809b2a1316f424e5507858a467aa82c2c529b9540e06d8218aa030bf438754ff94b229442148a68926702e449954fd877a4feaa7dc117096e143a3dac6070add0f4e2b5844c87a30f4c2e883d08f5f1ebc2e187b4a9f316ec889529d87fe0eb494e54f7820e4bd2a7ac38b0d0a53ce1c187390ed1113e0248687089d53c61ba83e8a9df0c3c35554ed84c609841f654eba93a35eaa74c6e70cc9249612b8924a9cf34dc6a7829d1aa553968098270a9c7054c19a54e1a99e0fa2904c1532411510633d9440a887011ca2154df82ae093aa6ec68329b7011c14354d9a2ee3cfaa6bc7330685535610591daa7ab16b49ea54d38d060b2ca68c041050d52de15f94b6a99f0c441f654cd90e6207c03d54cb80fe532640f8872a98f1b0ca62c6550e1d530e1688334a9830dc486754bf892e029214ac659052a0092a5ec6a30d8152ee3fe87c6a973081484d48038ce6200aa5bc6a3296b018414b54b38da20b6aa58c6cd0ded52be27e8f5aa95b00fc05254ab826a015403d54a9a026525aa53d38901b9529602b9494a94710141fc94a187fe3272a4fc0b105b55276310861d0ff9526e36982daa9331a4c35c47f58c4218743fa549780b2525634c82908e031c043325493816a04c2a48c0590d2e0a42a47c2030bf2086a994c59f2651215642a862aa91b1874311824ea9170a44a44c6b9290f23f443f5017a02e0b6aa42c5bb0c75520e1b08e94a90300d42178fc501bd51fe0168d94a8fb19d4a3c8fbd9f7a1bdaa3dc6930cde4f64a3cc0331b2951de2468fcea8eb01fc4638820a8e7060c1d98f82a8e316ec12490f8a8df114c28f8500a8db1ce41a65411807a050ca08546ba8d633ec28f8d0aa8d7146c2928cfca51b1844946546989221a04021844ca8cf169c28f8626a8cb05b405e8024a8c7169c31647cd8cd21f32047c5b7011e067c0fb4ea98bf2421c3144e7980861a04248844a9b4f1b7434483010e1d367e17f804701f9365e6cf8e851cf20a846cb4d9f9b4e0a6c1538d9e9b4f369c14e8ea8a8c3183c3088fe0a8bf003c00e80f4a8bb1a1c34587c4a7ab14949ea545b8d1a0df43b754598c221c0c3e454579cfe3af41778ddaa86f50dc74b54559d1a)))) (q (q (ReplayFast.packedGroup 6 0x579c0fc81c5191a27041d38bc0abcf0f04b4d501d98f615941a981cb03421c4c30385bb0f6a433c34595e703ea484c80a911f06fa0f04b4d848b20395a7620493aaa03b392c6c68e131c72396c0b4802b0cde0aac0c8901d04e15a6e36395671cb5294e1058a52ad33168cb4bc74d2c5d5a562638aeeac4b19ec139557b81a6087a646c2151fe64584221903f191931ee63d911f2c4a55eab49c34310c555ee5dc874d2af55a1e9ef80f6ac4b181c2d981b5077a0fe49fc91cea23710f481f93df191b50340284c81a1922ba263dd11f15e52e262d1874d27812e1e28c911a962712a494c84ca8acb15945c49687191a2c4c4b78c84962758942b28b8918f65a1c3048b872d262c4a5c3c56517125a1cb198c81191a0ef40da9575108e44845c34b89971259be1d3966eabbf17f4aef4b89ad0e159488f8b88ad271fdca4256918fee4e52b47c58d0bdd5a3640494949f3f3e7c3bf568b8bfa425a613ccfb0d6e309ab44c3bd21655a1e2b296872192447c5be50c9874e4322b43c3f908123952b42c5310c715a0e2a08712ad0316ec31c540b8042502ab3fc4412a3956560de9594acfb12c417486e6ab2b0e5c45090c310ce56525e0c5ad07f259222b2d669167e15941d89049178156567a185c50c514db63b68e60a54f17342e0914a9cd317dc3144d138b524db259bc2cf0d8d159659f96250aca16ec6898fe928e2182431c85170a6234145718d1d020e16b41fc81bd27fe08b22b2cb3f07625894b3e8fe9254e1c4c3b68b371a4e2d346828187234a212440b8f85129e5654734856508e61dfa953c5170a7e14c45718b4d1a0a34740da92a6acfb0ec4b148b3c967f0fe4ac04b3996722cfc2908a88ab031d3c1d884131166243cb3d95810b8a4392b3dc5790f0112fe30085d3097e1eca813c56f204e433ab12d11f2c4a2e12b3bc3a708315896b129676a5ef041c25492f7043d4ba62bc92e8acf31f3496e5677a23e2f12b3ac5992ab559ce88f8bb89f1f168c3aa8f8ea537035494d9392ace342dca7e566f87fa1e2483d562587625892b36c2e127d93e3e1018f8eacd706e41fc8342a473146c91c56698b520e9c42f555582d25552b2fc4292cbd599e1d58c16accb0eac610566398e245946655661874631c2b20c4a92c8157be1e095eeacbf168c2fd855eacaf1e9c2049607a5ce0c541f555e5838a57929e6d6470bdd23a647188e9210a2354b0387d2a70f595c9c38c849f4734948878c86920b16f404f83c104ea4b1c482838b1f464f328fcc51723f159763438446acb74b6caad562587f206f4b1256598c022262b2bc353270e1d5469156558ec61d7433256538762082c1fa96530af24392b29c3f507623d5497488b2a5fb168c97e56519012209ab27c3b121d159362dc85350c6d592e0de908aac933e7c3c056478f4e565c1f596458dca12e2b21c51d1eed15f61fe924a8af7041c25486010c36082c1fa878f045615ec430857d11e9590628e8500ac2716cc80d5595ac265654644563f8b72116c29a849ca007108c801563d88e223ca41bc837027d58eea8e93070f9558e62d993df2489587e8e8961eac6f0c341968fdaabeb05dc3a095eeab5f0b3c1e552b5904a206a3c2c90f11961e1495a847aa54f01d40838453254e21da0a0c839028155fe1de85b107fa57d27d9c45b2b5d36167d9813e9b070cb461e457b8c3612a4083851d2afe089c2bd88f510c135f66c18d850c6a35f2b1ac5390e2558ce3fb8222ac631e243c78c9c831b016c1038209101621040c6562f874e1e0258fc3a721922c7a35fc67d0d7d58b625489d086870ef448790ef113e49bc7a294fd10ee0e5c1cd873302d20d0a27cc92500ae1aa21a1c34309f22492875c6010de2104c87288b10ba243aab15c7630eba4272b14c3f9036a075420956278ec2433ab12c6012b01588e3b087050f9507562d888af1166226c48790ef072e3d141af81d4ac4314dc7c9561f8f921f1c3ad8f4eac3b45ac679561b813a128ab0cc6530cc61daab0bc3bd208958567408ed506b63882b09d5950eaa349ab08c6a7052d577632595dc8cb3196433087792ad1583e329865b0d7d583632886590d7d582e9be86beac13194c32d86c0ac0f1734265560585865732961c04f2585580e2148b1cac0312a44e88966abff517422344038f2a100c8e35057a0ae50caafec64d0caa1b02afdc37b2bf3012c14455f78d0a5402afac781128655ce7d890852ae557ce13b838aabe3125c36343d984b2096c1ec55bd809656f2af7c2750715514ea298384abdb05bc1a755eb8ca6197c38755e98d8e393a922c5b3203649143da55e7891a40fc22555e588be3ff2af1c6dd05d557863b2922ca447122c91155df8b46450aaeec6550e15576e3788c58abb3117c04684a0abaf193432e876aabab041c28055d3ab864fd2ae8c05d0141573e326865d0ed15736346830529b5572e1838710ab930bec07c469bab861a6a2c2c5850bdd567639c959cab8f1a143438574ab8b16243f855c38c9e197438555c188be128aadfc51b282d56260de9589075a43c49fd55bd8d120a2aaddc1bd22a903e605c80f8ab730b941f555b78d1a0a2298cd31912b51a6e34287688c930e5c1cd83430d36192279ec8631e7956d62318514ab671e6c3e455b18d6e17ec2149240ab5f553c289812d004956b62d485f50eaa) (q (ReplayFast.packedGroup 6 0x1014a504c0f981e2c0c1da8b0c981f0edc1df8c0eab2b193c1a7557585e2391a970c7d3173d450e2db92e10ade110c0124eff805a19d41384e67a0f65b1c2094b1f809606b242fc67504d91f4e88f96d308de1f4c42f8b1f0b5a2efc5e3860b0b760ff431c8539037a0e9c5d984532a6e41e258fd4f9177d217e1d3885f2daa1f4c04c96d30b5a11bc5c2910f0782554c5dc8d8b02ee3cfc2f9890112063e1448791b908ee1e0a1e9c04d07a51f4e1d38af3163e5b4c5e381b50b5a186c1fe95752c7a250c42385cb0ba21f4c3c14b1f88de5b4c1d38b1f08d22efc3f98223272a57fc5dc8e67175d2c7e77f8af30f3616b41fc83cd2b2a0cdc58f91429dff0fe45c88af30b5a3bfca6a88631f62243c47f862d08f249ba3e9c8770fa611c497c487f915a21fab6ad11f2daa2dca976d2ed116d2e561fa83fd17295b56b6984690d8e1adc72d563d877a06d42d6861b2aea0ff47ae8943108e476c2e4878310ee58f44315047a08e104ab01cf530f952c6eb018b1a96030ec41dd83bd16015b4e88f96d108de182c7ca8ba682eb065c0ba56d1a23e59a45df50478b52411ab67c1bd07f208b2b2bcff32cad5b362de819f22355b2e89e90cea08f22bc45b90852186411ab64c5c320f55b1e458904f23255b1610190e4ad871d94b0956a7881255b688985892ad959ae3a09612ac53080c0c190b2aa830624914553b878e39329cdc7fd1cc5217e1d885a910bd4c4622d953ca2b7098c13083e4a2873d0c43183bd2c5259aa80dc76522b539be30795e09b77173c7a1446f831a11bc67a484f8f1e4c42237c84f08de51c4482c7ff1cc51a6e48785ad0ef912fe480904f23dd11be0c68cd7120a12fc0c6861b0c02213c80d854f0e9a168c34d96a70852598c2af81bd11c6550497e88ef073a5994229847108de02646468ce1089214e46dd469b8e9a180434d49c1a33207d424e839d13811a6e04d85410b46153c2dd861b037a204c73786ad0d35406e482818d19d139be04d87810efa0e74356913b0b2e4e6a427c84f2d8524160c68cd7097e1c4c2a0818d120a16b46654905831a213c25f8b310e26150429c89050c0239bc665861b19c231c422992df037a250c4a288ef20e217243d84e6f8e2614e42a085170c0e16ccaab81a1248a40fc0fa839d1996181c2d98ce11842114c35b953a920b16cc3a0874f20362cc40d08c70897f063425f8cee8d374bf44a1842711de114424e44bf831a335c42784bf2d861ffc2fb85a9031a39a448089031f0a243cb6296c71ce21a6c3b68e6f0de233a461e9143234605dc4828c20ad8f06343a68ce8ad8b17dc2d48ce90e9a497466556c3831a2cc297ac10125e95ae69098024acb71a1c34290c4897f1ffc6a596b9031a33bc66b85a91cd2240c25f890f1932596cab98c70acb7063467785a9109e2cc4aab81a1184246849998ccb19ee026cb2d56c182ee47bab5fcc672342303aab9c74f25bd11b6ab991db108e238c431846d03a54a6602281a69ca70cbc61e48dd91ba21a4113484f831a33d40c696b90406394c42790f90b664a62427d6b9040606344279299a13633a2427c18d19ae5ae41018e530e2616cc30385170a824a646658c3d109e0ccc61056bd8d0e1c32b5cc18d173d394e729818d19dd4a6606d86f12d722eb494c92dcad731814b5c56bba7ca0dfc86656b98de22eb48a7d14f0f65394e31287ff075a394a833c53320cd394e0e58e532d6f0cc41e456b5836a5ace9a88ce8ad631d042b944bf9202413c101861b0f1e12fc9ad56af81b65ab61998c3cad571b1c73696a98d6e3082b53c18d19955a96650851f19595a8eb50894c91cb492c47295dead43430ca0d55b18cbe1c32aaac74d23c94dbe21a84f0a1fb17dc87e51fda57a323a22ad1fd07ad100e2fd85a30a9e06f430d86b72b62468420192fb1286251422a889b210a3e141cb87d326de1e4caaa569f8b7a14f4251569b8b5a5502b39c5a32bcf17f43a6962f20de425a8d0c5ad2341502620a91b1a362087a9bfcfd305bd4b4e0168270a483410ca96523da1d22c8a823d37f0fa505d61098174a03b0e9c8234d85a5a613c20c6c3a703193236049819d03e90636824818c99030fe40de90e4978714fc3894bad8c062eb20c6c18d17892eb606d821e96ef03a40b249b99b0a08aa0c6d66f031915962fe84d38e9a425a0c6c4d31902063488f8bc2831b447c64089b90396134c2b2835316ee06840c68bb696ef32044dc81cb09a615941a9818d176e0e9c26989b9190232342db81bd07f2439420985c50ba222bc458889b20e20e5c3d883370e82434420493ab175a43ac5bb4c8da1922e3a640c5a91cd2242c45c83a707f2105a5e0c4092cd92bc635792289373447c2698565137259a4578835307f20ef41e6966b239d2c7e100912a9373134c4dc8bc1163d26e664085a91cd223fc7d889030aca0d4c1de9045243626e25e0c3bd208a134c5c749b9836a43bc43b83bd27f616c430d89b9178131ee337827297830fe4a0444bf91fe240483884be89a74324269911f1721134e63d81cb0aca0d4c269911f031b1d342fe85a30a9e186c1d383f9037a58bc9cc923d1286107401c8fb1113623bc7a1822d280e06324e0c4272481134eb39856518f616eca7585530e26088c30381a1203a14ec3fb95130f6a1e9c26f84d30bde447c0d090cf0e82) (ReplayFast.packedGroup 6 0x14e43e994f90d2a16b435a8ce919ee28f451c8ce118e210140de8453080654dc61088e32b16554a02dc5250d6a1f4c02d8c6f19b62e72669c6b708a6241e0bb907c8d2b1f4c23786950c16424235ad10708de1f4c23686b5120e53e4669890f1e7a33da669d4f919ee16b423481bd25be4d8c3a08c992a3a584c3d0804d19a5241e2928906a20f11bc3e9860f0d2a42467ca8cca99a7183cb1d46b5a21e31c2292c7d30a4a1ad4848958f19a5424635a85250c4a1a543e995ad19d11ad629286250d2a11a402d87d318d2598c63641af835e3cfa292c7d319ae16a42fa86250d2a1494313846d0fa6016c35a4d4b8e824b7a35ac46f0c1e0cc4481890f1202413c2db84690b525afc96f8741219e05dc8f786b499b7339c2d1818b07464dc2668d37d0d811a5634a89078fa633ba34ac46d0fa61a5404d8cca8d2b016c34a83310fa611b42d4919b02ee2e5c432c5f925e11a56198846d00b60f140fa81770bea16a43e992f1173d100e1d5840280b71f4c677805b0b5a1a542fc86291206243c8d087d30662308234ac05b0b5a11b4237910f0fa61a54aa98b970a4a505c481890f0d6b46845b5469582ee2e5c92a8b9a80b71f4c67787d325c2016c2d4933319ed016e97087d311b633bc02d890682133fcc93d802480b711bc236809b0b7a443c3e98cd7147628fc674805b18420f04432405b840617e42d4862911fe3ec40de82270c36153c477805b08a228e451e8903121e24047c288d1233a468c35686950d6a1d1425184a1241e145c2138ce1237212a4084818902fa174c26486cf2451241e3e9890719dd330e0e0819703ed241e3e985a90bf218a447f8fb1257a326246dc7d319952196646913b0b320714b2b446d88da1f4c598446d920e219429f871308de4e543f986111f2a4b8410187d311b633a42ff818508da33da483ccdb19864b8410187d3120e33446738cf30bfe0614236c4050a9e16c40da861b08d93346661846f10ca18449708d4b19a1241e3e98cef198611bc432861125c244044838d4b8f42412c3a094ba920f240c8778cdb19864b842d881b510ca1f4cb6a96d3030a14f40e9806f120d336e66192e10fa6336c67785b1036a4d1cb5a4cdb998606d43e9846f2d5e49f4668ccc325c21f4ca5091a6998706d497087d319b6352c6618cd1267a31ba668c1b519a1352e66d92e108de219430887d32122339c1d693a507fe46cc64b874121b2352c7b150918fa64b8466d9101120643bc9138ce899b74b840da87d319b633bc9a38c7099b711bc3e992e110ca18443b28cdb21b23d8c67791a71a970fc438186fd0f3628ec51f8f53225e351e39587f099b71f4c67787d32d664b82668c3b7236d330e673934718d9241e0c285ff036a080c47f89011f62413c1139243043521a60078021034921963e98b31120e4b843e9886510d2330c66d934919a5330e3e992e108de241c3058f9510ca21a446d85b1036a424467448db999e4d2466348698fa6335c43489070b664b84237860b1f2a236c66187652a3a3d8c343910699871f4c389853919c21f4c23785b325c2182c30184530b6206d4101861b18e20edc0c191a522aa211c424874111de413c9f891911a8d236e43281b50fa65b5a434c9070b664b8443281b508de182c7ca87d3199e0eb49fc8f3c90cb16c40da846f0c163e5410187d30c361e6c3f991132ada088c31e8d4b0b120fc429c87e923b61c54430886310ca21a47c290ef11b645ac6618cd108a616028b5c5b12b122e1c66e81852a65241e3e98907166142461d69062920f4b8448391fd21221f4cabe50918b6206d43e9846f21223354679916b192e5abcb0e50918b6206d43e993472d6a11bcb5787d319ee424464c56b5a66631d2b57c7fd2a55578679c80fca3fb241c2d892e104061f4c8fe95e12d6a3354673818508525abc4ac56b5875a1f4cb5a55e18fa633bc0da87d3268e31c4b6e8203036a440447f8fb1044e04044818901209e469c1f8846f0c1e1e6c3e987650f964364af0948f06665b6aaf0c76521de183c234879b0b6205dcaf090cf0aea571c0eb858908424aa40378a3b0fe205943948542adbb1f4cb5955e1873a183c0bb95e0adb730f406d8cd6ad67469cb55c3ff193147f648392e10fa647f4abed6ab19aa339c0c2957d244d5aae0da92e10fa60eb4b595589a44e331a8fec5b10fa611bc8fe8cd519925624b0ecc6f076e060cabe91a4ab1316c47f281772b2655f630182031092413cb57821aa3fb47f43e9846f2c3a06d49a38cc318ce469c307879b0eca3d8cabe81772b1155f686c8a25144e0fc486795c70b1255f28fec7d323fa5b6c66a8ce70c060614b5556dba202469c480904f23de06149aac3ff192947f63e9935508de47f466a8cc918de180c7f281772d573df41ff8c96a3fb1f4c237910111fe3ec48fe961d875a16d488089030c1e06d49fc547388d21ff4b55527dac3a325a483d2e10fa649f467785f9120e308225ec4bd13a14d562d881b5076e060c9aa91a519aa325c4248603209e457293ec1b525c21f4c93e8c2119de33a41df9350a4fb06d497087d308de30846778ccb077e3e0ca3981771fca31c235dc6110a7a027486684350eb6127c35d927d0d795b6686785750b6a3f3ab6bccf722d63262b6acced22d63252b69cccf22d6323ab1ec51f19c157fe3438fe0a943))) (q (ReplayFast.packedGroup 6 0x16f4306843527ca14f4b66849d0332400c074926a8df30bc437c481182d21574399819110221d62b6bc19119b610cab6ace971c620d6c77156d39b7211dc78a56bf86f23752b5ec67f0ed55ad625a8514ad6757fc250568f82da085a97fc5a325fd53262f985f50bf22eaaa47d4c904dd4dae2d4936aa07b080c81e948ea11f080c2d485f9211d59ae2d4925aacc7091c7ca56578a52035ca39943ba87604fa829d0532c254f1e205821125223d9c2cc93c6ac7b07f40fc805d007e5192b1dc0412c3b1a0c14455f98ab2154c0d653d581ae4f52ac3c5b7033e561aaeac73906953b0e30080d51d864d6aadac3812bf156b602a8029026a01faad5c6690d2e11e435c55a38cda2494ac8c42f2b1f22fc43c558b859a56260f680a0845b148c116557da312062c476885d04314f3620582110f4e18849e6555d81824c8a7b0c2110f4e3d8486a51718b6e45c288dc5b522351b8e37182eaaa9b3b8474a83551de154d63a6957eaa6716c41de8780aa331814827907123ea425ca85c1772cd54fce2db860d27e64342a7ec37d2b6d53ee05680e0814f018415980a6a9431e6c30587f30f8d3df60c18f7c831f48740c754738bea14a431547c38c1e1e6c3e1537b82424dec12385d90bba143c2cb823891bb23fc842952d120606e41fd83428a07148c2e088ff11ba140aa12c1c3048a08faa0bc477085d4ffe09993f9a2ae33ba9edc18b1b85410e8219082a36f46dc1c353d18bf218a234dc12d24f5170646b8fb10d35140e315862d0b82140a116c5f70c5508ae291822d11fe08aa965c08d2595046e04e811aa15b1fcc85653c387f2560a9bdc2472a694dc62cf937a9987167c66153638b4254ca0a1c1432ab94d261d693f8a67b154ca1252cd8b5a4b32944c5b1251140d61d69034a65f14849ff53278b464c9a884c6192211418e2d29062a6575af427852afa55e1fba988c4b10dcd4bd62fb95ab1cd11dc639c8770a51f06f47ae422b820e148c97a862d0b8a17042bb822b251e5752281c5790a0523762e2862a8a07041c46e8502a5f71cb4978452f820e148c97a862b07e223fc3f88fb111ae1c5429752f58a4618ac11688fea5e3102497352ef8f124b261cf90e2a46f15ac91b52bf884a108427b52bb8ab2155c1a652ab8e5a441a93ec2e7018d476e42390ef1f62240c8ed4f719ee20c8423f527b895e56d292ad63d1995476e9ed85c523b548de93284f6845b235c7d88107045a08ac2bf9236a48716ac73451fd813e47f291dc3ad07462c32909c5372621236e1e088daa41f14dcad151fd8b7a4f440fd51fb820251ba8f7c4b3018d47ae2aa932ea36f4cac1c1519b8e2a142a8cccac70a4633128abd157199545ae27b84f3095e152a8b2c52b0a3e2b2a8abc52b159d450e2ab876ea27b098cac8513981163e2a883c123212314cc83ec4af0a213e6638487ca9ef31d5496f4ebb89e613d42b592aa9d3706d4a7e4dbd9ef21eca66dc8411185330e2f9855e991b15642ab835096ef12bcb47851493830a4caaf48db813e3e2a432c61f22ad110e221856e8ee714ac03a91fa8d6b05dc9d6452f8a5e1ad235dc8bf12351ad629192ba8d37041c95d852f8afe141225fc72d08ff12bc29792e28807102489a43b58a4617d431388ff1f62235c08bc4a9020e4afa02dc46f0fa611b402d9471080611a435d811700de026425f8c6f183e1adc1da847f03d60264af4447fa8e2307c1da86b7173a11fc6738755231244e43bf447fa8e2307c35b8a35146e18442db90d10ade1d043ad8761084e11fc228845319be14cc3b9872928e512fe25f84030fa61ad43e9846d00b6100c2d68117013216dc86887412d522e7c34d85f9278511fe2d6877f1f3211fa08bc46d00b651c43e98cef022e12fe35d87d311b62e7a08bc7d3173e1f4c02d84030b5a11b4909846f10ca27040bb819f022e17e425f8626822f145cb1e8b9f147e28ec2578695023a0324012811702c9270690985b70c224b248cc90d1073a1d044e08d130bf22e7a4e0c5b70ade108428b963d147653ec8a148db98e206bc67448658d76100c23687d3078a07d435ac1770d6a2e7a409cdbd1d360a7475d46bb880616b4236805b28e21f4c237861b221e1aec04c881319ce307c0de854f0d6e0eac97d845108a6337c29984af2a31204e23686bb0132100c2d687d325c217e43148903121e204a35dc46d00b651c43e98cef08da100c2d687d325c2080c2fc86291202240c827890f227a1aea409d1a118411aee2d6955303ea0e74b5487828d6b16b443246958bf24bbca47440388da016ca3887d30806236c04d853d0d761ad46378ce70eaa168c96f89451f0a462434a46b58d76016c46d853d08da026c20194710fa616a434a86b50bf218a4480904f2d8216f404d92c923320b3c25146bb80b611b4a3887d319de4b84101846d11b6026c02d853d0b5217e431488ff12023ec482786bb02ee523c06492f502c91aee04d85bd198614f4a8595532a9a07dc8cc81b1094612741139609087204045bb80248d6b16f404d83c5233644ec2cb81c1093a10e40d646958b7a186c5bf8b9b173a1d541d181bd0b4617cc91d881302ee1ab44e0452587823232201c46d00b61f4c23785b711b6026ca85853d219a10d48f58a3b0d75016e3e98cd70d2a1ad43e9805b22ca33a202dc05b08de182c23685bb0c72) (q (ReplayFast.packedGroup 6 0x55925d5cbab1cc15f067ee8924af6f5edcbdc97bfaf6a5ef63dd8e62af6f5edc176804b2f721a24ade828706f60b147268e5b2f771dec73057b785da5edcbdcce5d05e6391abdbd6d90c1e1c42bdac2ed0e212eae2ae8add01a6035c5d557b385da03ea66dccdb032924fe0b4873306be24fa7b9c55d00721ccc1af8f7283ab07541a14ddf81a6377abd8c24900b55ebe49a890321de16c485d57ad88265eae45990ef217507560dc81d4af5304944b257698a4a0092093c1c30a4a0f04bb481fd03f2151c0448197024d5e9e0bb91f0af4b3e74b175633848a58cabd1c1b9269121562fc820501a62152b2cd65926c55e86129824f038649cabcfc3f9074a4e92ad3c4a92b4d5e762d1920b8e9a482ab55c3f92d5522663028898a87717e4069943aaf371844384950caf3306148dc446d849a11b2bcbc8071062042abcac74d24b1596647188d7170d030688a840b0f4e1664060823c975b2eb42e89658a4eb0f8493a518d83060ebc8c68219209e22c420c518d827610648c681d0a753109c23e5253a4a60742957d3a9255d5e4e0d1911aaf23080c9c9578f8bfe061410d578d8a42499ab21c60301aa590abc5c8bb0c4d5e2630785eeaf0f08440e1824304755e160e1840724e544fe89f8514af07024c0fd578187ca0fac109946cadbb070c12190892dba020aa1dd43b0c5502ae08080ab048147060e1824523815dfe080872d2e4d4bde10180d50a3a4bdabbec11710a55dee3739654aef3243c9af5777823e552a950c6110e124a827ebc68d07ca0ddc7eb563d838658f2668c68319a156d634695b4a82f19b4a0b577584221e9c20583ea800b1a643698004aee73f744478fb50c8a24b273bc2cf0d85204ebb98e77054a204abb9c2650556204a6c0c02f1b015dc6306843509dd5dbe206812f0fe217a42f685150b2e0902bb6c7f32a915dae302878f040a0fcc88b88af1162229482783d705e6087abb4c3c1013e3e22bb3c755076e4e7a815cfb90dba40ac1755087a10e4402bb2c5ab2202240cbb1d0ef1f0d074e09a81d2aec31524866854aaebf05dcb09575d80665d6e36880af01ca52b67e882daa5d3098c13083eea4af0184a5648a98f1e1d3c1d88339115217148a5915112aa15e492b48a987aa227497488a8931706345e7446f93da11bc4c55759831a2f2ababc18d153d3f167e280e4aeab07140315265ab9e4992969c67925a516fe0dc8f870306211c42488ef209e172c2df821c8b03153c8ec885d0b015d4e2d99348a3e31d3491091f12bbd5d467798e9705363ae2ba7c20f04715d3607d86111e715d2e00683509ebb06f41018f5cae933cbc3bd8f24ae8f0a9c1508e74a0af1e6c82b51ffa3fe3882ba2cef106be3882ba1d74306b20d8c73f57439d020d7476a51ffa3fe3bc2ba0c2c522055cfe04580952b7300947f995b8ae7b0e7c82451ab8bfe46aab9dc24323cd5ce612296fcae6f07c40f0859a9e6707ac01f82cd0292574274ec67505ea51e274ccf331d3a19cc74c4f338cf619d479957358de2313ab99c1c525955a163049684ae530844b94508d8b524232b98c74123a55cbe3c4972d874e438a8e0d1c129095cae3c49716a4c7498c3325729880e3dbab93c53120f9030606087f0ac7b09142dd963d28495c961d781832e470fec7335721929e5c7e45c971cac7b58f411d56a1ad425c761d39116ae3717dc2d592ed2dd55a86b5088b6a38b16a48e25719838a022c7c4525183724942b8bc3a521c55c561de907aae273cac74b971185e23b4ab87d12f22394c8e99187f0ae1b0ef4874570b8b563e1ab84c321048140fe303903f24895c1e07580f3004943fe11d90ff048123e620e88f89fdf3fbc49655c7ab8e15d486784eb0b6a4aa2a74c5550aae178c2f294e8ae0b384c73083651c99527e368949eae07130423a842eadfb16ec31f56e785da1c3aa54c4fd0a5950ce2c58068a72339541e78e4685bb1a0ca5e406b8da20b72034c06b052e01a42cd4593863a0c7c2c9501f89225b9a7dbd4a904e1248617889209d2b004c00580a48b271a7c1698ffb0b251f963f28e171d2a0d7c73f47e58fca387c1ae8e2e8fcb0d9c1ad8ee08ef3004c00580a08b270b4c1e482d30d8e124424b81ed03d61de434f82d3078a3edc2ca851309e61a7c2c9858f0b121dd420487df0fca18fc36094330c9a1a0c33f83890ae60d440b9861300364e427dbd41d0c9e1b023bcc03d296e1a7c16981532df60f241e281cb03d60d4ca7182ed060a5bf436386c10ef211a424886670cfe1f3c204838906a2006c0b38fb7203d5c0601c96d6a03f407cb7fd6ff006e00ec71356ff9c2e00e4745501fa03e09cc74a8e172dfe3a2a80fc86b10e62434462842f1e263b1c75686d3203d5bfe2ae96d6adfb1cdc39d8388adf7054c01e848e893307cc24c80a8adf305a40c856f789261b1ab7ac67906ce00dc138548f805e523c03f56f3816240940868833110d5bc63378270addf0a6c13840058522001416d56ed881a1cb409793e6add70e9488b50bb874a42eab74c247272d5b9e34086c4adcb1504b71c5b90c6d5b861249484a24b16bc89256df8b7a400c012808b093954960e181fd2a4a5b760a58837841a08e22e0c1070b8220da08bc8d71f62080c08b4b138c06584ca8e8177084e2c4c10c537b8a724deab6dc1c50486046411c526b8136) (ReplayFast.packedGroup 6 0x1c7e100929e8c8b1c7c32287209a7f16c41db916c98a3183c8624c4b8c1218da0acc15901f531263058636906b1b3441a4c459fb2431a621c36325a5310617c9510987f0b1ca7e4c3b8da61c8a619c03501c92f3e1d6920a956306e41d693fb21e25062557c1a1228d2ab68d6919e922f095c34c89169557184443248a38802228c8824a7f847217ac869458198ae2f3c283858116f1274612390ac8b03091c856937b048e1b7c4e885bb0b6616743e98c3d187616043ca9717161116066258c511616185c2c049d1987a444c87c8c590c320fec61d8c49188a0814a968795095255644b3971713a230cc584910f189d1b7e12397768a0f2f3c62b8b790dbe29fc86f8c3d0dbe29fc55787d30b5a0e9c55582110f42182c30e84071e9a08f42c585910c7217bc5848c590a0e5fd4bfd4aab881655b253fca7f15530e9c61e4a7f8dbe30f43058aa915562ab48748a7f29f22ac2554cc3b187a081488b90e91162413c9c98aa90fe63162554d195187d1b7e1228c3d074e310455486df1876081488b88b1209e4e4c61fcb09222e22cc877890f1162413c0dc91d91e8a4ac49fd874102ee584c9a646df848a2c2410887a11552310461e83a70c1618740dc86df21ce1d048da903300ea30fc7b280fb18864a2c06a8d3e8dbf06e43d08c41187a182c30e85530b663ebc9a488b30dbe252462c46df842247ac20592930fda4ba436f912e9553310461e8245074e182c53f8aa915622ab45559675a78e5dd2556c1b9222e22c4459904f23b25d4c5564aa987f65c34b3a8aab155254ac87397d715b9310661e82450c161fcc6208a7f156260060dc970d07f607544a44c4198b20e9c1fd90e9161230ec0dc87a10422101c1f583e905d20cdc1cb88a1113640c44a192b122423d146208c4f0e82563297cd2f922095fee1fd81b9224a54dc423576d88125db20eac8b3074e07525e7cbcf187a447c5bc57ef8946127c21c9002af3f060c2ff9766ae3f0ef473356758306550e1d88e66877f0efc6d44e9b82ee3a6a9b9c5eb09dd228e4519372a5ef102c108967521fd48960dc926f244a49a28dfcf3f1ef75c7c4854dcbafde51ca623c0d528e63dec10c4c37834215ca5e8c3a70f052f360e1824321c12dee48791a096ab5feca5247d398823fa46e58b5516f62de43e98bcd0c16551497b4bcd840643b462b47d38fa62dee5bc8fe916f603ec5578dc901aa31125bdc7cf235e182c2ee8fe9179e437c5e84b559882372cc008bcd235e177461b8b55237e2dea61bd801187a2f3c86f9542979b31046e58aaf1fd260045e680fb2f3e2de25e6cc3d188e2f348f39119186d600661e8c5929f20632bd3c8cf0999550e8d7860b2d06262c61d8c4f18ae5e9c8e54bd197a24f0e0e1811f04712f463888c3d17a22f34aa193c3081e3c128dfc1c3237d5ffe1fb92409b97372c62047d38fa630f2bfed01312495fee809947eaff30ef48b34dcb96f23fa46228dcb189e5a0c07d8aaf2f3f03546e44dcb987a2c241de8fe9188a16e48b38c570c16444c7ca8c5901f62abc87480d518765e7c5e783fb080e372a464c5ff0b5e2324bcc532fa65e23cc2e59312aefb080cbbe9158afef23bc471965ea81b50349c157f588a63122bf9c3a523655fc6007886924895fbe7bd9392ad7f4724bf288609c8b1ce4b5f4e359c8a0aa471a5507aa0e0e1294ac03f25295fb63aa836b87460daabf5c3a52fd5160622981b90b015fae0dc97e9a3b242d48905417805e505a3e1c7650f855f9eba38d9cafcb413c9c957e3807e06aabf0c04d08915f7e43392bcafbb007c011821723d51b1632b86c4afb70924b7e52f796f22abc6228c490c064bda84ac3f3212945b610181b522d95f5e3a091b28b7f114c2df579f96125e7c5bc557580b23ed4085883310f92146aba88511c71488e26f9222af731a049544851afae214437482ed2f72395c726868f1f7e544498d8299058a0abc6c68e5b1c82015c9048e5908f256ac48f881f071e392c1ba8e132fb3073c0158080a413056c90457d790a255d41768e391cae0b047df520989be03ea0f9c061241207ccb0854878d2e521a461c69311855f5634b82a5290f1ae4a438fb4906b1a6427e810d0e3a22b441a57d382b60cd2b6bc2590162015440048118aba19cc0b488110de25b5abe8c90d0e395f3e2db90c4af77054c07d493d854a24f2bb5c03d02a64baa428d5751c72214414c82c3058a0abc6c68e5b127a3902a44c821075a020249ec69708ee19cc461d4891249214637495751c725ee40238e470ce61074368825905da0a0ca6e95cd06a6396c73097cf1c265eec726836f1c961ccc46184691ffe22f442888fb29ae1a5c9c883171c81230e399816900721574339841d05da5f447ff88bd1186214447d8841127a535c35881930eb25dac60b57d188ee538c6c657cfab9a3984176804729ba396c141837b0ef639327ffc0391ffd336e7f380390aba336a0f1c05f03c60282a45c29f0d2e0164a45510b8576442aa6bc16929ad40b605a902caf9b231c4108080af735ee46e457cb863e4472be4d5751cb95f1e16681eb079554460209510af7f010c9834bab97565ede72382ef1c712eaebdc97b725865efc5d58e56af8b0df4160942297570bb4bdc86892f6e2eac02595bd050e0dd41bd82af1c9639341c78e4097572eac70957c3858a))))) (q (q (q (ReplayFast.packedGroup 6 0x141412044c98e9a474a20dca5b0422053c2f880190c4a184c25d80ab1466290c011c78926590066008858b0422189452d84250aaa54a400c8a2b1466101c7b790ff179a30f42de898327aa289a00cc4250aaa54a400885f1029e296c00c8023217a2722011ca5b0a3610942aa95290b16162410886250c46108c1d383fb080e438487f9737048616f42a28ef4803310942aa95290f5a16a420d897114d229644f284a90a3656fc47f89011206235c468890f21de0e9cb1792270f061d144d785bd29fe294426584c9170e036c3e64011829e16a43118a5b132600445348a592b7e240c87789e50cb2070c91389ae8023264c0a78a5b0b52188c0088023003e00644ca89ab13922734adf8903121e19640e18f7911ba26624d5d0bd132b16a43118a2b137e28ccadf890321de19640e19227133d02ae33086510ed218943fc8a4512e229a453e906f12f2070c73880ab048626524c9c4250aaa54a40a786230cb2070c51f89ab14ca29dcbfc89dc92f329145348a7d13ca5fe44d745058202264a0a7c14f0f4e47ac2f885a9084218a447f890311ae243c877897913f614144df89e1149255ccb17899922da26da4fdc7a723d617c42d4862912f2240c487814f0022008c00f8019137e2784b4c89cc92f327ec3d391eb0be216a4314890b1172053c52d8a4d14ae408428d8978a04359dc5158a332a26267a52bc14f0816084452d89ad03865cec1208101250e264a4bcc7a723d617c42d4862911fe235c312814f0976184c2828901149a234452d8979133e5cec4c195a7250e30f24bcc7a723d6189425d86130be216a43148903121e2404838904f084258bc5d687410ae605dc623928725ee5cec4bc4a4d829e18940e592f694933d1481092508a0b1e9c8f5860d081608442c4858b0b6a43541208715020214124fdc7a723d617c42d48629120643bc91387a723d617c42d48629121620ec481890f029e102c108862514b627ec4cf8a4303865cecbca935f0482260c0bb839d02024a1caad8523187a162406981fb00de04f24fdc7a723d617c42d486291206243c0a789fb2d2e26b24fdc7a723d6053c2f885a90c52240c487840b0422296c0e1973b048204049439699132727ec4c98a478a4650ea0a7c4250aaa54a452b87a723d6183c20585a914b656fc48190ef029e49cc0e189ab14ca489c4ee414f94b616a4adf88ff11ae146c21285552a521894080952327621c5486a85890b32445452684210846291c0a781470939291e2a491cd04a5141652d8a49276214142298a46a467187421285550c164b528d5d1c910c2413c8d54a1583720e9430b854f0b4a4484423908511de420c2298a152466293a85dc3a5109642ea919c60b25a51ebe04d84a08f1b242c41d813c88af5e84aa540ab8b3e148c315890b117224048388f8511fe235c2af92330f621ebc01c85cd0f1a1e2c33980ab28de140422b88f8a9ef080ca7b513b8b1644eaa0cc55d1c5935f603a8d7ca73b0fc420952878f4e47ac205966ca3b305dc62351738bf245ca8e6c5bd0842108c24d849d013e547a89dc60f0842004401197530add41be534874d14f9281e16495fa8ba7176c3f844d3a0de134a2b0ca3f2f9215842e9951714d5261612181c3273925ce12181c32275174e2b08a3f14b6108421197d7140e277410285d3130e16e44c2941912e60ef48ec91cd10ae47740379286930b185c4ca95590f2a54b4b008984a8330f34ab69673132541be837935e8ba729ac4ee83a721d229ecba189f10ba626ac0dc94188ba708141e68011003e55b41228a771fd21e3c2e98a56ad175a2cb06895ab0075e9420c560d921e58ba503c9dd14ca5f5c5038a6b08421ed4a8e81770e825e4453b4a078ac228fcbeb80110b6a1084307856f004643143b281a50e8205dcb068a7b140e2254bfac8b12e395836b0690e8940f0f34ab68937140d5f5e51f97c99ef62772bc8c60523ea21744b09096aea738cc862560d877a0ec44d5910f141d15864ee8a3f0ac258329cec40d273958367bd8a6a94a7090c9ce4561947e158452955e78842004401187b52a3a38ce3b281a48ac358341e68a4d0b5a1584ab6920b14ee579c532456193ba08142d68011004626ac1de97c914ca069c2ff81852f2215848e6975314ae11d423b898f0a7e38cabe4c9ab077a108400880230f6a54740d2837f1dce3bac239956eae87447c4ee4a53947e296c53d952d2e1a25b44d588672e8627c4bd88a52ae8729ecb8689ab0c3a5d0abd5c1c30cb1294e529898eaf23180c2148560aea70ef403a88cc9ef73dec49a55138c1a544a7ced71d1f3a4682ba1c1c32e2f16ec32c4bc3848e2f0ab1dc7b5270a54728efc7b120e2477aab6c6210c161e6c3f991952fb955662108011084a007c3048f650a761fdc27884ef0e1203d292ec59f24b95536ba1954ca213114c884550f863e1faa872cfd1296534e61cf90e48ba704cc30b84bb0952180c9c980d501ee214c69c85d2a83350644ee52f983724be2a0cc3a52fd14d362d897ab2e394d2685b91a4a5a71e848f552b3830a42ea427d35f0e9a213c4a2529f8b6e15ba8f5c623042247aa945c5a92f29482e3039512a33f034c6e4516d8e8230de2db8c36a28f0b2cb1d50f9af9238e2878c861209e5e42114c203256608a2869c5e50bbe166a2eac5d50bae4df2390c5dd2a1d) (ReplayFast.packedGroup 6 0x42543d3879b197953361cf8dff1daa388419d81a5004e011401f8ddd1b4a02b409a80552f2d2e4e3ed8e6291571e9c3cd87a317260d2c1f983391db222ac2068b66a957229445748ab8f361e9c5c9833907e61e1c10583d52fbe22aaa41c2ab1ce94a0e29884af25064832a31c3391da9511620392d0a8870e2c3dd94f4a867131c6b253d983da02a29eacd6b1ab61dec6b953b1a88a34d29ccc1ed07914d2e2f185530bae4b0c421848b09e9155613085570aaa1b743448664a65b1b5c34287bb0e194c8e75d80248ce319c437b46478c8e0b6a948c6a325214c7e1c78d50a62b22f444794b2a5df01041639588a5ab1aec35c529b85925872948c31b29d14a1e02195fea4bb19bc14f86970d714966340849ca4a307acbf15249853a3eda91bc3cd181d3d3623b8f4ca467101c1f741ab83ca06aa90fc5530ab24a62901cd43039e34d22c2c5830b0914b614e802d06c2073ca6696ee87cf10bc1f3852ca07704e481d4835826e20d281dc4c1207547fe34c949723c321fc38e516d80b213f48a7d49710fa20cc08651298d2600b4155847927b2365288ac52b19f543868ff94831c2e0d8c71750d59996149c567508d98f231dc2938abaa0df18d42a650538cfe1dba7e9d16b0a990f7e36994a51fa60b6a1eec3df07b940fe014813b00fd20d602c8834a07739c423a8fc311c252a241ac0ad106940860b781a69fff11cc4fc4feb84224c527bec47708613de62cc943288071e9c2014f6188163d827a6c02f2b453b0e2948ec28ee716c4ac945af8b5e1dca529c5fd14a527e601d89f89e6300a4a5545058b3e141277ac5b124a13aee04489c09d0b1694bcc4e738b6640fa738c6732e0536060ae958a8df319d437c4c438bea4972219c67b08650c061808fea987f0a9c6214c0f86be535a5e7c6d7218d2dde0378d8089330b4c24c4b018cee3ffa053c041014d29f639b96bc94ef1eb40c64a6daa360042535c041187d29a6182950494cf0c2ca2140c5818a591252ed1e1002119262bf86488f0b16b43c24a5b8c1e563252cc5d92c8d001e20e800694af183c75d4a558b625a22268c5f509a1294e2d1939894a3187c5bb4a4f842a565a526cb01181d292e3039638886700ec2194a49a6964af24aec60312ba173c2e6914f2725257630180d5099a4a6c46a85d112ba1eca521c0d50c02413c8388a2ba72608642e8817720a5289e101957a942b070c047811293f716a42fc931f0c5127e633d930904dd2796025837b0505278633a8d9493ab27549c48e9c93ab00cc262813701c1272674282a51ce5110e30684429387151ca8a854a937f146c56d49b78cea51fa4d7c5bd012a07da4d6c4f50a9610e427b49ab8c9e480a4d1d1150b3243524d0c72d2edd267e206872d025e4abcbb787d72645266639681c3081a04bcbb78241132b1654924498f848e14fca9f43ff86720ffc10581bd07423df42e1889c81a317fc06881890435004600889dd223e28fa4c3c60d246d25e62d1854f0c2e114cbfb46b5873a344a32cc60b0c7a31242b0c5bb049508d61de9062829f162488e40118ac22884008814f046a27c432c89d5134602ac52e8185084a1554a948a550b624944424904f2e52540c4fc4659846a00440a789f1134629b451b972b25ee29ca11aca3f13e2084491982350ac2053c32c81b10d6908d62b089f1029e196411a85990422102c7b0823c846b16640d88211246608d44c386b50f4e4a4431791ea8d6b1ad44d6972f135d1ad621083bd14ee263c35a8978931f4bbc1fd9083068625a24c3c211246610844cf8a43137e0eb48948a330d6b1ed435a951c8cb327c432c840b0f4e445493991eb0c5e3d9c4c1c3272ee919664f882112466053c31186590b3a16e42d9898713063d344cf8a43146629141f88bce9307091c4c1899f148628cc513921f137d261e4f886230cb216cc2dc82112466053c2b08a5b130e091c3198631131e26b45338a7d142a27824c7c14f13e208449198a5b12f2101c4ca898f1496270cbfc89a0932b0fec798498f8a42263a4c3d0e113e1053e4f8862303862654b8b89f1029e437c008899514e627c40a78a370386296c2128555048627544c3899914da54a452a851d01aa101c9398101027e20e445a89489333004451b89952e5e29ca4cac9f1029e0044205903b14d5264e0dc88ee92e343141c0856e8be30dd41bb85748a0b061492c44c98d5a477200cc0190c51004600889f08837070c52940118022053e2b08a208033583448140118c46053c0088019148a106c4cf80ab148608442d48625084226fc880908d12060fc448790ef21fe162c52440198c4a053c00882110032279449a890b117213244d783bd08260fc4282858b21fd14164f28935135e240c877890f0b5210845244019802202ac0a78623003216d4bd5850511fe506c49a89e08a0b421431186590362420c4f089ad126a4d1c46e44c98c46106a00cc011029e188c00c841b838616dc32c4019802202ac00c8a4f2e562682055c60f25a5006652d851f28c623fc22985a90c4a084420390ff03620feca9b4011803200448f5878725a65cb4519932d1485006600891eb0f0e4b4c0a78a7d20de44da008c0110be2053c108862514b6006430984bb0156106c264972f13c113262c584c92e5e299a264c935120241c410886250992101cb3690ff179a)) (q (ReplayFast.packedGroup 6 0x25869c88e4a92833c2ca1f8ee2921347d442b90ef1de90d2e1a58ee28b3b2f7c6ce436b8316060c596432980163eea116c909065231f4116859d128231c43ed86050f461e6c3d385ed0bb60dac5c6874f229a53cc4af885b23ea05dc574876d17d24d54784436b840a18143c385db1c5e0daa4a0c909065231f41028605045a1e1c5ff894120be25825ffc909065231f4102822d0f461e6c2ed8b0d213631b45ff859d1c471e6c3ff459d8f3624241948c7d045a1e1c711836b1dc23e3c2ce85b51f1a417c5868c6f1d52319c30a88ff120635d448790ef2449417e0c1915f165d3e361168329121231f47118ee1040a18147c64f8f9dc21e1c3cd822d0652242463e8e2306d6081430287a30bb6409c0bb8f8d843a413c4808ea912120ca43028c7d040a087442b90ef045a1d3c8f28ef5165d0dae639836b23ca31ba1b5c36b22be339a5c9cb932a993b862ed87a70f361e8c1168329121231f4711834b1f1a31cc3b68ee123ca0ce46374f8d869608143028ae902ee08748278901213e3aa6a0d8c6e9c471e6c484832918fa0814302822d0f46176c4a08c711c4638be574817712c3087442e89612299388e639930292831e6c484832918fa081411687a30bb62504586909b18da2ffe2d98b1d17fe05dc4248ef4928308b4194890918fa0814598894110ae243c9864c7d845a1e9c64c4b7f80ea494a57bc5a90e9e5a8c96f490995ee0ca411687a70bda2e2c5bf8aeb18fa1f6c711907716b6242490a4c7d845a2dfc194874f0f4e2bdc575879b0f46176c63e95ed15d24c0a711d38d173931f61168b7f0f4e427c5c54b9383ce1f9257bcaf7045a2dfa57bcb93039608b43d1879b0f4e176c5ce8b8b076e544c0e581a915ee317e0c38b9a97270ca411687a717164e345bf4b83876e061c3aa8e2286531e6c5e28c5f081a0ca4116879b0f4e326c62f83390f460d2c5c981c30bda176c11d8b830746079c76a4c5f8f3608b41948c5f0f4e326c3c3907498bf1e6c5f74c5d8d0219fc8624b9397260ca4116879b0f4e326c3d1834b074254125c9c79b16992e0e5748ceb03162bda5bed76310ad2bde3b68af696af0edc9fd4af798e638ba4fec00d0149134e2d583a507e63aa2194c79b191108b63cd822d06523222116c22d2d422d5c5c985ed15ee1f6c90a824506522e0c302820507e60e9cb8e84d329fe22c463e81f117fd08b62f68b57133e00445c981c315ee1f6c90a82450486176c19487a70f461e6c3c389fd16fa31845598c5d0c0a08b448090710f621d3462f8ae9033e06649684af786522d5c3d3840d15ee3c2a778c3f31e15387e122948496af1e9c1948e1f16fa43245ab4e1fa23e2f5a5c9c7a706520e9c1e394ff15ef0fcc63148ab862a3b4a194cb93065222ac3cd87a30f0e176c1d895810e9e104c4589071229617f430294ff1c3e079c0f8902715ed387e19483b1078e53fa5efd4831d61020e04181f697270ca45c98e5497bb1d3c8a5895b121e4a2258ec5b3204d119e352846695ef2d841229137176d2ba62db90268faf50f476e432987e21e9c3d1834b212a0ca2353c1831c3e0f3c70d432995d20ca41cf83f90f4e1e8c1a588ab0f3617942ed8621204e1f5c862842115ee502c1e393ef163a55340b5868f0d4e436a57bc39f07e23bc43d385ed03ce077411d8be08faf176c3cd87a315d20ca481387d707f21e9c1a585ed17c20fc457b8b8d8386091411d4af7873e0fc41e38b1d15ee0c647ac4af786322e323ebcae906520fe43d387a306960fc43cd85ed0bb62bdc3eb82411eb2070c9f79027078e2e361cf8ed504b605dc2b594cd083a3b9a3ebc39f06522ba457b8b8d0f4e1e8c1a583f10f3617b42ed82330fae0a3458e902703ce43fa3ebc39f06522ba457b8b8d04660fc43cd87a30bda176c3108bdd0fae55a4119902721fe079c0cc819f1d4a097c0924bdd84661e6c3d185ed0bb6409c85090fe971b0fc42f6823b038654ea58eced507263a9257bc3f90f4e22ac3c3915f17bd2ba61fc88ab0f4e2ba45ac8bdd0f0e168c8364ae9873e1e9c3d1834b07e21e6c2f68ae90476070c0d483c70eda5d1476a4ae991561e9c3c38ae915ee3e34a798b8e95ef1e9c3c3906095d30e7c3d3824503522ba45c68b1d03060f1c7104ae9835222ac3cd87a70eae417c574818b0eda38ba194c39f0f4e1e8c1a583f10bda162c7c7823b06520e4c76a81f1078d0ca62c585ed07e23e3c11d82410f4e22ac1fc8af70b121e1c194863322a62e3c7c68b8ca2a716748f49061a2be32c2194c7ef06523ae27c7c5ed0f4e22ac1fc8af70b3a1e1c5ac906d17b92bde2c583f10b6e16cc87f8af7262e2f7a778c74f1de12ffe30287870bb6413c838821d23aa1ec252ad6e5049522aea6b87a70f3622ac1fc83f317c522ae455879b0f4e535c5ff82030f0e29547c7907516453e3e830879b0f4e1e1c7c7907519713e3e7c7879b0f4e1e1c8a990751969454e8a985bb07621e8c3cd85db204e079ca7f51538bb639543ed948497ff1e6c1d8946320c2300c8a98afd0b761e8c3d385db17c60d2c19c97ed1c96540c5ff54638f361e9c5f187a30696518a8a9c79b20c2300c1d887a717c608143d185db039616c48a98bff2a2716cc81395ed2a0b0f1ca31550383ce409a52ac18314a953fe77287db1de54cae9958710a9af10343d387a30696) (q (ReplayFast.packedGroup 6 0x297c531889d1966447c5fe86df15ba06e48b48c7f2e5634a41de85cb19fe16e429d884b14ca29841de85b124d201bc20c88b3232e243c35690af2c5d172e88f8bfd14be298c44e8cb304225cac694899f1a32185c0dc8605077a16c4892917d08a6211c4248c2b1326413c19685cb2af6313a44ec1b90c0a0ef4102878f222e0fcc9a6889d115e22c4459818102f20cfc44d88a5209e41c448790ef07360f5c9ad92210f6649bc9348057015e1d2c368943ca30b349cb958d290ffe34842bf84d3097632cc309c613265d42be3a090d9215d43f620485390e5a54f42ca92e6a15f128c24f8595086e427497846e7896a1b9a81bc1c503f920fe41f96f8822f035430184a9022e5e9a7c1d32526b539a6acc85489a5705dc7c14ceb8bd217ac1f44bada0e2413c5d6498f8bb217a43e348ef97be128a3ccc11f131d15fe1038bb885c70b8c9884501a78a049411f4207840e3dec67444598b921e6491481bf08b223ba1cac3a3067207fc7a483d1072a17343cc857f1fde14025c0c0d328112aa61eb83d50da2502cb7c4a318bb617a427849ad807a028a13dc2052af5081e5dc8207196508260e190372ed1045607484b3042a045493e42079a1a081c518862504122ff486f8bcd080e5e8456e8101025e2e046748ceb287609ec5548c5684f717e4315890b117200442038bcd038608440ba862505c259b48ad83eb25a217a40ce80f304f626b485794f499d7101c1088bbd8f422eee18983ea841318945fe90df179a101cbd08add020204bc5c0943b189e5ca41044b818a4634625a4c5cf2af52c3e1d884189463435c67449cb849e398a3b9c515002108266938af718fd081e3b98a31168e32cc2d58625040e08245dd8b9b1cd223fc842908325ee2ef2104c2070c4a08244e592f71a51273e07491bc9397440447f9085210633a2104c2070c4a33ac51692f71a55081e0dc85ab06a62c3c4e589cf17762e6c5b08e69074a0fe48ed88ff234a075c87e8fb10056081c10496cf0326015490e4b0f97fa440447f8fb11ea233a2519c2e12ee928c63b98a3117022bdc5dd4a31ac021dcc5878af716911dce68695bf17722d1c3b98cb2945b0e949764773a30a1dcc3d08a31042253b430892d3145a34a2518d10111fe3ec47a88bfc8ee746143088a2f146633b43b98a2d9fd60d1c82587411ec627cc7a94773946228b40dc9101120643bc48788ff113616ac312824d17d2496c3b9805b03022b74081880aa30b440448588b919d20e948c252ed87f616ac9765601a202240c877970b18fd56fe3128b45168e2ee4880890321de3e1c63f55b781a60862976d715082e170c976535592864b7a997c7a726a9236699788d8a6ab0844311840b25264d547b35331830606e41f98f4926622d5aad3c78f1019568e82296929b370a7c6cd49719f9e25c2acbc6532c3243caacac5bb048a070c0fb55938f6a317e26f900486d70dac62f8aeaab1b370c71682f31c35562e6dc8e9705563c92ac4cdef1e560bcc7695569823a12bcab452338f4248caab6c55327be5782362c64f0d8955a6004801301f94ede02b8697276d55762c385890d5555663d083ecaa7711dc83a551f884610942868010aa370d147f6551781720c0c37187c8963702e41754b1996362c62a8ac03b2a2719ec7db479d8c1e1e743ad87c6aa0b185cb1655038aa65e22a7fc183074216c49d154d7824a1292451c8a3172139264288e48a99b04bc00854c58c1e4864a068c50a957183c2ba5435a6364d64aca52898bf24a229dcc173042d403e0068173201d4d6600d800d01e94a269ac821e9c9f079401f81a488ab082c22a92bc9c971a3498d4e3b86fa50d271ac6830d8127ce395877725e11cde39b8e351c7d1cde39b8e4f053638ea39bc29f054638da0a7c14f22210d663d187370fe10d5e1ab835921f6408ca474359a5120d5e7268e4b06aa0d641ab8e611c7256d470949b38bda17749dc4977936625dc06a89f2a91f393471c83611c25520e3d08f998c223e62a31c5a925bd4a2614497051f8200349444289809657b43278288a273071489c543f8f4204228b5c3470e7d303e384861122d5255e1d18956901b0fcc0ff94ab1ea9202e82583ad24de05e493480551016203c406887d181e24941cc543d8d2e48a2a05c6f7102a21127bfc1851efe44829fdc5eb0bba03bc299812109e2010c0b24f81895e3e02950c427254148be2fc957b082a50ec100922ea59f240c48789011f0a169c9678cc2a45f0404917478d8f1a4ca29eec6052ce14e463d383ee882346c420848bb8bf222ec79f5197874e465a3d7c5950b121eba9c6c1a920420e124eac2f513a94d562c7955ca62f183cb13517787825e0a554cc3d155245dca0d530d8ffe3d9a923c605248d43cea8e90f32c253fae2058feaa5130ddcadb52598ce600d42175253875a0e9c58151e58d120c1ca8884dd23c947a61a981aca3cb0c1c4218fbf058a128a8afc66f055636528a9c057053a01fa850c2ef1a99427e32594c4a0eb0a9427c506d815e0a7417783dea0c3184427a44f9805213e282fc8511b9e39241778e3c9f7718344324f8f8c165512361c683058a1b0a7c6c683058a1b02784c61109e13b8614e948e9d531d9c8674e7d87465852717cdab1b420f3c6d147a58f461e9484e93dc98fb0f3c73e4bff8b664fba5efd2590d8d) (ReplayFast.packedGroup 6 0x172c699495d9a0a1fdcb9a90050a2e181c2d9972b2f463454459895d23ae576c1968c2e9a0b1fdc2d98f6528724ac45a68d1d1a6634141de85b108a65fea958c7f725625cd6b978b4ea56316cca1c8f650b625cac68f8d070c2e4ac422988471aea264ab91d7a311655c7eb3f971f15c659fcb8f8a892e562b92b8fc7f702c64012b8ad2192c7559feb8a824b23d659fab6cc3752db15c561239714a303181c2d99180ae2f181c2d997a310c63d446035715a23e5c3e57d85b3074e181c8c0d7a323014f767f9912a8c270ef43a786130306174492393dd128a59eab85c17724895c163b294a0ae0710343d240c58c0e154c30e85ef018a0faa3e1c7f3200a1d943e184dd2a395b1e3d085530c3a1d9480d888d2a3959fe10886070aa6267c9e652318ece59fa8f5c4070422181c3d391eb25d2101c86e82110c0e16cc2a9861d0f4e5b1c2f784430966493c968819b24615806b0096c2ad9f1fccb4956cb930a1fda060c211018148c61a29230ad8f4fdc895c7a72255110e0d18442ad7b4f7cac993590349204e4098daead63181c2a9861d1eca10d4b66853b240e3ce4b6f56a38c6a3792b50c3fd1ccd5a6688987f319fe092ab4bc7652a3a5b0c0d1860b0fe61f0c52a9306a4cf090c0e190891f4e16dc0d0917101060dcc91851c5a38a1062254c4a924cd020e0e182432112020aa1fc60f0eca50fc0d190cea36317448d85693881a552289dc1c304863d0289ac4dd1e551e963d291349307094c5a389831345045620582110f4e4ba45c692f722762e340e381c90b164bdc307811527de51b47f541158c1e08444cf85530eca04549e65689a3862b02b38c3f31dc94d263019348acb318d478b5635849258d2933c51924cd4e460cf844285cb3fcc01282e527214e9e1f293a707d5591e86c96459a524bc2b1cc5ed25a14ed6a8c93b496ff341c06a8b7ea5274a4c65c52638422101c931562d82ee589e1f9880d2d8e3d52623d473188e372c893890102ee174421390712d621ec2893c0d5224e51ca931d2e925a13e467c89262ac3b06640cf8124887b10f42b9560d8bba0804b65560182ee0fecb8f4115a1a204548b053c384864f0a269d101120643bc269970b18c556fe2878010ab535ebc0c184d318c9568e7ec870c8a0f04cc28355238782026496055098bba17b4a5d4325864a3c12a04c2f51b914ed64b3908292c7179c120441587f650244b1841496871d04bf94b0b875e4ed2523ca8d1686291c58554d789ae03ea55ccab923862afaa2cc1b126a149fe0998185243a42d4a1e50cb8c22432a85dc18521752b0e5618a8a886f13cc27a843724fd4a0e30492828a0f0fec28384151702258e45785d112c548361fd920ca87b56dc283543b8c120c3427b84f50a76210aa05c7871edb08442038f6ca60b04bcbc252ed86263b4a969c1252f094ace1298e62a527470c642527d9ea22f92917d50512cd330666097eb16a13eb6bf58b4e9a2f19f48854d098c3247240de8fac846b345c5a882351a1148762d292b2846b06e411a439f873e5c8a906c1850b4a0e925c6c211080e43fa222c44509dd050612285bb081a2e342ee86390a2e509408089990022435cb1e819d073a565420c806f028222d2380c7070e01476e2ae84cea38b2eb445851bd848a479a8cbc6110f3651643e487c70dfa58acb8751858eba43628bbd62b2ef545a62c4911d833a45da3abc55b0f5a1d5cad451198fe659d288bc531241941762ff912120ba3a1286bc40d215e4f1400894d6a15f10344d0812f0b3208fa11dc5890b1608ea711c7ef1c461fc284ed11d0dfe44ba848c40b1ecd0fbe205821107dd045e28e8116a0cf00f474a80f69fbf135c27185ee9c3b07b473141c1802a0704982423b8fd617b411d4be397c62bf2694c72d00224272657c5dd04712b0ebf58ac2994732bc65196591951348609090909a3304848334cff8a7e312a5f1d7eb17c50e961d297ac9967387c2ee8b8c989f11e49344bfd867238725eed335209e5fd22e5c3bd079a06e42e546138c0a2f722e5c3fb03aa104a2bfcce90b9615fc3098bfd21ba32cc62797ff1a51313e67485cb0afe184c5fe90dd1966091488c4613a23e33a22bfcce90b9634842bf85f9126a12ec47f89011216235c468883b1fbe2ff43098d29238a32cc5e6978515ba0404097852901aa04f468c85491eee01bca919641084e33fc22895088c27172c690857f1fbe2ff40e18ce9126a242c45c8901209e12ec2fc898515ba14a406a922f266a313c65997290ffe184a7efcce921ae3482693c4090fe63d9cb1590e698ff04640364c2b8bd656625a3c40b08ad172e6748b470b9660046944b4587f623760dc81d50829172e5a28ce9168e172c46e879b0fe630ac6599293081616643f6832124e530ae0dc83bd0f5a0fcc9a6971d030621de45788b31136243c877839b072e3d14937887714bf0cfc3358a5e968b33a45a38a6317f9295652a936094cb170cabd4a6384060e940dc973d1e860fe4ad148dd99d22d145a38d21220223fc4818fb11136243c87784d31ea249bcb858cb317fa23746948feb2eea102c19b8fdf18560cc4189845694c31d04a504a5f8eb25f0449d484b8bba43fa2e5cb4719d2349c88f8bfd230a447c5fe8a5f14c6227465982112e5634a436f899f15ba34642e58d0d0a3a257451997348b97)))) (q (q (ReplayFast.packedGroup 6 0x2a841e383a7231a55ba550cb11169e593c5904a838182181c2a982110f4221945419729018204cc3d6908a950703043d083c7074e04cc3d685b30c0e187459c97290b02034c99e96a31b8d296654690e9150516fe30b85be94974a547394a438b66181c9ef80f70652292a50ac243142928ae28e977c88df17ac2374a27aa3e4fa24eac2432a451eae3d5967c938319a4a584993805e40ea4c8c66d1ef9262e05689d4931305449d9497b8b223de24bbc2a52b550fbe3d383ee829f1fcc0a7428986ea0a224aec02d22bd230e263925891531ea48b547df86ee56723e9c3072f891e2e2ff8e848eff00bc73847678b6e4e423afc04924450d0e0dc83428e1716c49124127aa46049a377d15b2e7d04268ad81088dd717f45c445cb854a230a2b5c2432a491296a8f8fb288df178c52c436d8b62264a0fbc0b12ae9061e337948a819f061cbb340c58c0a289a060c5cb0182031402d83a7180e07dc06080cf018b030406285cb2ead03062e5822303ee5b2c06285cb0c0e07dc0e1958704461fdc060899121ad03062e581f72416088c3fb84a50182031430381c32b0e0db41f988a908dd11ee1f988a888df25ec86b436d92fa435a0fbc3a703ee0db40608a2a86db2d340fbc0c123023472060c3a708de03040fb836d2f62301a1b6c0c5223e2a820fbc46f0182172c0fb805b2e2e2bf20fbc0c515423d4454540cfac6a172cb4180c50c0a1c2c53b87130a2e181c2d98bf717f22fcc30b84530b5a033caab917103425d6436487411ce607dc8d191df036225342e488f0819f29dc5f985ad13d627bc30293a917ae25144a5894d0e9e413c44a90711f2e4f043d886ef0dd617442e4878b11e206c40dd81bf1e8205dc1b682210066131c0678af108f511be2e5856b2d06031406093b50e16088c3fb920b0c0e16cc237877f22e206843b3875f1ce632f23bfc5cb2d0629dc062870b17ee47ac9d48945175a0ccc4c5456b8b960314060856a8e1729dca388a9e8ad729dc54f40c18b96088c06087f6818b1c2c062920b0b96088c3fb81330c0e12942b540c58fa61dfc0628a2a8fa7172c11187f701821c2e88f870a8eff03145a6470b818a301a32fd1511291097e06a91b0818b04cc2e5822314ee031412f920b0fee197c4ae84a583421ed411187130c0e16cc30e855303865654ac38aaf091a0f0405280172eaa01743ef84a48cbf172c062865f14ee18145eb8be107e645ba32fc5cb04461fdc12f86070ad7070cac3840d21ae098c12e82612c3225849b3940084bf172c062825f14ee2bec5108be084bf15ac06281330b96088c38986070b661fdc3bf90af0a8e11a4bc990d70ca6007412e82610cbe1c2cb43905f0fa60cb432d86530d82097412f8133134e0ef41e4873712ee371a3bfc5b30886435c4d38a21143915ae2e582e5878e0e9c72640c58b96088c9da920b21ba0b9406287f685cb4ed42e582230fee04cc53b8ae921ba0e9c4e089890332181caa296cd0812482c38985170b6627b45fc8bf717ae290c06a874f238a22c44a28b131316475c3bf946d0ad60b94bac86ad2bb1270611187f721ba482c38986070b66151cacb91eb0e5a4bc42cc85950eea561caa7902703320094044812d13812ba62e582230fee102486e85b30b965a147f482230fee29dc38985170c0e2fcc5fc8bd72752114c3a78943128a491c46b907102ee4a9cb098ae909fe1c541ac53b58b9629dc11187f701825c3a9d4cbd717e616b4ab951eb878a4ea2060c6070c3a154c8f580c0a7531b24af452d98e722ba2958cf392d0d422e1de8419116222cc827890f287a542ca994f518c0e16ccbd188631ea115e61fe908b1cce15e4209523d87f60e9cb64850696a348f45a850b38b62080cabf83fd0e825d7c859515191621744bf2512b89fa47fa2e5c5cb048a44ac8a8512d87fa0ec4aa18f552d8a15e60bb88b30af2584c487912ca25744ac2e58245223e5cbc604512b8b9609148959151a23e301a895c5cb048a482c88f912b018a25764ae8be0818b181c8b887410342447c4f6914b0b5a03145f9514b874e600a895d11f0b9609145eb912b2b4e2f82895d11f0b96091489585ad17e62f5c4c4874f02ee491c587c8b1161d44ae88f85cb048a2f5c3a78249153e0e9c30286072c5e45449e0894517c21ba48279071248e452c0bb85d12c262ba49c9821f0eea1ce482d8bf7019244ac31a92d8818b4f940625033acb23c92062c4090c0e5b340d087b522e21d7c3b381750f4e16cc65e8d29091a022c7d98ff3018932f64f984092c8a19942cc82e903f60dcc1f249898c0e5b34905861d2c262ba4b0c87750e7257949ee45cb8b96262465e8b4d169e4ed45904cbd8b9626241de90331a6643a465e503394425cac65f49898b9626245a68d1d92ba2c824c4c5cb131228ae65e8a218c0e16cc68249898b96262430385b30c0a2884bd188b310ae256cb8e8ca701aa28aa510c5b1077a172c4c481330496181c2d98d1d246206e4bd1903511665c742098a21143a32841f887a500ea449431a9033109a5bb43a08f97195a54742298521275134763098c631412283444e4989abb6172c4c485cb25623474b0b89ef13d62272aedca89048e546688f8afa9313091c5608ae3131a262444e52b1980e585c65e4d1da23e2f82682d7232dd52576a8c97f48b975c7cb3f895d169a) (q (ReplayFast.packedGroup 6 0x30411b839509fe11742d986070af22fe45fb8be10c06035428e93351626215c42c8741112e2354b2184270ade05dc49b4579826616cc30385530c3a387c12287f30e26345468f85170a0f035458987b72562372227fcf6509923fa21cac45d018208dc2d9839509fe141c5fb8be10c06035499a904f11620fcc7aa45078182117411b86071c3e070c12287f32b0e32fcb16924489ff50e4b4284c98fe609146044395818204cc1ca82370992151c60487f30cb1132612285470e250e560608011046e181c2648e1f072a1fcc68f44c98b66181c60489ed0fe61e6c7d78ff10eb634a43f487771ea61f221cac3b108ba08dc06085b30c0e387c12287f30e2632fc5108517040a0fccb8e880d08a622bc45985c30b9a226c45288d7121e1e145c084ff23421a4c1ca44218b6610840088a5d18a21eeca1c445da23e03042648607046e46bc2bc845d221e2f5c54f8bf70a0e197c9644507818211744f88506899321340608237221e1324bd8973d1575132622e80c1046e443c2d986070e521f0c264484d826615e422e80c1046e443c3d685b30c0e0e9c42684c907f648f417687c3040644b479e88df20fe4a3c5048a0d18ee31e4846890f119e1e442d680d52cf21e0a3e1c3fb17ae1f0c8ea839e909b030411b910f0e525cf45078a0b2ed91ca6060845d13da27c4bb6457981821e8411b857927ca433429d8f65033247343dd96b12ee217aca7645078a0e30222bcc3a7018208dca38845d0f5a1ca4426923d0af22a7a426c72907f60e9c060845d046e443ca4187410f8641fc83c47c397ae2fcc7aa85ad2f491ca61d380c10b66117411b910f09921fcca1c80112092141e4f6976c8993322cb9e8c0888bb437411b443ba5965ea211bc50708760304b0082368877141c06082372d8605dc22e843b0e522aba21dc45d0a0e0ef411b80c12d86068c0bb95e72e0a29e468a8603087632fc85c904f116213245728247273a044a264c507018208dcb61817708ba5c1468a8603087632fc85c885911aa08141de88cd00de215c30385b30eca431421380752c86288468f8535099241ca21dd6c30346181c2d98765218a154c30e87a11ec6084421d445d8a0e0ef411b80c10f86117465f884d17864114604484d818208dc3e18765219a341c28385b1077a181c2d990c5084e5b0c0bb87ad15ca01d40e88849109a413c7cb943d04321c240648a57222e145c81c8d1e88bb030411b87c30a0e1174574443b9fb24c1c7b6843a8a0f0e9c06082372d8605dc2838afb0e525a845a747298f865a5a283c9a7046e0304b6181a30c0e16cc3b290c52bce5c145a785072cc62f0c123930702263d8c1f892411641141e1d38a890e522cec30180c1046e5c145a787ad21d2141c5904729818208dcb828b4f08ba16febff8b2088bb0844b6342378182181c11b845d14aa1fcc2df8b1117ae322c1de90b288bb1ca41de85bf0182579c5058a4b08ba16fc63c86030c0e08dcb318abb01821eb45788c8b0a0f5ca428341d583720752394cb110b7f030430382370b7e29543f9845d1336060c39445bf88ba16fc52188692e4a2a0a434ca430b7e060c1d88939078e098c4348bfd14392a0e68a8cbf0c0645748278b0e948716fc30382372cc6030422e8af12e4a060c2d88d1515ca03545be82188b7f181c11b966308ba0304af389a70b7e5b3c55045bf951203043d6860715e22a045a742378b7e08dc1de80c10b66181c5218bd72166322c3f991130c6e058c1254a438b7e08dc1de845d2fe20304af38a4314975b3c5414a438b7e117411b86df18ee31e45218a4b1576423406a8d7c95e31fcc99745bf95e208dc0c1845d0b7e1ca6b928aae8b7f1ca411b80c10b66181c3f986370a7216fc060845d2fe2579cbb64aaf8b620ef46048d1504064d22394caf1046e117406085b31486292c1259113155e1ca4abb8bf720d22fca578c23715e24dec36f85be95e308dc22e97f112725c9439449398182579cb67472983060ef468a8b7f15c908de58882370e521f3c4cd4729846e1174bf880c12bce2bec5a7976d27162c8211bcb11046e1ca4123977723862c82394c0c10b66091c8898b4e846f1174bf880c12bce16cc303855315e21fcc3cd91130c6e3ebc2a390f30eb61ca43f487ed0b2a44bc118823712712bc65a780c10f5a2a245508a81ae5248f222ec3a70b66030422e969915022bc464590b317ad2bc6540845d2e4a16cc060969915d33d446044aaf953e44b45724a818b66030422e969915022bd42bc8b14950316cc060969913372bec8968b4e88bb11745e1899b07620ef4540499b9786117455d80c113360f1c3f9845d17862a24af381831c4a21a4b49499b88ba2f0c55d845d17862a245e1845d2e4a2b9222ec0c12bce16cc30385530c3a04cc4cd8fe91eca14ec8c193e5219a10d41259207065221a43ad87bb09de4f7c258924f0cca11749be849a9507322c8748c629443341c8748ca0933704cc1d383c71336092c38985172add266e1d39181133516fe0dc85b11f0e211c44d8f4b195a16fc650499b874e0f1c5108a830182579c550879b1fe257545888ed7081a552477b825d04c231f44cd4a838b66181c31b80c10f5a154ca94979b09ae377c2c04a21874e2a0c06087f315422884874972518c5288606087f315062a845578a2118c92abe54180c10fe6) (ReplayFast.packedGroup 6 0x27bc4f587ad046907460a08083036607445f983a7153e0e545eb8175000e03042bf85ff13da27c43d0860b0f5a14ec91e85a31f321c243a08781128a3e142af842709de13cc25980f32dbd07460a08083153e001c3d6923d018206cc2bf814101062a7c1d3820917ee10a429380d5072a2f5c2ff85a307f607444748bcb26c6157c1e095f4841303042bf85a30282020c1ca8bd7000e1eb491e84690f423e6438487410ec61e04941894b17f23e5c240832d179506ce060857f0282020c57d920d028106260bb9594810706241049471000e29b49bd860b2cc606cc060857f048a16ec31c825f0106328467e8cfb040a1e54917952c84bf0e741dd92c10ad602644fb408383120824a38800714da4dec3059663036603042bf85a3048a16ec31c851708360cc49e183f10402083404187952a5a471c4b38c270d6e54146144083943a32b46538c1519a6020a104c1b3074e08248748ac08413062400383a7036603042bf82450f5a43a41048ca11436287c7f48ca7247a08d6176825e841306cc06080070afe168c3d690e907f648f40e8832d1829074635b8fa0836743740c4c1b30b7e1b7c0c481b3818248342bf41898f9e06240d983a714b106ce060857f072a26a44d280ca83132a2400387ad15010506003860b02820624b70857928e2001c12494f91a2a03042bf8395049253e4536860b0b7618e429c85172dc246bc1cf8a791a0e347c4ea96dd08a630bcaca86b7120d06260d98189018215fcbf58afa836706240d980070fe603042bf8be115f62d0c87341b3981206260038141031227440608fad0afd06260a08247000e42b465f86df02830504060857f0b46001c530914a82832b940c48141036632fa0dbd425299a58f20d9c1b3040a001c2dd860b1812091431c8517074e5c74ab788b111660f04827890f185e4e4c8d08d150a76341a0d9c007072a10820c4c0c10afe05047d68cbe8283001c1ca87a1028206243f984090fda1cb4008842122b6349a0c4c14121ba30220a0c00702825a9c88c824a8283050422e81890b4642ec5464189800e1eb493f8b4e8283001cb948c08800f447c0a08007180d032e1d390e907f617fc2d189492e5a399c45788b1116617443c98791031205f444d9085209e243c3ea821f0f021e0c34980cb0ea248a432481bf2a6d001e1d380c1000e05040d990dd0f9e07442ff81b7041208d212fc0d507f617fc2d196491f42105c3a288af1162421482788d121021f542e885cd0f9a476c8ac4235800e05040d987cf0f0a2b8a104d0e91952252412f972c83a35ffc65a41b38282001c060857f0366483457e41b3828206cc36f80c10afe001c906824726f603042bf80070f9e2d0459182050f2a54b44b395052d222cf20d9c3a7018215fc0a0800703661f3c9068b50836703042bf8007241a05040038a8b247a502cb964141ae5e001e88f80070282074460389850f09001e88f81b3028211745f18007041206cc0a0845d26f6091c206811f0f3208f411f953f0bda06c42cc85410fe21c545a68185077a5fa46514007836605040038ac308b908260d98141198211720d9d11f028206cc86e8c068367447c0d9814108ba153c0e886df21fa2bf41d38bfb0372487430b905d108e205c213836d129e1144229957117ea1ab42dc8541093507460a0800715c506ce3fb8141000e11745738c0b048e5ba49ca82348283447c22e8007036605043a685ff0b460744a388985074e1bacb178a53128a413c83887b10ba217fc5fb84c7043d07461ca8a9f0e9a168c20691bd13325094095968b0b76091490a85dd0c7217ac00893c5284a070c4be8ab309920e9c3758209033a26bc52986e92b2a151c213814309ed05060d9845d2ff2001c0608a8915f6103412386df023e1e64a9f8541028106ce22e80070366074428387852ce62f923c2d3c30fee1774b70450783a21b7c60441d1954643741d3884f158906ce22e97f9000e2a343c286df0f8505061d38a53109e2c62003d11f08ba06cc0e88507180e0e540038c8914ea0502003c0072fd62d32003cb231446001a283cc07237a0e9c20c88b321de489c5a641d18a0e11720dbc6090fee387a0d9c45d0a0e34ca003c3bd030a17fc2d1918f083206cc0db88b111664e7c8278f8521de47743a882190f16074423b80068f875fe4b398b248f0b2bfcbfc8c0a8a0f168c3a6914a8a0332bc70f445d818215fa1cac3b101824e842bf4237878e5852060c501072a11740608237221e5ffc6314501a23e0e540608237221e10861cf919517ad0e7e3f98c8a872b0e54896839f0c0e08dc8d78421072a1174b4444c992fe25f42804421872a117411b80c12c9e0e7c09985b30c0e154c30e8be11c3e09143898fe92a8a145c653850719590e7e21083952c9e117411b860717c2070c122839f2b0e5c2a210c3952c9e1f3c30c83b108ba08dc06085b30c0e1d9c2108be1144228740e182450b5a5a1465684530a020fc483d8f551cce1724459817711e6243c2644395ae7a0e5232fd71d115e22cc44d890f09fd0e561ca80c1046e181c32f85792dc22a7a32fc395046e03042d986071c3e09143f987130cbe29ec53c856b018208dc887872986620f1232fcae5153e1fcc70f44ff87620fccb138f4902ee132693b967a872b08dc0608607072a13fc7c784c92c9915e63f98c0889ff))) (q (ReplayFast.packedGroup 6 0xef499881b9269a5c741f98177115e22cc77d889b121e43bc3a083970736501c5e89269066e0a9430986b704ea0e2235bc0c1000e27d444e8c2c8c2703040038c85140a2272282c0c12e1a001c6988a6f14e22272240c0c106871d043b285050afd07c60f884810f3603041de81cb0372298c30989352f5e412c9a39351120605dc3a0857f0686183c1f897a30b121adc6318f99245a0cb41e446b7ae523d8c8ad8bd70e0a591a309c0c114c607c42408007196e1e6c00382e108125ca49f683eb22b627a42f58235230a032a240c1f101820ef48bc84808ba703040e583bd03724d442bf904b0e8224d448180070ffe174c3f585890b32212cbd145d38182072c00385db0bda108487f44818182298c0038481196d1596206856521fe162c2cc85d3219d15962ee85ed2b8a433a240c0c1077a072c00392f72ab6093460185890c265fe45ea857f2d3a2f0472683732981108606083bd0b1606c469590ce846b001c06081cb046907c621080c1077a072c00381b9090224d4825934726a228b447f89030e8215fc7d883430c1e0fc4bd181f10b1649f4a8490fe89030304003848119765c941fd920d18c20d0c2bf896921021e1c3fe91228903030453180072e523014b92920d17aa5abc2bf44218182001c3fc81cb065e4aca065c9f30f420b847a780ca88371d043a691710afd1046127939a83e354247b740c184be03020a0d18513e618447a98f632c561eacb2a40cba2ee3d8a060c00701820e9c8248c008183050485e814101820e9c0f883a707f6032c003907b0ba2170c5c08ade8197032c1d381f1800e43a45e68cb681970e9c0f8841106a6001c1fd90e920f62afc50b8a190f12032c65c910f1961104600383fb074e2ae4874841320f6399c63088b1116617443c4817725264e84827890f19624e4c2db860f219e15bc6528741086a10843c041f187f60e9c83d87871eda106a0d9c7411f31050612f80c10d6e05044c2800715bd050606081410d6e06cc0f8910f0afe17fc24080d3000e0e9c65b820507e61042240c48103e3034c2068999130a0bb400386eb0e3e15941d381f08acb0f041d385648e3f266400881c302ea1e9caad916924c51bae4c2865e83e3034c0038419116207c4827827b26b64efa2b2c1a10b6e2664008840d130a070c3118ddd03f644f49ac84c9007a58e20d9c0c102821adc11680d3130a0bb43118007074e159432f81b30dd615fc2ff957d17ba3182375c55b0b6e183ca6284c91b9237746e981ed03ce0b3c15b8d7f219e370c6f38dd7005a57544928ddb10f20d6c41f41b3800e0bb40698565036615fcabe8c828cbf0bb419a4565845a10344c286230ffe1fac2c48def09924e1c98144ffa786083408f8243038642244ea85250b0e4c8a240c2112f0a101c5de447d8422511222ec7f91de5050612f81408367101c10887a725d227cc98280112f0a188c2a985b70c1e58740d993170bde1d6c7c8846e882b0674af941b3a60a0044bc285b70c1e587486741418dd6197c0608985000e2b7c060814103661e6c20a42e385c6595220ac415000e22c48278cb7040a4e4c459890f221e15fc2d180072c5e106c3a08f991a1d06ce0d98415ae3a1d2a0d9c0c1028210344cc8985115e22c445988a5209e41c448781f1074e06cc1e0800707e61ffc77b41b3800e06cc2b28d2c836708149c983530182001c0d984151a4506ce1f98205272606ca20acc2d08ba34420f8c8b31196243c00381c3195632e41d3935f196206840f88c13122a236c0378c9f0b5a1484229878108fa1d042138c3683e322d441c88b3121e22c482780072342327c9f28ca509021c7c9c94141800e0e9c2068141186230e4bf6847b07e63b9472a8c4d18ae07c420a4141800e0504b8e8cb68283001c45788b3113605043a582050f0a243c30785b7000e13fc64147858afe4e3c641474b800e32da0a0c007065a0e9c1e281408cbf1bac0038cbb18aa197c1978ae08cbf001c1028c5501825c7445888b3209e243c9c98d150cbe1d2c7d187090b4658bc3a087fd0f891d2e06080070cbe0814b8e88b1209e4e4c83888af114a0fcc1d381b31a61197e102971d1162413c9c98d1520e2001c1cf938f1a62349430885b70cbd1bae00386b71466314a35bc0071a5d16fe36980570af31a64148887f0e3515ae01c88108a73023cb5c45078ffe59d2264c0fb0c1a4cf2240cabf1956461c652445d8b6e06849f290d11a061d0496644218b5a327a20dc00718a506ce10286050f1e213c0d944158c1e197a1cfc60522990e563ff8f0a818303040038b4b22f60cc458242098c1e4fba060c209217a001c0608b07150e034c1d390e30b861052104c2092a31097e49a890b117259da104c0c1041217e449a8901209e097c5848a8904f62c8212fc00704a62e34aa58599020204bc7b080c1148d08d612682e483a3362c71f829d1c6d030688f820903a20304b948afa8413001c5a541d1926a242c45c971d164106ce8fa935b24421ecc018874b155105063ff8ef281830cbc003808384a62412003d11f0282020c00397ff17c1001e0d985bb0282020c003860b072a03042bf8bd70b4607448d7947104922fcc5fb86390852145c29c8bf908a60e9c104955307825f84773420997e62f2c3649539234107460038141010603042bf87ad153e0e9c0e88bf7247a) (q (ReplayFast.packedGroup 6 0xece1e58eec81b304cc0c183b30afe1e1c2e980d887970cc41e547878306055c70940d985da4f6c3c3958d01b2036c90c9741284e0c3c7138e2b1b12386423b941700ae0a94a3a43b385da5c543da83b32412055c38941b1822a07c414081b10396060c38f46b79bba3a041778ebe836306c435b45d38f764eba0d8c18303960bb4b8a81b1076607242e9461d9cba502471c41c98b66154c305861d0f721eecb2d951d17fe05b444681c88ba70bb40e5971503620f1c1db8ddd1d020bd477643b3ac261eec3c3434b85da5c5474b90050f6a0d2c6f7959301f50d2e06980db05ea44d455b428186961fdc0f881cb022a001c63783b30f3a06a41408c6c8767072c1768007156a1e640698e311bde061407d8c6d0c12174a1a5c11503e2072c3fb81831c621eac003834b19e1099e1768c1f04ce0ecc74b89e51de51eae0d487990f3b40140b182228f330bb419480072502184c6f7471f85da001c566825301a6384c38f8dc88f0f385c71682f51b851e160038c708e97596cad1471f86524a0235bd79f0afd184e0698ace846b16dc90c940d2f9d07c60f882348ba716ccb5e41f1843204540f885d32f6212022e9c007159e080c83f821f10a629922bbce9106aa3b7a2b2c16f2841141667a86f119ad07c60f884808853332c2148cd688bb001c06980db15910ffe7498deb05de3b3a0f8c00717da43740f841c99fb21c3a0d8c5b30c1618749ac84c90f6e2ffa08ac1b10392045422e83ff040630c4876858088bb315461a8d3f0b0104560d881c9022a001c63883ff8306117208ac1c90362001c679800718ea0ffc64e83a10306072c2d881152b764e8c30385b30e820fc49f893aa88e316dc96c90ce88bb080c10f907f10a6464a0e4c1c9046b001c67741c98362072411a421f880a4a3a0e4c7ad0b02001c638821908ba08640e4848108e2086420285bb2222080c83f928f10a6170c8c9821f02ee0b8406485710f6a1eecb1b447189020864282847108bb11742bf45058492134e0038ace88e307242388203000e5afc66b44718f42001c3848a5d29061d042698a3b08e2332a269c5ad20fe4d52240c007166111c6b58819927c908d611a81b088bb080c8d542358432001c8f98cf4836308d40d8442188422a9403c8ac6884301d40398c16872b001c64c4281830a38c20d8c28103610d2e8a08cf286770b948824281800e31c41408007228233d2172d7a312d10a060038c7519f20e840c1874f26c9096e3ce834a836306c411ac25b000e30f45f5800718de33ccb94823484b7096c12fc00717d9096e3d685812e5207c60f88219800e33da0d8c1b10432001c6378cf3046b470c64b42198362001c6788c6f146a2fac5978a3719e62f3498297850e9e03044ab8acd19be04048e98ce70aee16b44aa961d1992235c9f2964119a906c610c81b1046a001cb198c730fee4c0a11ac0070469086610c800721ba2fb210cc00715f21b7c2038211150a001c5998605166a2c344ab80c10e9e16b45969041164e181c9fb895f07d2216c2f487a9163a05dc10c8607000e032406a8b290a764dba11acbdb17e2470c5e941f1800e31c40e4c007238632620d8c007162e2c348e18b34822b001c63a8ced01830e8c9d04007a23e097c0038c01046a06c40e481f1126a240c877890f11fe235c2408615022a03040e580071ef65ebcab8922724d205dc2bf8fe50aca1c5439696a5194232b423894050e1507260f88115039107c60d881150f5a0d4c06083bd03721d2cbf583f310ee5c720d8c11501820ef40d8908707e2174c08a81b1039303047bd8a2d197d06c60d8840d000e0e541f98cb6836303040038505168a32ea08ac0c1077a072c0038b8d036207c408a9351090215fc3078420822b101c0f887a104220fa41a383eb25d203040e58007171a071c0e485990b2206c42c583bd04b64f1c08a899f2c8a15fc0088763224241740848141102e109c14093cd129e1efc34886ad24dd096e3d092e9079a03042d8800711ba0fec539943f217615fa0f8c0c10396001c5c685990362162c1de955b04b624d49a88901120615fc0f88a2d2f4634cc3068bad1a2907c60f880c1145a316212dc0070182072c5c685992ab60f3446e800707f634ba11ac23504b60cec1728bd686770cec26980c0867703041de81cb000e04545c694590afd096e11a825b01820ef484383fb2b51096e11a80c104b60b945168bd885cb0304585823484b724d4481890f01820ef40e58007171a06c41e393512a6615fc3a084210c1e117211ac0c1077a072c00386130d6e08d45ea8c61081a0f1cb3842358182060c35b8613077a072c00383c705ca08d47108253081a42fc099811f0dd63b546ff8e4f034a096c6d28027008a013402a8ddd1dce02b420e810b10620cec40346b78c26030400386b7190e5c3463046b781824cc406080072e4a32ea309c613000e320c0038c010182060c0e58007171a06c45ab88491f0a46242bf8115822a260a309c3cd0182001c3098b45190d184e06081830c260ef4003979f0afe183c35b972518091ade0e58b8d0b1606c40e393ad27dd184e06083bd0396001c1e3845c83e307c47bd86b70c251bae0e3820d21fd184e30981f08d6f1eb40f880c10b620ef499881b92fd65c741f98efb115e22cc44d890f21de0e5c1cd8bd114be49a2309c0c10b62) (ReplayFast.packedGroup 6 0x127a284c78700d618942848f2512ba21ac439888f10522044708898906263cb4a4d8ed28a131e1c03586250cfa5404769850901ba209c437947f053a40a475c4509826604d42a48e110a122132458c13b09865202415ce971b7200d426388c305ea27e4463829d10563ae4408889d8632384244bc14b01492206239842e90ff1a7416591ec90ef1b44769486995aa2b623d5c4730f5521761908e109097039c7e394b0907f05842a647ab898619b4a404787815e02b442545818c4a153478e813b098a2b62224c68725510fd623c84751e4a5ee478a42d782ba398a0a4c4c509863cacbdf8f1480d701ac5df40ed898a2eba035c2d707ea01ac0ae81610292054c11193970c7e3c746f7858b0f56549c9708b5c80d70b5c03596e50c160cbc3c3406b85ae0fd403587870f5a182c3d087c70b025b843e486852a023b4c0768e9705de37bc0ab815b0c7903b684f8db90fa63f3c9c286c31de638c479281cf2da62bb2035cdb905ae0fd41e682ed107e37bc0ab815b028a03b417d830904463c7470884491da63cac78a80b10efe2204035483f85ae0ccc6dc883f10b3058c731483f85ae5f6c41f8ba315de01e45b6484ba5da3842406c4c5098e3c743eac48d1e291cee183958a85af0b5c5df44879c220b6618c8eb885af0fd41e682d70f0e03ec3d6860b0f421f1c6f785810f921a14a808ed305de3a5c19a82991faa1f541f242d787ea0f3417682d905fa0c241838ed31bde3a5c12c80af00661cec6dc84870bb61774305860727da0fb4ae19287062e0c7478a8eb91c22107433d82d700b22214403886f02ce09cc1a9834c890f1cec6dc84870b720b641848def060e3a5c01982fd1da602bc19682ed07ea0f349b08637091a125c16b8f151e4a221433d886f28f209cc15483531de607b41e1473b85b20c1c74b83091bde0bf476983f50e764fb418f831710951cee24385b905b20c246f783071d2e00cc17e8ed3015e0bb41fa83cd0c6e0b5c442888710de20a44ae88111e4a384424583191e2a3ae414e826e890f0b641848def060e3a5c01982fd1da602bc19682ed07ea0f3439d8487101a2dca426c31910973cb48368eb8901b36e474b958b053a19f48858eb88e770c1c74b82fd1da60bb430593ed2bba0c5c75c831f063a3cb470886d30d3242947f7829f1e49121e054948503da07947798e311ce60d84b2e82d71e2a510444242d9865a0bb41fa83cd1e56212c769884d08d220346dc8859060a3a5c24393ed063e0c5c16c8f2d1d72221402b829d2d19121e1fa832d10962134234880d1b7221641828e970b723b4c79582ed079a35dc6bd863705b2221443789b72b160a742438eb9062e0c6c351897b07ca3d9c2cd873b283921667698f2b05da0f346f7830d015e00a40358885110e3f0c41488c310223c5470892c31fb6181ca95831d07ca3f5cb6c480d88d23b4c79582ed07ea0f3442c9411060a00f47088e9701ee02c43bc806b110a21bc42d93612dfa4fb42468497062e3c54792880d1d71216e0f681e51de638c41b0892090b33b4c79582ed1bde0c34057806b110a3f0c4618f15258651dc802484d90963b4c795832d05da0fd41e6884d1bde0c148338e971b7200b416c888510de2784363958a909b3b4c79582ed019202bc186806b1f9e221c78a8829098e30ca425c2e107e920fe80287ab1e3920e67958ed30da20a6417682d105860ae4792830d1d72504434b8fef1c212046056813501b9203614f826e8fab0c7418f8317062238447968eb91da61b4ca4b80b126fd1f3616182c50f651eae26284c30f551f0e1898e1087eb0fd45df8e63048a2e445cf8af307e63c2c206970d178d1ed61c98ee28c8b17742ed840d0c891eceb698f248c8b4a8c3f54501838614022bdc299059e0b3416082b71e4a36e474b8eb90cde51fc9eb925c88ab2a14593807716050fde18d8eb887eb0fd43e183f687eb0fd422a879b1af6182cbee94a10f921a14322857b16c919163d2826304c225044dd457b87e22e7c80e8b90895b06f469c4455971e2d8c8648b9c87eb0fd45b243f796b62da45ac83f70f690fd63d98bbf2f621f0c3e7878705da35d46bc8b9f17222a6c5d78bc504160fd43c7857b0c022ecc3968f2d0c8a4af422a892f10c21b4c44888f5095a0b6a3e1cb9f172a1ed62078f0a8f0f1c443c38f2a8f672d945cf8af30f63585c5c847ab9e56597478a479d85763ae23ccd4a32b062fb23c3cb790e3f2ebc3788bc48ba70c6cba844d5aa3a137438943cb8c9e1974386432987562f22133c5ff2bbe23b4473885d12b608842e8934e822b16ec08a41f1992a1d3464d41158386478a06cc00703e2072c06c8267022a0ca40d4879d18dd0d2e176950d1e56545cb884329822a099c06c81f11c620614194879d19050ca60038c6c822b099c06c81f103960454176834b06524a046f780d315750d2e7188185000e31bc1a58c6c8767055c7314267822a03640f881cb030638c40d4828107661e74003833104cd0ece0e581831c6206a419482ed25021c7c6f7860f1aee0bb411190050b665c5474b82f505de3cac769965b2a02578c26a81c9aa52092a06cc0d90f0906c64288e5c81b304540f8828103621ff40e582ed01b206a40e481cb03520ecc0ab815b0e250ece1d981cb076e0f2c6ee43b3839606a41769715076e0ecc17a83cb1d01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa405695ad256a037a05dd6d3282e1aeca4c406b817603b447480bb01da124c6f787871d2e160478e814900d6037479286ed05de3b4c1898e11026e237478a8687256e3cb47c984fd05ae2a62376c06b16f103762c08f1d029211a474b80bb01da124c6f787870cfa39e4a808f151da60bbc376406b8b023c740a484691d2e02ec07684931bde00cc3c3806b05da0bf406e8ed3104e208c437890d0dda3c5473c8f250cde51e414f8eb906363cb438ed4af11391bb633d84c31169052605d80ed092637bc0a48bae8b0303b40b08a9b01763a5c2c0871101da01ac312883f091a3c542498def0dda0bbc06b8ed32a021a148c18f2f1a1a398c2ae8e31007e07949c6944b1b011bb65bc858181da01ac31280bb107e123478a841d12723c9433781610a9213ec2348517092637bc01982550f0e0bb417e8ed3119a3cb434986d311aa38448128885111221bc7e18911115a31ec2188c3b0e924ca43c8895111fe0d6c39a449386125eea0f9c1ed04a503b605d8db901da0c1c2848def09263c7409d81f308d2213478a8fbf058a0abc79290751d71124e05d80ed0d120c1cae5870f0db2160442c84928b034b0c8919218892702ec076830700d61894249909f1f1a4ae42de806b0c4a4aca284c689060e4adc7968d9f008e299c1fa8ed3205a0a641578f1d0da638448958eb881db36e405d806b1d2e142478e80ed1bde1e1c3768f250b0211a44258f150cf622c2376cdb90a123c740768def027602ec3c38e970f56121c78a8687120d160633e910b2a0221a475c8ed320da3cb48608333214d03b62848f1d1b723a5c01680bb061203ec09981451c22015407684690b023c94ac5849f00fe0124343881901fa4adc48680b91e5a52bc76945819c223c7405d90c11e5a3e4c27e8bb281db03b4284cdb91d2e00b405d83f51bde124c234884b1e2a19ec28482ed05de241c8088ed30d0a19f41898f2f1e4a562c70895ad103621b4b7896f506a64ddc6ea8e30892701ac31288590a99121e01694a712b90fd60ad830901f507ce7e78f15098611d45d140ed9e3a36e41fa8ba681cf053473140bb9e5602ec6f780ed017637bc795806b0c4a039c0b089391e4a19a40f98e9705860104a3b8f15006a131c4e28b6d05b211a447382ed05e65444769868d061e3cbc3e28eb917621a5c376874311f10b6605480a500c23ae4151895483e701ac31280e712723c9405d8def1e560bd40f98469101a12344738f1483e7189441f40e790b2039c05d8def1b7200a4795848708d207cc708813512ea2a5c2638f1509163c9416c8299055a3efc7ed8ef305da0be41bd836f10223b4c7188ee3104605a4b6b42d98cd204d40148a91055e4edc75c41f39b7207cc7928493054a0b62249c48708d23cac0f98f250cd201ac31289891e5a526448c890d0d261b342a484fb0e39121e03586250a9907ce0738db9017637bc795806b1aee35ec16283190b023ae424584931e2a131c54b8b6d00e60a847318aef1de6078466840e7817637bc6dc8f2b00d6039c42c858081cf02ec6f78f2b08d2039c4158f1481db03b478e40bb9e5601ac05d815b028a054c78e8e111b7207cc6cf830514d23b4c792866908f25f5475c82af1f7e3c5424f84c1174507ce6dc8e97090e0bb41788ed301720c5407e8f2d0092264c78a40bb9e5601ac31280fb05f60c147698e970d02504401e883901ee419c05d81f31e3a24744988f25053e0fdc3bc49319e3a01ac73c84891e2a143c2608ba90a462a5a48eca910a522db20f9c1f312891a0607d83051d2e0bec76982ed0c4a36e42438f1d10ee26dc435888f0d0203ec17683051d2e26dc435888f1fba0bec76989891e5a001416c47798cde3c747088f2d09fa1b4c7ad8931123a252c14c82a90ef2255670e8ef292971a4c8ff86b91d7211a415c8e94929344ac70841f38532054c01e8d771af624e479282a9053e3bcc75c81e303e5251601e81532b923b4c178867512723c9441f8469091a3c54466826f1e5a21d447e94989273125c41f449583c6029424a9610926f00f40aa94be90d321a42949114925f26fc56c4921853a0c3c75c48779d2e36e46bb8d7b0532562c14e8eb90a92153418c86a32dee25ec22d859b1356507418d8317255d1a06a4f8e10890f3a5c6dc892f1e2a121c14c958b053a1a04a5e8eb8890f012433a8db9005a26dc4398875103e205447e8877090e1a04792847912ee1ae475c86931241121e6dc92a908d201fc02a8057090d21de09985292b9221dc37b492f9d2e19d46dc847509821dfc4fc88c5053a24a475c94b112430c6c79640dd81ba14a4072484b9d2e37bc6dc80290d0e11a4483884b02763c74284848b0cde3c92483ce9705de5404769484b9bde1e1c74b802901ba209c411881d111e212c708831922a63ae2425d5011da63a5c6f795ad204a0a7442548ed815e1b4471886f700623f22425c3f71e59039e74b82f51b7200a4234806b0c4a039c78e848b1e4a562c4ae887310522044708898928f63cb2073ce9705ea19d46dc80290276131442580e71e5a209c4378d950532562c340887a91d31a24183951091cf230c46289290ce601ac31288b5138202b479689891c21237609b87aa91ab235414f82d891ab1b4c80b826e919b262418d8e111d720a7cbb9886b04dd22d601a8fc5085d213618384272f86) (ReplayFast.packedGroup 6 0xa8406e40e3817601ac74b80e306063c9435d8eb902fe38441898ed305de37bc27284eb0e3a3c7478a88c508e6247c92e417f9d2e0c0c79286bb1d720a7c337825501763cb403584bb00b2525c43c8825117e1c746f7878700660d2c06f8fb7026e0d4c78e8e6309ba3c5420e8433100a156c0b3817f1c6200fc0d5471d8cde12ec27284eb1e3a3c5401d88808d773cb41818f251d2e19bc07180bb00d612ec1878ed305de37bc27284eb1e3a3c5401d8473085e22f4486871c86973c9403584bb1b72562c09a80dd08f25b4c26e8f1c8607038c74b834b01763cb403584bb0d763ae41818ed305de37bc27284eb1e3a3c5439a8db905a2538a39ac67b00760a7402b84752b225252181c06b01763a5c1a580e30d763ae479684bb0dba0c4c8638e1100b20c0c6f7878700660f7406f8827104620244169497021a0a7427e8db92a623c721eec135026e36e439a8f1c860701ac30880bb1d7235dc6bd84db06060f743d08f0b201a0f843da46bb8cfa3cb425d831922163844234830f1da60bbc0588def09ca13ac78e8f1509fa00ec33d842f117a20b432594b71b71192e02a81390219038e74b80bb00d612ec3258f250cde203476980e31d720a7c35d8def10724e24a3c46bb8976139427586bb1e39038e05d879d1b723cb4369834b00d612ec07184e5063200f40a9877901e91e7603584bb12ba21cc41488c51072505c3ce480d9d2e192c792866f01763cb403583131c220c3c75c829f292e21e4436826f28f21e7678a84eb1bdd192e74b834b01763cb403584bb0c963b4c369879d0532203475c829d1b72538c071cdef0f0e038a406c0bb0cfa3cb403584bb0632442c7088469204a22144438fc3105220e46f784eb1e2a00ec33d842e8f3b3b4c7968c0d05a20aec6dc8eb920da52946f7887909d621b41378f148c9702ec74b834b1e5a01ac25d83131c22192c18782d11d72303402c97512df637bc3c3803301ca209c411882d0dda3c5426e8f1d09fa04dc08646ed9f8621bc12a841d0cf610cc40382730ab6059c0bf835324a238c2325ce9706960c4c7088f2d1b7200b43258def1022209c4048921181a525c3ce464b81760c4c708805500d61394275830f1e3a3c5475c813908ea3b821a5c0bb1e5a01ac25d82ed06120bf46f78ed30f0e1b4c071d4ad107102ee796806b09763cac36680e305da02ec1a58ed304b20bcc1788def1d2e29a4b0282c3284e54447928f2f1f7e192c33386931e2a107437694b50e863ae2376cf15083a3cac7968f251e5e12eca5a8eb90dda0164bb58e1086970bb479586cd09760d2c16194d3284e54441878fbf1e4a199c3468eb91e2a1a4c1898f2f04ae107470880590dda1d0e1518ef313ca0dbc4068e308ddb095c34986cd292a21e448988f70e861bca1a5cf2b1d2e0bd4b7d8dee8177038c1768f2d1e561b3403584bb1b720d2c3768ed304b20bcc6f7804714d23c94334869310963c54b6980bb005e23e414c82ad2b9a0a0c7798f2f06de1ccc771484b94d23c947df84df055e3c7475c874988f2172a376cdb91e561b3403584bb061e3ae43768f250cd20a9405d87491bde00a41898e11026a02b42c046ed861e3ae402b825700d612ec5348683058a440c6f782871f7e00a40258f151c6210741898e11026a02b406f882710123f0c40394971fce05a41508f2f1dc60dcc779434b9b72038c7968f2b0d9a01ac25d8e970cea0bd41788def1da61bb475c829d06963c9405d874989be0c4c4a48f1c86973cb434c829d1e56038c1788ed305ea37bc01686750d9a01ac1898e111f6e525c43c834b1e2a137c8958f1c869722fc1a98f2b05ea37bc33a82550d9a12ec20e8993086623dc78e855b0e921cc42718f2f0696426241fc0b9059e3bcc1b08e3106624a02376cf2b01c63a5c178830f1da502ee6dc80bb1e29038e7968f2b00d612ec0718f251382248c493888f1f861bb441f8db910963ae44268ed3204a526c70880af1bde0c14bb5484d8586310417c868d0d1e30347978f1505463f9c77989e51c61212e1878ed3204a227241fc6ed1e5a01ac25d89c1125220a44938fc312463f74a0b8f15107e249475c483f80d612ec157830f1f7e3b4c1828def015e00a407246ed9e5a01ac25d89c11246223c7ee8e970dda3b4c8128e1106323ae414f8004907300cc80046ed80d612ec4e0892710de3a5c4ae8db912463f741878eb9053e3a74a4b8def1c220becbb540e39e563cb403584bb0dda29a434182c51bde20e46dc914718823b4c057949b110e20a407280e3006200d40998e311e2a56d4a3484910c1a45c4054483994d237bc796806b097600a441c82c50d061b3418782f91d720a1c8818c0d1f7e095c34c804b05423c547188ef3083a19cc1be836f1e5e203677187ab9fce1ccc99f46ed9e563cb403584bb1d2e1bb46dc87ab1bde00cc4068839aeb63b4a415d0e501c920360358f2d1e561bb44068db88f570b4474b86750976203476987ab0cea050c23484911e2a52c401d88c1085d203674b86750d9a12ec189830f1c223ae434c87351e3a52c427e97d112451cd616895f08ddb3a5c33a8f2d00d61cd476986ed0cea12ec18c87ab9c224094444881529611cd633a830f0ddb3ae414e8b548d773ffc78a4581a92e594406f449387223c2a15fc05d112d052624b887e81db018415f893681bb)) (q (ReplayFast.packedGroup 6 0xa9474b8f250ee63cb47318163029a3c7441a8e109183233475c8def123a36e4795833505da247c46082f91de63b4c15180af0da20b6c79288850d8e3f0c234849111863c5248fcdef1e563a5c186829f062a0c4c7928f2d1c2257c441a8f1c923b35ec6bb829d054a0a8474b8f251de63e34350869f1cc65cdc12942bf8082052424b854b014a0afc93d49119bae37741508d7e920f123474a48f99b1a372409d8e5886d70dac58648ed800e2bca46ac1c30481233646682fb07670ecc19a48cd919a3b4c03580071e5623b474b83052b9a235461e87c50a0923b61788e5291cf30840038b7291bb33bc0038bbe91ab12ec75c8a691f7e3c9478a8f4d29c636e2466ceb900d60cd41828e97116a5d4414e8db9118307cc73148b5800e308211ec253047922c612790f8913b36846d982f31afd19869018d5a835719842128d290355225e0a9803d2b3d220675f8eed05e23a0243fc87f2fce3a9243fc87f053a5d1c740487f9b260a6c6d2487b82ae43e242ece9305e23b3a426c84d1e1e11e46d6484d88e611d46d8482b90563c7a054c1530151212e6c98db305e236823d5c7ab1e311f367628e8905e23c122cec7cd0b3920e67058dc105ea37e23cec79d1d6520ae74782f11d951f363e6829f054a364a406c76d0d211f566fc82f11bf91f367478db1053a3ac23e3cf191d1a0bd46f247b59d160bc476347ab9d920bc4746479d9cea1de61788ea08ee71a0c43d4743a49e090238ecfc316010c0e05683028ddb131c5944065826201947f146c38b1e17943f44501848a140235dceb71d5a157470c406580ca04c22c0cd731aca15746a14495911e00120aac061007a055424a4493800604321a5c6930d323ac2180c1ed1cb906ae211877281c71a648f094a4817709bc788406b817606ac07188e91b720d2c792806b054a0fda035c0bb0356038c1a58f2511d236e403584bb060237bc3c3802906363ae402b849309ba3c7409d847901be4ad403f449380d612ec05d81ab01c623a46dc834b1e4a0c6c35d8eb886971a747c6430191d236e425d84eb14d2299c78a8f25055e0b043e6802f282e3ae477988c700ae5222071c0bb03563a5c071829906363ae414f952f1e490b6601e815303c50a2674b829d07ed038e74b81ab017601ac25d80e31b72124c76982891bde00cc1778839104e21bc6ca826f0cde3c5479282d10922429a144c31b1d723a5c184815306423844a618f250d2e1c74ac78fb481c73a5c05d81ab00d612ec0718eb900ae0a2478e84931da60b646f782ef10721e7441388231e4a2074bb9867d0d3a40fc708846902fe39dc77942d980ae00b425d84eb1e2a19ec23a842f118e208403f813910b90a2674b81ab00d612ec26e84e51e2a37bc33d84931da60bbc41c938928fd06ae05d806b09763cac0d58f250cd20a246f783010d860a642c08db906363ae41518ef305b213cc3478fbf188257ec17688ed1da50b6605d85811b720c0402086c3053201ac79581ab1e4a0a246f784bb02c20c8418a8e111da602b417994b3110e20a41a580350faa0b62361c06b01763cac0d58f25051237bc18d8eb90d2e0c6c75c83211c220c5476986d105e63fba2c0c1ab1e4a038c75c806b01763cac1448def005212ec2c08e11015a04d406f8827101224922c0c32101750c060d58f2501763a5c180829f07ed0c0603580bb1e5606ac7928289060237ba144c66909760c5476982590da2160474b8047060a0a2414c95cd05063efc7978f15083a0c6c75c86970e850a262c08e97062a3b4c36884bb0d8636e418d8eb90d2e0c141618fbf1e2a5814797831b1d720c54769976b063e38440588fb510f2224445f82df1fce0f344a082891c611b0e2c08e97060a12ec18d8eb90d863c744bb85d312363bcc45f82c1282e3efc78a46c38976137c35dcf4d1e29174e02b897708f2246c48f88bf103e505cbec838f1e2a38c477183752431160618d8eb9053e0c6c75c8697062a3b4c17886d11fde21721eec66909763ef44ae41ab9e5602ec035869d01c63ae40d58def0b021b0c1ee80bb062a3b4c17980af00d612ec014882a8b0301ac05d80e31d7206ac6f78f2b09763a5c17a84932eba3b4a249c31501750f766dc8149092213ca1a5c0af05e60392180c4bb05ea3a744398829107222aa0d5c69d1e5612ec5348e97062a3b4c36882f103560a642e9829d1b720c847088059016224b44428301203e3c52180c03b0dd906ae5348e97062a3b4c178869d06423844bb9886b136e09bc6dc8f1505a2407a0bfc31d0925038e18d80bb80d612ec79680bb01c623a46dc817f1e4a06ac75c82a5060237bc3c380291e9a529478a887909ba209478e813b01bd0c0e01481350b010c063498db9097613ac78a96d30cda4b54a0b41ab82fe3c9405d80e311d236e4183806b09760abc5338fbf1bde3c54b6987870cda520409a889c82ff02ec07188e91b721a241838f2d00d612ec53482c5220637bc1438fbf0f0e00a40258f151c6210740bf8ed304b21b4c0d58eb90d32015c1808879294a0a8477987d306de3cbc77186770f550c0612c841d112222fc40282df1fce05a41e68f2f12563b8a0d5c0e301760c1c34482c5261d05fe07180bb060e1a241628287001629a46f788e91b7201ac25d8313061e0c04af18e111d7218443d083dd0f8e1b1c3e984691de6) (q (ReplayFast.packedGroup 6 0x3fc6dc83f502a237bc19a906d060e3a5a119c321021f36e403580071c2208cc78e82891e4a11e408784931e59043e087831b062a3ae476982a509f10a261198f1d1b723844087806b000e0a2479684fd06122b345658f9322ad0c261198f1d1c220a2479684fd02fe03fc0358007065e0ecc67042899b72384408780ff00d6001c0bf8309060e0cbc1448aa486131a7485386d7179e43047b890570e5d08ce6dc8e11021e03fc035800702fe08cc42c83350e762a92119cdb902fe01ac1fa8def0052384408780ff000e08cc7968859066a2a9417682fd060e21dc76984bb204a3f44a7d423381fe36e4035800702fe08cc19a8aa5060e0a22119d0a70dae14f4197902e81ff36e4035800702fe03fc099810f1c2208cc1848f1d27fe04ec24f8def09d6504a184c17f07ee03fa119cdb901fe043c708813300d6001c0bf82cf0a123c749ff813b1cc637bc129824f04660c2405a92811f1514260bf83f780d6001c1fa8def01a6360a087c97702fd03fe07f806b000e039c56740ff9b7201ac0038e11021e3ae415d8f2507ee3cb407f8f1d08f2124e27e8ccb1f26338207fc3f7021e3ae415d8f25055e3a5c3378db9005a384414c817f09263b4c17e885901fd0fde08783f6892705fc03583f51bde0a646dc800712820bbcb56410f9b72384402a8299021e3c942848f2d292e266c43e8f1d103e20cc23c84fd092601fa284ce111b72150c78e88ab09f311e434b805502fe3ed427c885b10fa37bc284881f1d2e00b403f45438a863842087cdb91c22015414c82c51d2e00b44d48f1d0c823cb427e949710fa207c419807b021e072c73182250499190670888ab13523c746dc82c51d2e00b40bf867d00aa0a6403589a71bde0c2495b84eb1e2a11d4320807e93530b1474b817f053236e403583f5133637bc79688ab134f001c1778d8292ef04e409a8f1d07ea37ba07fcdb91c2201540bf80ff0976137478a96d312ed2506016817f07ea37bc177947910e620a440f89408f0f06d42d5925a8a8705fc1fa8def0f0e36e409a82a500ae05fc49284f910fa11a4b69883309ba043427d8542934b05fc0a28a67061240b407d8e97009212ec39a8f14933705fc1fa8def026a1e1c02b94a510fa207c41995ad021a11a427d8e6302c6152a1fac4e507e919060bf881910363f7445f82910c8210bc25d92b72a020bb4bb98ed290b712ec23c805702fe24947a6887d1e2a207c275903f1bdd03fe07f8710909b213442d4991800e2e9a367cf4f0d9d262e4978ade93130dbc1e149839bfa0bbc6fc483f907e35fa1adcd931b120d6c6d1497f805e2642212c42513a525f60038aa492f70d8477446a58d4a128a4bbd475282d25d65f68c99271631c24aad46b1a02343c28c8d1a929715fc5dc4949875a2cba466d359042d216e78b8daf08ee3c3241fcda105de364a41bcdd71bce35fc7a68de290073b2c1778e8e884b001c51a41c7838e20da211c423084a56fa3e1c59103f51c3e6c68e411cae3d3472d46fb9aaa428469d40ff9cd21bec2ec85e901fd1bee38786db1cd11b3ea2f8f5301f51a067478de705de3b2a338ce891d8a0bbc6f045d3af6e37222bdc70521390ece33e91072c42531a0bfc3b3061e05fa1eec2f51bdd0ece0bf83b3055e0ecc7958ed30da201ac003817f1d2e0bc461e830d05760ae41998f251b7233bc1ee8680876715ec7958ed30da201ac003817f063238442e983b31bde0bcc4018c3d293e3c541978889009e2b3c40a94fd01aa19c479743b3860a0eca2e9cef300d6001cb32457b82fe0c6c03580071da63cac74b82f1187a0c34796806b000e3cac1788c3d0cea05fc18c832f0af638446108ef3293e0a9c4428e631b7221bc42d82528af701ac0038c3d1e561b440bf8319065e384467790251112398c40a81f30dee12ec34042d7919a36320c3c009002603d20bfcf2b02fe3c94035800705ae0a640c38def0af60b0c1668e971de60bd461e83331d3a21d440a82f50cd22374031877b01aa51f437d86cf226d15ee0c38def1d7205fc7928f2b05ae36e42bd82c11de636e4035800705321f0c76982f9187a034c06d85d31e3a216403147c380d6001c1798d828af7061c6f7817f1e4a01ac0038f2b05ae0a6474b82f51d3a30f443a8333061a205441f8e11064e3cb44e080d500c5061e0bf806b000e3cac16b818702a60b0c01e848f1d2e3b4c1788d82830f3c943348eb90532061c1828047205a38442bd8697290e1ae47698919062a3f74a4b8f2c8af736e4b69847924123c720c3cf251d723a5c16a857b1da60c5479686cd0f860a6489591ff030e3c7427d84690662152a2bdcdb900d6001c14c82f10da2247461e857b07ba384419994132da505fe03580071e560b5c1628e9702fe37bc17a8d82907f3a74439881f10520bd4016898b12823c720bfc2d71d7220fc167817f1de520fe1628e9705a236e40168f2b0cea0a64708891d1da60c5417d8f2d107e3eda48ec2f1123915e63668578928b3b24a288de4928302b409a95ad01c211a425d854c92631e6c9dd492d860a4d12494c14d1cb9248e0b18e5c92430c74782491f82ae397248ed77310d626da466cdc9026a37d2031c4d31535017e02f806283c712640f1937c91830bb407a48b58bba4dca16bc2d7116a01aa16bc8cd1bde3ae479588c1123a0b5c6dc491d853a) (ReplayFast.packedGroup 6 0x59848e180c119ee15fc2a985b71f4e285489d83c507e205dc0f5853902325b6c2f581ff036606ea0ffc4630b361f9c28a41bb800e332c19c8a3d147216a410285f924aa33843138d1326d623fc48087530e8e1abc44d88a5209e22547a481ff07a208841b481bb015e00cc22c427b82ee46a496f41b3a39606640e18243011e1204008809b12e6422415b8784820b1ffc07340d18b52081404881c30bf2001c0688105159e24d4480904f1f0a09ec61e81b319ea443c2bf842b02ee46ec67b879b0906236c6104483800e33d461e89351206243c48088d1147a28e42d4919d234619ac35887410e8a15747cc8cd701aa3cec26884ab0de910ae2fc800726a6254410d91b919ae1d0406492a0836704140038acf0b520244aaa92f51d86106c2bf860d19ad041604880d10386189400382432112472c4b9848102ee06840ce819706fe00442bf91f1066a28ec01296db149626143fe40d181a205dc08285f90b52001c8ab978a820b02444c28091020a026431287fd01cd041604880070c4a17e40688177034215fc4ab82430d8e04144c287fd2786292c3a092fe820b18943ff8e6c81a316a410283cd0122188c2fc86250c2a001c4a389f522ae189c47f89011206413c7c2890f03660f04241910f0f3615fc2a78acf147228f4665885501a230f413a95ef07061d049b88cc302fa109c214842b0c22303c0649551191a08343be92cf10ca17bc357878d19c2129c08288f50f2e1162241c091036617e42d4800713ea455c313890120e22b3c67a8855212e30f43a095ee8367001c4fa8947012218944ab8a05221e1e6c2bf85f90b52001c8ab86271206232c4878acf1996308442a8483259a30f40d98cd6940b1b1c3ff8f2493eb024400382432aa627b64ab914893473f344f649478bf2001c4a34957ad52332a171c7770eea3d3c3cd93bb1f321f7417148bb8a463382434c26323591e16012900318fd12060908a7e8753561c86b43338d8e16f4668409181225d94240409181221e12147c5890eea409a0c5c5531f7505fe49a817f1201051e0c588ba81ff16a44ab40918122189450284812202240c87780ff0f36051c1298ef5244e412c0bb857f0e823f947cc88690a9a39620a3ca0501fe1e6c2409101120643bc04892ad0afe1d947cc8ef502ee39bc19983c881ff189407f82530c4a241207fc4810122189419983c90751024631289f5171a16644f589f5080e456c4d186250ffa001c07f939b04a6051c048815f013a3c74147925493eb268c00385f90c4a1854502840d0902295464c8877040a06e44fc89f502ee15fc88083431fca183c86788ff1206332c2c488d7121e43bc38589a11c46171c8cd8ce094ab189400387ff13d2039c7318253013a057c92a8f1c9497177487b4a058c4a1ff473186250ffa039c0ae82529347001c31289a3140a2e342cc8b3114961e8410884072c0d292e880890321de18943fe952b148f489c2bf4a059346120400383c919324404480904f0bf20814502821d0afe05dc3b294ab1f7e0e2a4f5d2f1062a5dd24d1c3c9090218941d4c7ff1de60ea492948cdae923bca2fec5ed2e1117de4d185fd2ee915ae2fb89ea86530e9c19442bd816e233206ec13501b9055615e815488470d7c2b5428f88464faa0dfc1bf051d290e1d69200946f0e9c91d491d853a2472408c029102128b63349498912f55a40c3480b8572225a16cc2cd05b1112627584488c93202c77a44598c2e116220fc41f0c9110de95f84369453006c80741c18ab207023abc3530ead288e15293b694434794961435786a60d5a50fc607163914b602b852c824b04bc0088124823b12bc299811d10ca083c10693fb004910ee0e188db032e0674092843a943b149486b4a1b80b62b3a4e9c9d317d923b64768b30943347cc5cf4a17a6662fb2504c4051eb927de2d48a090e8227dc0f84a0f979a2b4a4a3c94719ed28363968bb29417098c13083ef142128262fb9054940b08148b949f9a16e3bd24fbc1a10b6e30dc8688427224e32424fad121216a45ca1cdd31924410a3e1d5828f073527c6b9d92f693df59a45a948998de2036c30286271202234483892dd113111b6112846c887b16d421e49ed824234642cb823e93d736f4a0d49e9881a1cb409792ae91df559c77e46458b2a1624477463b88124ff211dc40d0c8a08ec31d49e1837225e21b5c55b000e06141b549d581b22e7a4e9c00716c927460038bae91b3082c5c5461b88a616b430d81bd11b10cd619a8cf4938f2fbc0038b66938b4c94062433b867632624e0d23f166126fe86e8c98936f4c2413849a98f5a1fda08ad1f102ee04541ce935c934f28a400389c6934b2fa40038b6093372af40038a9292ef2a740038a8e9283186497c48ab875a2cca43bc3ad1661216e079917e90b3080c5ed474ba3e62fb239dc64d27c11b5e56e8755156919062a9874a82ff41c40bf45fd864e4f4a2d0c4430a8d150e2e692dd23f2133a284d0c9172113e60d48b8515e62e0c5dc44938e821d34b098bb887ef001c5e343b3800e2f1cabb8b64866b001c5e243098b424422144c3bd08325de445942678756494a119c0d3030a099a0bfc5fd269d043e334874881cf05fc08783131da603fc6dc83191d7208cc79682891e3a26946f7906d1d2e0c1c0738334851308cc796810f06323ae40bf83131da6)))) (q (q (ReplayFast.packedGroup 6 0x26044ce8183003a3d9451280a306b50076007801d134e03dc06a8dc2895712ac2fb4627865a149a2e2c25d0042003c13181ad0b8a1f922fbc0d91379171633186530edd0d6e03a835a8b87520c29340bf8ade098405f45a5a04657b439e87ca8b3f31c40038b848afb514c556974b050d03ee25d80d70de21c4407d8de8865f0cbc293457386a20e1a2b7c9dd000e28fa2b6c5eb0bba14ec278430d861a50c429345638b520fccb8e8339115e22dc45290c30c5217142e183d48a8b5bb4857863513d114e62be957f12d21d048778e9b2c250b9617290828a4f30f40038b788a37102c2fb45079bfe38243bd8e0e8883183c3b08c5d08821a4227fc60f2c45134604889bc897b28ec255c00713b112a65008007136912962908cca8907058c83744818b52600a1eecf2b07ba3a5a22ccf85209e5e3c25e878a887b183cb0f43bf8bca177c9be91d080e701cc1df442d87e2080c4fd442b8a4e343a203d54d217e4382046c08d2b810f460449036870b0e2c0b7838486f30de42cb846312c90de67ba85150bd61d0a094c129025a45821b4ce9f1dfa0a9c6df41ab83562efa13dc3ab2f3908868d192f3242d08763d38ff307d508662fa8d1283ff34a43f841f1921205dcb0987410735074e2948bae837726ac82941b38c9e0d3200fc5a50ac5006e00f80130016006c08e41ab97662d942818a9a82ff4fc47f693ee823b456cadc4011a2b61e9c008951b021100460088123023904fe00a89fc812b0254252413d920643bc480904f11fe3ec41018185036a49840e9978e82431844b01411d8ca206aa068c12d01a1046629e86c6818310b48dc40998b6e245488e94288123046404880c1013207fc003811d2e5230f463885a9126a2404481904f121e09ecadb411d804607fc31287ff21220244b9d8321168d046606080230c4a02440ff910f0a0d030601180911332001c3128091004607fcb9d8b470afe17e42cf8629121620ec04c810119c2148c519813d187902ae1bc837322710266011809103fe5cec031402380460862047c707250a216a011c0c10122008c2de81ff0422188c04c808f0f42540c25380ab0c1e17e4a39852901aa240446884cb084e47642b740ab8122008c060808f0c1e5b340ff80ab0f42070c003926303324f9466b40998182024401181ff0f9e001c09080990c1e5b3405581190332472c567411982424b4a060c09103fe4c140608119023a04cc0ff87cf0c4a001c2a487fd2e5230f407d80d30ada335a08cc7cf000e02645178f3f11fe421408c411d83fe024498284bb040e030479f88ff210a04640ff890b10760244003811d2e525e1461e8101027b034c09f411d800e22ea08cc1ff0f9e001c04c8a41249a456a060c1ff0f9e024400381210181008e0ff8091260a008c09980070232023c2fc862b1202413c47f88d703fe0244b949785187a04046708ccb169251ba047c7cf000e28ec04c402383fe024498281ff0122070c00880230f4204740ff80230f42004410887cf0122188c2fc80070182540c04784a7158e2b2ca3388ff11ae47ecbc2402383fe1f3c0488007004604865e68980823b003c010926281ff109c8fe40d188c63aea060c0ff018204740038add156a1b5c83240c181a2001c64a80c118b504765e6809081ff03fc04c87a101220844bc28407177503fe04c80d10122070c2fc8625000e284c4cd8c95048604f464780ff024208e42ee85e70bda04746488c430e82542209ed1cb12e64f0c1bf950881ff324c5098c8f28ce13fc4818b7b18210266003809919f203fc57b8c7481ff03fc003809901a2327401181330c4a1fe40bf40ff800e026467c80232836242c41d8903121e16a452280d1193a02440e18ced29e6497c945874d18ea109c0bb81752346309446d8ccf0a565e1423e8101012609dc88680508133008c31287f90122070c3118007013216dc07f82112f0a4c1408080112c3a06ec67189350a4623fc480890b11ae234441d81f1036633349f28cd901aa48e4b21813d08a2109c0378ffd094229f42b941b38aa612a4a3781b319b107c60489305000e338c00897850202070c0ba847d0ece462c66c41bb81225e1498280112c3a040410885b70266188c003941b22c623fc46b817f18d607c463393e5037631a20f8c553095251bc63481b3894e18349f987a90bdd05fe0489785260a0044b0e84070b6e070c0ba847d0ece05fc31280070232151478e417f812a10f488d81fb202a451207fc02301a202440038c9b2c62458c4fb8c5a8133008c003809919ea024498297850202001c0bf8cdd2316081a04cc0d1000e326c0f89631226d008e0688091000e008c04c8c9d148a023c56940998122008c2db81c3000e0264bc28407260a2f34080801115962b4449a91632c3a16a447f8ab511ae05d423e84431592146c2548899158e30f4b36911a8133034404880071426326c4cd93c30bba499c07f8c5a811f08440e182432112023c7d396db0a72009404c81750789008e0688091000e008c0d9417f8f1205fa011c091000e07fc5e68ad100462b720ffc00701a232620ddc5f9188d06ce5078c9c828f05f4aa04119a2ca4662068c205012217e400385a901a231c408c8acf1b9624d40a38cd71202240c2bf904f121e16dc10e81771a96434208cc007147e28ec0688c710122070c31182432112) (q (ReplayFast.packedGroup 6 0x23740598249048e23b41d9824911da091c3058bed147233dc5cf958519321e840a388ed036a2e7c2d8859f247649e40c1962922aa252c1f887410b6605fa059c8dd0c163e5402d818b03462fb467b8b9f199606dc9bd85ad19c2114c08980b281e303c4293411380b62fb49bd8ce1019228ec3058f950b662f0c389876527be335c28b951d0226180c213844907e23ddc7b188cf24e232620d1c3530c163e543d6800713ae276c5e38b65174e06249bd8af31766114c0df854f0b92171c2a8894b17861c4c3b296c30a2e547487981a312d64c1c33387190e2e3d8c47d8b9112761d6489941bf800e2e9c9bd8bb308a616b436f8941172106de02d860b1f2a2fb467b8ccb26f616b46708453036e02ce4a5854f173e1b7c64c8941166202cc8ca41b79476182c7ca85b317861d94b6189712a3a068c983811306220c320c5c8dd00b6167c4ea8007178e2d940c48af30dbe228a0c4cb65036e46520a5c8dd066a1fdc031814b02f30fdc67b414b82f2052c12488ec829705e402d818b11da5bf44e98cb30a020fc40a5818911c905e60bc9397272a016c0c5874d037e4dec0fc8b9f19ae10a46658ce122ce25e422981cd0a3223220fcc007077a2ebcb4d8ba6837f2fcc5f68bf7077a5a6a0c5c223129505e612381791296062c003874a83172e7c29c8b6482f341ac5cf953516c9051e1a9817881eb5ca429340d9830e03d435780b907d503060c581b701822fb404888dc8183062c06089bf03162fb2060c1b703162fb4059c24501661fcc51d83350182167c86b82450386067429289af13d9030651d824503860e7c4af88eb231233a430383a88167189406c8cf70f2a186412282050b761004882896712d2229c7c2890f113e0f641eb83d5067e0cf451d87f7221e15fc2a785ff11ea02cc36a80c103f2239a060c5ff0b4628f40df91a12346467466587510d623fa491481470182335a0dbcb9f0317001c3d28bc716ca062c19a83b10ffe001c8de8b91048a070c4ec840d036e287486b839d033a0fcc24989af2ace3e7a1d8c0070b3e062c19a87ff237a11ec5c8418b800e1fcc0c5859f0762001c8878bb9177e04cc79f890b11725c745c88b470202001c4ec97290282149cb2b8bae8317001c3f9818b0763261454d418b8762001c5df879b0c4204cc8268bb90ac608445a3950302025ca425385272cae10642408baf115e1d040c588d7219a2eccbc68ba68ac7001c2b18b908f4b1e9400387a916c907e60e183c1223a07e41e88197024a5d3c01247a9800e5ffc86f8b908f4b1f3c0038b65048a1ff23cbc15303b11e4e30587ca8f233aac6d58f011e0624f478247839dda1dec78f456f90a238f224acfdd0929107ea65827082f3561410181b50b6218641d68405043e41fc79e931d274617243c98791128605e447987810f0619ac20f43bf8ade0efa21ec56f087904a62b7812886f315bc1bc478d8ade5c1a090c56f024102662b78098823b15bc08e42e38ade0b8a21dc56f08751b3e2b786ce8e8715bc3a141418ade0502065c56f01951e2e2b797028f0b15bcbd447018ade1c023b8c56f232d15ee2b7857a8ecf15bc69347618ade273a3a9c56f25a111f62b7847c8e9f15bc3d240858ade0212093c56f024d1d1e2b796548e2315bc92746ef8ade1bba201c56f080504262b781088e0f15bcb6f46f58ade58aa378c56f26851b5e2b7928c8d7b15bca3246af8ade3fca089c56f02251a9e2b786bc8d2315bc8e846658ade44ba331c56f21b5194e2b789648ca315bc7a9462b8ade3d3a2e2c56f0cc900962b780248ae3194cad845238b0616440fe421d8ade0872268c95528a90da61b484d105520aac6d444d19b323a1a256c2992acd12ae2cb858b24090b8617085268953495467743ef9eb251b21d7c6850ee10d6e1828fbe846f0c1415794da8417082c4c5851d0a46343a105cd1b125e14a468540f78b12165425084dd0945007607b801d1402082c4ce83b7137a02449de89e6841703dc00e84d101ee279c1058a41003a16a450089bd035e24d451789011206413c4878d4b2d8215c2105c0f714022bdc00e40f7846e001c4ef820b0952001c07b420b846e12a48ad83f1000e098413189df06b6278c1f787a71362082c256435ba2b60fc4821423786b608dc003801d13c625bc4d8435b800e0984131835b137608449194237846e0d6e00e8563095108de00e800704c2098c4dd83ef2cd226c2051d69d0a4d0076212800f0042028c0d2825d04c612a400e8007132e0ebc11b40a38952007400384ab04c2097413180a30fe6277cb0c8b9314ee26c4bba80f788f626ea051c01d000e12ac11684a9014609144d880f704170984131820104160fb44dd40f7803a0fe40de8d39095100762558a35140203dc1ad85c5003a279c315938b142118ae204915a8bef26cc29345c59402097413187f3148258643a78b931cc10d6e4de8a0104ba00840078263133a06940c187e527921d041258a0b003a1fccbc88a4081ef28d425580f713ce28043318021001e17dc00e85c5034a1fcc50f40f7946a2804255826104c617dc07b835b07e20f9450845f78b7651c412491130b8a5a0cacb435b940226f41308021001e098c4ce81a50d4e03de4ce8a0129fe26f200eca010042003c0518245034a0072051c2230b8900764de825d001e098c00b8247048a) (ReplayFast.packedGroup 6 0x23a429c03b2c4910561e084148b8b21a400e42d3a27a0072165c2630e7217120f1c2d303c50afe16582be8ba315642e8446b90d211aa1ddc00707762dd232accc500ea2caa21bc2610caa197436e84368c37041c290861a90a301b401246d586ea0e7a22acf390da910862108454909335546b682f11a9918de7c9813f144d158631b85610c7911c60f3961306e611c2423c173070d20ee0488b6a8f871b4c05882de8e871abc1f646038b061f0a2b3c00713de2dc2270c059229d0f9e23980350cda0f9a26ac1e504a50f9e26183e6890f001c24344cf8ace1db2258c4dd0a99081e003820719cd129e270905887f711fc1fd93f888ff23742948ace87f723741fd847f19ad0fee45d8ace86e31994978433b83320092176cdbb0a150b9664b8007171d08a60df82110e85066e782817987223aca0a5c6890fcd045e8658a671f01044e32a84b10dad03fe3368477144502ce3e78023822e2e7c0bc802300e7045c4ea8117173e05e40398023804616a450b4073822e53ac5cf8179097a237405980ff0aa616cc303814b17da01cc089876518a22cc4213819b04221e847b19503111a1ba42538cd72f46035430188d3099d066e2d986070675062619585cf045101ce30385b319ea1fdc70f8b310676181c70f8b310b665e8c4b4895b24960fc4b9885b30c0e387c5988133200a5e8c42b82112c2654740bb804d033656dc3a983b10e22189c1b8890700e630820a5c8dd022e03fc0598b9f02f2080c0a590ed19e9052e11286070b6604cc5cf96c3221e1d940bb8b310496561464c8f6309aa596c66b90f314563e3c6704117874e05e41fd9047000e05e446e811702962f1430387f70312387cb378b648313001c0a58bc50c0e16cc1728af28297181c2d9800707f60e9c0a58af32f46473a0a5c007074e592c0c4411791ba001c0bc8095022e2f140a58b9126020624b868af281f70bb407d40d985da03623cbc2ed0f2d205e1768e3a8ff30bb458d457d85da15f23f3c2ed1fe915c617685708a4f0bb4a1744ff89fe149a21ec43d0a4d023e04785268f1b1e34293401b8036149a08ec11d0a4d0b8e17185268fa30bb495241d985da0762320c2ed0c811ea6176945e830f0bb40c347a585da534215ec2ed05791e5649885268f270bb4a6b478985da43021e5c2ed079508d617682348efb0bb4940475985da55b2264c2ed0991032e06585268ea350ec29347018e02149a3a5c2ed2b451c667b685268af715ec293471785da5782386c2ed112d1c26176909e8e0b0bb4ba646ff85da50aa377c2ed2c751b8e1768e4a8dab0bb49a246b185da50d2315c2ed2ed5186617693588ba30bb451445cf85da40aa2e6c2ed218d172617693b08b8f0bb4996456385da4caa2afc2ed2bc5154617689e48a870bb4622415985da056229cc2ed205d1466176902c8a030bb495b44cd85da5442265c2ed2fa5124e176920889030bb490c446b85da541a22cd79b0a4d10a61769740882f0bb493243fd85da4c6a1fbc6ef0a4d0f6617686e287af0bb44c343d585da4e0a1d9c2ed14b50ec69d5852687532f04293439f85da56f21b6c2ed20210cfe17695ea81f30bb407c433d85da5592196c2ed29a50c2e176953086130bb4a6e430785da4baa182c2ed284d0bfe176942285fb0bb49c242fb85da3efa17cc2ed1f710bae176892a85173dbc29342878c56149a142c6ff0a4d0a0e185852685030c1c293427f85da0a2a13ec2ff0a4d09ee182852681e703cc293427585f2149a114c2fd0a4d088617d852681d703ac293421f84ea149a0fcc2ed050907561768286839b0bb414140fd85da03f20dfc2ed05d506de3828526834709fc293418b84fa149a0bfc2ed0e19052e1fd83cd000e0e9c20b88af20fe06240ea88ec822f252c0bc81172e5623b208bc179000e18242a785bb1352387c7b2943916ca2e9c1848bb281ff237404a894b01fe045c0bc83350f122e7c304814b1c3e28245f6414b822e05e419a8789173e2824060411782f2186408b40ff9296237404a81790c3203fc08b41479f32149a093c7090a4d045e47681b9173e153c9138877108e205c82e836d129e109c228926f0d5a11ac66585b90a76126a07fcb9f012a252c46e80b302f203fc64c910512da219c8e4818a81ff2e7c2ff818b0b46080c83f840510a603fcabd852681ff520c19687410442239a04ac94b11ba02cc0bc8127066a052c66b817f028e062c04a9301193102564a58cd7028e05d43d08b9f0316080c2d180d50bfe153c25e813320fe237c68481bd080a087c4a188cf11c61c5422882290b9a05dc04a8cd721aa10a426540958b76168c2ff80950dd21e4c3a087810efa157c1ce96650d5a03fa04ac5cd01aa133408b85430a2e0254670418b82262fb20a3cb9f01aa17fc51c860b11da06140d18c99028e2fb491388770372211c424939f20c63dfc84288d10e82332c2e785d10fa23d8c38a86e9031613320d1c619040a1e5422c8849244d05fe46e8127066a27540a5c17902fe001c0c4980111d9049e4a588dd02f2052c093800716ca5cac47682450f51049e3d688dd02f22e7c5f682810fee270425e85bb048a5ce4659812707e209ec473418b8a2e14747b48ce081f71eb407d414b82f2052c0bfc3fd20fe42a20a5ca1902f103ee09980fb0a4d02ce0598062822703048ca40b38296))) (q (ReplayFast.packedGroup 6 0x13c42c08d770f765ed2063cd49023a01c405388e90c060a043448553012a210c12e85570ab2058c125865f055e063c2c0876f04ee0494063428386120c541414309814e02542c6858f05061554a7782c9858a1b1a141c11d014e1a242a980951086179c2f2855707da3eac2c0411d814e23a403885530ab2012c08e82830502219415782c5053223a42a980951086487c0ab97b3039612ec6b28d351ad6354402b88a6823b029c1408865055e012c474825d031e031c190811c8507148c0d3411d84ba029c474804b05022194157818f018e0c742c780a704ba012c08e85e50fe235842f385590b221d4c3cc40c78bce178c063418f855e0b142c6858f0aaa0c54355411d85020e7c1ba85e70bca533ca7840a78aa61564053811d031d031e0638850831f029c2a980951086063c1bb8580831f15642ab834d014d047602583750359029e6b685e30bae154c04a8843023a13dc2f2818f055e029cada87cb1a76359415795b5098e0c243a68d72814f178c2eb8553012a210c27b8071014e0a0c69d40a7861e0abc03880951016029c0ae95608507154c04a88430c060a0c6b286612d290a0e2a980951086001c3018d650cc21bb210fc6272b69063e03888d2823b09ec534807101520bf49ea40a980e2154c04a88431ab616046ac868d046e4c7a038c071058209ec0238a670a3235b4038827b0582011c0ea864d0a4e0dbc08e87f91aaa1544ae68a690aa6025442185811ae635646a18d6b1a8205a46b284230072072c0548d348073107401c897f2dae22f208ec5e70bca5382038c0710aa615640c78b1f0239063e2ab855326f104761608071023a0bfc14040718582154c04a884306a60dec1b7837d023a0a040c78d5500e2001c6b98d650b0234ec6ac8d430b9219dc60e80db02d2331c03c9700831f1a2414081d50016179c2f2855f06220fa2038c68903aa009c2a98095108609646b285811a7635646a185c9083a2e945b780af02d201c403c818e823b175c2a980951086178c27b811c812b087c04a82fb009e154c961868f04ba179c2ac858d0b0628841ad828304ea4d2c24682c906360c64a7491ef05290b262f382c9064247bc42842c98b1a163c1e1421f843e1eb404a8553258616342c182c50586230c251421f843e0eec04a855328d20b2434785570ede0e0447243bb843e0b2404a8553258609742f185590b1a160c1dd84a308d6128409390610f1a023404582671ab512862c685830946025434784cc88d7087c04a85530d1e155c3b443bb843e025424682c90b220eec1c08f8b012a154c46f92c28777154c04a868f22850b262a9855728b5087e2a980952586087c1dd82c905f611aa1ddc095043e154c961858d0b06128424082fb07820b1c47184a31a9214ec12942838aa64b0c2f1858d0bae160c510827b09e9087e14192bb06ea02542c8821f05f6236c45583bb1ab5238e2c685830a7a586a455c0950aa617942c685d70b0628843e543bb874e22aa10fc2832576154c04a92c30bca051c10f8d5b07760eac61148c38a760412250c553012a4b0c235c5e5028e0cd2141c0950506154c2c68583144235b2141c5e50bae1ba43e58553012a4b0c347858d0b061284240846b099a0a0c25144a18dd217942eb87cb0aa6025496185e304f609d427a8751091a0412184ccd9000e2ec204ac0950942062c184837506f6097413a828111864a44469cd5b263e3562461c09506120e041bd93d489430254184837b07020dd49ea846b8d0611aa184c09506120df42c884a11f16160c2c6849d1a92058c12986351aed128647483090d1a1334184868d08d235946b6827b188234ec6aa88c3015e4c521e1c6ab29d10c262c0827d8aa6252a08ecd6d0aa604742c08d0c823b50cc69d40958aa6156458f858d0b06025425082c5023a0f14301411d878629346ad409584fa16342c18041228e0b0c24d8161023a57446a485e70aa61644129824b0c4a09042068094823b01042f3830504ea178c184825d0ab2022c01280c7064217942c7831d024a04743f887991ac10c262c6858314d209ec18284a084fb09f4469853d0bc616342eb8583061213dc47188e90941238e162865e861309f447182c506112396301866111d9238e469827d0a7a16342c184a10def0b0c32f427d8bc6175c13e84f7024e234c141c53b050509f625d846904ba15643c688e3011609f2141c7ff1aed09f613e8d55050635b46b286730dee249c7e1842f005e34d237bc6d10ded238e46988df8a7614f41298d4891a7178c2c685d70b0613bc278849d09360cb414148479c360bbc70b417382e605b41c346bd8d5e02f435e8847042d233e5d58dd09197068494f48c9857a40323a5c8c91fb21d2cb7387b9201923263df84ed2f6922ee3d080d89173582c16a48b79dda0bcc6ee48a788ee505c01797cc914b0dd4af648a39dda0a8c759489f8cea390472f8fb71be921462c8858d0ab221422c3c5870b1601b244ccfe92f651f563ea8e0a912f3c7c6d982ad1dd9202e405959f00820c3244ac9831b8121a6bd988c109da02dc79c88678f721d2a432c6890096075242dd7b50db6263c34296e683f31b1c3058f950cbd06ce0e681f9001a06ca42ac4e52f650a3e3ba8dd5051d044e3268112880f0d4c20340118812004207fc02f01fd110604d969e83471c0c220408f8346) (q (ReplayFast.packedGroup 6 0xf5e166865e86b312ec7a6433bacd22d92194caeb01222cba16ec2dd040a216216ec8d916b50ad63138ff8833f067c19d42b1859e197a11fc0470d0609fa10fc54b155615320f5c3f103fd077615a82dc8357237403181ab000e33842818bec8367016c364418d8e221d4a068c2b10365030e11280c080cf0dfc1e2823f06fe1db42b4822d0aa61884061806701a23ce402283311182189a068c30d05fa087a033c23f06fe1db42b485532bae08b42678621003a1a143328329081210341e283c703d607740f38199033e166c0688331031a574c16b8067033e066401284b307ae189a068cf392d1e00942f7900d01a24f8a194c37f047e007434293f506b21d3c2e380ca831b25dc0c68ace81870dfc065837f0e520dfc116823f0c4200743b685530ad20c4c18883150cbe1fc41e385950332067c75d802501863e9211fc62106fe1e6c194862705820cc421f83f706260c4418a922b0fe20f1c3f987bd0b32163c0f386ff047e0af221fc37f2f8e1f043dd80e7078e079ca4243f7861a2124382877c87571a143dd874f0cca5f2a194c37f07890b2e60f800716e10676131800f0042513a0c5ced105de37b2065c6270789023e2cc858903b21df40fd406d8812456c13c83751a520ba41f240518812456c02892f113e61c9cb2382cb2859019628280070e3d0146032905b00a218d4319862f0812456c3b392f10e4e006c3d386210cbe27ac18a827904960fac1e085e70bd601b4b2d85630dfe53d2036c3eb0bd6456c18697b3088a0362032c33100a2092482d86350c5e10248ad876725e21c9c00d87a7062a055c1f585270bd6158a028d2f125f6006c204915b2ab6050437a805100c901a646e96690181019632f831502ba058c0ab93ed1ec61e243448687093e1342028c33113d6093a00dc32f08120ec41a3915b09ee34a439683a90f4e27cc310805120b6189c38c82e107d6080400d8007074e0eaa00dc3eb0036456ca8d96650bce093c12585bb00d218d4032818b0bd601b42cb81df03c2076c5ef8ea90716510c251868b09de3ea46d78ea71d063804760891d1ca101b6127824b0b76179c2cd806d159e3384252851d2006335c0ce808e80db093c12585bb0bce166c034806503160d4c0368ea71d0638047608883053e0a7477c8daf09121b1a036c24b03161c540f6850d061a54bc4098c2080a31e9c38c824f049610241d8834722b613dc694872d0e2a0ea417083eb0bd6032c100951b13e616642ca87dd0ac20ca41ce847103ce07b41fb8321063601b435780510a8e1c043c6875080a3093c2b08517031610fc028850d81922b3c67085c117d90fde00383ab99022d92194c7a70e321f742ca859908120ec41a3915b1a52062c39682e10c4e0fdc3638329000e0e9c47743298d8e0ca44ab8efc86530ca41d58aa487ef16ec1f5951b1eca0fdc7c5819d03423cdc186952f2d6513de20487a705c20fac2f5871913e63d9c973832f0b2a093c12586350a1a018c2aa85730c4e157c194c3ab065213dcb3345738aaa102419787a70e32093c1258f670c6a018c17083eb0bd64b9c2ca850d13e615cc1e081ed0abe12946d78c2100ee332a2b9c9f308121e9c313855f0d8e12944ab8ef8894b1294670455f8b2a1624a8d83f70c8a1b04251455588121e9c00382e107d61c6410083b1066e2d940de83f9074e43d47a1452582ea0f041e88525021112863f995b288bb1174250453b9c161304702452784ce148e1e483c289ef186c60d43d98f420f6227ac3c904ce1ada278cdf7026e3742266c5ed0b9d128654a80d7172d11ae12785d288cf25f45484239838608e418e9214884738246fd8d87127a3812174c26105d20dc21f6c7db06550fa67958f251e2a3ae449e8db8878722dc75f435b86260c321a6c85d1e4d0af6127861c855b094c30e42a38f323952141c24f1076307a140c2a3055a363a0f7c1ef03be58420e0c66d0cd619a479a418f850618247b2834d0a7e139426f865f2b660704b3a91c1081a08ec31886190f521d3c326864f12660d440c7923104f20a0494c82b72aa1063e310822d078e28dc264818f11010a063278619097648c494c835a83830a0c304834d09ca56cc29f865f09ae137c2988f6505020c5418f82bd03820eea1adc299236e0b0416682cf2dfe0e24425882b0e820d6c7458f4d1ce90eee12581b083831f8c3d187a70e5618842dd94850382061c116835108ce0f0446591b703b6434a15ec6210fd616242cc858f0eea270c79c85ef1182092c15e911d274d0a061a682830a7e139432f828107760abcb8943bb869a0a04141853f09ca1f3c32f82992e260b0c75c8db91e5a16fc76943819e3e3d34788435b86b61db47ab835310560e04b78869710d63f7449282911096014c4d643818ef23aca1adcf2905e23b421a6c2830c12312c31e85890b1616ec0ab824b061310343f785fd0fd50a0e08e83090b120a0cbd981570c7a176ca874283823a0c242c487e90bb60a0c31e43098c7e0a0e0ab97b2850302e418887ed1ece0f6213ec3150619063e03886212f6624b430c860906a23ce4116944d236d04760ad97b2818f2fb447693a5129502a602e8024814f0224012407184fa0a0c06380a7023a0a0403882eb015101c605380c726ea0a0c038811d0aae15642b940c7814e04741408553012a210c2f185d7018e) (ReplayFast.packedGroup 6 0xcbc01c8f1f0d060a640ee8eb305423bb45038e2d04b2247c6f480291252382c02a80ad05f610a440b8f1106a60dbc794841d1dbe05a4400883d117a5be403c8b00807301bc14c89291c161ab415288971d660c3c7668039065d038607088271046201c447864681a3248c78c403985f6205c2a88f111e5238b42ae803902d23b7c1b780d0834b525c759419f800e2eca0c7c1670349061e1c98ede830b0d4c238843f1c5904261c88f0481b33f3c961850d1ff90266535837b28323ca2047c46908ee112c788408982ba3972036d4b911d901963d3860b0fe642ac25086850805017e03281850b76197c02f806d02ea1e9c204831506264bc42cc8595223a3aec084406d81b2001c0c2805f04c2197c047806505ce0c5418992f10b2a1dd475d806d18e61db46f680d300c501b62dd819f0c0e409a02fc65f011e01940c285bb01b21e9c310805f0c0e01b4186965b0ae20f2c32084092c8a084c10a93a70b320262036c607046a06840c3405f8cbe023c03281850b7603640038089061a01c4160805f00da31cc7688f2905e637b2036c65f011e022418682c101b2061403285bb00e2017c86c806d030f197c16082c30b7607ec0fa859900a1017e12e87a70c42573c3b6868d0fbe0bf413b866500be1d0a044c0d9082e023c06c8007011231cc3098dec8113197c0478065030a16ec06c80070c420f0420a8089084e57fc26e84d90c125a046c2857f00a2027c28685ff0b32163c0fd86ad0a8605dc10085a325fa25643a680d315a1022632f80650782171420a808f030a03642dd87a7081227ccbda821d07d60f940e28293011215b40fd86bf0daa0b52047c065030a16ec06c87a70c4218640c397b3099206a432f818f0812042431a8049011e0fac45a83cb082e10549d3408f8c320614bd984090f4e061c08480490016197c31080d900ca16ec264860907ee0c5497882e90b32163c047911d04360ac4406421b835202e43be86210f4e03640c280650b761324bd9860907ee001c806841707c22e4c1c48c708353188403281850b761e9c26480d9000e197c204852518e64db20c2c185049e0364482418581b201940c1c1c308165dd48de9273064e4c3206cc0d900ca1e9c31081832f6618440c2824f1a921c1437f81d925b64bc497d871503550616bd987a90c322d1c7f58f610282551a0c1c06503060894060967483070364127919f09a503663d3860b0fe642ac2508685010710248ad840280cb020c0c1822504965a9c0c182250496020c00380650c121174bd98dc880cb060c04180070f4e188403285830b6633a4101822501b2034c1258dc90dfe384c0c288ec81b3001c476909b15a10196031818301061e9c204915b044a092c06980d900ca5eccbda8dce81b3034c112824b000e5a147f48dc9030e0364a49803d1bea363408386548307060c10d8083000e0f341259675141618cc317818d0466001c6748335146e0dac1e3859f03521d5a119d775081601442cc831324e50636bba8feb0422102c3d386210aa64fdc52785ef2a361b940c68545088612e210dc1830106001c3d386210a3625dc57c89c701a608cc4d28dc90b6613220c1c083000e1e9c3f990ab2cea1d041258af904460eb40dc91b51349020e129851b04be23b403180d30106094c00387a7043616c41a18177030a060c6738c6f0c1e406c3b284b08687086c003834310ae43bc4a491a4868756dc031421b836a080c03180d30bf216ac1a1821b207a254c42b8139266d0d0e03180d3000e0f340c1834313fe280c259434380c6034c04187a7030a05dc129800719d20d0c307901b09633f942ba95c727f212c46e644b38b5606d434a93d10f0e060447f89030206226c48790ef0c91129e81183e107c6129a1dfcd4d1aca35046b895151aa10c163e28ff9268258242ea83bf0f9106560ab8195047f0abc32f4195839a3ac40ca81cf047e38aa0cac1cd1d62065411fc375060906560e68eb10ace3c8c11f8e0902ae0e74017842706a638ac2ae84b3032a20f47ee94971e420e4418f8f02896707341c397b3096615fa2b3c377060b0e3c76e423f82ae011c18341cd808e4dd437181cd047e09fc24082991e46193c33382c1060a0abc7758db10ace15a41838e0886cb0d9466d45699e1e159c7588057005e10742478eb104ae3c7c76586d1016215a418f8f210696525c43c8891100a23dc3e181670e660f341a78edc8ad30e44781456782ae396a02fc1c500be07ea2b0c3510cba06fa0f3c1e704a5157e39286e68aab199402f42818502365c2aa8d9b1b21155615589c88a5314a446e40a9807a02d4054452782a6197a28ec8dd01222e7a286c58925c9140e0168e0724923aba27bce271c3238ac49e8e2c81f3137c02480f8895b0f7431a861c88ab1b740bf42438c4a01ca0f0c57f134a2edcb348b9a83b7058c0ed81df03c2165c2c5832f0662090c24e82fb08a9090e19886c7066207840b181df0b2e3f2c124824309ee140c0038567074e12b4775450392ae12a478b44f7aa7a1ff446642c7858e1e92277ce5d1c725bfc44f42f999d60be21aec35d1dbd13461c4801c899f4b0c7f48842896718342f844a585d2008a244c5ed0bc2179c2ee83e10b9d11c61b38e9088ab43841c5859e87a3067c2db83d0888b00ac51142819b2e0aa4140443f83ce40221fbc07108a9))))) (q (q (q (ReplayFast.packedGroup 6 0xfc32f831d0572066a01fce910cde01e401e8eed017e09b4435831906263acc24a8ecc807b001403c8e9100723ccc16683d71c5a00dc18c83131d663b3424a95f110d648d478f400580f23a4401c8f1901c636cc02e8005007e3ccc166803d07ae38b478f80370cde1a4c91a887511fa1ae42348473014a010c788403f85323a4401e8f1f053e00ca01ece911e6638b401b803907ae35b46b780d11e2219ec189830d007a050c0f184691ff23ca4238930b1601001603c8e911dda001414d803386323aca002ceed000a063c03c40059d2200cc716803705a601e40718db31dda02fc78c8039061a00f40548167000a3c7c33786932de2167c43888750716210447e86b908d211cc94b8f1103961a2c226855b0321001601c800505a221ac32f80dc806701e40718db300ba3a4401c803f00663c7c0d2886b05a2029432f8491017506960198f1f01c636cc03c8eed000a063e1918eb307220c92002c88f1fba01e401c8ecd06320b44759865f000900ce03c80e31b663bb405f8f191d221ab43378693006621d447e86b90f06063c79440339d2209b413880330c5637a205fc05d1d220d4c2bb8361003a38b401f816f017e02a4186418f88d211cc1e98f1081bb3bb4748826f246a09ac7888f1f2a420d8424880dc81c701e474880e3034a0c640c78eb31dda0e4449041a59e323c7c3379128831f038c78c80791d220c64759818f06263b320c7c29d005a125403d886b039609ac1a995ae81c73c6403c81a506263a4403c83191d660a7401680391d9a0c3405a807b031e0ac4776407ba94a21f440f86d300ae020403d852101c50696748802d1e3201e401c8f1f0cde1a4c15584790d72246c43696f10cbe0c4c1868749016a3acc15b81879dda0d840c3418f8072073c0c3c77d1c5905567af8252827f25741378f1f0ebe3c42076c1551dd902267af824e80f301e47058e91007235b46b780891b6600f409f82211d9a4094442886f1012061c78c81a5031e3acc07695a102aa3c7c2468eed0cde3c44154803b1b29069614c82b90349063ea4b829f2be23c7a0c3c0891b6601e409f82211d9a382c8128889115a52bc78f888510123a44a5b8e0b0e2a00e46b68d6f1d660caca4b829b1dda0b6424c8b370b2647da09fc0891b6601e401e8e0b0072149c09f829905723c64759912b0da6123c766413f811236cc03c8e0b1d2200e4bd984930a4e0f5c25d8f1105320ae4776803b0cf63acca4b8fb710f20d4c1b08577117e38b42b2855b0865022603c8e0b1d2200e402a802d027e197c30c97b3053212ec0c3808909263c7c78888a7282e22f44628fdd10e6525cb788eb3076e0adc776408985320aec759949710f221b445f875f01123c44716867b08660114138855b23d1061e705871500723c6483e813909fa2b2c0038a98827f088476680b1204a2214443886f1066257478f813f04de3c443af8f1902f713f4325413f84423b34812888510de257478f802d053a3acc351813f04e619e415a8f28827f0a9c77682991fed022614c82cf05761d7c7768eb31e220d84a8940799c163a446f4830d011201e46d98055026a02b401c830f1d660a74a4b887d103e20cc798810b03960894070c24b1cb901e603c830d0072125c168830f027e1b14759830b05c20c447828351030d01e61868e911e3e038414f807881c303847888f1f1bd20c340bd8db308ee56b440c8fdd292e01e20bdc30d061e0384788841d1d223c7c3378de9006602b412a80391d660164a4b8fb710f20d4c4368805246a059c1eb8eed2a4251b42bb40e19e3e00e4070817b1b66123416693d91cb905ee7488039055605ec40c881b1fba21b4a4b895d1d660adc32f417b807237a409a898d1d220aac02a866f006602b403f8f3108d2072c0c78e2d02f63acc15b865f035105ee01980ad04aa525c7db887902f620120c7ce91055637a479881cb026a01540198039131a19bc0568255009a06ec75994971f6e21e41a9818f100906ee187830c8353121c21040e19d223c7c3378de900660c3477682a901c236cc03c81351d223bb4154866f006614b47db90751c5a548423483d281c33bb4748803900861234ad08eb31f6e0d84a9080dd87a638b2044c2611c1637a4056871500723c6409b84fd011236cc06e8f1f07ce3c4402180e11dda0aa48b68eb3057205f631b8aa681c3010c01c82cd0c6e2b6a06ec0891b6600e47058de91e3204dc4c684fd04c200cc05682550e2a0b441878eb300b245b414d810d1dda20c44178fc3100e20940688f1109e6130c56b843301be18dc0be803f1c5903462488b368113382c78c8de9026e02b478c8089053a01e2044ce0b22da01e61878eb2807301e44948e0b123e00e4186830f1d660c547938e911bd202b4099829d22da034201cc0d1011236cc28b8039123e37a44948e0b065e0cc417d8f1109e6130c23a8c19000e037201cc03900f302246d94039853224a4705891f1bd202b402a802900723c7c34180791d9a09d4187831505f610a40ea8eb31e4e3c44005804b04ae0a8434c841d1c5a3bb440b836f1e523b7c33b81690e6648a440786cb112648dc0df407980723c7c341891f1bd200a44948e0b00aa0a64056813303ba3acc1508eed140e38b403c855b03523ca42ae8f111fb64b0c1b784bb1dbe05a417d825901c106a61be81ba80f3) (ReplayFast.packedGroup 6 0x19c31380a106ae065c2cf4089844a008486b80798182094a020c127061a03c4313804080bb103c151404182d600543fe841100820b2c02e944703ce094c0f4830506d10106048804100bb071c18e93c480831f143a0816b002a05dca2381e704a607a44a88199060a0da45b7403d9c66069a01cc0590af100ce0ba80a6800b375c1798ea08007182c25040018072018c0008f27006600f40028de900063acc0008f27007204dc09a8f191cba36cc0208275058605247668f1f063e017445181ed27b229ac9778469091a070400a8f11006a01e445e888f26d22624ab5407994d63ca458084311c5a156c04c925080bb3c140008f2702923c7c34b8ecd00b20a4443c889126d255ac1c88eed03da2622020c00104fa3c9a01ec00500023c9c01c865f007a36cc161827c807b00146f480011e4e04d4019c3211c15001600280031d663bb40008f27063e0422002c0051b6639740008f27062a3b340018eb3007200a4748803d053a1a74167865f06420ad47058f290066220a01ec0051b6600e40148e9100063acc78f803d2f6600146d980031d66000479384bb0642382c1c0813909be3c6201ed7fd12b900a616080a4800b39740018eb300520004793831f0c4e3c149cc800480673a440c2835c8053000479380031d6600e418f83d7007900161c88eec8007000418d8f26800300040198005007208fa000ceb3006600e432f805d008236cc0008f19005200141628f1f08f201e4705912b22da190c0018a2280f3000478c80411b6600141628f1f08f2017403c90751bd101e6019800500ba01046d982c51e3e03fc788804f0a3101760208db30066000478c8005027604e46f48e0b008e1462029c1cf00f50106019800500721bda019c0011e32001401c80531bd20104019813b1b66397402e92ef063a3bb4782831902f100ce00280331b6600a401c82c308cd00ce03c8eb3000a09d40198ecc80f30c64020c0531bd2000478c8029000a1c5401c8e0b015a13f409b84e11d6601046d980552de602a2020c25d00820acc0be405384f60012000c0050072000413a80530dee36ca029ce5d000a00041878eb304ea00e432f82c51e3e014c78880f9009e1a3c6f48089011e01e2044c005000209d401c80531e2203e46f4830f1d6600a425d83131c1604d4269830280f30c4c83a81351c15014e002800104ea00e432f82c51e3e0c3c7598359000a000413a80390cbe0b14160851704ba1c543c18f2b1ebe3ca424185490ffa1a34189831108b65ad4332959a8003145c01480051d9a397400082c105860b141578eed1b663c7c75980570066529443e881f00a601e478884772fb21e0c71682fd1e5101e601480050072013c34784811fc2023cbec8e2d03420552029c0051d9a00041618db3055e3acc01494a510fa207c01982c506960b0401c84bb0702137c6f4803d063a382c09a81f71e6208940e583ba807b042477640019cba1b4c01480050072197c13d8de9015e3cac31a82db110a221c4048829007a36cc000805309760394003828280a7397401c8f2b007a36cc36980050cbe09ec6f480af05b6222445686351272152478f84fb0d261c8c018c7cf0ff900060148039000200c401a94951c5a3c44759848d24ad00f636980050072197c13d8de9015e0b6c4438829005200cc75983191c1604d44be8810806700a4002827b07be02bc6f44029800a0a6401c8029008200cc705825d1cba022401e805300b2028475981df062e194a01ec0331c16001414c802900f237a401e81371e32397401c865f04ea3b348128887106602b40448225022213ec05d804104ba00e412981f30a92152c0ef82bf0116194c78f8317114502ee0198e0b000a0a6401480791bd200f409b8f5e811300cc7058005053200a403c8de9007a04dc72e8039011100f672e8299007200a432f80331c16001413a8ecd204a221c41980791bd202b401e96f3021613f41128088807b00cc7058005053200e40148e5d008235b46b7805300b202840f78eb28053001401e8029015309d47664029800a0a640198e0b015200f46d98de9005204d402a803901624094b798885110e13ec27e881d105220cc78c94fb021612ec112854708d201f40e580e0807b0a6401c865e8067001401e8db3053200cc18c8eb305423bb471a800506323acc32b831d1e0a0e4c76f836f27964a6a019c03d1b663c7c1528032815300e4052c65f04f500f614c8005007a01e6293827a807b0c646f48005007a0a6401c865f04ea3b340578f190082574402e80a50b7a11a46b68d6f293622147e1830111463c7c2488f11006a130c21786771cba3ca40ef937d056900f66f48299000a00e432f82751d9a02bc18c8005053200e432f82751d9a017402080a5091a3c4424b8f1f08d2228ca4d8a6b1e662214794871d1c5900167488079000a00f40548db300ba0d6c14c8d6d1ade24dc78f829f055203b475940a9853a00ca01fc1590c323f7c1f18fc0807b3a4401e8db3005a001403c803906320c4c759830d294a02d443c886d027e00fc788867b04e2061c748803d1b6601e418c8eb3294a21e44368039000a0c4c186813f007e21f440f8f11117e21b402b802d00720ac478f96f1070211dc021c97f0bf6033c040403f89be01243e8403d80f20174002803d1e3e0b4449b835a807b01e401e8eed0072)) (q (ReplayFast.packedGroup 6 0x3a427584e529d63964052808513463482052c559041a1d2a042c4a9000e396c04295668113032c008804109d6136c27280a10f721eec05380150c2251c4a8e81570c72161403c80892d6e510a042c517097a2e9c042884c8023004401080150d0202840658331014a51c43fe92ab130a06cc0b194550952001cab340a581960cc427a80148023032c00a8331002251c427a401181960cc400a84f501421ff406580150a7a01043dd90cd00421bec3dc80a729d6110404d859508be127c446843904020044052831f0ce2033eb5580c0814b1ff44c28e2307e2078446e90930181008602080cb00420cc4a9740218082032c01083311ff500de003809119bd008605080cb0082029c00a865b019e1b1c0108037002a029c02080cb0142196c06786c700421a7c35080d10a7a3fa40b280a50ff9034600a80a70082032c05086c700421bec29e87b90f7653ac06885eb1e1212140ed84f481a31bec446849d0b7a13d2010c53d20521c0ca7580ef01d2054c0a2802110a21d2a067c331019500863dd80ef00421ee403c876109d643340679299010e510c255811b079101e6a75816d00f1033ea758707032e01e62e8838880430084b04960f00f21714b5d83c1034d0286065801501424e540ab94368197010438180a7002a032c06787bb0ffa0344070c65f0df653ac2359775081a174c12981c3082a0f041c295510b8a1e140f281e908760a4c45c40d18196033c3fe80410f721eec38186fd014e53ac00a861109ca13ac068824f0f5235240a088c881a31ff4206865f29d61ea406e85570dfe3ce443495c72886076420a839d0562094c24f8e5927f2252ca6c88dc819f008c06780a7002a1ea43b840cfa86e0052065c01500ba50dc065805d0082139432c40cb80ba18940658c490b12162c18480728197017402080cb002901763f980228083033c18680a7002a184402087fd0f361f2c3b1875d00ba21ec458405da9d621241868f390ffa017420680d10f990376694809881a31ea44608d2903d64c44a0f40cfae260052065c4e5286d02fe7b885b90d4a1cba05dc83f02722252054c0010f3a3d343da40a78046022e0458729014d022e04580150976197c05383d7059e0adc87c85d309d61c3a053c0150116007487c86fd075643ec2cf40a181ce054ca1b408b81160284bba80a70152055c0ae830d0b3e039c3dd83c7080d02a6053808b04a5029e05097750f3600742cf840d014e1bf438183ab0cca2e4c3f8834906423d62053c0a1044a184406095b28143022c050824e814b0c7471140a1802a055c2cf872907461ada045c01d0006528437e83aa80c31fcc67f405d90f60c3201bc15d0ba50056093830d01e200dc01187f3002a537c0618252807b1e6c0a3875d0ec60b8c0ff4015824e0c3400a805d00c200dc01187f30f36051c01e8763014a1564010808b0c4203ac05083832772044c3328d470e8d0296aa880a186e62584047c3951721022e9e2955106e625841728091172100f600a803c80f3098c2684037824e017400a84bb1da61eb43e28e3100023a5c33a86f9006e249c437827306a65754b6a406180c21e54011406180c2019e206802280c3049c02e8061061a03ac03380790f361f842af8147063a18449628a5108c2085c010874680f31ff4298831d063e41f2033c12700ba018418680f100ce103c16e831f07e203c406481270fe61e6c1fd901b17da01e4566909315b901e61f889b9020e3374649932119bd019e0038b65000e0fc4011806317661fcc11588dc80c3017400a8127061a0184033807929bd019e093806700f3000c207406780ce1ff2030c05d002a018401180678f36167c0a395d5279101861128127061a03c401187f300f1017602e806708b2170c03083730116028c3fe40618b86019c3b28015024e0c3407984bb0f5a0b4c1c183450f1a0e0c7268e3906a60284429808f05320a6c13381f50156018496b8e42814321d440a80010df2391a047c26b10be00dc70a4067802a017401ec0cb00790176093830d01ea0104a6f403da91e167a00bc63529bd005602e80150b8608440474015802e167c313801700ba049c18680f3002a06b400e9007078a18442d2803d0b6e068caa6875b00ce1e6c694840d262202663328e2280cf005c00e8127061a03cc00a900700ba18442d2803d00ce05dc3fe90a280cf435c11c87fd0e4100f600e80f32bf2401c0d680eb0c22167c122968109ae54a406583d106ad005e045805d044a0054093830d01e6026401e801701821e5200bc7650e8205dc07980eb00ce005c212809112a22732033c611024e1ff43e4879f0bee03cc01e80eb01e21e343a38465024a0a5411c84d52abd0176093830d01e2022c1278067028e170c3cd805c80cf049c1868015097a1e34078808b049e03cc01e81c5014206b4afc85b703461d6c05286210f3634a403393110aaa07f2052c127061a03c404584108143049c18680f3002a00f425e878d01e2022c127837f2e32189c093830d097a03c4045824f0d8e10443cd82e32ac61cdc4734099824e1f149368146811f3914aac408b824e0102044c7132d024a6200ac127002a01060018242802b05b40b79559024e0c3407980f100821e543cd81470112093c045816b002a019c31388e7011e0a5c3bb9562811f0a043638f8904ce0742045c24f002a) (q (ReplayFast.packedGroup 6 0x6f4a3185530c1e5b34a81925b2322293c10986af02020e64801828d2abd033e04e81150a3a274c06380cf11d9047e076809d11ba2e7c49a8903121e46840374115804601b404e88dd173e14744e980c711da080c0308113126a23fc7d888d7022a48ac9088715242e5aac041863b2682517407487af170e03b208ac09d11ba2e7c28e842d13a5031e0e5846c813b008c25e806d01d60fc43f9860b2dca03b4b7088ed022a274ca5087410f36018408983ad0112001c0328b9121624e2c430859f1f0a448cb2f894a811323b44e98b9f018e53fc3b2859e80db008c04489d300da1ffc011808913a600ac19a96e911ba147408f88ed0b56490c48190ef01ce06e404e411f8112274c4c2802281130cd404488ed023e04945cf411f811223b408f833500c2044c0038203024232643c797b111ba039c73192890ad6057c2628f1c8243048404488ed066a001c0308113004604ccbd888dd1436506c4808bad0035049653b82492da104862cf808911da0cd4bd88af711b9047e04488ed2f621ffa044c335023e022459f859e8113047c1fc811f066a0184089808914ee0ef40da802321d6006a08fc1cb023e252c0308b9f08da16c41018113066a180443b89f902ee584c3a093c10a0a0cba08fcb9f0406426c19a4089800e1ec2030c06112960224a3888ed0046182408a89d3036a40d4076917d00df0cc4473406180c203b4011808928e223b403792ab01d101be0dc854f0b6244c44a1806e81d3067c670406f80460eb47a2935f0e82528419a40618a9e0224a3888ed004616c429f85b900c20cd43a68f45075a4c9c4a68a5300de109cb1f849d037246cc5d984510c2e23c2044c4bb097a008c46e8089023e2e7c28e8bed0406049407482071e7e23fc481905126763ec448788ed0b3e026c07381210fba0504aad40e9823e14740748bec824b047c64c811f173e14745f6808911ba12ec25e8133024a49ac9908206824b14745f6824d1435047e003811f1722022446e84bd024a46fc5dc4125a4d640d4476411f800e5b445b2808900465cec7f5811f1296433472293e4823f237447684bd00464ce42cf921b02820cd2074c089097a49ac2364089824a008c08f92ab11ba008c074800716ca03b42d38bb3011218b447f8fb111ae0bb2092c11f11ba03b42d3802301d218545cf8bed27a223fc48188d7024a06f43968ce108a650542854125973e237407685a7004603a4092411f91ba03b42d3802301d21c5408f8b9f024b2fb49e888ff12063ec44878121973e080c46e84bd00464af490b8c9907e227cc97887a7261a1dd40a081210b3e1d04a31411f91ba008c074811b800e0cea08ad6630055044e5d7800719ad042e015802282132ed40038ce4820f16e424d4095812a53ac44640f9aaba402a04ac553012a210a07ac84d093e03b2079c5d90bd21f22075d4a100061fcc342874e80db00ac2068247023e1504a9f405f8f4e102417083eb04260ec43f8954702824c32015c0eb173e00ac0758cf500be03cc07a806d0afd03d607480f30afe045402f40f381d203cc11286070182387a079c0e90c0e16cc02f88ed0c0a08141cd91d513f103ae075802b066903ae1d3805f07e6001c07480ed08f6213c2cf8f9d11ce03cc45788b3121e43bc20680eb1abe358c122870b11d903ceb8e805e81d703a411d802b177212f419880ea81d300ac28e87ff01d2017a048d13f0a25023e46a823c8057023c28e808f11ba18540158091044a03b44a580c10a9e3cfc47688ff1206243c877870a805703b42d6805f00565c845e8402b8122023c02f822501da237406088ed077a1acc2ad83f3037200ac19b83971142430c8188c4f22e900ae47683f30b5a1eb4015840d1db100ae1de80072af20e94209893f116600ac9ab40918f36017c1e680912246167c19c825a8123023c02f8091129646fc46e40918a3a023ea5080030d0a1fcc25e878a80bf023c048840b22b6019402f88dc811f023c19a405f811e0cd404880f32eee0244079973b00be18947f5840b000e047c3758b8d0b16166402883c707de082427c40f38122189407a409181e6017e04780ed00be2b3c07c8c9b17160244172824726f652843f994f904464e546498741162e33a44f08c9081f31b7c28e405f9416023c0768c9900be46f428e4037806e2e6202fc05f16660194194405faeea04cc02f8ba100ca503c5ce408f811e3264079808f811e03d407c91bd074e102c8ad87ad0a3659d4319862f08320634459890f26be252a07cd775173e017e02f82e081eb2d1c1899774811f023c3d686df13e103ce0038b9081df04bc07740f1800e2374476971b172103be4d0899f0e5a2652076c991199503ae2d987130fee42bc2d090d6813b01bc04e81d70772239a074c40d1de1039631a8db881c71fcc62440d19b5a131c6bf40cb8bba08442e740a7849638e2052c1571cb102860b185d2811312a40038ba71766147c46e40879d8e01ec75640858b3e0d2484a4079836a449202dc25d04c20042020c3ad11d900861c8838d1d45005662f86ee8023010438180a7002a032c05087bb0f72008400884e509d603bc074807900b6433424f809b010e0674012405b802a029c020870301421eec3dc801100f2022406584e50042055c0428e59097a1d8438684a9000e016c5b24079a9d6156403c874a810b) (ReplayFast.packedGroup 6 0xc5418980f701f204d46f581159bae00c614c8031007103e600a806d0cbe002441c8e0309020b0404c80e11bfd03de00a806d0cbe00240008d7f1b560bd46c98481058202646d280e186ee0082050c0491afe36d46ce88351b0d012609c813b1b8100966d7808d1c0d005600a806d017e137c0248009091e018c42587ab02720c1c3ea4015817e137c274806d04ba29a434794eb002a038401288990c66402c1fb8691014100960708015017e137c02484e929d61a3c11b848114d201c412e806d0132143408287fd0f6e1d7469486191e72388c18e802481c30054240884301c202643b287fe81c3210c00a80bf09be0124a75868f046e01b408a8633091e132428c80230fb20fb200ac0bf01ce3d9400a8842817f01b4bd940a18c6a1fdc80586628133039c004804f0ffd025618a807a809f1f14027868f28c2057a045c1630c3901ee6f582f51d2500260368008809b0284a2a402b8ff6039a004c02302f2018c02697b509ba23e4004843501da1a1c0bf86d909ce1f9c1e5865f0056092c127807b0fe20c74b9389d30c3603a203dc599122a12043b5828f1726167a026c07b0012154c0bc868702da008c310879b01160c8418e87ed0fe21eec3f985890b32433c0268095003a1204029846b1fb204ac1068784812b1e6c190831d0fda1fcc031910f01c2094c12e80948117008c031800902f20b5c045910f0eca5284129408b8116008a04ac8f902525d82045c06300f605e43438481011620fc44a85012dce023436d8e690fe650da03dc68704c21b7422a8311062a008c029c74f0fe60262004c1790d0e0024421844d088e002c26e84e709b2014c36e8315094a06fa029c0ed28aa004441f84790ac61cec34040279d420bbc6eb40139c2e39ec0298e74801305e434384690026137424597b50e120cfcb7395012bfe4e04961868102da1a4436d86fb107e0024005802700f617bc04a8dd3017e018c32f81350532225471c8319045e39d4098892500ae14d443e8251103e072c04040bf82c638e204ad7b502da540441f868108d219bc15580951b8602fc099815102d622543dd805503160d9c20f40bfaa021a0441f82ab2dce1b6cbda8501017a0c646eb892510f250dc43687bb2dea062a05ec0631cd20b5c31a9436812b1a0441f97b508d2211c17780951da202ee3dd9436812b0bbc15596f510d621cc7ee881f2b5a37f43bd81511d7e197c15b89251d4101ee69e8d5705de353a009c1790d0e061c273817d0322004c04a807b11ce02ec18794e7024a223205dc095031e00443fa407b8662139c343817d032213642c2817900c6197c47c948d031e223413086dd0319004e0c3843909b2139c0bc8687002601b4031865f11f20a6405d832106260c6411783ff28aa20fc125813b039637646e98dd7005a01ea05dc06311f2197c0be8191017a115405d9454817b17842f3801104c2173c35797330391004e343818709ce05f40c8843902f2075413f82c501ee004c0a58455017a0c743f887f6817b052c16282c1055e0cc403182d7065608c41258fcb258e0bf4283808d1afe04dc6d7408d827204d46f24025804a161cbf74013858a03dc16082af04ba05f43dd8173017e03e4328873f11521b540098025017a083c19885e10bce018c16b8189049e103c2dc80e28027004c04681770256161a05fc6fd017e065c04640bf804a02f4107833100c60b5c12785b901c602fa0cbc3210b0d06462f285df0bda219a0c7c0950df622320c6c58d0aae1a9c251418782f21a1c28097b52dce540496186db25c651540c2806d041506162dc80e3004505f6b7180e682f31a1c2758449089e16d4bda870906da0cfc0b686910d9e05aca4e875882ef1eec3288387068e4ee20bac6bd04fd05b630587bf01cd05aeb7280e68153056c30c811d09760fd424980a9062a123c02283e902da008c188859f02d608b43f895470fc905b62ce88e705aa0f041a9831309de18d4129416b87ea124c08e84bb01520c540ad8619091e01142ce88e705aa167ca3683e900460c449e48017045a1fc40158f47078d02a641580a91095057e3fe81598f361f2a0a4c66902921bca0aacecb08ee3b1a07fcde301fe379a0a4c7ad0ff5050e70484771c09050609c8dfe827f3b1c4c98dfc824b353469a829d1aa104866c38dfb053a37e208fcdb51e2611dc790411b9b3a3ab423b8eb0822b1c4c26740cfa1ba16cc30380650319031e2dc80ec813b11fc66b406380da018a04dcbe7000e2d7a036c09d00c2044c46e85f5004616a4314890321de243c47f889b00da001c04d8b91026659a41f9962f17a2274c335802b08d226144768ab124d21114521409b813a237401180c70b5201b403081130bea04cc06789d300565e1c7f5846911da0cdc1de862911fe240c44d890f21de49bc0dc8ab12c5e49a404d8398819f027446e966900d9031e036809d11ba008c206811a813719ac222406d813a23745cf851d13a6080c49a88ff1f62500c04e88dd173e24d447f8fb10a3a274c1019217004601b404e88dd173e14744e980c711da033c08f809b0b7a24d448088d10b5204cc50d8061022617d490980e908de569408a910f00a2006c4a5859901b61a547bb81770aba1ad40fd411591ba2e7c49a8903121e240482788ff113616a428e89d30406008c3cd8621097a167c0d796611296)))) (q (q (ReplayFast.packedGroup 6 0xc34018813b0efe3f0c4708475098252a404a4025800a0054012830d00c604d4018c313107100960128009000a00545bb805901ce01d423480310266054403bc83900aa374c1868001061e0c546eb807b053a1aa4a524031861a000432f82bb062a0c4c6eb807b006220e203ac059000a0c34004807500c6152c7e98311062a0c4c04885dd05ae165c120824e80b300141868077000100960028001061a009402c8077821e018a02cc009000a00540008059061901d60b18dc8804b001400a80090002007c012830c80b3039c187809a804b0c3c057401f9bc60bd47454005800a009400480751bc6007c03b80f5058a10a44328dc300fa24443e9836f1bda0cf402c81051bb612ec3d68f7280fb0b14473401f84ca0014374807505ee222c4758015004a375c02b82570012378c017841d0d12197c14c82c50582379c6ee8837124a11dc34b866d097621e443e96e7117e207c365897f01025f6447b85fb0e8a007a03bc00500ea00540128dd7001204cc06880fe80eb002400a8025000a028403a82c50cbe01dc02c81050f76039a03bc005002a00940508075058a0cf40048015004a00140508075059210a4a7582c50cbe1a24038825d095601644d5833301ce00e43fe8409079215f203ac00901ea036c08d807502a2050a03ac00900c6197c03b8075019a034c06b82c101ba3c3c03e8e091dd63b2c190831d023e1b4ca52887911220b7c1e687d70daa0bac71583651e450376004865f058211dc7028ee7063a0e4478040db81b6197c160806301ae033406e8ead1bf63ac4752832106260c74a0b8eb51d423aac45e86d3111e0b7c1e683cf0ef63a8c1758eb681bb197c14c8063019a015c06e807d1c123bac7658321063a3c8436994a510f221f4448881f05be5f643eb86d51c55037602b865f0532018c06b80cd124a3d3443c887d013238147738891103e3b1c190831d2fb23c4c7808e270da61b5416f83cf1db5036e09981511c0a3824a9d8dfa81a30b1408c833c81430054025c13500c5001600a80250012012c000800501ea0284073809b81360344099816301b6396ca9d8e4081b7379c49e8dd681a3197c18a8313015e37ac08a8dc0815f0c4c031807d026a24f46fd40a18012012c0028001004a00540318313021e01f409a80d71c0a3d346fd409b9bc6026603181350626381203ec063026a0c4c704404b858a197c004804b00b30b143638f8d0a8216e480c404b800a0b14188868304ba039c01cc9ab0ffa57f406e40058002009400a8009000a015c04c802f00721a0c162865f03aa04cc025958d00b225143bf8475118e208403e81cb039e148a02cc2c500b2197a01cc009000202640128005002a24f401c40999bc60bcc763405982c606c201ccecb05e6379a01ac475279e05ea012c2af00da197a00ac009002a20fc01280351b3a36340b181dd01e900d601280151b42227441f8d7f00b2368c04d80351b120e7c1bd8098806b36dc39980091b5a19dc344841d006a05a41af80390aba12ec06d81930a0221146da86d3122d026e02c8da3002a20fc44e87d301330e3c6d24059804a005441f800900b20ddc21480f680b3005441f889d0daa362414680250d1236840048dad1afe34dc69a80390976130c2808daf02a25ed41b696e702da3f64198832b05fe0f6c1b7857c807300246d68db7026602bc7f388bd105a36340b1814d01ea36bc6c382c500b2043427e87731b69009600a883f0cbe0abc1608d9d1b4a009401bcd87063a00da012c015107e197c1628db1055e367434b80091b5a19b41608da5053235fc03180d71b4202bc12c889d083a00d47da805910f220140128db5063e00de1c88daa804b22fc4488259001236b420e86d30f8623dc1e683411b461b541758d891fce36da00ac0091b5a35fc01a8d371a6a00e418986dd1b0e005429c8315061e36d46ce802500c6197c09b8299058a0b3c6d78d931b4a19ec7db836306c20d546db8d89094e368a012c0390626361c00a86dd0b9a0c3c6ce80591a6a34dc0b683151b6a0c446d58539097619f46bf80ad001236b401a8133220e00945188daf02ca173c27e82e9021a20bc41280df000e0424202809b048e00da00ac00901ea02841988299001236b46d8866d1afe0c4c6c380ad006a018c06b82d7061e367400a8879117e10bc2348db9001203d46d88299061e367400a887d10660c4c6c380590c6a152c27d8111044a093a01ccd7f00120004068830f1b3a36e404c80f51b62039414c8063062a0c4c00a8db505ae361c43c80390d9a18d448987cf029103de01280f481cb00246bf8001013203d4050c0250cbd026617a8d93061e3674162865f062a0c4c6da8d87106a36bc012c1631b19005618994911b0d0026004800100da018c32f8015013203dc6bf889d05ea364c157831506260b5c05080e5004903de04c801500da002407b812501f237946f786351b91049607b8099002a018c0048001021f0c3c18a831305ae028401286351bdd03de031813b026a03dc04c801500c60c4c16b80250c6a384207bc0630276002400082f30132005472489450c6a562204cc01500da197c004800101ee0c3424082af058200141e1809906ee0e3c75e82f31bb503e6000865f061a0abc00282c500c6012409d83211bce043c6f540f7802a01b432f806300120004073830f0622) (q (ReplayFast.packedGroup 6 0x1eac0d897b30022041431a9712804b19f403a401f800a002400f40158e5a52842a44013802a0c3c0094015800a002400a801f815203d200ac005002602e4004806d0cbe0a6416782bb002a36b46c98db51b4a367401d867b0626361c7db83610efa362200ac06d0cbe0aec1678013000a002418880151dde3ad41c88f06802b197c16782bb062200547408e7507223a2200ac65f05320b3c15d8313002a0fd4000801f1c82529443c886d1dfe02e43be948e803f197c14c82cf05760c4c00a83f5000219d401680b90efa007c01283bf1f6e197c16783110576354c7528eab0cbe0aecbd9879309c6008430c80b924ea1582012c0b90efa0d4c8708e7d0e72009c1b08d451a860092013c7391ab63574012c619007e0f841a7401f805a38146fd8dff1be619eca52836129c9005603180b90efa005400086dd0cfa5b9c25d8025027237e400f8e0c804b5bfc7868e8d1d5e3c6c7038e290cf625ec7db40158dd200540128e8d1d323c6c28183611c51009609c8df91c1a14ec00fce050e6a37ea00ac1411dd1004e00280090026007c0128db51e26005401381571cbd009e33d802d0cbe5ecc14c82cf057612ec2728eef1d6a3c6c02b8475006210ba00ac009003e00540024025803e004c0028009004a00540048dad007619ec69b8d35000a009c32f97b305320b3c15d84ed002236946ce85cd0db21bfc6c483611f6e00da013c00502ae3632012c013000a002401280f5004e01b4016865f05320b3c15d97b3097600d401783611e1a3abc33d8057292a404cb77402f805a00d41b081cf010e00b433d8475136d009e00f8009004a03d433e8013000a009c036865f057600bc021847501da5ecc25d84ed00221cd40be87f51aa238640c886fe8087381c71480b50ef900be03181391ad2359c714877d2f6602dc27680110a85009e7868e27004e055c72b4027808a018c09c83071c09009600f83f50009007e009800500120004425834d0d9a0bc40168ec7083a3b4c00f815b0cbe0a6401287d500aa009c76581550d2628b448c890d01661c6a013c1b10faa056c32f829900020bc433a834d0d9a095415882bb11021e7434c94951f6e21e41a9836106aa0d8c47b801d1c363af47688731008a05bc811801702e211f2012c65f053200b400082f10cea02d418c879d00ae24f4a4a882b10f20ac4436888104e20d843be8e1a803f0004178800910963b1c76484c1027e0c6439a879c802700140048d931d163a4c73d841d005e1b4c12c8013000219cc00f80250f56132c14c82bb0f3a015c34c949510f2224447b8731004e1f5405887c3100a0f341a0816706a239fa013c0091d16004c00f80051b2600943d584cb05761e7414c8057292a21f440f82cf1102056c05a802708d23a5c2b7800502b618d42a680110209009ebec877d1c2d0096000877f132622f46fc8fdd028a0c6432f879d0532529200fc0091d16004c00086731cf6364c00280f51056056c23b86930cbe172c14c8e75145a2464447890d0da60c6418b871b0faa1f3420087c2802700247458d93000a004c00ac3f501e9004e00983f51d19004e01780151bf2051405a83190cbe0a641678e810efa004a00ac13900c500160128015004e001400f804b1bf100d67748ee71dde1cd4752401f803e010c0138025002a018c09a830f062237ec6ff83911c05007e0218027004a0054004801f00c6197c04c813501ae0b3c15b8dfb1e9a382200fc06f003e010c36e8027004a0054004800516ee0a6414e82690cbe0c3c18a887f0b3a04847568eb50a7202b425d8049006a3aba024c53d166d010e0128015004e00140258894804f009400f8015001200145bb831306320c8418e83ff0ce2010c0a880630cbe035c14c804905de009c7638f4d294a19ec4018879059e21b445f86b7187e09c4219818b06a60d542ad945701760eba024c0d71d1639d47a68803059e0e4435b4043800a0c4c012801528aa04ec0314025804a370418c80251b8200246f180051ba619ec00a8b771bae015c14e80491bce11dc1908deb294a20dc43c887d10da22fc40f804304e1012600a80051ba6375c14e8057004a37040048de30cf62ddc1908deb0d320a4443c887d10da207c13880590cbe0b3c6ee8c3f00910166099815100fe11d46f240258012378c0028dd30cf6007c00a8b7700c604cc32f8299004a03b423b8de70cfa345c1678dd71bba01647db8deb062a01d628080110fcd01661b1804986c20d546f68dc31c8a376a012c0630266197c14c801500aa00246f180051ba619ec00f8b7708d2009433e82bb059e375c6ee8031085e10c425d855b06da1e246f58fb706a60d8c3b78dec806323144638873104209c41d08080804b018c099865f0532005402a80091bc600146e9867b16ee379c0248271004a22f44638fdd104224940408dd7056e0edc6ee4025803e0054004800516ee378c6e980630266197c6f380251bda1a140468101282e12ecafb96e70a0200c2024c01f002a00240028b771bc6374c03181330cbe379c0128ded0d0a0234080886b10e63f744628925282e375c25d830f06365b9c018c6db0179009614c867b004a09c44358fdd124a375c15b877b1bb9009614c83631bba0adc6eb949110f222fc3aa897e803f0054004800516ee0004186801f004a1f1c23a80310626012403b40318002) (ReplayFast.packedGroup 6 0x3400583130622009c00f800f049e3964006801f06220c4c005800f049e1b7418a82610012152438180532735003e3118457011e13342c88962801b0004013800d02ba3962006c1610001002e00b8311061e0984013801f00161f1c006833102c2058c473859d03f20f7401c87fd0cfe0562006c02700161f1c004865f095a152c01282ac801702e43cb8000801301b4014865f004e004c0058009012e0002004d7b30cbe1534006800928a9003618a831106264f9c1278e588017004c32f8029001a003c0058027004200c48198e5a8063197c16880008043187c00f86ad0de20174010802302161e6c39680650d865122014c013006200a403697b3004e005ca2a854d00ba004c018806d2f66005ca1b402f804e2514015830c805300c400980270052048c29b920f005e03f44a240298062004c013801f2f6600cc01494550a6a11aca1b80ef0f721eeca5d4029802600cc19f97b30cbe116c018861f003e01c40148689058214d428096e71fb25ad4097812d02ea093c3dd88ce8067004cbd9865f0062002418640318026187c013801f04c20c54188831306f200cc2f185e900420be438b80310f9600dc3e3803f0a6e3dac15e403f804e007c38b87cb006e1f1c241861c806f0ddc1ea4031806617a400985e306220be425a84b70bd60c4c18a830f1b4e57dca8086670d0e00dc289801f0c3e1c5c130800102c2197c1eb803f05320004130837900620ecc04f80a7204243ec7208df51cbe37147db403f806a087a01bc0330bd20c4418a85950fe2008a019c31306220c3c18a82610c3e007c28a858d08c600cc01b803b8f36008a01bc0430bdd00ce0098037023a09841898315062200cc04580132b3200d631280eb00e500ce01580368027187c00f805b095e3dc400985310a6600d418a830f06220c4c34d85150b2a1634230803f091e0de401d80451fa600cc027404580b61c0c34886d700871abc0c4403b80b60af4381869100761b5a01fc5330a62187c00f800b07b22aac3f8803b0ffa1f2201dc05b0ca21224065873f049e5ef201ac01300560042009c4af003e00dc008801306620bec08b4013895e00dc0098010804f145c01380ed00c614ac290803501d201cc39680e31f36053a01bc3150626144201ac02701da018c29588dc8067210c3b28480804f009c03080270a2e016c01180010cbe007c04b809f0586004418a8311091e10dc07580530e060ab2018c097013e08a4125402f88b6007c7c9850f0a021e2439685e90d0e1a1408394ba8053116c30f865f00520b0c16280d90b1641ca013c06d004e00b6031809d0a522742013c5170309008642d80f2803f01b4307861100424b0c00f85170c16018c01380ed0053197c16182c5093d009e295842a8043182c30885dd0042009c3df806d2f66093ca1b83130622023a013c611004e02fc1ee40278c16184403697b3057a030c1564021803e184401087bf00da018cbd99437062613c2010c60b0c22177403697b3057a08e4156401f8c1618442ec801f0192009c014802d061a022c010402d804e00ae00081610ded00a6013801f0192182c30885d90f7e1f0400080290d120cb416388cc805350dc0b08020804f009c00f80c9002e1f1a013c7bf1e39009604f8000803f184403697b30c16176432f80250f7e1f046f88549003e50dc16082c511990096308806d2f66182c2ec80170f8e0c34010c549003f0c4c18a9598802f01b4009c65f00130b0c0004005812600ca000c013000a002453480f502b6005c023865f055e000400f848f0a32008c1dd840d0655005e00f80050012004c53480f502b6011c01080c1044a123c00b81b080430014004801314d203d40ad801f0cbe0abc1f4401f800a00240098a6901ea056c42a4001801200140098a6901ea000434484e50a0100060028009002629a407a815b063e0c8418a865f055e0a6401480010846007c6d08da51b3a36c436880b1292221e444882df079a38bc175877b1b6d007e0098005001229a407a815b0cbe0abc000831f0f2200a4a75802f0056007c39e8020803f0014009800914d203d40ad865f055e000401283fd005200bc18f879101c20024002801314d203d40ad80290cbe0abc000802f062a06c414c8027003e00b2015c15b07ee138cbd9401f801200140098a6901ea056c32f8299062a0abc00081b1005200bc013802504ba34a400f8013000a002453480f502b6197c1578321062a000421180b10da200a4017802507fa06c402a831f0532011c12e83cd07ca22ec16f83750056221427b8635103a1eccbec401f801200140098a6901ea056c014865f055e0004017802507fa0c5419084230362015418f8791071a0024002801314d203d40ad80290cbe0abc000802f0532007c45e88c71fba2084492811b1d465f641ba8e18805f00bc775401f803e009e0ca8f0e803f000400f83911d59009600283150026002453480f502b6197c15783210002108c18f87910052193c3468279039a00b40178025004d00be773893d1d4900b6763893d1d4100960588024804f004c002800914d203d40ad865f04f2073434682af10f224943bd8eb6804b000436881cd112222fc16f83cd079e007c3588eda803f24f44bf8ea3114a1aea009c013063600140098315003e00940d88157000a004c18a80251096018c19087d50272))) (q (ReplayFast.packedGroup 5 0x3384080872d25f6165428a85eb07d603ec170400b93a62e7c00290f119ad00160318609000633d44e9800500163264b5590770b3e003c4768b9f08362922007c60929aa218c48790ef00f2031c94e935f19d1002e01184090f4e0014304800319ea274c5cf8605003a2184431904f121e43bc06282e1001e004c1f5894b11da16cc00597812c19002e31388e72342002c465401d93a6080c0de80232626089cbbf8ce0800b182451d800319ea008c4e9966110ee59942dd8b9f003a32643d384090c4e14940008051000a163c527401d938a189a00cc1330a91005e099824e802b04cc12940118266092a004c00900790036004828a801710d4076400380c6003401181330006002c4e54003800628ec30587f32942019400a400d800628ec011800d01d60fc40084015803a25d2006c9d3000623b400688dd0b622e7c8d3813d1296005cb55400d91ba44045cf40038006001c4e98009097a018c01187f311ba002c2d488ed036a0ef4b0b85af172203b40068741002a017c25f87150049005646e806d022600b410c400d80120b84011879b08120fac10093ed00c612f43e5800d036e0a140898371076a2832001c00900061f1409384bd00da018c0118113294215ec294824f002a39aa001c0230e82000c2cf801911ba182c25e801d8dea008200cc79b224600243ca8018800700243ca874113a6007400180198b52532400c40038012001c46e8003036e594c0418b90804b01b40d5401d86a60074004879b0c1e13fc21e872b004300242bd95b2803f1894204806d261a1c5439681aa802f274c00487a109fe0f3431280070046020c00588ed147228f4880890321de243c47f889b0f0e06f42fc8ab10302018c08186488027291c7a2950b1de90046011804101125282007c5a30f024d7c3a08335001b0024308812702b1002e46e802301820894034800b0b3e1ffc004879b00c604cc5cf8935040623fc4818fb1121e25d40de94f728c6485cb3580e90e820fc4080828b0e5a051c615400b80d21ffc8878ce90182237400680690ffe443c67488dd1e7e23fc7d88b9f00c601b42f980091476008c31080c1230a002c2c485990b1e16543bb86e10fba06f4a7b828707f6423c074810107520b84051862701223d8c19580ab2c2100369908c9880171e9c29792fb01d10026013800b001200340078011023a1eaa007c00d004e00ac6b4800102a6003400f803b07ed0036004800b005d00260058009001a0042004c009001b23a4000400980160024013800d001e004c1fa80a48027009c004800b001a0134007d7b30a925152006c05d0016009ca1b83f51e39002e1308311006a) (q (ReplayFast.packedGroup 3 0x2e001800700d50016002802312961fcc19a82890005001625e80230002181c2d98003000e033c6828b908007000451d8003193214740118b9f081a03ac67a800511da52e40f88ce8800b008c000840d0a3a08940608cb28007008c00096750422102c006818311da33d451d87ff173e033c91f894a8003000446e8003000a33d4a0d88ff1f62274c01192bd003e3262002c0030002274c19a8063002e29da000c00113a6001400385088003274c00283f900c6008c00183352b020e9c53b859f0022102400d800103da3b92002c063000a335c0018cf513a606f40118b9f040603547c18c990f4e10240059313044e) (ReplayFast.packedGroup 2 0x31800500020894011800b0182005428d8003000e2e4400280630002089400580c1002a00349e288dd097a008c078808507e60cd407780090032074c732400d80ce0002002c003000e0004112800511da030412291950046479c1118335172259cc4a54005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37994 : (runProg 6 (evenMask 217) (s37994,get4 s37994 0) p37994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h78 h87 h88 h91 h94 h96 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s37994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z618,(R Z4430 u96 96),Z618,Z618⟩,⟨(R u27 Z1585 27),(R (R Z5303 u56 56) u120 120),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2337 45),Z7131,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z165,Z3517,Z165,Z165⟩,⟨Z929,Z4738,Z929,Z929⟩,⟨Z1862,Z5641,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1128,Z4939,Z1128,Z1128⟩,⟨Z2018,(R (R Z5807 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2770,(R (R Z7769 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z470,(R Z4010 u96 96),Z470,Z470⟩,⟨Z1353,(R Z5121 u78 78),Z1353,Z1353⟩,⟨(R (R u43 Z2225 43) u59 59),Z6724,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z696 u30 30),(R (R Z4540 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7248 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z188,Z3578,Z188,Z188⟩,⟨Z997,Z4782,Z997,Z997⟩,⟨Z1887,(R (R Z5721 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2604 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5008 u56 56) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2056,(R (R Z5853 u56 56) u120 120),Z2056,Z2056⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7788 u30 30) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z501,Z4088,Z501,Z501⟩,⟨(R u27 Z1416 27),(R (R Z5155 u78 78) u96 96),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2244 43),(R (R Z6809 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R Z4582 u96 96),Z776,Z776⟩,⟨Z1774,(R (R Z5477 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2490 49),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1026 88),(R (R Z4855 u56 56) u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1955,Z5752,Z1955,Z1955⟩,⟨(R (R Z2676 u120 120) u124 124),Z7591,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3854,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1273,Z5040,Z1273,Z1273⟩,⟨Z2093,(R (R Z6134 u30 30) u94 94),Z2093,Z2093⟩,Z2946⟩,⟨⟨(R u107 Z542 107),(R Z4154 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1453,(R Z5185 u78 78),Z1453,Z1453⟩,⟨(R u45 Z2299 45),(R (R Z6892 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4678 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5603,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨(R u87 Z1070 87),Z4897,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1983,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3879,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1321,(R Z5067 u78 78),Z1321,Z1321⟩,⟨Z2177,(R (R Z6570 u30 30) u94 94),Z2177,Z2177⟩,Z2989⟩,⟨⟨Z597,(R Z4184 u78 78),Z597,Z597⟩,⟨Z1509,(R (R Z5264 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R (R Z7001 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 Z633 45),(R (R Z4453 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1613 87),(R (R Z5309 u56 56) u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R (R Z7140 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z175,Z3525,Z175,Z175⟩,⟨Z933,(R (R Z4747 u56 56) u120 120),Z933,Z933⟩,⟨Z1873,(R (R Z5648 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨(R u88 Z1137 88),(R (R Z4962 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨Z2780,(R (R Z7774 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z477,(R (R Z4033 u56 56) u120 120),Z477,Z477⟩,⟨(R Z1358 u94 94),(R Z5126 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z6755 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R Z4558 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R (R Z5399 u56 56) u120 120),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7259 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z192,Z3593,Z192,Z192⟩,⟨Z1004,Z4800,Z1004,Z1004⟩,⟨(R u45 Z1892 45),Z5730,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3816,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1193 87),(R Z5013 u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,(R (R Z5859 u56 56) u120 120),Z2064,Z2064⟩,⟨Z2830,(R (R Z7792 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4107 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1421 27),(R Z5165 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6847 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z821,Z4596,Z821,Z821⟩,⟨Z1779,(R (R Z5490 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z7328 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3653,Z247,Z247⟩,⟨Z1030,(R Z4860 u96 96),Z1030,Z1030⟩,⟨Z1964,(R Z5756 u96 96),Z1964,Z1964⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7599 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z385 88),Z3861,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1301 u91 91),Z5045,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2099 u120 120),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2956⟩,⟨⟨(R u107 Z556 107),(R Z4160 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),(R Z5198 u96 96),(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2307 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z896,Z4692,Z896,Z896⟩,⟨Z1837,(R Z5609 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z7386 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3712,Z277,Z277⟩,⟨(R u87 Z1083 87),(R Z4910 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1987,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1987,Z1987⟩,⟨Z2734,(R (R Z7735 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1328 u30 30),(R Z5072 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2200,(R (R Z6580 u30 30) u94 94),Z2200,Z2200⟩,(R Z2993 u124 124)⟩,⟨⟨Z604,Z4236,Z604,Z604⟩,⟨(R Z1515 u94 94),(R Z5271 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 Z660 109),(R Z4514 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5363 u96 96),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2363 109),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z179,Z3559,Z179,Z179⟩,⟨(R Z959 u23 23),(R Z4752 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,(R Z5709 u96 96),Z1879,Z1879⟩,⟨Z2574,(R (R Z7457 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z326 u23 23),Z3769,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4987 u56 56) u120 120),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2046,Z5830,Z2046,Z2046⟩,⟨(R Z2784 u120 120),(R (R Z7778 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z483,Z4042,Z483,Z483⟩,⟨(R u27 Z1365 27),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2234 107),Z6783,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z753,(R Z4567 u96 96),Z753,Z753⟩,⟨Z1755,Z5438,Z1755,Z1755⟩,⟨Z2479,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2479,Z2479⟩⟩,⟨⟨(R u1 Z206 1),Z3615,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1017,Z4812,Z1017,Z1017⟩,⟨(R u109 Z1924 109),Z5738,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2637 60),(R (R Z7534 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z348,Z3821,Z348,Z348⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R (R Z5017 u56 56) u96 96) u120 120),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2077,Z5868,Z2077,Z2077⟩,⟨Z2893,(R Z7807 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z4122 u78 78),Z512,Z512⟩,⟨(R u60 Z1426 60),(R Z5170 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6851 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z87,Z3439,Z87,Z87⟩,⟨(R Z828 u96 96),Z4620,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1784,Z5498,Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R Z7358 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z258,Z3672,Z258,Z258⟩,⟨(R u88 Z1034 88),(R Z4866 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1969,(R Z5761 u96 96),Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R (R Z7603 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3866,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1306 u91 91),Z5056,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6366 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z586 u16 16),(R Z4168 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1487 u30 30),Z5220,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6931 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z151,Z3493,Z151,Z151⟩,⟨Z907,Z4707,Z907,Z907⟩,⟨Z1847,(R (R (R Z5613 u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,⟨Z1102,(R Z4916 u78 78),Z1102,Z1102⟩,⟨Z1991,(R Z5781 u96 96),Z1991,Z1991⟩,⟨Z2754,(R (R Z7739 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),Z3970,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R Z5083 u78 78),Z1336,Z1336⟩,⟨Z2204,(R (R Z6590 u30 30) u94 94),Z2204,Z2204⟩,Z2997⟩,⟨⟨Z610,(R (R Z4240 u56 56) u120 120),Z610,Z610⟩,⟨Z1572,(R Z5276 u96 96),Z1572,Z1572⟩,⟨Z2329,(R Z7026 u64 64),Z2329,Z2329⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4535,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5374 u96 96),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7206 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z184,Z3569,Z184,Z184⟩,⟨Z989,(R Z4761 u78 78),Z989,Z989⟩,⟨Z1883,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z7468,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5003,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2050,(R (R Z5839 u56 56) u120 120),Z2050,Z2050⟩,⟨Z2804,(R (R Z7783 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z489,(R Z4052 u78 78),Z489,Z489⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z5150 u78 78) u96 96),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2240 107),(R Z6792 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z772,(R (R (R Z4573 u56 56) u96 96) u120 120),Z772,Z772⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨Z2483,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1021 88),Z4833,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1939,Z5745,Z1939,Z1939⟩,⟨(R Z2651 u56 56),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z360,Z3833,Z360,Z360⟩,⟨(R u27 Z1255 27),(R (R Z5025 u56 56) u120 120),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2084,(R Z6037 u16 16),Z2084,Z2084⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4145 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1430,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4648,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1802 43),(R (R Z5505 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z264,Z3683,Z264,Z264⟩,⟨(R Z1064 u23 23),(R (R Z4879 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1975,(R Z5766 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z394,Z3875,Z394,Z394⟩,⟨Z1311,(R Z5062 u78 78),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6498 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2971⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1492,Z5246,Z1492,Z1492⟩,⟨(R u109 Z2315 109),(R (R Z6962 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3239⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z924,(R (R Z4718 u56 56) u120 120),Z924,Z924⟩,⟨Z1856,(R (R Z5628 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z7406,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨(R u88 Z1122 88),(R Z4927 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1995,(R Z5788 u96 96),Z1995,Z1995⟩,⟨Z2759,Z7754,Z2759,Z2759⟩⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,⟨Z1343,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1343,Z1343⟩,⟨(R u43 Z2214 43),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z614,Z4352,Z614,Z614⟩,⟨(R u27 Z1578 27),(R (R Z5294 u56 56) u120 120),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2333 45),(R (R Z7073 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 Z622 45),(R Z4431 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1588,Z5305,Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R (R Z7137 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z172,Z3519,Z172,Z172⟩,⟨Z930,Z4740,Z930,Z930⟩,⟨Z1863,(R (R Z5643 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z7447,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3760,Z302,Z302⟩,⟨Z1131,(R Z4942 u96 96),Z1131,Z1131⟩,⟨Z2020,Z5809,Z2020,Z2020⟩,⟨Z2777,(R (R Z7771 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z471,(R Z4012 u96 96),Z471,Z471⟩,⟨(R Z1354 u94 94),(R Z5122 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2226 107),Z6725,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4545,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5380 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7255,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z189,Z3579,Z189,Z189⟩,⟨Z998,Z4783,Z998,Z998⟩,⟨Z1888,Z5723,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R (R Z7513 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3810,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),Z5010,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,Z5855,Z2058,Z2058⟩,⟨(R Z2813 u23 23),(R (R Z7789 u30 30) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z505,Z4104,Z505,Z505⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z5157 u78 78),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6830 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z808,(R Z4584 u96 96),Z808,Z808⟩,⟨Z1775,Z5482,Z1775,Z1775⟩,⟨(R u49 Z2491 49),(R Z7313 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1027 88),Z4857,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1956,(R Z5753 u96 96),Z1956,Z1956⟩,⟨(R Z2677 u120 120),(R Z7596 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨Z1279,Z5041,Z1279,Z1279⟩,⟨(R Z2096 u120 120),(R (R Z6198 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u107 Z545 107),(R Z4156 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z5186 u78 78),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 Z2300 45),(R (R Z6908 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4679 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5604 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z271,Z3707,Z271,Z271⟩,⟨(R u87 Z1072 87),(R (R Z4899 u56 56) u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1984,(R Z5772 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u88 Z399 88),Z3880,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1322,(R Z5068 u78 78),Z1322,Z1322⟩,⟨Z2178,(R (R Z6571 u30 30) u94 94),Z2178,Z2178⟩,Z2990⟩,⟨⟨Z599,(R Z4186 u78 78),Z599,Z599⟩,⟨Z1510,Z5266,Z1510,Z1510⟩,⟨(R u109 Z2322 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 Z634 45),(R (R Z4454 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1614,Z5312,Z1614,Z1614⟩,⟨(R u109 Z2358 109),(R (R Z7141 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z176,Z3533,Z176,Z176⟩,⟨Z934,Z4749,Z934,Z934⟩,⟨Z1875,(R (R Z5649 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3764,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1140,Z4965,Z1140,Z1140⟩,⟨Z2038,(R (R Z5819 u56 56) u120 120),Z2038,Z2038⟩,⟨(R Z2781 u120 120),(R (R (R Z7775 u30 30) u64 64) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4034 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1359 u94 94),(R (R Z5138 u78 78) u96 96),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2230 107),(R Z6769 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),(R Z4560 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1745,(R (R Z5404 u56 56) u120 120),Z1745,Z1745⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7260 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z3595,Z193,Z193⟩,⟨Z1005,Z4802,Z1005,Z1005⟩,⟨(R u45 Z1898 45),Z5733,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,(R (R Z7531 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z343 87),Z3817,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1200 87),(R Z5014 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨(R u87 Z2831 87),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z509,(R (R Z4108 u56 56) u120 120),Z509,Z509⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5166 u78 78),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u43 Z2249 43),(R (R Z6848 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4600,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1780,Z5493,Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,Z3654,Z249,Z249⟩,⟨Z1031,(R Z4861 u96 96),Z1031,Z1031⟩,⟨Z1965,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1965,Z1965⟩,⟨Z2681,(R (R Z7600 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z386,Z3862,Z386,Z386⟩,⟨(R Z1302 u91 91),(R (R Z5047 u56 56) u120 120),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R Z2100 u120 120),(R (R Z6289 u16 16) u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u60 Z2957 60)⟩,⟨⟨Z565,(R Z4165 u78 78),Z565,Z565⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z5204 u56 56) u120 120),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2308 45),(R Z6924 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z904,(R (R Z4696 u56 56) u120 120),Z904,Z904⟩,⟨Z1840,(R Z5610 u96 96),Z1840,Z1840⟩,⟨(R u49 Z2524 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3713,Z283,Z283⟩,⟨Z1093,(R (R Z4911 u78 78) u96 96),Z1093,Z1093⟩,⟨Z1988,(R Z5777 u96 96),Z1988,Z1988⟩,⟨Z2742,(R (R Z7736 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u30 30),(R (R Z5078 u78 78) u96 96),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2201,(R (R Z6582 u30 30) u94 94),Z2201,Z2201⟩,(R Z2994 u124 124)⟩,⟨⟨Z605,(R (R Z4237 u56 56) u120 120),Z605,Z605⟩,⟨(R Z1516 u94 94),(R Z5272 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7006 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 Z663 109),(R Z4516 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5368,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z181,Z3560,Z181,Z181⟩,⟨(R u87 Z968 87),(R Z4757 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1880,(R Z5710 u96 96),Z1880,Z1880⟩,⟨(R u49 Z2576 49),(R (R Z7458 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3771,Z328,Z328⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4989,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2047,(R (R Z5833 u56 56) u120 120),Z2047,Z2047⟩,⟨(R Z2786 u120 120),(R (R Z7779 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z484,Z4044,Z484,Z484⟩,⟨(R u27 Z1371 27),(R Z5146 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2236 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z755,(R Z4568 u96 96),Z755,Z755⟩,⟨Z1756,(R (R Z5439 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2480,Z7278,Z2480,Z2480⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1018,Z4827,Z1018,Z1018⟩,⟨(R u109 Z1925 109),(R (R Z5739 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2642 60),(R (R Z7535 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨(R u88 Z1239 88),(R Z5019 u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2079,(R (R Z5871 u56 56) u120 120),Z2079,Z2079⟩,⟨(R u49 Z2902 49),Z7819,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4126 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1427,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2269 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z88,Z3451,Z88,Z88⟩,⟨(R (R Z829 u78 78) u96 96),Z4624,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u43 Z1789 43),(R (R Z5499 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3674,Z261,Z261⟩,⟨Z1035,(R Z4867 u96 96),Z1035,Z1035⟩,⟨Z1970,(R Z5762 u96 96),Z1970,Z1970⟩,⟨(R u49 Z2694 49),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,(R Z5057 u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6368 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z587 u16 16),(R Z4170 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1488 u30 30),(R Z5237 u96 96),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2312 45),(R (R Z6937 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z158,Z3495,Z158,Z158⟩,⟨Z908,Z4708,Z908,Z908⟩,⟨Z1849,(R Z5615 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z7401,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3719,Z292,Z292⟩,⟨Z1105,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨Z1992,(R Z5782 u96 96),Z1992,Z1992⟩,⟨(R Z2755 u56 56),(R (R (R Z7740 u30 30) u64 64) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3976,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1337,Z1337⟩,⟨Z2205,(R (R Z6594 u30 30) u94 94),Z2205,Z2205⟩,(R Z2998 u124 124)⟩,⟨⟨Z611,Z4282,Z611,Z611⟩,⟨(R u27 Z1573 27),(R (R Z5281 u56 56) u120 120),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2330 45),(R (R Z7044 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z693 u16 16),(R (R Z4537 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1678,(R Z5375 u96 96),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7218 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z185,Z3572,Z185,Z185⟩,⟨Z991,(R (R (R Z4764 u56 56) u78 78) u120 120),Z991,Z991⟩,⟨Z1884,(R Z5715 u96 96),Z1884,Z1884⟩,⟨(R u49 Z2591 49),Z7474,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3794,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5004,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2051,(R (R Z5843 u56 56) u120 120),Z2051,Z2051⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7784 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z495,Z4078,Z495,Z495⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z5151 u78 78) u96 96),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2241 107),Z6796,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z773,(R (R (R Z4574 u56 56) u96 96) u120 120),Z773,Z773⟩,⟨Z1771,(R (R Z5460 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2484,(R Z7302 u16 16),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1022 88),(R (R Z4834 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨Z2664,Z7552,Z2664,Z2664⟩⟩,⟨⟨Z366,Z3842,Z366,Z366⟩,⟨(R u27 Z1257 27),(R (R Z5032 u56 56) u120 120),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2086,(R (R Z6066 u30 30) u94 94),Z2086,Z2086⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4146 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u60 Z1431 60),(R Z5181 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2275 107),Z6863,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4660 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5598 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,Z3684,Z267,Z267⟩,⟨(R Z1065 u23 23),(R (R Z4885 u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1979,(R Z5767 u96 96),Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R (R Z7698 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3876,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1315,(R (R Z5063 u78 78) u96 96),Z1315,Z1315⟩,⟨Z2155,(R (R Z6534 u30 30) u94 94),Z2155,Z2155⟩,Z2978⟩,⟨⟨Z592,(R (R (R Z4175 u56 56) u78 78) u120 120),Z592,Z592⟩,⟨Z1504,(R Z5258 u96 96),Z1504,Z1504⟩,⟨(R u109 Z2316 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3241⟩⟩,⟨⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z926,(R (R Z4720 u56 56) u120 120),Z926,Z926⟩,⟨Z1858,Z5630,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3735,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1124 88),(R (R Z4933 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1996,(R (R Z5792 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2760 u56 56),Z7755,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z462,Z3998,Z462,Z462⟩,⟨Z1347,(R Z5101 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2216 43),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u60 Z3067 60)⟩,⟨⟨Z615,Z4364,Z615,Z615⟩,⟨(R u27 Z1579 27),Z5296,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2334 45),(R (R Z7086 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 Z628 45),Z4451,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u27 Z1591 27),Z5306,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2339 45),(R (R Z7138 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z173,Z3521,Z173,Z173⟩,⟨Z931,(R Z4741 u96 96),Z931,Z931⟩,⟨Z1866,Z5645,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z7448,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z304,Z3761,Z304,Z304⟩,⟨(R u88 Z1133 88),(R (R Z4948 u56 56) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2021,(R (R Z5812 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2778,(R (R Z7772 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,⟨(R Z1355 u94 94),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2227 107),(R Z6730 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z724,(R Z4554 u96 96),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5381 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z7256 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z190,Z3589,Z190,Z190⟩,⟨Z999,(R Z4789 u96 96),Z999,Z999⟩,⟨Z1889,Z5727,Z1889,Z1889⟩,⟨(R u113 Z2613 113),(R (R Z7522 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3811,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),Z5011,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,Z5856,Z2060,Z2060⟩,⟨Z2827,(R (R (R Z7790 u30 30) u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4105 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1419 27),(R Z5159 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2246 43),(R (R Z6839 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z810,(R Z4588 u96 96),Z810,Z810⟩,⟨Z1776,(R (R Z5484 u56 56) u120 120),Z1776,Z1776⟩,⟨(R u49 Z2495 49),(R Z7315 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1028 88),Z4858,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1959,(R Z5754 u96 96),Z1959,Z1959⟩,⟨(R Z2678 u124 124),(R (R Z7597 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u88 Z382 88),Z3859,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1286,Z5042,Z1286,Z1286⟩,⟨Z2097,(R (R Z6200 u30 30) u94 94),Z2097,Z2097⟩,(R u60 Z2949 60)⟩,⟨⟨(R u107 Z547 107),(R Z4157 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z5188 u56 56) u78 78) u120 120),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2301 45),Z6910,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z883,(R (R Z4680 u56 56) u120 120),Z883,Z883⟩,⟨(R u107 Z1830 107),Z5607,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R Z7371 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,Z3708,Z272,Z272⟩,⟨Z1076,(R (R Z4900 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1985,(R Z5773 u96 96),Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z401,Z3881,Z401,Z401⟩,⟨Z1323,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1323,Z1323⟩,⟨Z2179,(R (R Z6574 u30 30) u94 94),Z2179,Z2179⟩,Z2991⟩,⟨⟨Z602,(R Z4188 u78 78),Z602,Z602⟩,⟨(R Z1513 u94 94),Z5267,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 Z657 109),(R (R Z4455 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R (R Z5323 u56 56) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),(R (R Z7142 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z177,Z3553,Z177,Z177⟩,⟨Z936,Z4750,Z936,Z936⟩,⟨Z1876,Z5652,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3765,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1146 u94 94),(R Z4981 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2043,(R (R Z5824 u56 56) u120 120),Z2043,Z2043⟩,⟨(R Z2782 u120 120),(R (R Z7776 u30 30) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z480,(R (R Z4035 u56 56) u120 120),Z480,Z480⟩,⟨(R u27 Z1361 27),(R Z5142 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2232 107),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z749 u16 16),(R Z4565 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1749,Z5410,Z1749,Z1749⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7261 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,Z4807,Z1009,Z1009⟩,⟨(R u45 Z1899 45),(R (R Z5734 u56 56) u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2628,(R (R Z7532 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z345 87),Z3818,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5015 u96 96),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R Z2072 u56 56),(R (R Z5864 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u87 Z2833 87),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z510 u78 78),Z4116,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5167 u78 78),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6849 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4608 u56 56) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1781,Z5494,Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z250,Z3656,Z250,Z250⟩,⟨(R u88 Z1032 88),(R Z4863 u96 96),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1967,(R Z5759 u96 96),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z387 88),Z3863,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1304 u91 91),(R (R Z5052 u56 56) u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2101 u120 120),(R (R Z6314 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u60 Z2958 60)⟩,⟨⟨Z573,(R Z4166 u78 78),Z573,Z573⟩,⟨Z1466,Z5214,Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R Z6926 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨Z139,Z3489,Z139,Z139⟩,⟨Z905,Z4704,Z905,Z905⟩,⟨Z1841,(R Z5611 u96 96),Z1841,Z1841⟩,⟨(R u49 Z2525 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨Z1095,(R Z4912 u78 78),Z1095,Z1095⟩,⟨Z1989,(R Z5778 u96 96),Z1989,Z1989⟩,⟨Z2743,(R (R Z7737 u30 30) u94 94),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1333 u30 30),(R Z5080 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2202,(R (R Z6586 u30 30) u94 94),Z2202,Z2202⟩,(R Z2995 u124 124)⟩,⟨⟨Z608,(R (R Z4238 u56 56) u120 120),Z608,Z608⟩,⟨(R Z1517 u94 94),(R (R (R Z5273 u56 56) u96 96) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 Z664 109),Z4520,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5369 u56 56) u120 120),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z182,Z3564,Z182,Z182⟩,⟨(R u87 Z981 87),(R (R Z4758 u78 78) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1881,(R Z5711 u96 96),Z1881,Z1881⟩,⟨(R u49 Z2578 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3773,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4990,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2048,(R (R Z5834 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2787,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z485,Z4048,Z485,Z485⟩,⟨(R (R u27 Z1382 27) u59 59),(R Z5147 u78 78),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u107 Z2238 107),Z6786,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3390,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z756,(R Z4570 u96 96),Z756,Z756⟩,⟨Z1768,Z5442,Z1768,Z1768⟩,⟨Z2481,(R Z7293 u16 16),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z221 65),Z3617,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1019,(R Z4828 u96 96),Z1019,Z1019⟩,⟨(R u109 Z1930 109),Z5741,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2643 60),(R (R Z7536 u30 30) u94 94),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z5020 u96 96),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2080,(R (R Z5994 u30 30) u94 94),Z2080,Z2080⟩,⟨(R Z2916 u59 59),Z7828,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4138 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1428 60),(R Z5177 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2270 107),(R (R Z6853 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),Z5502,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2511 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3675,Z262,Z262⟩,⟨Z1039,(R (R Z4872 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1972,(R Z5763 u96 96),Z1972,Z1972⟩,⟨(R u49 Z2700 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨Z1309,(R Z5058 u78 78),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6414 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z588 u16 16),(R Z4172 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1489 u30 30),Z5242,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2313 109),Z6939,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z159,Z3496,Z159,Z159⟩,⟨Z920,(R (R Z4714 u56 56) u120 120),Z920,Z920⟩,⟨Z1850,(R Z5616 u96 96),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,Z4924,Z1114,Z1114⟩,⟨Z1993,(R (R (R Z5784 u56 56) u96 96) u120 120),Z1993,Z1993⟩,⟨(R Z2756 u56 56),Z7742,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z455,(R Z3979 u78 78),Z455,Z455⟩,⟨Z1341,(R Z5086 u78 78),Z1341,Z1341⟩,⟨Z2206,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨Z612,Z4295,Z612,Z612⟩,⟨Z1575,Z5283,Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3353,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4538 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5376 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7238,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z186,Z3574,Z186,Z186⟩,⟨Z992,(R Z4774 u96 96),Z992,Z992⟩,⟨Z1885,(R Z5716 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z7475,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3795,Z333,Z333⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5006,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2053,(R (R Z5848 u56 56) u120 120),Z2053,Z2053⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (R Z7786 u30 30) u64 64) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z499,(R Z4082 u96 96),Z499,Z499⟩,⟨Z1413,(R (R Z5152 u78 78) u96 96),Z1413,Z1413⟩,⟨Z2242,(R (R Z6797 u30 30) u94 94),Z2242,Z2242⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,(R (R (R Z4575 u56 56) u96 96) u120 120),Z774,Z774⟩,⟨Z1772,(R (R (R Z5469 u56 56) u96 96) u120 120),Z1772,Z1772⟩,⟨Z2485,(R Z7303 u16 16),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1023,(R Z4849 u96 96),Z1023,Z1023⟩,⟨Z1950,(R (R Z5748 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2670,(R (R Z7579 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z375 u16 16),Z3847,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1266 27),Z5034,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2088,(R (R Z6068 u30 30) u94 94),Z2088,Z2088⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4150 u78 78) u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u60 Z1432 60),(R Z5182 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2277 107),Z6869,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5601,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,Z3688,Z268,Z268⟩,⟨Z1067,(R (R Z4890 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1981,(R Z5768 u96 96),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3877,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1316,(R Z5065 u78 78),Z1316,Z1316⟩,⟨Z2175,(R (R Z6536 u30 30) u94 94),Z2175,Z2175⟩,Z2979⟩,⟨⟨Z594,(R (R (R Z4176 u56 56) u78 78) u120 120),Z594,Z594⟩,⟨Z1506,Z5262,Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R (R Z6992 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3242⟩⟩,⟨⟨⟨Z163,Z3505,Z163,Z163⟩,⟨Z927,Z4732,Z927,Z927⟩,⟨Z1859,Z5638,Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z7422 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3756,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1125 88),Z4935,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2006,(R (R Z5798 u56 56) u120 120),Z2006,Z2006⟩,⟨Z2768,(R Z7762 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z466,Z4006,Z466,Z466⟩,⟨Z1348,(R Z5116 u78 78),Z1348,Z1348⟩,⟨(R u43 Z2218 43),(R Z6715 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z616,Z4426,Z616,Z616⟩,⟨Z1582,(R (R Z5299 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R (R Z7098 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 Z631 45),Z4452,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1612 87),(R (R Z5308 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R (R Z7139 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z174,Z3524,Z174,Z174⟩,⟨Z932,Z4746,Z932,Z932⟩,⟨Z1869,Z5646,Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R Z7452 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨(R u88 Z1134 88),Z4961,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2026,(R (R Z5813 u56 56) u120 120),Z2026,Z2026⟩,⟨Z2779,(R (R Z7773 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z475,Z4032,Z475,Z475⟩,⟨(R Z1356 u94 94),(R Z5125 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z6739 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3105⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨(R Z746 u16 16),(R Z4556 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (R Z5393 u56 56) u120 120),Z1731,Z1731⟩,⟨(R Z2457 u16 16),(R (R Z7258 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z191,Z3591,Z191,Z191⟩,⟨Z1003,Z4792,Z1003,Z1003⟩,⟨Z1890,(R (R Z5728 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2616 113),Z7525,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z341,Z3813,Z341,Z341⟩,⟨(R u87 Z1190 87),(R Z5012 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2062,(R (R Z5858 u56 56) u120 120),Z2062,Z2062⟩,⟨(R u87 Z2828 87),(R (R Z7791 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4106 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2247 43),Z6843,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z812,Z4592,Z812,Z812⟩,⟨Z1778,Z5487,Z1778,Z1778⟩,⟨(R u49 Z2500 49),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨Z1029,(R Z4859 u96 96),Z1029,Z1029⟩,⟨Z1962,(R Z5755 u96 96),Z1962,Z1962⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7598 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z384,Z3860,Z384,Z384⟩,⟨Z1287,(R (R Z5043 u56 56) u120 120),Z1287,Z1287⟩,⟨(R Z2098 u120 120),(R Z6249 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u107 Z551 107),(R Z4158 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z5189 u56 56) u78 78) u120 120),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6922 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z894,Z4688,Z894,Z894⟩,⟨Z1833,(R Z5608 u96 96),Z1833,Z1833⟩,⟨Z2522,(R (R Z7382 u16 16) u64 64),Z2522,Z2522⟩⟩,⟨⟨Z273,Z3710,Z273,Z273⟩,⟨(R u87 Z1082 87),Z4903,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1986,(R Z5774 u96 96),Z1986,Z1986⟩,⟨Z2731,(R (R Z7734 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1327,(R Z5071 u78 78),Z1327,Z1327⟩,⟨Z2197,(R (R Z6578 u30 30) u94 94),Z2197,Z2197⟩,Z2992⟩,⟨⟨Z603,(R Z4214 u96 96),Z603,Z603⟩,⟨(R Z1514 u94 94),(R Z5270 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 Z659 109),(R (R Z4456 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5342 u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2361 109),(R (R Z7143 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z178,Z3555,Z178,Z178⟩,⟨(R u27 Z944 27),(R Z4751 u78 78),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1877,(R Z5708 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3767,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4985,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2044,(R (R Z5828 u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2783 u120 120),(R (R Z7777 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z481,(R (R Z4036 u56 56) u120 120),Z481,Z481⟩,⟨(R u27 Z1362 27),(R Z5143 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z752,(R Z4566 u96 96),Z752,Z752⟩,⟨Z1754,(R (R Z5414 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2477,(R (R Z7263 u30 30) u94 94),Z2477,Z2477⟩⟩,⟨⟨(R u1 Z200 1),Z3614,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1016 88),(R (R Z4809 u56 56) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 Z1918 109),Z5736,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2636 60),(R (R Z7533 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3820,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5016 u96 96),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2076,(R (R Z5865 u56 56) u120 120),Z2076,Z2076⟩,⟨(R Z2834 u120 120),(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4120,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1425,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1425,Z1425⟩,⟨(R u43 Z2251 43),(R (R Z6850 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4616,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1782,(R (R Z5495 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R Z7357 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3671,Z256,Z256⟩,⟨(R u88 Z1033 88),(R (R (R Z4864 u56 56) u96 96) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1968,(R Z5760 u96 96),Z1968,Z1968⟩,⟨(R u49 Z2686 49),(R (R Z7602 u30 30) u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z388,Z3864,Z388,Z388⟩,⟨Z1305,(R (R Z5053 u56 56) u120 120),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6316 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z2959 60)⟩,⟨⟨Z579,(R Z4167 u78 78),Z579,Z579⟩,⟨Z1477,(R (R Z5218 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u45 Z2310 45),(R Z6928 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3211⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z906,Z4705,Z906,Z906⟩,⟨Z1843,(R Z5612 u96 96),Z1843,Z1843⟩,⟨(R u49 Z2526 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,⟨Z1101,(R Z4913 u78 78),Z1101,Z1101⟩,⟨Z1990,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨Z2751,(R (R Z7738 u30 30) u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z5082 u78 78),Z1335,Z1335⟩,⟨Z2203,(R (R Z6588 u30 30) u94 94),Z2203,Z2203⟩,(R Z2996 u124 124)⟩,⟨⟨Z609,(R (R Z4239 u56 56) u120 120),Z609,Z609⟩,⟨Z1518,(R Z5275 u96 96),Z1518,Z1518⟩,⟨(R u109 Z2328 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z665 u78 78),Z4533,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5373 u96 96),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7193 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z183,Z3566,Z183,Z183⟩,⟨(R Z986 u91 91),(R Z4760 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1882,(R Z5712 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z330,Z3774,Z330,Z330⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5002 u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2049,Z5837,Z2049,Z2049⟩,⟨Z2801,(R (R Z7782 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z488,(R Z4050 u78 78),Z488,Z488⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R Z5149 u78 78) u96 96),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2239 107),Z6788,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z758,(R Z4572 u96 96),Z758,Z758⟩,⟨Z1769,Z5456,Z1769,Z1769⟩,⟨Z2482,(R Z7297 u16 16),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1020 88),Z4830,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u109 Z1931 109),(R (R Z5743 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2648 60),(R (R Z7537 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z357,Z3830,Z357,Z357⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨Z2082,(R (R Z5996 u30 30) u94 94),Z2082,Z2082⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z521 43),(R Z4140 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1429 60),(R Z5178 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2272 107),(R (R Z6854 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3185⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4636 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1801 43),(R (R Z5504 u56 56) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨(R Z1063 u23 23),Z4876,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1973,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z7696 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3874,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1310,(R Z5060 u78 78),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6416 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2965⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4173 u56 56) u78 78) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z5243 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3238⟩⟩,⟨⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z923,(R (R Z4716 u56 56) u120 120),Z923,Z923⟩,⟨Z1853,(R (R Z5621 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z7405,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3724,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1121 u24 24) u30 30),Z4926,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1994,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1994,Z1994⟩,⟨(R Z2757 u56 56),(R Z7747 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,⟨Z1342,(R Z5097 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2212 43),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z613,(R (R Z4298 u56 56) u120 120),Z613,Z613⟩,⟨Z1576,(R (R Z5288 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R (R Z7067 u16 16) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4539 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5377 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7239 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z187,Z3575,Z187,Z187⟩,⟨Z993,(R (R Z4780 u56 56) u120 120),Z993,Z993⟩,⟨Z1886,Z5720,Z1886,Z1886⟩,⟨(R u113 Z2603 113),(R Z7482 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3799,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5007,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2054,(R (R Z5849 u56 56) u120 120),Z2054,Z2054⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7787 u30 30) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z500,(R Z4084 u96 96),Z500,Z500⟩,⟨(R u27 Z1414 27),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2243 43),Z6801,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z775,(R (R (R Z4576 u56 56) u96 96) u120 120),Z775,Z775⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨Z2486,(R Z7310 u16 16),Z2486,Z2486⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,Z4854,Z1025,Z1025⟩,⟨Z1953,(R (R Z5749 u56 56) u120 120),Z1953,Z1953⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7588 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3848,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1267 27),(R (R Z5038 u56 56) u120 120),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2090,(R Z6098 u64 64),Z2090,Z2090⟩,Z2942⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4152 u78 78) u96 96),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 Z1433 60),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2298 45),(R Z6877 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4677 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z5602,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z269,Z3690,Z269,Z269⟩,⟨(R Z1068 u23 23),(R (R Z4894 u56 56) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1982,(R Z5769 u96 96),Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z397,Z3878,Z397,Z397⟩,⟨Z1317,(R Z5066 u78 78),Z1317,Z1317⟩,⟨Z2176,(R (R Z6569 u30 30) u94 94),Z2176,Z2176⟩,Z2982⟩,⟨⟨Z596,(R Z4182 u78 78),Z596,Z596⟩,⟨Z1507,Z5263,Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z7000 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3244⟩⟩,⟨⟨⟨Z164,Z3506,Z164,Z164⟩,⟨Z928,Z4736,Z928,Z928⟩,⟨Z1861,(R (R Z5639 u56 56) u120 120),Z1861,Z1861⟩,⟨(R u113 Z2550 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3758,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1127,Z4936,Z1127,Z1127⟩,⟨Z2017,(R (R Z5803 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2769,(R Z7765 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,⟨Z1349,(R (R Z5117 u78 78) u96 96),Z1349,Z1349⟩,⟨(R u43 Z2223 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z617,(R Z4429 u96 96),Z617,Z617⟩,⟨(R u27 Z1584 27),Z5301,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2336 45),(R (R Z7128 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37994 ok37994)
