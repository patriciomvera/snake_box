import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s26037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774711505823563816) (lf 90117) (lf 90117)) (node (lf 11879702671) (lf 9371846803936382615596) (lf 11879702671) (lf 11879702671)) (node (lf 133055538446547) (lf 74773770321928) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727732084845) (lf 1062957271447568452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3020136465) (lf 981886984287633466) (lf 3020136465) (lf 3020136465)) (node (lf 3825639465) (lf 111061479989322) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 675621310516346900) (lf 6241820749) (lf 6241820749)) (lf 3211543)) (node (node (lf 47832447000599) (lf 7527046280379342618640) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 1062938032812687382) (lf 516153) (lf 516153)) (node (lf 66528037642281) (lf 107756703236132) (lf 66528037642281) (lf 66528037642281)) (lf 3195211)) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 1053962173398221003) (lf 141303082745906) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 134706483601589) (lf 1062957271447273510) (lf 134706483601589) (lf 134706483601589)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 810742501865848876) (lf 4630683653) (lf 4630683653)) (node (lf 16174686383) (lf 8043708253324154880046) (lf 16174686383) (lf 16174686383)) (node (lf 134154714497172) (lf 882780300735184904) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816759) (lf 1108015258624950376) (lf 17114816759) (lf 17114816759))) (node (node (lf 87420906365067) (lf 963883580894396494) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 74773770280968) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1098959680723795988) (lf 14967070935) (lf 14967070935)) (lf 3473695)) (node (node (lf 1253401) (lf 9372062961325334003728) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 115454224138273) (lf 1548449) (lf 1548449)) (node (lf 1639378441399271468) (lf 137447141097508) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424599)) (node (node (lf 2751782919) (lf 9372026939125384740892) (lf 2751782919) (lf 2751782919)) (node (lf 129756131049668) (lf 1107996569813041226) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523817079) (lf 135247849914406) (lf 8523817079) (lf 8523817079)) (lf 900809545336029200))) (node (node (node (lf 22541666230281) (lf 918829992434565166) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 9372080996614564446262) (lf 64324987412517) (lf 64324987412517)) (node (lf 14967038103) (lf 675618016410648590) (lf 14967038103) (lf 14967038103)) (lf 3187075)) (node (node (lf 82209907429036952849072136) (lf 1135043456478969976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 1157540562485264398) (lf 8389107741) (lf 8389107741)) (node (lf 761889) (lf 9003074038853966594068) (lf 761889) (lf 761889)) (lf 3309867)) (node (node (lf 14698143901) (lf 6420178589958019465240) (lf 14698143901) (lf 14698143901)) (node (lf 125907840344261) (lf 3355754529) (lf 125907840344261) (lf 125907840344261)) (node (lf 16174932143) (lf 1107996566926999588) (lf 16174932143) (lf 16174932143)) (lf 3260781)) (node (node (lf 89464347826477860678565896) (lf 7822203200455068467230) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972559) (lf 639585917232857096) (lf 14966972559) (lf 14966972559)) (node (lf 1117028513516011702) (lf 1062957271447273514) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 837759151089598488))) (node (node (node (lf 110512261243017) (lf 1144013272338382900) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307680295) (lf 9372026966613175435342) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072694859) (lf 909805195020812302) (lf 67626072694859) (lf 67626072694859)) (lf 3211529)) (node (node (lf 117108525703317) (lf 7600761199080276983824) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309039) (lf 909815645347594260) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 82470351749142) (lf 1990819) (lf 1990819)) (lf 3440961)) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 12101532535098593321028) (lf 10804936746) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16846332147) (lf 6979665958) (lf 16846332147) (lf 16846332147)) (lf 3424633)) (node (node (lf 3020251173) (lf 7527046293573482151976) (lf 3020251173) (lf 3020251173)) (node (lf 16174948557) (lf 74769341120520) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 107759119401010) (lf 69827377979451) (lf 69827377979451)) (lf 756694358199435294)))) (node (node (node (node (lf 1335429) (lf 837761900606865448) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 9150539918246993887276) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158341) (lf 1125974681820905480) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 9003074065242245660740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9887797121270329458692) (lf 963880282359513160) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 8120639513) (lf 1157506477221642248) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 81366679322644) (lf 8389369885) (lf 8389369885)) (lf 3408153)) (node (node (lf 10256777031044749778950) (lf 7527055287578597376016) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 499745) (lf 1107967979624341526) (lf 499745) (lf 499745)) (node (lf 16846266603) (lf 129749620146212) (lf 16846266603) (lf 16846266603)) (lf 3342667)) (node (node (lf 1319069) (lf 8043555121041219354652) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 945863684692525124) (lf 1679437) (lf 1679437)) (node (lf 136905641205973) (lf 945866977925742630) (lf 136905641205973) (lf 136905641205973)) (lf 3473791))) (node (node (node (lf 13221666949) (lf 927836092177694764) (lf 13221666949) (lf 13221666949)) (node (lf 11879653521) (lf 9371765743541136310324) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254355) (lf 9076707886164538376200) (lf 65426915254355) (lf 65426915254355)) (lf 17114816703)) (node (node (lf 113810124972175) (lf 1135023665269669972) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104751533025091634) (lf 1098966828892192776) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038159) (lf 81370840186900) (lf 14967038159) (lf 14967038159)) (lf 3227941)) (node (node (lf 84628054252200188107210772) (lf 6346382606463792283672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105529) (lf 129749620129825) (lf 2105529) (lf 2105529)) (node (lf 139104396091565) (lf 6979731492) (lf 139104396091565) (lf 139104396091565)) (lf 3490139)) (node (node (lf 10846928735012546469894) (lf 6420223629252828135454) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12322848423588720623630) (lf 1157560358258262098) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8121147447) (lf 1126029657402867750) (lf 8121147447) (lf 8121147447)) (lf 963859940119330832))) (node (node (node (lf 79790579942186610048679940) (lf 1080959579020197934) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93091568025198314593337364) (lf 9371909869724328706120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401673) (lf 1062927584633061390) (lf 5973401673) (lf 5973401673)) (lf 3260675)) (node (node (lf 936845490254913678) (lf 5829855753602429288464) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091067) (lf 1157559254183215118) (lf 16980091067) (lf 16980091067)) (node (lf 106390194915959185433296928) (lf 1107967979624366102) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227955)) (node (node (lf 12550660235) (lf 8043492068447412797464) (lf 12550660235) (lf 12550660235)) (node (lf 1026937276964864197) (lf 115454224154657) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 139654084772014) (lf 129749620686884) (lf 139654084772014) (lf 139654084772014)) (lf 3408241)) (node (node (lf 12349415560) (lf 7822230222052832739358) (lf 12349415560) (lf 12349415560)) (node (lf 5436465225) (lf 666607514191822856) (lf 5436465225) (lf 5436465225)) (node (lf 66528440393817) (lf 111057654333482) (lf 66528440393817) (lf 66528440393817)) (lf 963859940656201752))) (node (node (node (lf 900812294652502148) (lf 927841589735833654) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 65424633258007) (lf 9372081013107238862932) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967070931) (lf 882783596854001678) (lf 14967070931) (lf 14967070931)) (lf 3293453)) (node (node (lf 117108525670533) (lf 6198817656675055681552) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341871) (lf 1157559254585868308) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 882787997316579350) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 10551960966121102950414) (lf 9371909843336049639448) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 14027399365) (lf 6979665953) (lf 14027399365) (lf 14027399365)) (node (lf 16846315731) (lf 137447141097510) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 7315234853) (lf 9371909852132142661672) (lf 7315234853) (lf 7315234853)) (node (lf 16174948497) (lf 909801896485879816) (lf 16174948497) (lf 16174948497)) (node (lf 1702428837122097210) (lf 1107996566926999602) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 819744752982736926)))) (node (node (node (node (lf 73733) (lf 954855490918711336) (lf 73733) (lf 73733)) (node (lf 3288702993) (lf 9371909854331165917228) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 74773770354696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153060609606975676) (lf 1098989367538286666) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 25839664226311) (lf 1144024267454660680) (lf 25839664226311) (lf 25839664226311)) (node (lf 16711622839) (lf 74769341095944) (lf 16711622839) (lf 16711622839)) (node (lf 8523604059) (lf 1062930883167944724) (lf 8523604059) (lf 8523604059)) (lf 3375389)) (node (node (lf 100615985504407) (lf 9371765723749927010320) (lf 100615985504407) (lf 100615985504407)) (node (lf 96718788214909369626001440) (lf 10804838436) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16846250187) (lf 3355787300) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 1315079681447624741) (lf 7822230220953321111580) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59929625469003) (lf 1098986072023400516) (lf 59929625469003) (lf 59929625469003)) (node (lf 134705544077493) (lf 1107996566926999590) (lf 134705544077493) (lf 134705544077493)) (lf 734172510832263184))) (node (node (node (lf 2617319431) (lf 1080958479508570156) (lf 2617319431) (lf 2617319431)) (node (lf 1378133375436881971) (lf 9372062981116543303732) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65427317907479) (lf 1107960283043528712) (lf 65427317907479) (lf 65427317907479)) (lf 1056893)) (node (node (lf 927837190414786698) (lf 1135024764781297750) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 78067741761550) (lf 137451705696443) (lf 137451705696443)) (node (lf 14966972575) (lf 909808495569223700) (lf 14966972575) (lf 14966972575)) (lf 3211559)) (node (node (lf 101715094462613) (lf 7379400274593406222360) (lf 101715094462613) (lf 101715094462613)) (node (lf 9445588753034933305504) (lf 135247849357345) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9298240007368016167116) (lf 107759119400996) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440993)) (node (node (lf 57727112241189) (lf 6420241643651337650206) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712335) (lf 141304022384744) (lf 1712335) (lf 1712335)) (node (lf 69826975031351) (lf 111055640870954) (lf 69826975031351) (lf 69826975031351)) (lf 1144003925214478352))) (node (node (node (lf 92918464454789) (lf 900818892459933748) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098981675520925844) (lf 8855419052257054507084) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120901717) (lf 882783596853903374) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 15944596496389) (lf 6641512492847125954576) (lf 15944596496389) (lf 15944596496389)) (node (lf 12684992669) (lf 725162013311025172) (lf 12684992669) (lf 12684992669)) (node (lf 2105553) (lf 882787994900414486) (lf 2105553) (lf 2105553)) (lf 3375413)) (node (node (lf 119857371906186) (lf 8043537104443686584344) (lf 119857371906186) (lf 119857371906186)) (node (lf 1026937276964839556) (lf 10805379110) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974385) (lf 1099008059235991588) (lf 1974385) (lf 1974385)) (lf 3506545)) (node (node (lf 25841543503883) (lf 7896044219945569435678) (lf 25841543503883) (lf 25841543503883)) (node (lf 7583965257) (lf 9076464691784659927048) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 115455700910122) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1144003925751349272))) (node (node (node (lf 352267) (lf 1080963977066709046) (lf 352267) (lf 352267)) (node (lf 135252682408119) (lf 9150666044325327929434) (lf 135252682408119) (lf 135252682408119)) (node (lf 138003407855819) (lf 909805197034340366) (lf 138003407855819) (lf 138003407855819)) (lf 3375377)) (node (node (lf 954848893111279748) (lf 6862900443329807499280) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819325087) (lf 88520752676886) (lf 12819325087) (lf 12819325087)) (node (lf 196820501069862) (lf 1062931982680129558) (lf 196820501069862) (lf 196820501069862)) (lf 3293509)) (node (node (lf 10671546511) (lf 9372062965723380514840) (lf 10671546511) (lf 10671546511)) (node (lf 114362699776136) (lf 141303082745898) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727597867061) (lf 6979731494) (lf 68727597867061) (lf 68727597867061)) (lf 3309947)) (node (node (lf 129754989985965) (lf 7527055302971760164908) (lf 129754989985965) (lf 129754989985965)) (node (lf 1522266157846528083) (lf 1098953083654012936) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067032763) (lf 134148204068914) (lf 139105067032763) (lf 139105067032763)) (lf 927831144039825438)))) (node (node (node (node (lf 172037) (lf 1116985077504344104) (lf 172037) (lf 172037)) (node (lf 7583703057) (lf 9372062976718496792620) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319253) (lf 1062924286098292744) (lf 134704470319253) (lf 134704470319253)) (node (lf 14093889002893577470014) (lf 1098993765584797778) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 43433863536647) (lf 1080976071694614604) (lf 43433863536647) (lf 43433863536647)) (node (lf 12416524441) (lf 1157532865501102088) (lf 12416524441) (lf 12416524441)) (node (lf 6376054815) (lf 882786895388786708) (lf 6376054815) (lf 6376054815)) (lf 3522845)) (node (node (lf 100066162573463) (lf 9371864802941729341456) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564833) (lf 10804936740) (lf 1564833) (lf 1564833)) (node (lf 62129722466349) (lf 6979665956) (lf 62129722466349) (lf 62129722466349)) (lf 3342675)) (node (node (lf 30239724216359) (lf 7822338307344378200092) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315497029) (lf 141300801011786) (lf 7315497029) (lf 7315497029)) (node (lf 9150688575524852891828) (lf 1108000964973576230) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 783715955024183312))) (node (node (node (lf 1122313) (lf 810743601377476654) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9371900852629469298742) (lf 1482805) (lf 1482805)) (node (lf 16577650899) (lf 666610813532012558) (lf 16577650899) (lf 16577650899)) (lf 2105597)) (node (node (lf 1140973577) (lf 1144034163059310682) (lf 1140973577) (lf 1140973577)) (node (lf 4094074925) (lf 882794047180668942) (lf 4094074925) (lf 4094074925)) (node (lf 778321) (lf 1062930883168501780) (lf 778321) (lf 778321)) (lf 3522857)) (node (node (lf 828750302635278472) (lf 8855139800492854706200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1459208065542299652) (lf 141304022384676) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9298226494919463764140) (lf 945866977925742628) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539297)) (node (node (lf 57728185999397) (lf 8855211861385427648542) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695947) (lf 1157560360539963508) (lf 1695947) (lf 1695947)) (node (lf 140204444672183) (lf 137447141163050) (lf 140204444672183) (lf 140204444672183)) (lf 774708756306296856))) (node (node (node (lf 110512261111941) (lf 963869287243235380) (lf 110512261111941) (lf 110512261111941)) (node (lf 1499191) (lf 9298239989218691383372) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 1062927584633077774) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 10182981059645284720644) (lf 7895891089861657165840) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228341815) (lf 81366410862612) (lf 4228341815) (lf 4228341815)) (node (lf 1990885) (lf 1062931982679588886) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 1286173) (lf 8043555118842196099096) (lf 1286173) (lf 1286173)) (node (lf 1753288) (lf 134148203528225) (lf 1753288) (lf 1753288)) (node (lf 16175177937) (lf 3355787302) (lf 16175177937) (lf 16175177937)) (lf 3309941)) (node (node (lf 1342104577880973322) (lf 9371900839435329765406) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027448521) (lf 675614714251886600) (lf 14027448521) (lf 14027448521)) (node (lf 140754200477880) (lf 135247849914410) (lf 140754200477880) (lf 140754200477880)) (lf 819744752848519196))) (node (node (node (lf 5033517067) (lf 918836589504331834) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 9372081028500401651824) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1098956382189453326) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178773)) (node (node (lf 1237015) (lf 8043492064049366286352) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 909815645481811990) (lf 17114325175) (lf 17114325175)) (node (lf 8121032777) (lf 9076897045045469675542) (lf 8121032777) (lf 8121032777)) (lf 3424585)) (node (node (lf 14966579343) (lf 7379409283991684235292) (lf 14966579343) (lf 14966579343)) (node (lf 1486237360290627659) (lf 141303753916458) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1675405039931916340) (lf 137447141163046) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3416479)) (node (node (lf 26941189349415) (lf 9150395803058917769260) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 74770146443272) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034554964132026) (lf 1126035154961088562) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1080953531370700830))))) (node (node (node (node (node (lf 90119) (lf 783718705078321192) (lf 90119) (lf 90119)) (node (lf 12819226767) (lf 8043699245025388494892) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 1062924286098194440) (lf 1744981) (lf 1744981)) (node (lf 68727732084797) (lf 1098986069003403332) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5167620113) (lf 1144016570873266234) (lf 5167620113) (lf 5167620113)) (node (lf 3825639449) (lf 17247830049) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 675621314945531924) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 30238650327047) (lf 7600833256674315042832) (lf 30238650327047) (lf 30238650327047)) (node (lf 516145) (lf 1157554856673509398) (lf 516145) (lf 516145)) (node (lf 62129453998121) (lf 111055640772644) (lf 62129453998121) (lf 62129453998121)) (lf 3244363)) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 1053955576194228362) (lf 135247849472033) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104933028069) (lf 1098986069003108390) (lf 139104933028069) (lf 139104933028069)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 819749701120606252) (lf 4630814725) (lf 4630814725)) (node (lf 11879686313) (lf 9372026949020989390894) (lf 11879686313) (lf 11879686313)) (node (lf 1098995421161226388) (lf 9076680864566774104072) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204578889951) (lf 1108019656671527016) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 96216999387275) (lf 981897979403911246) (lf 96216999387275) (lf 96216999387275)) (node (lf 33539064487979) (lf 88519813693448) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967070927) (lf 1107966880112754708) (lf 14967070927) (lf 14967070927)) (lf 3490079)) (node (node (lf 13745439023113) (lf 9372080975723843518480) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105533) (lf 115459526115364) (lf 2105533) (lf 2105533)) (node (lf 139104396091627) (lf 107756703334436) (lf 139104396091627) (lf 139104396091627)) (lf 3359067)) (node (node (lf 3691372583) (lf 9372062967922403770396) (lf 3691372583) (lf 3691372583)) (node (lf 129756332400836) (lf 1126010968322555978) (lf 129756332400836) (lf 129756332400836)) (node (lf 69827109511255) (lf 137447141605414) (lf 69827109511255) (lf 69827109511255)) (lf 918823943845543952))) (node (node (node (lf 40133852274697) (lf 927837191689322542) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 8043699252721969889338) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 78067876003854) (lf 16577650839) (lf 16577650839)) (lf 3195139)) (node (node (lf 114908697059465) (lf 1144050655733727352) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107381) (lf 141296774479886) (lf 12685107381) (lf 12685107381)) (node (lf 729169) (lf 82465922514966) (lf 729169) (lf 729169)) (lf 3326251)) (node (node (lf 12550643851) (lf 6641539518842936737816) (lf 12550643851) (lf 12550643851)) (node (lf 112713432342661) (lf 8657453094) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114685647) (lf 1126010965704917028) (lf 17114685647) (lf 17114685647)) (lf 3309933)) (node (node (lf 101166882300040) (lf 8043564129339985739806) (lf 101166882300040) (lf 101166882300040)) (node (lf 1695887) (lf 639585920856735752) (lf 1695887) (lf 1695887)) (node (lf 1144050111280234678) (lf 1107993268392067114) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 900809545872900120))) (node (node (node (lf 756688309946753156) (lf 837769597188259894) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 65425170161715) (lf 9371909876321398472788) (lf 65425170161715) (lf 65425170161715)) (node (lf 12765696389844770185298) (lf 78072305238030) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326217)) (node (node (lf 117108257235077) (lf 7822122127965194256400) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309023) (lf 945844442366623764) (lf 4228309023) (lf 4228309023)) (node (lf 133056612303010) (lf 1107967979624415254) (lf 133056612303010) (lf 133056612303010)) (lf 3473729)) (node (node (lf 34636696838159) (lf 8043681219631762702360) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101460473106039078920) (lf 107762944606250) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443662547) (lf 129749620178982) (lf 16443662547) (lf 16443662547)) (lf 3449251)) (node (node (lf 59926403964965) (lf 7822230227550390878248) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432081) (lf 74769609555976) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 1062957271447273522) (lf 68727731871803) (lf 68727731871803)) (lf 774708756708950046)))) (node (node (node (node (lf 1335435) (lf 900812295390167080) (lf 1335435) (lf 1335435)) (node (lf 3288719401) (lf 9298113870836938735660) (lf 3288719401) (lf 3288719401)) (node (lf 46734814781461) (lf 74770146476040) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792886373586534460) (lf 9224480030123436720196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9887797121271134765060) (lf 981894680869027912) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 12416639157) (lf 725162012505718792) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 882786895388770324) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 10256777044238889312262) (lf 8043564121643404345360) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 466993) (lf 1157560354231730198) (lf 466993) (lf 466993)) (node (lf 15906726091) (lf 134148203528228) (lf 15906726091) (lf 15906726091)) (lf 3408207)) (node (node (lf 1319065) (lf 9371720694350722990108) (lf 1319065) (lf 1319065)) (node (lf 59928820162635) (lf 141300398358596) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905641074869) (lf 111057654333478) (lf 136905641074869) (lf 136905641074869)) (lf 3506559))) (node (node (node (lf 107762072748165) (lf 954857689941966892) (lf 107762072748165) (lf 107762072748165)) (node (lf 16174686377) (lf 7822338320538517733428) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 945830695518486536) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099733975230)) (node (node (lf 113811198713999) (lf 1144030864524427348) (lf 113811198713999) (lf 113811198713999)) (node (lf 11585104751533025091626) (lf 1157559253780561928) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 17114587351) (lf 1062930883168059412) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 84628054252200188107210760) (lf 6420169582758764707864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 141303082745892) (lf 1450145) (lf 1450145)) (node (lf 132507057627309) (lf 129749620244516) (lf 132507057627309) (lf 132507057627309)) (lf 3318163)) (node (node (lf 1384489) (lf 6862945487022662680606) (lf 1384489) (lf 1384489)) (node (lf 1504253957957607438) (lf 141303082745960) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 66528440148023) (lf 1108019656671526950) (lf 66528440148023) (lf 66528440148023)) (lf 981874338628845584))) (node (node (node (lf 79791760605864921497911300) (lf 1144009973803499566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93091568025198314593222676) (lf 9372026963314640552008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901719) (lf 1098956382188896270) (lf 8120901719) (lf 8120901719)) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 6198790635077291409424) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 1107974028549603342) (lf 12685058221) (lf 12685058221)) (node (lf 1827025) (lf 1125982378402283542) (lf 1827025) (lf 1827025)) (lf 3277107)) (node (node (lf 14698143883) (lf 8855148807692109463576) (lf 14698143883) (lf 14698143883)) (node (lf 954875284611965060) (lf 115459526115366) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131957100495022) (lf 134148204068900) (lf 131957100495022) (lf 131957100495022)) (lf 3441009)) (node (node (lf 101166882300040) (lf 7379535385880762466334) (lf 101166882300040) (lf 101166882300040)) (node (lf 7583965263) (lf 666607514997129224) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393785) (lf 1062960569982205994) (lf 66528440393785) (lf 66528440393785)) (lf 981874339165716504))) (node (node (node (lf 900812294652559497) (lf 954863187500105782) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93696104730989123407855638) (lf 9372026971011221946454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003676356811) (lf 78072305303566) (lf 138003676356811) (lf 138003676356811)) (lf 3326221)) (node (node (lf 117110136348821) (lf 6346391609265000529936) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341855) (lf 1107974028952256532) (lf 8523341855) (lf 8523341855)) (node (lf 974953) (lf 909809595080851478) (lf 974953) (lf 974953)) (lf 3178821)) (node (node (lf 10551960982613844549654) (lf 8855419023669752184856) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 13490495625) (lf 8657895466) (lf 13490495625) (lf 13490495625)) (node (lf 1126035163149394130) (lf 107756703334438) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3219847)) (node (node (lf 12617908397) (lf 9372026945722454507560) (lf 12617908397) (lf 12617908397)) (node (lf 8855378520966094717072) (lf 945830694041714696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1702429936633724986) (lf 115455700910130) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 837759151492251678)))) (node (node (node (node (lf 1409359877) (lf 963862690173468712) (lf 1409359877) (lf 1409359877)) (node (lf 7583703085) (lf 9150666019036560490540) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400518164) (lf 1062924286098227208) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153060609606910140) (lf 1107996566927245386) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 25840603766799) (lf 927853684363739212) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 88519813152776) (lf 12416622761) (lf 12416622761)) (node (lf 6376087583) (lf 1125981278890655764) (lf 6376087583) (lf 6376087583)) (lf 3391773)) (node (node (lf 118208171548823) (lf 7527109330774125920272) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 8657354788) (lf 1564861) (lf 1564861)) (node (lf 1941613) (lf 107756703268900) (lf 1941613) (lf 1941613)) (lf 3227987)) (node (node (lf 1315075283132653572) (lf 8043600157037493141532) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7315497035) (lf 1157560357318737988) (lf 7315497035) (lf 7315497035)) (node (lf 9298276040563618513108) (lf 115455700910118) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 734173610343907344))) (node (node (node (lf 1543626759) (lf 1116987276527599660) (lf 1543626759) (lf 1543626759)) (node (lf 168228903354419) (lf 9372080995515052818484) (lf 168228903354419) (lf 168228903354419)) (node (lf 103367511432038939215151126) (lf 1125974681821446152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056889)) (node (node (lf 927837191354318991) (lf 1144031964036055126) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 88520215789582) (lf 4094124085) (lf 4094124085)) (node (lf 17114587295) (lf 9076707892761608142868) (lf 17114587295) (lf 17114587295)) (lf 3408169)) (node (node (lf 101715094462601) (lf 7526974227183351070744) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 141303753916452) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167084) (lf 1062957271447273508) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473761)) (node (node (lf 57727112241161) (lf 7379472335485979164702) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448463) (lf 1157559260491448428) (lf 14027448463) (lf 14027448463)) (node (lf 7986667575) (lf 115454224252970) (lf 7986667575) (lf 7986667575)) (lf 734172511369134104))) (node (node (node (lf 110510650499205) (lf 918833290969448500) (lf 110510650499205) (lf 110510650499205)) (node (lf 134152768102548) (lf 9150566957436944203852) (lf 134152768102548) (lf 134152768102548)) (node (lf 5973385241) (lf 909805195020779534) (lf 5973385241) (lf 5973385241)) (lf 3416479)) (node (node (lf 29139004497941) (lf 6862873421732043227152) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 81366276644884) (lf 16980091053) (lf 16980091053)) (node (lf 1712289) (lf 909809593067290646) (lf 1712289) (lf 1712289)) (lf 3424565)) (node (node (lf 119859250970780) (lf 6641602569237720039448) (lf 119859250970780) (lf 119859250970780)) (node (lf 14430101705) (lf 8657895462) (lf 14430101705) (lf 14430101705)) (node (lf 13577380161132188794928) (lf 1126029657402867748) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3539313)) (node (node (lf 32438613270539) (lf 9297996769550045495326) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436416017) (lf 9224038644374604775432) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 1108000964973576234) (lf 136905775554745) (lf 136905775554745)) (lf 734173611149213724))) (node (node (node (lf 614411) (lf 1116992774085738550) (lf 614411) (lf 614411)) (node (lf 1107989974287310998) (lf 9372026973210245202010) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698569931) (lf 8707773007988211138574) (lf 14698569931) (lf 14698569931)) (lf 3440913)) (node (node (lf 954862087519273109) (lf 7526983229984559317008) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325179) (lf 88520752709654) (lf 17114325179) (lf 17114325179)) (node (lf 8121098345) (lf 1098960780235964438) (lf 8121098345) (lf 8121098345)) (lf 3342661)) (node (node (lf 12819095703) (lf 9372080980121890029592) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 134151224066090) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 129749620244518) (lf 66528305913909) (lf 66528305913909)) (lf 3342715)) (node (node (lf 15839232173) (lf 7379508371979579588652) (lf 15839232173) (lf 15839232173)) (node (lf 185823237144659) (lf 1107960283042971656) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204578660539) (lf 135247849914418) (lf 140204578660539) (lf 140204578660539)) (lf 954852741804097566)))) (node (node (node (node (lf 303109) (lf 1134999476013858856) (lf 303109) (lf 303109)) (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 134704470204565) (lf 1098953083654127624) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711704186634616894) (lf 1108000964973756498) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 43433863667727) (lf 1117004868713644108) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 909815644542287880) (lf 16711622825) (lf 16711622825)) (node (lf 8523604047) (lf 945837291111497748) (lf 8523604047) (lf 8523604047)) (lf 3359007)) (node (node (lf 117658348617879) (lf 8043708236831480463376) (lf 117658348617879) (lf 117658348617879)) (node (lf 2105535) (lf 107756703219745) (lf 2105535) (lf 2105535)) (node (lf 68726792233005) (lf 129749620178980) (lf 68726792233005) (lf 68726792233005)) (lf 3391829)) (node (node (lf 25841275035655) (lf 9371900838335818137628) (lf 25841275035655) (lf 25841275035655)) (node (lf 130305886871749) (lf 1062960573539254346) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298262528114529304756) (lf 1126015363751493670) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 810737552788455440))) (node (node (node (lf 13745036271623) (lf 819750800632234030) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339638579237) (lf 9371909859828724056118) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 666610817155891214) (lf 14430134423) (lf 14430134423)) (lf 2105593)) (node (node (lf 3288473615) (lf 1117024659922944112) (lf 3288473615) (lf 3288473615)) (node (lf 8389107765) (lf 1157532865903755278) (lf 8389107765) (lf 8389107765)) (node (lf 1056863) (lf 1098959680724336660) (lf 1056863) (lf 1056863)) (lf 3162411)) (node (node (lf 828750302635262088) (lf 9371648634557661675544) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1459212463588810756) (lf 2818883617) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9298240007367613317292) (lf 111057654333476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3359079)) (node (node (lf 57727112224777) (lf 6641611579735509680158) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197967) (lf 1157562559563251828) (lf 13893197967) (lf 13893197967)) (node (lf 140204310192311) (lf 909834881834975274) (lf 140204310192311) (lf 140204310192311)) (lf 783715955561054232))) (node (node (node (lf 92919001391241) (lf 981883685752750132) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339772796967) (lf 9372026965513663807564) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1098956382188912654) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 10182981059645553156100) (lf 8043465042451602014224) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4228341807) (lf 88520618491924) (lf 4228341807) (lf 4228341807)) (node (lf 1876131) (lf 1098960780235423766) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 10478164998020239958036) (lf 9371720692151699734552) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1753294) (lf 135247849373729) (lf 1753294) (lf 1753294)) (node (lf 16174948529) (lf 107756703268902) (lf 16174948529) (lf 16174948529)) (lf 3211639)) (node (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 675614717875765256) (lf 16174948559) (lf 16174948559)) (node (lf 140754200461496) (lf 137447141605418) (lf 140754200461496) (lf 140754200461496)) (lf 918823944650850332))) (node (node (node (lf 1171595) (lf 927843788759089210) (lf 1171595) (lf 1171595)) (node (lf 3825655861) (lf 9372081032898448162936) (lf 3825655861) (lf 3825655861)) (node (lf 6241869909) (lf 1107963581578412046) (lf 6241869909) (lf 6241869909)) (lf 3277077)) (node (node (lf 17044108140551) (lf 9297870661063897497616) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819226783) (lf 945844442500841494) (lf 12819226783) (lf 12819226783)) (node (lf 8121032745) (lf 9224480004834669281302) (lf 8121032745) (lf 8121032745)) (lf 3457353)) (node (node (lf 8191210140627843072142) (lf 7526983236581629083676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486230763086635018) (lf 107762944606258) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1675407238955171892) (lf 909834881834975270) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3441021)) (node (node (lf 26941189349391) (lf 9297969755648862617644) (lf 26941189349391) (lf 26941189349391)) (node (lf 119861130461395) (lf 882780298319020040) (lf 119861130461395) (lf 119861130461395)) (node (lf 9298289549712696230074) (lf 7748542345840383574084) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1116982328389730334))))) (node (node (node (node (node (lf 141837671120900) (lf 810740302842593320) (lf 141837671120900) (lf 141837671120900)) (node (lf 104465417232526) (lf 9298077842039919706156) (lf 104465417232526) (lf 104465417232526)) (node (lf 48933972369477) (lf 1098953083654029320) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329235005) (lf 1107993268392362052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5167751185) (lf 918844286085726280) (lf 5167751185) (lf 5167751185)) (node (lf 8120639541) (lf 725157614459142152) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 9076473705580984451092) (lf 6241820701) (lf 6241820701)) (lf 3326231)) (node (node (lf 47832447049751) (lf 8043555114444149587984) (lf 47832447049751) (lf 47832447049751)) (node (lf 516129) (lf 1098966829831716886) (lf 516129) (lf 516129)) (node (lf 66527500509225) (lf 115454224154660) (lf 66527500509225) (lf 66527500509225)) (lf 3260747)) (node (node (lf 270353) (lf 9371657643955939688476) (lf 270353) (lf 270353)) (node (lf 1053962173263995018) (lf 141303753916466) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104933028053) (lf 1107993268392067110) (lf 139104933028053) (lf 139104933028053)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 837764099630121004) (lf 10000343173) (lf 10000343173)) (node (lf 11879686289) (lf 9372062977818008420398) (lf 11879686289) (lf 11879686289)) (node (lf 134154714382484) (lf 9224254817156718952456) (lf 134154714382484) (lf 134154714382484)) (node (lf 140204578889919) (lf 1126035154961088616) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 113809185431691) (lf 1144027565989544014) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638576115755) (lf 141296371826696) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114587355) (lf 81370840121364) (lf 17114587355) (lf 17114587355)) (lf 3522847)) (node (node (lf 48929945346069) (lf 5829873772398985314328) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515697) (lf 10805379108) (lf 1515697) (lf 1515697)) (node (lf 139104396091621) (lf 111055640870948) (lf 139104396091621) (lf 139104396091621)) (lf 3391835)) (node (node (lf 3154436103) (lf 9372080982320913285148) (lf 3154436103) (lf 3154436103)) (node (lf 1695823) (lf 141301337882706) (lf 1695823) (lf 1695823)) (node (lf 69827109511223) (lf 1099008059235991590) (lf 69827109511223) (lf 69827109511223)) (lf 927831143100301328))) (node (node (node (lf 40134926016521) (lf 954858789453594670) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299813) (lf 9298077849736501100602) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 78068144439310) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227907)) (node (node (lf 114910844559503) (lf 1144052854756982908) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107373) (lf 1062938032275816462) (lf 12685107373) (lf 12685107373)) (node (lf 729121) (lf 909809593067274262) (lf 729121) (lf 729121)) (lf 3162419)) (node (node (lf 14698127499) (lf 6862900447727854010392) (lf 14698127499) (lf 14698127499)) (node (lf 117111478853765) (lf 107756703236129) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114456239) (lf 115455700910116) (lf 17114456239) (lf 17114456239)) (lf 3342701)) (node (node (lf 12349472937) (lf 9371729702649489375262) (lf 12349472937) (lf 12349472937)) (node (lf 1712209) (lf 8707502788712033533960) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1126007667169984554) (lf 2039929) (lf 2039929)) (lf 918823944382414872))) (node (node (node (lf 900803498022609028) (lf 900819991971561526) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 30239992635415) (lf 9372026969911710318676) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844770185290) (lf 1062927584633110542) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3178765)) (node (node (lf 117110136316053) (lf 7895909104260166680592) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341879) (lf 141297177133076) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 82470351814678) (lf 16443613413) (lf 16443613413)) (lf 3506497)) (node (node (lf 52228882882575) (lf 7822338305145354944536) (lf 52228882882575) (lf 52228882882575)) (node (lf 12101532535098593320968) (lf 111061479538730) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846348531) (lf 134148203560998) (lf 16846348531) (lf 16846348531)) (lf 3473785)) (node (node (lf 4094009387) (lf 9371765736944066543656) (lf 4094009387) (lf 4094009387)) (node (lf 16174948553) (lf 74770146426888) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 111057654333490) (lf 69827243499579) (lf 69827243499579)) (lf 783715955963707422)))) (node (node (node (node (lf 10872766596) (lf 918826693899681832) (lf 10872766596) (lf 10872766596)) (node (lf 7583703087) (lf 9371900847131911159852) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 882780298319052808) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245805) (lf 945866979402203210) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1171471) (lf 1080973872671359048) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 74769206878216) (lf 12416639145) (lf 12416639145)) (node (lf 6376087639) (lf 909808493555646484) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 84023517546408279848181766) (lf 7822230214356251344912) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 466977) (lf 1125988427595989014) (lf 466977) (lf 466977)) (node (lf 2056427) (lf 135247849373732) (lf 2056427) (lf 2056427)) (lf 3440975)) (node (node (lf 1319057) (lf 7527055294175667142684) (lf 1319057) (lf 1319057)) (node (lf 59928551710789) (lf 1062957275004371012) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664461525) (lf 1062960569982205990) (lf 139104664461525) (lf 139104664461525)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 963864889196724268) (lf 1006706695) (lf 1006706695)) (node (lf 16174686353) (lf 9150539922645040398388) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907539) (lf 1062924286098735112) (lf 65427317907539) (lf 65427317907539)) (lf 2105473)) (node (node (lf 783713206245908618) (lf 981902377450422358) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16845873339) (lf 725160913396727822) (lf 16845873339) (lf 16845873339)) (node (lf 14967038111) (lf 7453367392674450538516) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 84628054252200188107194376) (lf 6641530511643681980440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105521) (lf 134148203511841) (lf 2105521) (lf 2105521)) (node (lf 130307497500845) (lf 135247849472036) (lf 130307497500845) (lf 130307497500845)) (lf 3375457)) (node (node (lf 26940786663461) (lf 8043537107742221467678) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 141303619682408) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 1126034055449444390) (lf 8523800663) (lf 8523800663)) (lf 1080953530431176720))) (node (node (node (lf 79791760605869319544422404) (lf 819754099167117364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103366442524820) (lf 9372062992111659581512) (lf 103366442524820) (lf 103366442524820)) (node (lf 5973401625) (lf 78068144455694) (lf 5973401625) (lf 5973401625)) (lf 3318163)) (node (node (lf 936845490254913672) (lf 6346364587667236257808) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12685058205) (lf 1157560353694859278) (lf 12685058205) (lf 12685058205)) (node (lf 2105567) (lf 82466190966806) (lf 2105567) (lf 2105567)) (lf 3309875)) (node (node (lf 14698373279) (lf 9297870665461944008728) (lf 14698373279) (lf 14698373279)) (node (lf 1026932878649892996) (lf 141301337702438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 139654084542638) (lf 135247849914404) (lf 139654084542638) (lf 139654084542638)) (lf 3457393)) (node (node (lf 101166882300040) (lf 7527109338470707314718) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465169) (lf 666607518621007880) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 1098989367538040874) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116982327987077144))) (node (node (node (lf 1138699) (lf 963870386754863158) (lf 1138699) (lf 1138699)) (node (lf 135802102669463) (lf 9372062999808240975958) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070923) (lf 882783599270068238) (lf 14967070923) (lf 14967070923)) (lf 3260687)) (node (node (lf 117110136283269) (lf 6420178585559972954128) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325111) (lf 82465788272662) (lf 12819325111) (lf 12819325111)) (node (lf 860199) (lf 945838392099880982) (lf 860199) (lf 860199)) (lf 3227973)) (node (node (lf 10551960982613844549646) (lf 9371927857734559154200) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027399305) (lf 17247830058) (lf 14027399305) (lf 14027399305)) (node (lf 2007157) (lf 111055640870950) (lf 2007157) (lf 2007157)) (lf 3244411)) (node (node (lf 129754989985965) (lf 9372062974519473537064) (lf 129754989985965) (lf 129754989985965)) (node (lf 1728595) (lf 74773770305544) (lf 1728595) (lf 1728595)) (node (lf 140204713140443) (lf 1108000964973576242) (lf 140204713140443) (lf 140204713140443)) (lf 900809546275553310)))) (node (node (node (node (lf 2483101701) (lf 981877088682983464) (lf 2483101701) (lf 2483101701)) (node (lf 3288670225) (lf 9372026947921477763116) (lf 3288670225) (lf 3288670225)) (node (lf 134704470319301) (lf 1125974681820938248) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609204256956) (lf 9003074068540780544074) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 43432789811215) (lf 954875282128011340) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 88519813185544) (lf 12416622745) (lf 12416622745)) (node (lf 6376054863) (lf 81366679339028) (lf 6376054863) (lf 6376054863)) (lf 3440925)) (node (node (lf 118209782161559) (lf 7896044212248988041232) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564857) (lf 17247322148) (lf 1564857) (lf 1564857)) (node (lf 68727060930637) (lf 111055640805412) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)) (node (node (lf 1315079681179164676) (lf 9371765730346996776988) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5436448837) (lf 1126007669787672644) (lf 5436448837) (lf 5436448837)) (node (lf 9298276040563618513076) (lf 1062964968028782630) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 756694357259911184))) (node (node (node (lf 2617368583) (lf 1135001675037114412) (lf 2617368583) (lf 2617368583)) (node (lf 168229171789875) (lf 9371846809433940754486) (lf 168229171789875) (lf 168229171789875)) (node (lf 12618104422856315822102) (lf 9224434961141814099976) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1056881)) (node (node (lf 927837191354310794) (lf 1117012565295038554) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 88520215838734) (lf 4094124077) (lf 4094124077)) (node (lf 778333) (lf 945837292588253204) (lf 778333) (lf 778333)) (lf 3424553)) (node (node (lf 720660063086346376) (lf 7895909108658213191704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412161093) (lf 137447141048353) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855504637150434525356) (lf 1098986069003108388) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3490145)) (node (node (lf 26940786647049) (lf 7527046288075924013086) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448463) (lf 1157560360003092588) (lf 14027448463) (lf 14027448463)) (node (lf 13798732086666477617206) (lf 6979731498) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 734173610880778264))) (node (node (node (lf 92919001325701) (lf 927840490224205876) (lf 92919001325701) (lf 92919001325701)) (node (lf 134153036538004) (lf 9298140910026889052236) (lf 134153036538004) (lf 134153036538004)) (node (lf 8120901705) (lf 945833992576614414) (lf 8120901705) (lf 8120901705)) (lf 3449251)) (node (node (lf 46731190542357) (lf 7526956208386795044880) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 88520618442772) (lf 16980091037) (lf 16980091037)) (node (lf 140752388227232) (lf 945838390623125526) (lf 140752388227232) (lf 140752388227232)) (lf 3359031)) (node (node (lf 119859250954378) (lf 7527046284777389129752) (lf 119859250954378) (lf 119859250954378)) (node (lf 14362984648) (lf 17247830054) (lf 14362984648) (lf 14362984648)) (node (lf 13577380161131920359472) (lf 1108019656671526948) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178869)) (node (node (lf 1342097980676988938) (lf 7600977379558972555294) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7583965201) (lf 675614713312362504) (lf 7583965201) (lf 7583965201)) (node (lf 140754200477940) (lf 129749620686890) (lf 140754200477940) (lf 140754200477940)) (lf 774708756574732316))) (node (node (node (lf 2885804043) (lf 1144014371850010678) (lf 2885804043) (lf 2885804043)) (node (lf 135252279746710) (lf 9298276037806919712880) (lf 135252279746710) (lf 135252279746710)) (node (lf 16846119123) (lf 9076743918260092289038) (lf 16846119123) (lf 16846119123)) (lf 3457297)) (node (node (lf 954862087250813060) (lf 7822131135164449013776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292335) (lf 88520752775190) (lf 12819292335) (lf 12819292335)) (node (lf 7584161865) (lf 1107967979624923158) (lf 7584161865) (lf 7584161865)) (lf 3375433)) (node (node (lf 14966579351) (lf 6198817663272125448220) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 141303619682346) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727329169461) (lf 134148203626534) (lf 68727329169461) (lf 68727329169461)) (lf 3375485)) (node (node (lf 129754989985965) (lf 7527082324569524437036) (lf 129754989985965) (lf 129754989985965)) (node (lf 185823505580115) (lf 1125974681820889096) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372081034555501134042) (lf 1099008059235991602) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 963859941058854942)))) (node (node (node (node (lf 565253) (lf 1144006675268616232) (lf 565253) (lf 565253)) (node (lf 11879702697) (lf 9371756733043346669614) (lf 11879702697) (lf 11879702697)) (node (lf 134154714497220) (lf 7453367386077380771848) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093889002893577273406) (lf 1126015363751673938) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 81604190059559036492267526) (lf 1135019267223158860) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16711622809) (lf 945844441561317384) (lf 16711622809) (lf 16711622809)) (node (lf 6375989279) (lf 81370840088596) (lf 6375989279) (lf 6375989279)) (lf 3408159)) (node (node (lf 117659959230615) (lf 8043744265628499492880) (lf 117659959230615) (lf 117659959230615)) (node (lf 1548473) (lf 107762944606244) (lf 1548473) (lf 1548473)) (node (lf 1639378441600868396) (lf 134148203560996) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3424597)) (node (node (lf 3154452519) (lf 8043744272225569259548) (lf 3154452519) (lf 3154452519)) (node (lf 114362968260804) (lf 1157554860163170378) (lf 114362968260804) (lf 114362968260804)) (node (lf 9298276040562678857908) (lf 129749620686886) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 819744752043212816))) (node (node (node (lf 22541129293831) (lf 837765199141748782) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538661834789) (lf 9372026953419035902006) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164759) (lf 675618011981463566) (lf 135804116164759) (lf 135804116164759)) (lf 2105585)) (node (node (lf 5435957263) (lf 1135039058432458864) (lf 5435957263) (lf 5435957263)) (node (lf 4094009373) (lf 909815644944941070) (lf 4094009373) (lf 4094009373)) (node (lf 778273) (lf 1107966880113295380) (lf 778273) (lf 778273)) (lf 3244331)) (node (node (lf 10671595659) (lf 6198817661073102192664) (lf 10671595659) (lf 10671595659)) (node (lf 1459212463857246212) (lf 10804871206) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114734799) (lf 1062960569982205988) (lf 17114734799) (lf 17114734799)) (lf 3178861)) (node (node (lf 89462576903014139050622984) (lf 7379481342685233922078) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13893197967) (lf 5534662808028219293704) (lf 13893197967) (lf 13893197967)) (node (lf 1144050661371822294) (lf 945863679390810154) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 810737553325326360))) (node (node (node (lf 110511187435657) (lf 1080962877555081268) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772796951) (lf 9298276018015710412876) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 1107963581577871374) (lf 51133398278219) (lf 51133398278219)) (lf 3383707)) (node (node (lf 86321931657349) (lf 5829873768000938803216) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228341791) (lf 88520618557460) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 1107967979624382486) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 12684861589) (lf 8043564126041450856472) (lf 12684861589) (lf 12684861589)) (node (lf 1646665) (lf 141303753916454) (lf 1646665) (lf 1646665)) (node (lf 1153054011597390000) (lf 111055640805414) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3252619)) (node (node (lf 26941055131685) (lf 9372062969021915398174) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448465) (lf 8707538817509052563464) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 1099008059235991594) (lf 2056315) (lf 2056315)) (lf 963859940924637212))) (node (node (node (lf 13624270987) (lf 954865386523361338) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 88520216551438) (lf 3825655833) (lf 3825655833)) (node (lf 6241869901) (lf 1125977980356329486) (lf 6241869901) (lf 6241869901)) (lf 3293461)) (node (node (lf 30238650343447) (lf 9371657637358869921808) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 88520753217558) (lf 17114325167) (lf 17114325167)) (node (lf 7047028777) (lf 2818883620) (lf 7047028777) (lf 7047028777)) (lf 3490121)) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1318945) (lf 1318945)) (node (lf 1486237360156401674) (lf 111061479538738) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 139104933028083) (lf 945863679390810150) (lf 139104933028083) (lf 139104933028083)) (lf 3506557)) (node (node (lf 25841409253391) (lf 9371765739143089799212) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055269994707) (lf 909801896485896200) (lf 133055269994707) (lf 133055269994707)) (node (lf 9372076526007534436538) (lf 909834883848290372) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 1134996726899245086))))) (node (node (node (node (node (lf 1138821) (lf 819747502097350696) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1107960283042988040) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658288700) (lf 1126007667170279492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5167751197) (lf 927851485340483656) (lf 5167751197) (lf 5167751197)) (node (lf 8120639529) (lf 725160912994074632) (lf 8120639529) (lf 8120639529)) (node (lf 6241755165) (lf 81366410887188) (lf 6241755165) (lf 6241755165)) (lf 3375385)) (node (node (lf 10256632915856673923078) (lf 9371720687753653223440) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1056831) (lf 1157559254720086038) (lf 1056831) (lf 1056831)) (node (lf 1941739) (lf 6979633188) (lf 1941739) (lf 1941739)) (lf 3293515)) (node (node (lf 1319071) (lf 6641602571436743295004) (lf 1319071) (lf 1319071)) (node (lf 1053962173398212746) (lf 909834887673495620) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028021) (lf 1126007667169984550) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 918828892922937388) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 9372080992216517935150) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 909801898499457032) (lf 1761367) (lf 1761367)) (lf 17114816735)) (node (node (lf 96217938927759) (lf 981901277938794580) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924949035) (lf 1157554855733985288) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967070879) (lf 1125981278890704916) (lf 14967070879) (lf 14967070879)) (lf 3178789)) (node (node (lf 84626873552489231146975240) (lf 6198808653873847435288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515681) (lf 17247830052) (lf 1515681) (lf 1515681)) (node (lf 139104396091597) (lf 115454224252964) (lf 139104396091597) (lf 139104396091597)) (lf 3440987)) (node (node (lf 3691307015) (lf 6346436652957855711262) (lf 3691307015) (lf 3691307015)) (node (lf 52232104534031) (lf 1157554860700041298) (lf 52232104534031) (lf 52232104534031)) (node (lf 8121147479) (lf 1108015258624950310) (lf 8121147479) (lf 8121147479)) (lf 954852740864573456))) (node (node (node (lf 40134926082057) (lf 963865988708352046) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987297813) (lf 9372026955618059157562) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 78072305188878) (lf 5973401685) (lf 5973401685)) (lf 3252619)) (node (node (lf 114910844559497) (lf 5756068777307456864272) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107357) (lf 1098966829294845966) (lf 12685107357) (lf 12685107357)) (node (lf 663585) (lf 82470351699990) (lf 663585) (lf 663585)) (lf 3195187)) (node (node (lf 14698373277) (lf 7379409281792660979736) (lf 14698373277) (lf 14698373277)) (node (lf 117111747289221) (lf 141300800765990) (lf 117111747289221) (lf 117111747289221)) (node (lf 139654084772046) (lf 1062964968028782628) (lf 139654084772046) (lf 139654084772046)) (lf 3285391)) (node (node (lf 11812544648) (lf 6862999530218191224862) (lf 11812544648) (lf 11812544648)) (node (lf 5436465229) (lf 666607514057605128) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393833) (lf 945866977925742634) (lf 66528440393833) (lf 66528440393833)) (lf 927831143637172248))) (node (node (node (lf 900812294115631236) (lf 918834390481076278) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 65424633258023) (lf 9372062998708729348180) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003676356819) (lf 1125977980355821582) (lf 138003676356819) (lf 138003676356819)) (lf 3244301)) (node (node (lf 99516339626117) (lf 9371648630159615164432) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243487) (lf 1157554856539291668) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 1107967979624480790) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 10551816850933027094542) (lf 8043708241229526974488) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 99135754527527676485861384) (lf 115459526115370) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577880275) (lf 135247849406502) (lf 16577880275) (lf 16577880275)) (lf 3506553)) (node (node (lf 7315234859) (lf 9371846801737359360040) (lf 7315234859) (lf 7315234859)) (node (lf 14027399313) (lf 882780298319003656) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936701104218) (lf 1062960569982206002) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 810737553727979550)))) (node (node (node (node (lf 1089541) (lf 927833893154439208) (lf 1089541) (lf 1089541)) (node (lf 3288703017) (lf 8043744281021662281772) (lf 3288703017) (lf 3288703017)) (node (lf 64327135043605) (lf 909801896485928968) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345131196) (lf 1062960569982451786) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 17043571204103) (lf 1117002669690388552) (lf 17043571204103) (lf 17043571204103)) (node (lf 12416639129) (lf 88519813136392) (lf 12416639129) (lf 12416639129)) (node (lf 6376087631) (lf 81370840072212) (lf 6376087631) (lf 6376087631)) (lf 3490073)) (node (node (lf 10256777044239291965446) (lf 9371756716550672252944) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 401441) (lf 2550431777) (lf 401441) (lf 401441)) (node (lf 1925323) (lf 137447141064740) (lf 1925323) (lf 1925323)) (lf 3457359)) (node (node (lf 29140078370853) (lf 7600842270470639566876) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996997) (lf 1157554859760517188) (lf 5167996997) (lf 5167996997)) (node (lf 139104664330421) (lf 1098989367538040870) (lf 139104664330421) (lf 139104664330421)) (lf 734170311808974864))) (node (node (node (lf 1543577607) (lf 981879287706239020) (lf 1543577607) (lf 1543577607)) (node (lf 32439284441139) (lf 9372026952319524274228) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 1098953083654569992) (lf 65426781003799) (lf 65426781003799)) (lf 1056895)) (node (node (lf 927828394321764490) (lf 1117010366271782998) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16845889723) (lf 725162012908371982) (lf 16845889723) (lf 16845889723)) (node (lf 17114587343) (lf 882786897804951572) (lf 17114587343) (lf 17114587343)) (lf 3326245)) (node (node (lf 84122774184073) (lf 6862891440528599253016) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105505) (lf 141303619682340) (lf 2105505) (lf 2105505)) (node (lf 139104127393965) (lf 909834881834975268) (lf 139104127393965) (lf 139104127393965)) (lf 3408225)) (node (node (lf 22542605918217) (lf 9297915704756752678942) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 141303753916520) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 1126035154961088550) (lf 8523800631) (lf 8523800631)) (lf 1116982327450206224))) (node (node (node (lf 84122371432581) (lf 837768497676632116) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036562613) (lf 9372081006510169096264) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973385289) (lf 78068681326606) (lf 5973385289) (lf 5973385289)) (lf 3326211)) (node (node (lf 1220629) (lf 6420151563962208682000) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 1125988427059118094) (lf 16980091061) (lf 16980091061)) (node (lf 1826977) (lf 82466727837718) (lf 1826977) (lf 1826977)) (lf 3326259)) (node (node (lf 102265185861770) (lf 6346436649659320827928) (lf 102265185861770) (lf 102265185861770)) (node (lf 1026937276696404100) (lf 6979633185) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139653681889454) (lf 137447141605412) (lf 139653681889454) (lf 139653681889454)) (lf 3482023)) (node (node (lf 32438747504683) (lf 7822257243650597011486) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448785) (lf 9002677715489687502856) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 1107996566926999594) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1134996726496591896))) (node (node (node (lf 122891) (lf 981884785264377910) (lf 122891) (lf 122891)) (node (lf 104465954168982) (lf 9372081014206750490710) (lf 104465954168982) (lf 104465954168982)) (node (lf 16846151899) (lf 8707745986390446866446) (lf 16846151899) (lf 16846151899)) (lf 3293455)) (node (node (lf 810733705035423876) (lf 6641539514444890226704) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819325103) (lf 88520752660502) (lf 12819325103) (lf 12819325103)) (node (lf 974887) (lf 9076743922658138800150) (lf 974887) (lf 974887)) (lf 3260741)) (node (node (lf 86441664369572614550765582) (lf 9372026936926361485336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455598217) (lf 129753177489450) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727597867093) (lf 115454224252966) (lf 68727597867093) (lf 68727597867093)) (lf 3277179)) (node (node (lf 15839133869) (lf 9372080988917983051816) (lf 15839133869) (lf 15839133869)) (node (lf 50033618231379) (lf 1062924286098178056) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140411) (lf 129749620686898) (lf 140204713140411) (lf 140204713140411)) (lf 918823944785068062)))) (node (node (node (node (lf 4630585349) (lf 1080956280485314600) (lf 4630585349) (lf 4630585349)) (node (lf 7583703081) (lf 9298276000423524368428) (lf 7583703081) (lf 7583703081)) (node (lf 117112149942421) (lf 74773770420232) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 1062964968028962898) (lf 2089087) (lf 2089087))) (node (node (lf 43433863553039) (lf 981896879892283468) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 882794046778015752) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 81367216209940) (lf 8523604055) (lf 8523604055)) (lf 3490077)) (node (node (lf 118209782210711) (lf 7600977371862391160848) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564849) (lf 3355738145) (lf 1564849) (lf 1564849)) (node (lf 68727060930605) (lf 115454224187428) (lf 68727060930605) (lf 68727060930605)) (lf 3293523)) (node (node (lf 1315079681447600132) (lf 7527109337371195686940) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 6241755205) (lf 945866983227408458) (lf 6241755205) (lf 6241755205)) (node (lf 9298276040563618382004) (lf 1098993765584617510) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 774708755769425936))) (node (node (node (lf 2617434119) (lf 1144008874291871788) (lf 2617434119) (lf 2617434119)) (node (lf 168229171806259) (lf 9371864823832450269238) (lf 168229171806259) (lf 168229171806259)) (node (lf 14967038163) (lf 666610812726706190) (lf 14967038163) (lf 14967038163)) (lf 2105599)) (node (node (lf 1187857) (lf 1135026963804553306) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 88520215904270) (lf 8389107771) (lf 8389107771)) (node (lf 778329) (lf 8707809040083765051412) (lf 778329) (lf 778329)) (lf 3457321)) (node (node (lf 828750302635278484) (lf 8043483061248158040088) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1459212463857270853) (lf 137449758998564) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9298240007368015970476) (lf 1107993268392067108) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3514795)) (node (node (lf 57727649128485) (lf 7822194193255813709854) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 1157562559026380908) (lf 14966972619) (lf 14966972619)) (node (lf 140204444672215) (lf 135247849472042) (lf 140204444672215) (lf 140204444672215)) (lf 756694357796782104))) (node (node (node (lf 110511187370117) (lf 954862087988478004) (lf 110511187370117) (lf 110511187370117)) (node (lf 1098981675520925844) (lf 9150666036628746534988) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 5973286937) (lf 78072305205262) (lf 5973286937) (lf 5973286937)) (lf 3482023)) (node (node (lf 46732801155093) (lf 7822104113566684741648) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 141297176576020) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 82470351716374) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 119859250970762) (lf 7895981166252251250712) (lf 119859250970762) (lf 119859250970762)) (node (lf 1687752) (lf 141303082745894) (lf 1687752) (lf 1687752)) (node (lf 111225898279994892218925104) (lf 1126035154961088548) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3277173)) (node (node (lf 1342104577746755594) (lf 8043708244528061857822) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027448525) (lf 675614713446580232) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315284664) (lf 134148204068906) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 810737553593761820))) (node (node (node (lf 5033287691) (lf 900822190994817082) (lf 5033287691) (lf 5033287691)) (node (lf 135252682399894) (lf 9372063014101892137072) (lf 135252682399894) (lf 135252682399894)) (node (lf 16846119115) (lf 1062927584633618446) (lf 16846119115) (lf 16846119115)) (lf 3490065)) (node (node (lf 954862087519248516) (lf 7895918111459421437968) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292319) (lf 882794047717539862) (lf 12819292319) (lf 12819292319)) (node (lf 7584161833) (lf 1125982378402840598) (lf 7584161833) (lf 7584161833)) (lf 3408201)) (node (node (lf 12819095695) (lf 6346391615862070296604) (lf 12819095695) (lf 12819095695)) (node (lf 50032947060747) (lf 135250735710250) (lf 50032947060747) (lf 50032947060747)) (node (lf 1675407239156768820) (lf 135247849472038) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3391869)) (node (node (lf 1433647) (lf 7822230229749414133804) (lf 1433647) (lf 1433647)) (node (lf 185823505596499) (lf 74769609572360) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372081034555501134010) (lf 1108019656671526962) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 981874339568369694)))) (node (node (node (node (lf 2483200005) (lf 783720904101576748) (lf 2483200005) (lf 2483200005)) (node (lf 11879702673) (lf 7896044228741662457902) (lf 11879702673) (lf 11879702673)) (node (lf 117112082825364) (lf 7748515291257270468616) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093889002893308837950) (lf 1099008059235991656) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 81605370723245044522893318) (lf 1144026466477916236) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9150418326558640242840) (lf 1157540562082611208) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8523603999) (lf 1062930883167961108) (lf 8523603999) (lf 8523603999)) (lf 3440927)) (node (node (lf 117659959279767) (lf 9372026932528314974224) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548465) (lf 111061479538724) (lf 1548465) (lf 1548465)) (node (lf 1639371844329504812) (lf 135247849406500) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539285)) (node (node (lf 3691323431) (lf 9371909845535072895004) (lf 3691323431) (lf 3691323431)) (node (lf 129756332400842) (lf 1098989370558283850) (lf 129756332400842) (lf 129756332400842)) (node (lf 2023543) (lf 134148204068902) (lf 2023543) (lf 2023543)) (lf 837759150552727568))) (node (node (node (lf 40134925950983) (lf 900815593925050414) (lf 40134925950983) (lf 40134925950983)) (node (lf 29140480991253) (lf 9372062982216054931510) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716439) (lf 675618012786769934) (lf 16577716439) (lf 16577716439)) (lf 3162371)) (node (node (lf 5435957257) (lf 1144046257687216240) (lf 5435957257) (lf 5435957257)) (node (lf 8389107757) (lf 945844441963970574) (lf 8389107757) (lf 8389107757)) (node (lf 761945) (lf 1125981278891212820) (lf 761945) (lf 761945)) (lf 3260715)) (node (node (lf 12550660253) (lf 6346391613663047041048) (lf 12550660253) (lf 12550660253)) (node (lf 117111747322053) (lf 8657387558) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114734767) (lf 1098989367538040868) (lf 17114734767) (lf 17114734767)) (lf 3244397)) (node (node (lf 89464347826477860678582280) (lf 7527055295275178770462) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1827023) (lf 639585916427550728) (lf 1827023) (lf 1827023)) (node (lf 1144050661371822262) (lf 107759119401002) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 819744752580083736))) (node (node (node (lf 110512261177481) (lf 1135006073083625524) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508531) (lf 9372081008709192351820) (lf 65424767508531) (lf 65424767508531)) (node (lf 52232909905995) (lf 1125977980355788814) (lf 52232909905995) (lf 52232909905995)) (lf 3178761)) (node (node (lf 99516339658901) (lf 6420169578360718196752) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341883) (lf 882794047583322132) (lf 8523341883) (lf 8523341883)) (node (lf 1925283) (lf 1125982378402299926) (lf 1925283) (lf 1925283)) (lf 3408193)) (node (node (lf 103364831715476) (lf 7822230218754297856024) (lf 103364831715476) (lf 103364831715476)) (node (lf 57729259970569) (lf 141304022384678) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 115454224187430) (lf 16577896691) (lf 16577896691)) (lf 3408249)) (node (node (lf 3288703019) (lf 9372080983420424912926) (lf 3288703019) (lf 3288703019)) (node (lf 14027432137) (lf 9002686722688942260232) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 1126029657402867754) (lf 69827377979483) (lf 69827377979483)) (lf 1144003926019784732))) (node (node (node (lf 1663115) (lf 963872585778118714) (lf 1663115) (lf 1663115)) (node (lf 8120639543) (lf 17247289377) (lf 8120639543) (lf 8120639543)) (node (lf 8389369947) (lf 9003074035555431710734) (lf 8389369947) (lf 8389369947)) (lf 3326229)) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 141297311350806) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 3355754532) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 1486237360290619402) (lf 17247830066) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139104664576213) (lf 107759119400998) (lf 139104664576213) (lf 139104664576213)) (lf 3539325)) (node (node (lf 34637770743823) (lf 7527109346167288709164) (lf 34637770743823) (lf 34637770743823)) (node (lf 133055538430163) (lf 945830694041731080) (lf 133055538430163) (lf 133055538430163)) (node (lf 2072701) (lf 945863680867319876) (lf 2072701) (lf 2072701)) (lf 1144003926154002462))))))
set_option maxRecDepth 524288 in
private def p26037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b419483230ba2180c72b860584ae28ba301c6390c6e083410c86030ae2248c0538a268c0718dc19483230c06029c12b890e8c0718dc194832304ae2872170c333099a0cbc18d860305c205ea301c63d0c7618dc31689db13ba13fc1b385570df21d8c3a542e1811a0fb4199827d030618f431d86390c6e18b403d86b906ce1bd437c86fb0cba195432b87230ce61d2c3b280c10aae247c53c8a7714d60b8405485d107f2180c3028a6114e6123c23146b98c7a18dc196832912c213fc28288bf0d7227aa4b0c63d0c7618dc196832914ee230c28189ed0d73003401381cc85c3023413e81830c7a18dc31686730dc20304188891f05c2029c51143618cb61ae2185c6370c7a28f431d8a3f06c228d427f830b0c72290473a89fd0a2e2eaa488c63b0c720ca419184e90b3a0d44014824c8e93005c19c45cb865a0ca40e643618c6e18ec51f863d147a0cb419483610a0227940e686370c7a28f431d8a3f06c214044f2805f1222172c3a48a368ec319643a885528e9318dc185832d0646021477545cb8c6e18f451e863b147e0d8428089e500b20c2c43a84d1073e172603f800c86c318dc31c8a410c7a28f41b0851713fa0c2c73a436197560c2e31b863b147e18e45208eef0616136427384e50b7e2a0c5d78bad0b9615bc2b885c9147228a421280eb019e03944ca896109120b041b084bf825a1d8434443618c6e18e4520863b147e0c2c77784e5175a15bc51c85711452139c21280e512c21344196832900723bb2185ceef0a0e144c31b863b147e18f451e8639148218b426685311d2a0c2c25f84c30896114422a8459147628e451a8961067e107420f856d01c203944ca85950582157c30584450eee04bc3298ef10e92244410c855686173a5431e86390a0e14c477786370c7628fc5208ef9019e0c2c2b6856f0ae228e4514841d01ca03ac199833f12c2265451a818309120b041b087618ca61a4c0ad43618c6e18f451e83d10dee0d82185ceef0a2618dc31d8a3f0c7a28f431c8a410c5a1344197832d0ec2265424482c11dee182c185828705121ddc4f289610ca61d242ab83d107aa28d4488806101991d8677c80cf0c7a3bbc28986370c7628fc51e862d1df617443af87610ece194c32a86590eee1d2c3478eff12c2060c09680391de22444780c21907aa155a77fc6390c6e290431680e101be28e451484831dfb0aec3054efb85120a144b080df14513be674a8637065e0c8c77c8efb02be265277dceef0a2618dc31d8a3f0c7a28f431c8a410c5a0cbc19484890582182c77b877706160a1c144865313ca25843a4813b0aae01841e88a349df318dc31d8a3f0c7229042b6856f084228e277bc2c1091217443058ef58ebe3bce3bc87769de31344197832d01993ba635686f18e561bc274ac63d0c72141c29986370c7628fc520887506523bc474a8a290ae23ba2778c56309c53bbe31b863b147e18f42798a3c9ddb0dc40e68a35008e2792595cb7103c22caa775c1f513f93ba631b832d06462cbc5ba81eb03c227f2773c07706f539561538e549dcb01ec0ab4ee38c7a18e428385309dc30ac40ab4edf87ee3b7600287150e8e192276dc17102a13b661c781e10172240232fc7690cbd3b5e2758baa9dab10ec1ad4ed380f60032716c2471c593b4623083f49d9f13f419d4ecd8c6e12bc26a4ecb85c209ec1884ec98c66112c24684c89d8f0c442e78ea10dc13b160a1800c8e5b132430d87810e593b0e0a2800c9d77062475d4ec183120b1c17683309d7f0bd41374ebd864a0c541024ebb8946135275cc4a31d5d3a6631e8e989d6f133426783309d6b0cfc1ce4eb38c7a157256bc5651d0d2b5656b8ad50661176e31d85da9d631b7c1884eaf87b2135274dce9b06213ab609e800c9d57157c2df4ea984ca328a753c5650b793a9615382369d47196c39c4e9d85ca3a72750c6550ec13a7e3bc871a8e6b196439a84c89d3b09ec2d883110c3e3a6e36e87818f061e02340c76b0d013a661f2855c9d2f142429c4b3984460b2c0f54b37966e2ce419846d38ec61b4a74ac2cb049d3a4e1ef833f06e13a463a386be9d1f0dec71ece3d03ad3a3627384e28273062c09c4e8b87ea0df4744ce650e251b5e3c186d69d0f14342714e858c42170a741c6210a1a151a30fc62f0c3d3a063bc86929cff18d42aa8e7d86221d343a786e29cf718c431a851c9cf31c4c3b6c75d0ed939de38b857b0c9a1d6239ec7690e791a0e3a386829ceb0cb419181f49ce7159c71a4e719c8a0dfa737c645000939b603a81fd03b1194632886c29cd71b04734c0050c9a192a733c027001939963ae87029cc71bac3b486c48d7b008c0cb46478d7a064c32386a88d5f19443574e618d4e1aea72fce370e2138be0028e2f032d19e63b4867881db03b40064e5d846a394c1fa4e5b8e561c5a72cc7470e29395e31e863b0c7218dc53b857114f139561fb82371ca71c5c39586cc9ca309945854e4f8d8a1a9e3b486a69c9b090411a46658ed21992725c63b0c7210642c94e498e8e1b2a723c37d1c8b0014381875d0c89390e03c837c9c83008c0c94e3f9c720ce271ec6c11c771cac3834e398dfe38de3b486ea9c6b18ec31b84390b7938ce0ca8e31800a38be35387690c7d38b600f81969c571d7435e4e2988761002358c76b0d6108c615082309c4f0f4410b85030aa9) (q (ReplayFast.packedGroup 6 0x15c180827f061604444ed8499099202f40b740578ebe18dc31e80bb145e18ec53b836314d6112c3168057146a1bdc2e640578dbe060431c86370c7a29e4160862d0ebe18ec53b844b06060c44397832f06520c8c09d814b079e015c12b856d0ba10f3e1978329027602dc31b863d117e019c00686370c7618f453b844b0c7229e424481810c5a0f4c4ed849909920f3c3a6836b0d350f4e31e863702220c2c16c8149148d052e1978329027618dc31d863d14ee112c397863914f212240c088bf0c5a018402a8a4b07a61324764849914e6052c4ed43638c6e18f436f863914f20b040c0863b14ee18b4089811513b60c2c13f82e306c60c42488c5cb13d50d8e31b863d017628bc34e818109a20cbc1968303123e03240468166860718f431b8215042227ac59c8a1481771b7c34e86890c7218dc31e8a790582060431d8a770c5a1344197832d0ae20a1451e896f06c612dc225845108aa29ac5328a4b0606044c08a89db06160b8c188816f011a032405d891e860718f431b88bf065e0ca409b8b0701c628fa05dc63d0c6e0ca41818215017627ac0b7806113b6044c09c46f580b601744884363865e0ca431b863d0c7629dc3448a3d12de0d8c0678137050a18e453c85710c5a1d7c2e686df0d3a0b040c084d1065a1bdc5358113022a276c18582e302ce0c4404680bb0de91bde397869d0c7218dc31e8a790912060431d8a770c5a1344197832d0b560c2c08889db093213240b4808d017a1bd6064891e86c718dc31d863d14ee0a1431c8a790ae218b43af85d10d1228f44b78239065e0ca450e813b15d20d8c02bc05700aa24421b1c6390c7608341978329027600e437b86370c7a22fc53b800d0dea0ccc2748a41067e292c488805b123e0f4c1b14a418c6e18f43a6834d0106017448f46f58dea1a6c272874d1cea24845734a1d8c7218dc31e8a790c7629dc2b88239117e0ca450e8139160e00941068a3f8b0219d620d8674943b18dc31d863d14ee08e40ac84d1065e0cb4194812f019a247c041874d143a13441b88029067e03da51ec2850302116406981288d6f1d3c35b4a3b8c7618dc75549d98c6e18ec31e8a77099a2c2c22289d8947318ec31c84150ac6164a345c7630d1528de53280eb145d28d631c86370c7a29e431d8a770ade15c453280e5145d28c610285488dab1e0c36a469b89a21a6a3b3c767144b1cdc3474a1d839a2442503c07d001927f62b88efc93cf18f431d863909ca164c26e8532922318f431b891109fe281a488c63d0c6e279c525467589a2244232bc6570ce92776305877d0cb21a5c0ad4911801a1a6e03f839c8ce71e0c34d414b82960032326c5070a91165e01483508b0324442cb84e509b2160432683fd1c6a10ec33949118b2e13944ee464d8b2e139426c84d70b0218e431d820d047218dc5d38b81175624442de85bf084e096411986cd0c9a1c5c1fb845b0bea28945db45978b0218e431d863d0b2613742af85310b2e18f431c85810c76164c26e853113bb28743a6496187e6394c119491189d62ed2339cb0317020ca418d8273176a09a418545979dae2ed22c0c419122227f4012874d0c7a18e4514830b0b2e136426e84e10abe1604298867312c204bc08c8ead01dd2586266844513ba25822cbca290b2e1d3429d8a1d0ce528a631d863706520c6c13782710abe110c2de49dd8c7a18ec31b89dc944f009400649958c7618e426d84e10b29248631e86390c6e24844ca8a78944b11845ce807f0709288e2308e548ce72e045da8329063619ca4fec74d0a76172c4fe8a1d8c7218dc50e85150a3239d450d4a1d8c7a18e431b8a791cea24824fec4d106e218f431d863713fa2eac53b8a4b140f14144f549fd89a20dc431d863717562e3c553835f149a279e28089e693db18ec31c80e101be08324f2c9710b5625a24eec9c50a2a29dc4ecc5ab14d5271631d86390c6e29ec2d58a6e932b146450d49218c7a18dc4904961970a39445ae49218a2a146c50a491188362442487c33d11fb3ba40ca474d8c0a0cb419181f50e991d960d78b548e9b181431b863914be18f452d8a070a2e2caa3a5c3cb1cfd1bd631d86390b2a08342b1841e8d731344197832d00be0332339cb5704e2099c18546058c7218f41e48603865a0c8c0f5459d86723ba40c9453b89ca3b8a29bc6570e990f2629d84d70a6d02a622c8ef68147028c1858101019e02a41e445978c7618dc2df43c981f20c2c31e863b0c7218dc26683c90b2a157c2b1844514d629b427f8b7f04d22eba1e4c63b0c6e136427285bf176a09a45c0420d8b3a13642cb40a986520c8c12640a381f20c2c07e80a90202033c266832f0636028c1e4820d02f50f2631e863b0c7218dc4ef89db13ba276427f856f1759083606783290646095c18580cf01f203f408080a90146083431d86370792299c06b8a308793033c31684ff175a180c2ab82e18e96195437c8364841b033c31e863706520c8c53280d70c0902a631e8637099a0cbc18d83d107a60f244ed891f14c202a40bd40a3884a108413e863d0c6e1344266832f065a0c6c17080a302f6276c10c80c911f9028e212863d0c6e1344197832d0ce61ffc4ed820d0432271447e80a3001a009c0664673884a0ccc31e863b0c6e01ec35c83670df6195c3b2867314ee083410c8a25014e2482339c63d0c6e) (ReplayFast.packedGroup 6 0xb0405480d50c16140427f87770ca61d7c2e685ab1422298c4f48a490102021c20f86b9067e246213fc0570c7618e431b862d12b624ec4b8897312d20d8c15f848904fe145c22583010c15172e0c1828908b204a43b385d08b93122416089dc8a771df4296c7370d2d02a614480a8897f157c271443186d601a21b1c63b0c6e27921a2c33f06b10d0e0808b0a850f3bcc36f427389d2138a0fac5631c51056e32d86a4829718f431c84e50a65051628082871cfa155a05ec63d0c6e151a05dc4d1065e0cb4191807f00f6032405d815f017a1d3429d8637065a0c8c0f880e781ba239c043890681bb020c042898a817b0c8c03f84d1065a18f431c839f09ca141c32e40bb89a20cb41918581073e0e7420d80e680af18f431b84d1065e0cb419188bf00ae26840af80bd004a02ec4f68581001a01ec34d80c9017f0dac03240bb86460cbc31b863d00ae26840af80bd004a02ec45f863914f2003476283cf028a291c5d98a730bc62eec28485f8817b02fc05e86370c7a015c4d08323065e057c45f86390c7603740a586750419052e31b863d00ae2684191832f02be037405e88bf09a20cb407585c9073e039e0f589e681bb18ec31c80e701d2083205fc0bd0c6e18f4268832d065e033448f80bb0646015c4d0815f155602e4564807b017e00a41ce83a30a160eec1c38141015d02fe31b863d00f60d0a05ec6370c7a1344196832f019a247c05d832300ae26840af88bf0b022aac05c8ac90b9601ec4f5804112de037400640bb86460cbc31b863d00ae26840af863914f218ec53b856f0ae228da02bc6370c7a1344197832d0296033448f805701061d3202bc6370c7618f453b832d06460ca402b80f9029604e44b7828908b2134419780cd123e02f431c8a790582122405f80bb0ade15c45328a2f1d6a292c0218273019e095a05dc0bf09a218dc31e832d0652015c07c814b027225bc19780cd123e02ec55540bf89a202f41ce839f09ce144c31b863b0c7a29dc196832900ae03e40a5813912de0a2422c832f019a247c31c8a79058212240c0862d099a15b451c860b0eee194c397875f0b9a167c2228a6b085e10c454f80bf0991052e05e805701f218e431b863d14f20b04244863b14ee18b426884cd0072052c532815b12de116414483450ada07d43a68eb5073e0e7428984150c161ddc329875f0b9a167c222835883eb18dc31e832d0646021c50a81f5071214ec1a2c6390c6e18f453c8489058200e40ad896f0c7629dc22c828904e6034c51780cf06520c8c12b4273830212fa0adc0bd00ae03e431c86370c7a29e41608489030218b4268832f065a0ca41918137146a033c0ad86970cb21df4305851306c5052e31b863b0c7a29dc228863914f215bc05e805701f20b0424481810c5a13441978329068a25bc09b80cf02b61a5434b86550cb21c743be84130c160ccc1ce83990e9902f602b80f90c7218dc31e8a790582122431d8a77065e0ca405e8039029629941a2896f04e604da1a2c45103020a2406a84be84e718dc31e80bd00fe22fc513414b817a18f431b827314e611cc03f863914f20b0424481810c5a13440a5841f083a033c2b6858102b60e8c34b85130cb21df4305414b8c7a18dc45f8e66817b18f431b814b017a29920a5c6370c7618f453b832d0652015c07c813912de0a2422c84d1065e033448f863914f20b0424481810ade03540a5815b0ca61a543448655025a1c74021841314960ccc1b840bd8c6e18f403f88bf001a100c31b863d065a0ca402b80f9027225bc268832f019a247c1398a7308e6003c1a28a4b00862a7c04183f50e9a1c4405e864115321bac19e434589a20d141b8427380ae03e431b863d099a0cbc18d8273091e124c53089db077605ea139c45b00fe05640aa82730a5919760f585328a5b0c8c18d82b084e7116c1b9805701f218e431b863d14f20b042448181099a0cbc194831b0bba144423285f50e4615942b4865d04e61114348830b14d6056c08080cf026e25ba1a1c8bf00190c0677a85cc817b18f431b8029004e0d0c1a38a4b14ca02f418043d386460cb40f5863d0c721d341e489211655015e31c86370c7a29e41608489030218ec53b862d06520c8c02b86530d261ddc1e9851313fa182c517856d04ae033c0ad43d387a618dc31e8323065a07d450a81e703d22c521e9c6370c7a0c8c19681f5165628521e7c51309a20cb4191807f06c707c41cf89210e990c0e0c0815a860318dc31e84d1065a0cbc066891f065204ec544804312dd052e31b863d09a20cb419780cd123e1ddc38d863914f20b04244863b14ee18b42b784510c16144c05e841301060ccc1d1874c817b18f431b832f0652033c06a813b12dd015e31b863d030218ec53b84d1065e0cb4344805712de1164144812b0072033448f80bb8082244202bc6370c7a02ec517875f117e18ec53b8639065e0ca418d8057026e04e451a802501ca2c1c532858108a202f413f830b04e600342af869b09d2164a05ec32f065204dc51a8b070b020cb418d8323027218dc31d863d14ee18b42e885cd0dea167c48f827301020c2c50a89d903ea158c2968e4a80af1d7c31b863b0c7a29dc31684d1065e0cb41b18a6b0896015c48f80cd0dea016c4f582870dee173a02bc6370c7618f453b836314d6112c397869d0c7229e424481810c5a))) (q (ReplayFast.packedGroup 6 0x18e430942a38c721842131c6390c1d04560c5811484bf06fc26183108133097c134826303ee13ac66b80990c92315a04ccb53169e078c03c81fb0722026439586ad0d82075c151822f062210a4261c6e1085b1d8c35a40998c960262214c197032200540df439183c61c0c383875d0e56191435486c10bf2075c151822f0622064437186b7037d0e2e0fb84eb16aa14341c8838b18ae01ec1e180b10a960d5c1f3822d0ab90e2e214845f08b601e40f18695054a0a8c150850d16a62d3c0fb81fb0b6a10b41f987150e2e1d1c39587410d9a0e2c11984c30476090473f8d9f0a3a158433b442d96a62d3c0fb80990c86193c325876b0db61cac3ad8745085a0e2a04cc5f918020e4c1bd83a501320d5c002836b004635fa2fcc015005a00121c5c6cd0e8608cc11d8241047e0e2c28f874b06f516d628687010e061c1c347876b0eba1cac3ad87130e860fcc216c5f908a2185c2da442987ee1c5438b87470e561c143668e4304660e241c68241047e35fc6cf859719390e4603c81e30d2a0a942868b53169e109c216842906b60e941e18c5703f60e4422d86928d2b08dc32d81d68d270e940f1807905420a8c347869187260dea347cb530e061c1c3ae872b0d921d0c119823b048208fc6cf838b0ac2148433bc5ff0bf50e461bf87030e0e1d7439586c90e261d0c11983f5047a08ec120823f06221b9c374877f07161484241860687170e441c545518aa20e942a5438b87120e2c1c686770d130c442648ea30dcd19de5a28b5915b2165e274841b0b2d19d636e83108cdf0c4437486e68cbb08dc0ec865b9d221b2a32cc171015d19561e1835a8bf314342fc85ff0a3a15442a4465382e23b92324c3c30b0301ec2c046418c920012316c72b0cdd18163a3876e8c0717ac73c83f68b9305c408f458d8d8617ac36d87728b0305c405a457f97722ea413f8b928aaf17942f1802a8aab18e43a68a450bbe290a1e9c0791d1d0f3e4848917013623ca1e4c3c911f2026c48543c9812a025c4e1436394aa294428b8a02868f15fc2c684e2868718d410b85030aad0cbe16a861286530f7c26a430b8c6a1552180c3e70191057e0c4815e857719cc3434115822a0a3c09b428789ce0d32122c4a91d5d0496283854e80bf0aec31882090a363b2c143805e8177113407f812880bf18c424185750c1501662b1841907fd00ae05d802b0c7218dc196832300be016401281eb024a286c59781e116e9016626880bb048a0e7402c807d0c7218dc462800c848b18e431b832d064618140f883d31435052e014800c81970d2c1a784e7073d02ee02c86390c6e2314769802700bf18e431b863b14f6015c1968329064607344f78501164e07ac5b681e11435016631c86370c7629ec02b832d0652016402f8ac309fe140452789ef06d6073202fc059005618e431b863b14f6017c739836280bf016455d802b159218e431b83471581016631c86370c7629ec02b832d065201640658501038a27ba02cc0bb0c7218dc31d8a7b00ae091428089ef00ae0cb419481cd00b218dc31c805f1246033c0a5830b007218ec53d806112e6116414483430c5a061409687610d1d091631c8637065a0ca45938245154a07343b289ee848b02ec31c8637118a18f4268832d06460dac012800d00fe0f3c0f5839d07922eaa05dc6390c6e18ec53d8057149e0f4427f845501760d9437d874f0d1a2a0c06580cf048a25cc144812c848b18dc31c82451466015c31d8a7b149e13fc05d80cb15062a941e8845506ca1be43b187310c5a0cbc266831b025e039406f817b15fe29a44d289df02ca121426442458176015c31c86370c7629ec52784ff154a032c0678a8300562eb459383d108aa0d9437d874f0d1a1bf439b86e50c5a0cbc26884cd065a0c6c1428245025a25cc097817b15fe277c0b180c90622086449140cb80562eb459386390c6e0ca41918300817718e431b8a4f065e134419683290072032c491804501750d8e5648ac30b8e2b321a3c41d081229a21a1c6390c6e23141e7800c861718e431b8057065e134419683d50192248a180cae504ae091c519414b80ae18e431b8217043227bc02f8922824b00ac31c86370c7629ec194832304ae1094519857314d1039e3a880dd8e6e19da05dc1cd13dd028e0f18b26805718ec31c80bb0c0600ac2c0814b09d2106c014859309c20032015c603017618f431c863709a20cbc196832302be00ac092874d0792039c06480cd02e2028c06e800c814718dc0738027009e028c21d811a824b052c31d863906520c8c06e800d068e093410640dd86520c8c1268994805700ac514830a8153009c1b5834c814724845d38ae70c6e107c5c7840b1336021c506402b865e0ca409b8603017618dc12c80a904fe052c3a6892107a6256c31c863d02960f243a68323065e057c31b83d315ce2c0c41b8123024a0374006802b0146241c0298a00829713441ce83a30a16052a13fc4e9147102a612c8a3b065e0ca409b832302be180c2b680570c7618dc266844504fe0c041b185170152268c1a1899e86c718ec31b8a1914220d0e2d583428153096451d84cd088a15b43018323065e057c194813704fe0c040c1863d0c7618e431b862d0152172453680d50202299c581841f068a0f22180c6390c6e27141a18a6e8153116413e818300ae18dc31685c90912) (q (ReplayFast.packedGroup 6 0x397c1f94a4789da2d1a3aac0790ea929160118e3e9487139427147558eaa0dea326c64d0c7a18dc196831b040a141c1e18546948313ac5bc4a3f867238e450d4a3d8a0e138a51dce37067528e631e8637065a0c6c10283bd0a8d28de73581d8921f008c4874a35835639022c6c58d03b128ce20483f0945f39cc23c4a2980a6033250ec46107ed286e03c837a8e0701bc38146db80de1b6a490c3330046248236ec1e10db9286629b8788942b01c40ea464d8c7a18dc3264a118a160e0a506c2910ab9280e17a8a01851e09c24fec0b5015e087c066466b811619ac38449ef9de63ac2488c38d067a0df4201891093db39ac0eb49eb80f2079c00e890903ad27a6019896893cf10ec4f2c4750eed277e23a85fc93bb00b44b449db8ac2163c2fd49d984ce08ca4e2c40919411dae2048337866e1bb4732837b074a1dac1ad410f82c2043a4e1c3db06ad269674d861c8e0f0d7c38349a39cca0df24d0c54b045a02c24cfc15901150cde19b835d06b21dae213876a9337079c044499587e6262e1ae8973884e0d623aac7550e1125c600b8be092df0e3419e49699cde1da473288e692b7398c11a493b846e248e72486409243248400b8013191524865f38021178d247e1d8874a923338c40c94917859e16d2488c45b07fd242e23a856907fd1d8613482368cef0d5c3b083588cb71aa471581d68aa3075c32d823484ef0dac1ac427584ee0c5413a409989de0264361446788b60ffc20183d18e760cf205ec4e9082a0d4204cc099017a13bc275807900460e34484890b0ad2078c03c81d503ae008c1c6850d0aa20d741ab83a507620dec37f873d07a219dc0be8a7f08cd242e0f1807903aa075c011838d169214341e885510dfe239a484c6c10de238ec19c88e78dc20dea3c1c1ed0fc5119e23384d48edf007c64c40bd8ede026403c88e706ae02f436084ef09d61e0c484843b06d6335c3758c00817b1dbc47383570a1a02f40f1851300f207540fb854b0a9e3a641f2862706561352473c3b10952239a484c4ef120f13ac6bf48e789de13ac5a88b5509a91e0e27784eb1b251de620a83fc8eef15a4200476f89de13ac1ad835916aa2d441df8eae8ed70fcc38987111cca38dc1bd86e1066d1da639d83388ecf00bc00986408ecb0dfc74483f48ec714341394761877e11123afc40d07e51d76744837e8c5b18b4360475b9dba0fca3abc339011219ac37943d185b6008c3538e370e7a065c0c983390a3e0acc140820b07a239fa3aac65103a91d3e013836b069d1d2e1b483568df706bc37d46eb802a1baa30ac6930c2915461c685508e9304bc01280688aa30ce42a886ec8e8f38e41bd4741804600545fd473f848208ca39dce3700091ce6147811a8133144c27780988e6f078c0cb473383fa075233bc1d70a420a8433b45c78b8e15e2398c02d0c1d1cbe0918013005e042c395c6830c811ca60168e688e4b39a436682328e47183c384837a8e4305c4056471b855a1c6a38ec24304651c6e15783308e2f0b540af47159de6181a387c62b0d891c1e1c687488e0702e4044470183c61bf60dd86fb802a064a37cc37f084e1bde1d2835a8deb0d5c38983a51cca0dfa375c02f1cd11ba672d86ac8dcf19a436046e587860d5a2a8c0791c56399432281d506f6147c0fb85508dc7103412189608dc30d741d283568dbf075435d86dd8d4e1b2a36dc02d01720044737864301111b6611986cf9c9e065a365c01b032509ce2b082728d93079c1c9852081330264361c4eb1a0d1ae61f98e5f06791ade2ba8234880b153c1e5c45b074a0dfa04cc09909d635c21c5c01b032d026604c819189d6367204cc0790bba078c1c582690132075436086bb1cb61a9c39e8e7b0b6613ac1f983f7169e335c201847b08be064411c822f048208fc11e8d9f193a158435b83d30a42147c2ff86070796166c3be84e90e6a10146bf41918322065c0d58023003e00546bf8c9d180204bc218409981320e2e0f180790bba0e2c34a81d505421b0435d86bf1c761cf4724823309d6090411f8d9f193a14342b086b706fa148422d86768d6f0e241c685971afd051610b81448d6b0a3475f45cb8c66172a218c027086102ee0c180ba8c6318cc4fe45d18c6617422e7c6330b9d186e317861a8c3b18bc30e46198c5e18622e6c6330b9904b60c1812c8253060c09441278306049a095c1830255181e31886068c1718c430546098c6218222a9c6350aa51a6637486988d4b1cdc39446a38e6e1bf234dc7370d45183e36d860e8d2f1b6c36746858db61a1233fc6db0cfd19ae36d866a8cc71b6c331467d8e5619f2334c72b0cd11a4e3a7870e8d1f1d8c390467b8ec61be2333c7790e4919863bc86d889e31e0c278464f8f061c8a325c7470ead19263a3867a8c8b1d7439f46438eba199a31fc76b0cc118ae3b4875489e31cec27844c98e72132230ac7330991184e39884c88c231cbc26443118dca0c42002c63f0009183e32780048bf3190c002416982fe05a20b5c17f02d505b60bf816c82cf05fc0b340c1830a03020b7c17f02dd0d0e1e88342865f18e41974301831a0c022ecc6351e01175e1ef8eb4819b063406640c9831a03220bdc18702f5175631a8e268277062c09d4135831604d209bc18b026d16d631c86148abb18ec2ec451d8c76175a261c63b0ba910a631b862a8723) (ReplayFast.packedGroup 6 0x71e0e48325038d2a6622c8a988e7b128439e4a898aca3a123a6c5650e990bfe17f8a8897630a742ed4a7385e629ca5d7c01706be0cea5d6c3dd01912eae1ec834d069613a42104ba9862e0c941374ba7843608125d2c21d173b0bd41024b99864a0c7c1264b9388860d625c7c01d07a12e2e29284e296f30f545bc4b858a0e290a5c0c2411cee0fca510c6210bf9275e2938546931306340c489050106262248dc18d030e275c48d809314412dfe2b3843908012de610c8552932f02044cb4b75830e06240a94b71807639a257fc07d15fd28567358a1496db11fc2f1846494a7294c1be41f1830e0c84269832b073e07c44da4b5f851211647634b5d83ee02b2279c4f31cfd133624f84cc8dab16dc2ae426b8cea1b5413546138c262d66347843296af0d5c1ad835d084e2a0a5a7c1e103251cce03a873292f306040c2817f11ba01744bc4aa1852a039409d4a91969e2a840d88a90969f06bc0dd8b4e96632e0c1208b3096ab0e6c1c24ae783c62b9c0eb4b5386b20f641ad4b4d83ae2d267308196968f0b2c1264a438abe290a5a2c2d3043607aa04fc09f03b12cce1c283d7070d2cbe28485610c1a17ea595c02706952c9e0f78826964b001c76d477787ae1d543bb4b1588160fd24c3c98715992c1e0f486ca930f2c1c1de8b1492a706240c5895301aa261a52ac327030e0c640c5811914aa046a58ac18d030e01b40578b0694ff0a8411a4a33881229fc5194b0b80e22bca53ac00114e92c1e038806f15691b8e13286e2960706340c380ae95ff06340c383bb015d2ba60d7859c95cf0004367c6cf04692b96039806f15792b360388acc95b308fc11a4acd80e62d92564ce6506f12b0e24f82eb02d92b061608606957706cc5924aab830e06240a74aa7874a02ba552c0d507e502ae1ee80aa83e701ec0b88a1283df07bc18f81f28eaf0e3c3ab4a9f80d2018c1f3833095330a242e64a89896605ea541c3f314ff397c19d4a7b80fa29e24e1ce9913863aca53cc3bd070529de1ee80cc8157087c05580c894eb102451c4a73894a17cc2144a718a9e08847594a6f86ae0d6c536c4a1065129ae1af833894d302e402546638cc61bca026c123009929962308a5894bb128c254840094b30dfc529ce8907ed29463768e651dcd293e17b8117095a05ea523c4b10966153a05bc3a5016e02c2520c223058a095251cca11067928be03a860e9423397c1fa4a058562053a4f5c02901e123f60c4818b01e11d5625483308e9b18842de473d87f21112396c2d904f63ac238dc4ab05f216ec21446e787362842364c2d30a5e0e42344c29d02751936012815e8c7b110c1ad463b83ce266c3738a148c730bf42a34637852a04e2015c02b0e350ca60158328848b00ac12245a180563ae22bfc02b1d75155e0158ec089ab00ac75743318056135212ac02b0661094e12a831d04a500ae015863d0c6e143c51c45558d2e08d218dc02311fa0cea015c31b005628bc5d844f583ce285226ec81b102e145c40044d1893e0bac39644cd85d618721b1c49f05d61a22196c47502a1053604a80930ea9028e26f84e10bea05342fb402b8056028c7398a4100562db2191c1590cf2036a051c5dd099a11e4015864d01462dc40158b6d0c9a13441cf8a470c7a18ec1c98a5081471934268839f148e18f431d863908c22e945d3839314b21d32015ca470056028c23084ed169a00ac27580a30c9a18e4268832d064639cc26e839f03e229943a685df1409028e01585dd099a028c23c8e7306c61376523864d09d60e4c5da43638c9a39cc1f684f5148e01e41be86ff1c6e1cf42758bb506c613742bf43639ce6298c599427f86fe0e94527835a814709fc326832d0646028c52981f106c509fe5238393014700ac32684ed16ad015e3b68e2b03ae146c2f4402b948e19345d5839300ae00ac3268bab148e01e42ee84cd06fa1bfc39e80a308f209fc5d684dd8c021b22051ca47005601e41be87090ca2193426880a3073e155202bc02b00ae0e941ab835d0c9a2eac523807917160e341be86ff1c6e298c593402b80ae0e941ab864d1756291c22d837508c2155c5d28e73005627ac5c5402b975e19345d5863d0c7618e431b827f175a1804015854709ba0ffc19f85a114b9015e3268bab148e015c1c98a1a80af291c03c86ff0e121cf432880a3148e19345d580570bc21b22051c0a303ad015e3268bab09a2015c1cf874c81cf0c2c07380c094cf09941194a658c9a079c5da465980f6196252ac44304e1294e32684d1073d155615085570c721d3452a85e10aa9294652984f314a129662ef8a5909e629721b1c63d0c720d8a525c01f1495298e011833894c30d7419d4a5f9c9208ca52dc0791c7a390a52bc6a7032d28e651c85489463187c3c5869b02d5028e32680a31755015e02b8515005518b603f84730709027e316809e89eb0c6c27a8a2f89da2d7a18dc63d0c6e14342a3863d0c6e0cb418d83c30a1a28c2509c15f029d13d627a8a1309f2193431e863b09a20e7c52b4a13945e296c27a864d0c7a18ec28d84f91cea284a52dc4f50c7a18ec31c8a5a899305ac0ad84c8945f13d431e863b0c7228bc52dc4f914e928be27a80570bba177c5174a4f884e0fda517c64d0c7a18ec26684eb09f22ed45178a70948f291c5cc4a4d80460cf2525c24703291676011859c9493)))) (q (q (ReplayFast.packedGroup 6 0x358c6ac8cfd09d6359c5a9843906d2109c6af8e751ab53f0626f83df07b20f946b084db0a6a14c416982a309d63a0c6b34fbf99fa008c00a8d5b06de2fda796cf2d09b600241a78d5b167a002c5dd8f67871e3572796c4db00120d3c6ad835719fa008c59e800b1f662e4c6668f2d00662eec7b38d5c9f7b078439943bb87763b1a7dbc265006e3eda7ddc35d15052ed624b8bb48eaf00743ab44d18c5e1342645c01d191502fe01380be8ef3158c3bc4eef80fe3bba763c07f1d8d3ee615081569f6f01d42fc8f570d6207f40d4818f0e653ed60fe865c9f67359c2758d609f633644709c4ed1c253ebe30685f494d30d7c0dd8a689f5b13b46ec4fab89da38927d4cd0909ca342a7d3c4ed18c53e962768dd68df738c437d4f57806e3d5a2e2c409048215e41f985c504652ede38c86f3176d3c9625485c294f701f453d4e978c1a3a5a541c02315053bbe2888f249d8f14447774a5b8dae0aaa083c17f0306041a2d9c4610b6528460f18461071a296a2d9ca1112dd143e28784be8b5b16cc2d68ec7046d3e8e2af8f639c92181411a8f630bd13e8630685309f3f10243b24ec79d8e17aa7cec0331f3701dc734495392a627da7ccc4eb1b3138f671e8eec9f2f13b46a64f9580d2019411481c492c309a421789609f27248c3b046c38d8634327c8c60d0b353e3e2758d8a832306446d3410b805e048c0854f8d9ea6357a739c40f006639ca791c41d1e453e2e1c789689f1313b468c4f51806e3d425abc29902711d963b28b569f0f10244ca4f85871e0cda7c1c4610df3183c76f87090df13e061c781e114b524ee03c82a712753dfe1c485ff0a713df62768cec9cd700d415380751cd528ee1ae8a3a9ed7102c7b5876588c20e943b24f7b999a09a46b34f7984ca09a46cc4a5f94be3bb2399c0750e653dde1538bf49eeb00b451745438b86150c1ad4f739e963272729c42f1ca61d827b8c07900ee31327b7cd0d0abe342a7b6c61f02de056e0ad878c9ed700842058b56809b00841af81b3175e198c0264f6989da372270dc4ef1c350136017804c9ecf01dc4b44bbb8a1e2eea7b2c7091c853d8e2ff82390b35171e362862b0b8d3d8620583369ebf110c32a4733806a1cca7aec4d908861702735ce6b1cd93d6e15082369eb3008420589949eaf09943924f5589da34ea7a9c4ed1ba13d46132893a9e9f13b46944f4d89da35127a1c0171e853d2e2758ca29e93367c2758daa9e8f35c47a2c4eb1aed3d0e1af802f0ed13d0604189909e7f13b47064f3d83c6075279dc4390ca93ce66ea84e51bad3cde62c84e518b53cd663b84e518f11d1e3a38a628e3f0e3447346998d321c7a799c3b906b53cc61e083b306613cbe21f83c106b53cb61e18c4c9c9700043788e5b1c960cf24d1c9a306793cae1988f29887e3c9e1df835a9e4b11dc1c24e858c423a141df83b106613c6e2058f1a9e47062c1908189064e093c0794e739ce60012790c4ed1b693c7e2768de48e6739a43994f1d806e0f4278bc38d1e2d246601b89189e370f0c5ab4f19884e195278bc079066d27a603b89e89e2b08142a54bb7976e0cf253dcaff14f5265638c86f313292ede5db83f49e2700cc5174bb983d21b6a53dca7b07762ee2788c40d07e93c3e010840f07a124660d889189dd73bac27484e71c3d3c366a484e51a9538666ce84e51b3d385e70b84e51c313c2e65c84e519753c2670784e51c213c1e33486ac9cf3103c73c4f059bde13946f84f03803601c40f08e2e9e030d740344c8b803600646454df5848e37d277fc1e11c593bf600e8d129df7018c18080688d4b1a943be4ef980de183a727ce4f04691d4e64f84e519410d861b087529def07a46b14ef1804600846434eef88ee0e1a776c01f047e0652760c0151d811cce36087329dd7380c2728e009dcf007c11f8e348e6f007c11f87369dc7099411b4edb88120f42524ca4914993b5e09080d89d9f34a40d98cfe9ceb102473a459d86be06ec2ce4ecb9d9a16f2764c24301b13b1e34b87729d8300bc380ce310e013afe10f825494e3135c3108a711d053aee2ff85f49d730e1c1c1845b071228e24d1c9a30dd93ad635688e78de238ec4738a629d631bc472d8995932a0cea730c4ef1cc13abe21d83589d5b06c40d78bc28a7b14f41ab4eab86be06ec18d4ea38586093a73cc0231cf10d8e0bf83629d3b065c29086450d51394e72983f29d37248c11a4e9585da0952748c17b14093a3e1c38b330ea93a2631085f49d0b136426b85470a4a17d273fc2fb02f539f60c5818901dd39ee0ca8a5f94be1aaa73cc6a71c6e18ac0ca833b0a0a15e2387c70f0af539de31085be9ceb090401183f317021c443538e37032e146c5264e7380461a9c71b8ecf1495399e1b683569cc7398c27784eb18ad398e62e8e6189da31ea72fc4a50a8d395e6298c7189da31c2728cc4309da311a725c37707e938f60cf823294cf09045334e3989da31aa71ac2a715cf078c5a48ae68b8b109c12c85c50b81389e1108204976f116c5db4bbb87720e0c5dcca6f070d2ede1c4838486c718bc1b14bb58c5e3a725afc18316bd1d5e0398756813f01d404f463b80e218ea268c17f09a1051631981448e5b0acc3964bb386d20cc24cdc07113352eae1eb8baa969f006c5a7470380221c0a560c48915812d562858b54839313a4014841b069d) (q (ReplayFast.packedGroup 6 0xde46af83ff00b218ac2c2858b192a0e3411f8d6310b614c41ba8855095216ce1ed833086f30d6421383790cfe0fca2aac38d1ac514f62e28cfd0c1a358c0f48b2686f31c4471b8f2d0016137c1a283851aba0de42308d6919fa002426d834d1ab6008c2e284e1080616144b785f51ac614f4298437980120d1426d834d1ab6002c26f83851aba0e3c44b4345967a15541a2837913ad0d162aa84e10802357c1a2842f0016047c08d828f04e20bb40ab437989620d6a1a2cb3d0016137c48785c509c215541bc85bd167a137c1a285f50b0a3cb41ef8f2a868b1714270855506f216f42e985c3068a10046af8d5919fa00246b48461116e16142c386c910b620bc11f818f192a205407a81c7038a04bc5d44379868a13842aa84011abe0e2459e800b09be185c2d98d5d0c4235a42f384610ee238ec37b83788bcf11842f343458aaa2cf4270800b09be17fc1a282a1170217ec6b485e11172055c25989d796a60cc21a2c5ff09c215542008d5f167a002c26f83450bf622046b484610bbe357444185b396663b341c343458bfe0d146b485b30bfe0d146b484e109be17d417985550b8a136c4eb8e5304e20a2c14885949ca7171427084db023a2a842ca859305860a54072824c95430a742ae49d78bfe0d146b484e109be3a222d9c4e109be17d42aa84011abe1884217cccd1ab2359c13a8f7b085d0d1627085550802357c6ac800b0bba0d140a882c705620bcc17685c3023e359c7bd8ccd085f10bc43643458bba356427085550802357c2e28b3d09b6137c17882b1063a0b0c162859b08060d146b1853307c20cc40ba84b3199a09bc2e18e531acd0d1620185550b660d146ad45b389c215542008d5f167a33f400584df004616cc487cd5d16660e1c1db8330914f0ac417881508eab002c4874555884e0e242e28d5919fa15543158d5f114e08fc64a81c91ab60e243aa48a79ab20e242aa862b1abe109c2e28cfd0012136c00588a71ab607241a78c950806007c1f987110e3219e434b80db046a0564487c2a102a9229e1c485550c56357c213875599fa292433fc4031e5918ae2e28d5919fa138400483ff00b2100c20a8c951ab6008411f8a4d121e1bcc0d5867f01b204840348bf7037635822aac42707122cf467e83df06621554201833f1ab629343778e5907e610dc6af45558016137c59e8245070e35741ef83310956109c2e28d5909c2136c1ff8d5f0c56166c2fa82391ad211841fb88b9116e1c642f085548c57002c26f8b3d048a0e1c6ae83df066212b421385ff0c5635a423083f70e261db40ab82a10bd118ae00584df167a09141c383df0b8a18341cf45c5967a356467e84e10012136c00584df1aca39d43aa85c5084e2a846ad8fcb1abe18ac1a88a6d114e39343668e5b07ee3f3c6ae84611ad23f341988245095617f415689d70b693f367e685f49f9f29b41228386914f229c59e85c50eaa00245508d5b09b618ac1a88a6d1cea356467e8d650482138426f82a11f9e216c7e988b70bf615bc6b488b50bc20a5c45c8fd58b6e14727e9c2cf06620a8c7e8c4ab0bf93f3e1508b3d0b8a1d540048aa11ab6136c315835114da3f2c6af8e7509c2002c26f8331048a12ac1c385fd1aba11846b44fcd89560cc25c0c2a109c2137c2ff8fcc914f2cf42e2875500122a846ad84db0c560d445368d591f96357c2138d6519fa138426f83f31702229c38c85ff0d2e39341508fcd8bc617ec6b4462b9f96357c5508d5b0b8a109c3aa8cfd08060cfc1f987110c5600541b58bf69f972a846ad85c50eaa356467e8d6504822cf4270800909b6002c26f8fc7067e0fe420b8385048a094c6ae885510b60dd44294fc786a229b41ff4aa18eaa1714213835d1cea359459e8cfd09c22a846af8fc708060ffc7e4c4a106613f1e67e8d591aca1d541ae85c5084e2a846af802304820cec37986ef0d5e1a5c32581970af63f2472685c507f217fc6ac8cfd1aca090427084df054217ec6b485e310b63f1c1294fc98bfe076c2e28755167a138426d84df07fe29b444a85390a36358a7e3c2a1001603ac1fc81549543102454145c58eaa0d7467e8d651ab209045508d5b00463f1c6af840915060cec37986ef0d2e396432585c50af13f1e73a8b3d09c2100423483308b8b33f46ac824109c2171411985ab1acd2a866ac8cfd1aca09042708aa107fa357c7e38253192a103442b4fc795423f2473a80091f8e03dc2bf835a9f8f2a847e484e107fa357c7e5824f05160a5c14a8fc7023a1704666842f1acd3f2e73a8b3d00160b341618331094e053a7e4c4e107fa357c6ac8cfd1aca09040058fc91f9a216c7e58fc39ab213841458297052a04747e1886e9f9b0fbc7e64fc99ab233f46b2824109c2215c7e4824f05160a5c14a811d1f8621aa7e4c00b1f913f366ac8cfd1aca090400588591f8e3f2e1278fc9859a0b0c0aa4fc79ab213841458297052a21b408e8fc38b823dea550c7551cea2cf4198836b0eaa0cfc6ac8cfd1aca0904270800b17ee005431586c51f8609645508f7b0b86393425984a51f712a8600584df023e047425884a7154221541c3885b10a60dd46ae462b880633f46b28d590482136c26f86a70c56065c2bd81db0bfe3f1629c8ef69f87356439f8cfc9f83128c198475586ae39d459e875506b139d673a83b106ad39d66b08d651f82) (ReplayFast.packedGroup 6 0x6dc2018323070a356c01180bb0b1e0fdc1d283d707b614c46b183af1aba25bc1c68ac90dd902ee05d83f79f660e146ad8323036e100c67e8b5308720d5c2138fbb1abd02ee7d98cfd070a356c0118323036e100c05d83d907b6214442e8d610a0606545a984390d5e26546af4385864606dc2e28009083610541bccbab0e950c8e0db84030176016422d85c5167a356467e84e11f920c8c25284a706f2356c20d8415192a357c00f83f50e221c6433c869701b208cc09082590236170c217437986460de402c846906450de667e802300b2128c0db840308b6002c26f8d5f14723ae47b34323967a0cc20dbc379036e357c1c286ab1c9210ec05d8d5904660c8c7bd4385967a01641bc84a1066211fc67e8d61017600240ca81ab03762fdc1b6806707ba0d5a1a7c593059e0932191c43906f106e67e3834e836f33f46b0805906f2128421380bb08b6171459e8d5909c2002426d83ed07ee1c4438c86a70d2e08cc12c81b70b32164c167833108fe06540d581bb17ee2a7c14a824d025e11142df83850bda11e20dbc0bb1ab2016422d8379084e0fdc38c8697046608d416c87110d4e0fb467e8d610942171459d8b3f167a14b42c3833106460a742ae859f0b6e218423f8197032a0ad40db81b9070a19d423c87810bba186223fccfd0012136c23f452d854233f46b0805906f2128405d85c5167a138400484db09be166c14b855d0b6e17dc1988479070a065423fc0231f7e0d3c6ad438599fa06ec5fb836d075a0d5a1bccb3d13ae0de402c4345913a2c9c28b8898864702ec2e284e10012136c2cd80f510ae1ef464a80d50e2e1f5a05dc34501762cf400584df06460ca426a838286470d1405d8cfd0646356c0118059167a002c26f84731abe0cc47968403075e3ae21a2c0bb08da016205dc385017633f46ac823f192a01642e28345083211e21a2cd5d19fa0c8c6ad805908b601cc1c7834488d701cc1c7837c870b016425083788647356405d8cfd047e325411c80590b8a2cf4270800909b6137c0e4841b0b3603dc1a8832f0652149c2518e5e817733f46ac823f192a016459e800909b602ec1918d5b069e0d44536832906f3128c1ad434586fa1bfc71b8a6306ba3cb2191c3330b8a138426d823919fa356411f8c950176166c3068d6300b211dc6ae83a1071a14f205dc05908b6171459e8cfd09b6002c26f8403083610646ad8d5f004628e41c480bb1ac618342988f671d7211ac2d940bb87120e347778d5c80b3171459e8cfd09c2136c00584df068a0e146ae80590176100c1918379192a106c20c8d5b1abe11846b4847f047216543068d63071a292444d84270b4e0d6c6b38b531d9511fe00584df068a0e146ae83230b8a02ec1bc8c950832357c2308d691ab233f420d8d5b0046138423f85fb054214e4367447f8016137c1a283851aba0c8c2e280bb06f2325420c8d5f08c235a420d8d5b0b1e18342aa885286f3356467e84e109be08fc1bc8d6908fe19f4366852d14fe17f2296c47f0c921aac1bc8d6919fa007c6ac823f064602ec00584df068a0e146ae85c5167a002426d852d0542276c59788531ac60dd41c68855032e356c2578519069a0cc41f2885c8a5b11fc33e86cd19fa2b646ac447f99fa007c6ac823f0176100c06d852d1c9e171405d8cfd1ab208fc00f834508fe163c0cb853999fa136c26f81db1f8911fe1bc8d6919fa356411f80590016137c1a283851aba171427084db0b2a214c30683931ac50de667e801f1ab208fc05d840306f2192472480db0a5a08d21bcccfd0176171400584df068a0e146ae832308c2357c20a8d5b1ab2007c20186ab0dde3bb419d84fd1ac10c8e05d84030b8a356467e8379192a08fc00f847f1ab610546af83f51cba1c44191875488ff11fc2e280bb19fa35641bc8c95047e216c2c7801f068a225c201800b09be0e146ae84db071a358c29c81db05962d1c0cb83150d5a0ac433e888101b614b60ac875488ff171405d8cfd1ab20de464a823f10b6163c1a288970806002c26f83851aba2cf4270800909b6276c2fa82a1058639741268d5f052a3f0c14984150f9612ac54f88151ab60cc45fb838d008e358c44583e50a610de602c88b50176100c2e28cfd083610646ad8d5f00460fd43888e37067613e46b040bb8016137c1a283851aba002426d83511ab60e3c67e8009068a136c1a88d5b0046138402c85c50b3208e42c985ff07fe357c00584df070a357444b84611ad218346b181e91d3901661a285c51ab233f400484db00b20d7405d83511ab60de411c858708fe225c44e8a631702256a23fc009068a136c05d83511ab6002c26f83851ecd0de627080bb00120d1426d83511ab6002c26f83851aba17142cd838f09c202ec1ff8d5f068a002c26f83851aba225c230853d1ad102ee00584df068a0e146ae85c50ada356467e84030b0a162c1bc8897113a214c5c0847f047e08ec11e8879192a106c20c8d5b1abe292423086070ef61df4345852d06061f6c070813f0f8a02ec3f743798b8a162c2c2840300b20d7400584df068a0e146ae8b3d19fa136c1bc8c95083610646ad8d5f071a358c5418531084e0f94793833086f3100c6ac8cfd047e007c42d885f170208d436686c50cfa1a9c06d8087032d016600584df068a0e146ae85c5167a356467e84e10012136c1a68d5b06b2))) (q (q (ReplayFast.packedGroup 6 0x1e2434983aa81930d942828a0d130502860288055030206140bf8039014223744bc805b070a25d44c08503098e131417085d4815708845ce40a7898e0c3c18284bd0616286430e40a18222014602a80a10302060c0bf8925149e061446380511252089421640518306060402a87b302fe24942aa80a100a200340c288c701560f9c064821f014d02ae0c1818100aa1ecc0bf89250aaa0284028800d00d22e94053c92b039e052449740518302060c0c288c7098e131401c805100a60e1449389311272029c49481e703c2050a053c3851272140c0f7851305c20d0a050c181030601540bf892502e206040c1805502fe249417b826f0302060c02a828b125a02ac494828d124e063c0c288c702fe2494053892b0aaa074405087b304b2041c00640ab81560c740cd40ab80aa06040c1817f124a0bdc1374055822a015417b8555030605f40e0828b059a095409f81d3044a04f405581c1059a19320e9c1d3022a01541668183030a155409f82f702fa0a2c12a83550b4e0c220e9c2cd0516009412641c180aa0bdc0e981c102e209ba0e0c1c1022a01542aa8183030a293c1b0831f058e2e74184842d860210b21b0c05503a6070408a82f70aaa060c0be813f04aa04f432680ab813a02ac10f8355843a018a0e9c1c1022a01542aa8259064a0c7414681d30c9a3bea0e9c13f02e2074c05380a10306193404e80ab815600320e9c183030a234446588cd11a6018c0c781d3020f003c5878aed006e041a184c8cf119a073c46941c1822a015417b817d05a2066c2d382d10c99066e19281ea822b0154088c2f7051e0436088826e81571ee40e787ba813b1f04006405582fe060c02a87b50aaa0274065893f03ce02ac08a815d058e0b541668945129a250c0e78941021a24f40c78b2915a63b0c3528b17166a090c5978b2c821b04345d241158aaa01540bf8183013a032c49f80ab0f6a3b142aa805502fe060c04e80cb127e02ac0c288c90f6a05f44a281cf12820d9c1468f01128e0c04086cec31dc9032e16881ea815705fc0c181851192014449e8053128e001c0be803903ce193416382cd128a055c4a181cf031e25040a180ab12960fa47e48354813b06140bf818300aa23242aa831f044a087c49f8941039e2514326817f030601543da8ec480ab0a3c02a812f0382155402a809d02ba1b4c0cd817d051e0d9c02e80e1004a05fc2ab86c501961b240ab83e30afe02d4064409d80aa037c0bf818511de043447d80e111ea15d43c9812f02ba009406781151d8a0274475824b844607aa08ac55509820c34184818502fe23a408a88eb03ce063c125860a822b0a3c1b0410d80aa04bc0ae828f030a05fc08a810d11d60d860f581c1862e09ba086c18500aa05fc08a8793004a3b1404ec18500aa03840bf88f501be23bc3c9812f004a15540c1825911e2073c0e988ed0d6a23a40c78aed0d9e3b0c03d88f9156200cc04e866d0d06043421383ef07f62c820a1c30f061a140c1a183610381045602a80e102ba0094147855502fa05fc02e86d303360d9c08a814301961b1208ac17d051e017409785550d920f8c198811502ae06f6176826e822b11bc151846d03920452065c17f028601fc065867f022a06f21b3c2f51d7d032e59583e30195066e02e805b01c2131c262817f00721bbc03f807b070a269c4d989b71372140c0cd83670d461d442ea419b86660cd44da811587c60e7202ac71700aa0174027819b022a05fc0af831f05a2179c03d842d975a0d520cdc28f0b66015402e805b009e0454147855502fe00e40af82c70336271c0e786f7137506f631583350cf9066e0f3817f058e066c3fe89af13a63b0c0c78ad316522c5c12182a7165a2cbc59a419b858e079c260830f061a0c240bf82590b2a1fac4d58ec3031e2b4c5948b170032090c0388b2d0c162cbc3bd8b35085a3a940de865d0d9a066c7344595858e0c4c0f384c106120c140e786a50c121dd436b82a90e56063c5698b29166a090c2848b2d04e213942b085950b7217da395c17f13521bde05583548d4b05fc15385e3162e063c3f08ec31359015608a8555030a05fc47b86f711da057c18f82d1058e0b5416688eb11e223bc352872b004e015420f88e913ca063c59a82a7162d1cae0bf818505ea1e4c76982048d4b05fc0c288ef11f61e4c260830911ea15d43aa8ec311f2178c39586a50c0d1d560bf818511de23ec47a8575004e01540f3867f11d2063c5698b29165a102c2728b210ac6166a395c4c1097a178c1f784628def15540c2817f02be0b4416388eb039e23c2377c17f004a179c36782d10da708940f546cf830a05fc3c9800c8d9305fc027805d069619fc36486cf066a1fbc00646cf8fe60032364c7ed00191b164e581cf137919fe0f08b1a8cfb273c0e789c08c5726fc0e789cc84971dec369824a8bcf1f8c00645d18fd600322e2cef50ba116fe1f1839e870b0fa41c245b3859a09322d3c2d104aa088c1128062820f1cac0834555967613b45b4453d830606040c2817f124a013c46e453985ce05b2296c28b1d2911fe008873281cb039409b442f9b1a0e646bd43f787ee35f46c1840d19310fde1fb89c519350fde207840b1b2d0ebe15982810ce90e1611680c886470bd4110825481b3048c00980d8836f04ec08c40bb8a1a3a2202cc4df09b633f42e2805908b6) (ReplayFast.packedGroup 6 0x2ad41c780331c8d01ae0108b7508b601ac5ca8ba3159e0e3c7898f6480d706340c482a700d62ae455e838f13fe265c489406b854e00845ba898708b605f40198e691cde1b0436687711cca075c0ec8ea50ec208d42f581df03ca07dc5da85cb079e10e45d0403b803a006c58e402194aa2bcc01d8a5500422c14035838901a613a4068814915f20e4c5808e97161a133c0b3800706a2105457d847908c226220b3c0d114aa0084582806b0712034c274814915f20e4c5808e97061d034e52a80d115f201ac1c78af680d729545858a5502d22abc0b38af701a61b6c54582bb049201aa0b3ca5505760ef452a8169155e29540c6818b0db6059a1dec1e115e50e760f081d482d329540b48aff15f1095e2848e8c82d305a40698a55155e0524579818d030e0cac18c8af1040a07f447f814d136105a60698a5515e601e40c6818702d22dd422d8e430e1219440ea807b16b905a60c6818705420f4c03d8aa681a7295401d8af28167139451e403b83c22bba010ca55004208e401d8aaf01a62be45798aef00e606340c3801b03c2065c35686a91c7638ac0eb81d5054207dc5ba83cb0165034e52a803b15fe2aba01dc0d30076008411c8a5504ae2bdc0b482bb94aa2bba0b4ca55031a062c0b4802d15160094031806503560d7418d416994aa05a212bc021047229543268aef02d33c0c57940d3807629540c4818b0806034c57d840913d62bda069c403007629540c4818b0a7a03c457b800f004a2954545802d15de01bc002865f14d22bf2068c187031201fc23b8150811f006c717403b804215b4193832104ad008652a803b0042023c1c48af707322c04285856d0316062457780d101e618b420e40d194aa00840b4803b0ada06245688425048e3d04068408f94aa2bdc1c78af8804329540698aaf02d200ec57b8021003a01bc73e833d004a1bcc3988a8a804305a452a803b15ee2b44010833d0de6295456881690ada00ec21280d115ee00840698aaf030e01bc307808f0c222bba069c16914aa00ec2b684d305762b4421283bd01a60e74315863e81a706240c58a2b1332034c4b2463f877a00ec52a8af702d2007457d8a3908b60d921deca5500762bdc1c4838f07322be4580807d0a1629e215dca5515ee06340c38e7d000e02bc1d282bb071e0ef457c42bb803a295419e86ed1cca2bfc57c807306f505a652a803b15ee06240c58403081e03cc568403b94aa05a4557803b15f60aec039862b15f10aee52a8169155e0aec52a86668c5711cc1b2416994aa18ac568816914aa18fc57a4667854218ac5688af315de196e77f81e10cb518fe046863f0c9a295401d8afb0c562b4452a80191cd21b3411a82a116ea11d458682a715e5193652a818d031600b40b3463f94aa01bc55742bb830e062403d814e82d3091c577403b94aa18ac568856d031a062c1f6840d084200ec06880b902cf02fc54540d1831a06240c5890d11c6034c46b403b94aa2bd452a862b0ada0fb42108ad1081a0c9c0c681870312062c1218991139224344af80d1130e00ec2ed8a2c807711641448243081a05a438c86970c1e1c7411a803b05b204ac15d816682d3116414483f307ea123422d816916ea1a7c150868b046a04ac5b886cc8c5706240c5802901dd184612389c88c1701cc348460981722ab2025c34300950d960c3818906c9066e304819b16a118260d78aba8b9f061c0c4807f02a10f3e0c68187143e27440498914861b06340c38189061a0f3c2e789f1010226322e7c093012e27522e5c98708b6390c1bf83a5061916e6011819488ef11cc23b830a8b672df45b0845b030e06240a782a11f022c6217bc07b05ed169e0058e868b2b08fc52f455786420c645ba83ff0ad20ac229ec1890316105c4f5428787360a1a263c015035e38ca262ce4d002a248a260cedf1cd2116c3668f5b16e911b628085ca88cb2b7c11f8b1c885b116c0a8430b830e0624190831906160ac403f814e8793001c55541f189a60e7c0a4818d07260dec38483c903ce24040a681f087932b6c00c860e87572e7c5708f0f170d0c360c68187061a0eac1e4808711d6026c47f43c9831a061c0c488df013623721d5c1870312021404a808312ed0c361d5808306190eae0c681891206021c47043858ace1594185436580f605421b0ca9b02462b821aacaaf150a1cbc55643438c7e17e2187c2f706150c360c38189131e024c4be430b899e0c8418c82b108f22dd2184c18d030e0c161e180ae85ef061c0c4832106320cb450242e1831a061c1e4891a84ff00b471886fc849300d40198af083a738b42078ee9149901ae011818d03161da4002835d0d4e28d403541d180621bea0e0c4d3073902ee2b280ba833706ec0d98b1082930cac19081ea8287396c71d827e822b2e147594111852a037c09b410d8bde10a2083c27b045e0922064c0e1026d02961ba847d0143184402ac66708c90146028828f00aa0bdc086405582fe060402a80a10a7a061446e87d3019202944be40c981921c34050808d098e12f41d540c982fe060402a803900a2028429e8979030a237402d8975098e13141868ea10cf604444be8107019226142cf85b9130614142e74111830205fc3e9818511ba0296052800c820f19ec02a818102fe01440c288dd00b625d40508979011a131c2628305097a00e4064859f0c3e)) (q (ReplayFast.packedGroup 6 0xec0c680bf064e062419581cb05ee249c4658081129d023e068808e81a702fc0b3408f81a607040c681870312023c03d8acd065a058c3078709015e0e9476f837f172d058e03d803b004206340c3818b005e02bc1d280bf153a296454d408f81a62b940b181cd15ca070401d818d031602fc0b3830902ce2b9401d8189031600a407780f10472100c1708b671646078404743099dbe2b8a0e6c1c10076008429e89e508ea2ab421c8b7515ba00cc57582a11f25058e06980cf15ca070401d802114aa06340c580bf02ce058c1aa8ab71dbe09a455f8acb02cb10e44f24163831600ec0c680bf02ce008457281c102c62a545b0872f1dbe09941348b6700b22ddc23a825082c7062c01d818d017e059c572814902ca0a840b141658382183c38480cf031a061c0b28475039a0c241bf8a37012e23e20e6c02106c207320b2c1c1004217e43408165024604241848edf172d0c263078709079e0dfa0b1c1c115ca062c01d818d017e059c307870902920cac18c8b7508ea0c240b18b968613070476f416583823b7c54e40d3829a062c01d818d017e034c29e832706420cac18c814902ca2b6c54383090c1224140f08ad4861300ec069853d02ca2b845568adb02920cac18c8205038200842e58f130e1105960a480d302ca2af45b2818b0076063405f8a9b004214f4118c361017223340f08b1e839b06340c4818b126e236c040895882cb0c8418c816505622dd20b2c0210382062c01d818d017e059c572860f0e1205240b2812301a6052457281c1031600ec0c680bf02ce183c384832b06320dfc1d28205039a06340c4818b126a23640408956839b133c269832b063210e421481251d6615320b2c18b0076063405f832b06322a1454a8163840a172a069c0d3029b01ec18440d381a6062c01d818d099e0c3405f8479061e061c0c4816702c605341184163831a062c46d8187129200ec05f859f00420c9c195816502c60254049896712ba0d4c4b185410a8a25ac4b6861f0f1214dc2ea81cd12a1034e0c5803b031a133c05f8479030e06240a8836502922b34003816701a623f4201823105c22d9c54e8b230172078448242e183823b741f8423183823b7c55f40d3899e11e40c5803b031a02fc566823106ca059c0e0802106c2183c38c80d3072e0b8455f8aa515590e5e19583190409034e0c5803b031a133c05f847906ca059c56681c101a508c60c38189004225fc07e823113250c362678479031226740c6830d12390c3e52a84cf031a0624222891d133a0c360a48081141d0bde0cd8aa3151e06c4549425180760c8456b80bb09d2139c2da423194aa0c9c18c826e8383006c01d818d0316004405f8a8e8077034401d4167885a00820a6c06d02a100ee0e0803a80d7078436d403b80d63bbc01d40fb83e2028404180f3810e2332050c18d0312062c0f88929010a231a01dc14901422e1c079816705762d8c0398b7b00d600840c68231172200ec23b8b8d072607c448080fd01f603fc0a684c115720bdc5c4423181422dec0358189031615b411880ef15be10941218952846315b4193832104720944791847516ea0a842a8416781420f2c5b140f381422dec5c3806b064e0c840a48b1d01e62a5c0128adf049a11940b38b8d08ee10944a981e116c5059e1c981e913e903ce0508b8702922c74007807300422dec01786eb000a1ab433280f3171a0e4c0f486cb03e2010404440f3814201ac23b8b9104823c0c5b140a1803a01ac77780a10042052415d816703e203ec5668e690d9a03f40c3818903160f4420180f301e208e400383c902a208c42d9416782920284566806b030e06240c5838f07320c3c5cd84771e460cb423a800716fa2dd407782a104723a6a050cacd00d61774010817d02ce0e3c1cc8395072e2a045708b9b02920c3c15d84770c1e10945cf87191216103c5cb83f3162a126421580a082cf01ac0108167029207c415d80fb01fe03f43078709030e062403d832d061a13042d98150861b2c0c1d28b6714362e5a15dc61107a507c60c4818b0c5a24ca0b3c06b02ce07c457080210066052456d82bb0e120c320f8c02100d6059c0198f0f0c1e1c240a481f108ee2dcc18683aa83e3052401080331cde38ac002866503e22d945cd81e703aa266c04983d283e3052401080330c1e1c240f88b6f061b286c72183a508b60c345ba81f7054228da0f8c021006607c4370876882cf2ab43158abd0042052455a81670c5a2acc07d81e107a518b60c6818b12aa020446a41678c1e3c3c3848ac71c8611dc22d8ac516ea079c15081668c5700840c38189031625ec49980fb000a3c3c3328ac70116076c23b8ab503ce2b12308c18d030e0624308897b010223ca308c18d030e0624043808511b9142e1c783d088ef139474b430f831a0524010818b16ca2c7c0f083d301f60c3a216c02f00662a12187c30f11990f4e0c68187031226d44bb808311d50f3e04d8a368797078458e41678042061c0c581d712aa26d40b386c0877b00840198071146d0c3e0c4818b1252020c4aa430b804200cc038834285773c4c010424994ae1bfa0efc38f1c8505a60c381890859059e07d8e6881a70e94738406b86160c8418c82b116ea261c22d802101a20bdc01d806b16f62d845be8ab7071e00cc7228e4280d705245ba898708b600840358b6316ca) (ReplayFast.packedGroup 6 0x19ec33f886b01ae2f340d88bc681ab191c33e8857179203540af87d68a73138426d800b09be166c30884150a720f7c1f283830a6207b40af86910c8e1a8c33e885317fa0e4c60146a38cf61e741a987d88d23137c26d85311036203440b88010a2a0caa33dc67f04ce19ec5f9467f97c208fc5e44611883e138400584df06b61d2c0f88611029119f642688050646099c0d88bf28cf708fc1338bd08cdb06c45e446478c8e2f92333c46f0bf5197e02080470f41194625585f48c9b01641538c088c8f2fe40d88c168c7f2f8c7bb8be48c63200c0c7881e8c5b09941338c848c57201c023886487830c041e083e3064a033230fc4a102a10f061e083568c13201c080881281ff03fc43680fd0fe903fe07f81010fd10f0618084e10012136c00584df063a0c541f3814906e20d6c1a884a1095a12ac2c2860886030a6c14e83010b0a0024034806307ce052418e8325062a138400584df07821284308c4ad095618262fa8ee087830d6c1e08bac8bc312a4255854e8a73052429c841e88cb241c6c24301853a002414d806900c60f9c26d829701ea0524270859b063a0c94180815f07821192152c2a5093e17821e9c22b07a51786153815b82d6056c30d45d58932127c45945cf8ae60a142e645c581be09322d9c2ed140116861df835b0b42002c25084ad016a07dc2d985c50b9713b46f945c58aae01e400582651f7219722d9c4410a510c3e00582ef061d168600584df06b6128425684ab0b42151c110820505de055a2d0c35b0956137c2a745579f5a016217cc4df023614ec08f854f051e0be4138454d843a08122a2c35906ae1506254853d8762052229dc11b1406047a29cc4e1086e0d6c25184008a5b10dc0a4452999ba13b467a44d583c2006c50a44d3807201040e38804899f2304454857310bd0d3e27084db04a60a541a744c1902e206427f880a88cb002c0bc8151016a053c23782ef05920ac222fc2431a5510b629d83028857144c0f48393164d103e011896e87e30b140f543d3853207121cbc397047e091c6f84397872e32ea1e8c2850c6215c42e243cf863e0c740e243cb85a614a411381ec87930f2411f8df4879332ac1208cc0877b002c45343ab878e0dd41d44397848232a21c2c1af036230421bfc00b0586229a1b3cde3071e379a1b2c879113e178419381e903ce3482193c3271aa50d86005814e86ab01840e143538102020c413433189b6137c0f78531044e07aa052c48f078e0292195c32903c2372c1c78dc0865334cc1c78d3c864f07846ef4323980230c41338c1680a301445488b0f03662a32190c2190181008601484170041023e08d808f023d0c660b8811a861f054416382b0861b38541208d3c86170c2c5f28bf104862f1a185c30b1836091c5e5430b848208fc5e74309985e2fb41208c1685ef15942868a2085c312a415dc34d04ab0f5c0a442518c8e075a010c02107f909161ec83e51d0506e644284e2804300840dc423980420d9a11bc021064508c60108e8e83e300847e441e5804214b20e6c0211e61072e0108e84838300845dd419b804229ba0c6c021153d062e0108a6c831300843bb4187804229020bec021176500ae010802a82d300841944167804209120b1c0210b41054e0108ecc829b008426a414980420cc2091c02104a903ee53a8409134503ce53a84091d15028601080a081a7118452940d180f605e44fe40bf8042107c21c80a196a63f041ad408f851e04ea024c4eb1b5d00ee1b58eae8043028405f81c1011e01ec06889870076008429e860f0e121c64024818b0312001c078833f08060e241d283591436109c1f98b66814300ec024808f031606240038021014203c205fc1c1011e01ec068898700fe00ec010853d0c1e1c640c58189000e03c4024833f08062e5c4b983f28043023c03d807f029200ec010818d0316034c5b28abd017e08c454d40d3811e01ec0e080d1130e183c384803b0092134c03f839f09ce002c1c48a55099e0df41bd845b074a141c1ab835b067e138c1c28557088902f67838702811f05a404740a1867e0d5a024c14d01a2261c01d81c1031a061c0c4818b017e023c22d81530542034c02480bd146e052415d89870382008454a80b9014203fc07e84c116c102f6047845b0b9e052415d81c101a2261c010860f0e1239a436080930136028407f80fd09822d840c38189011e116c0a982a1130e075c0f08b1f07da023c22d898714aa133c193818d03120c84195831908c20dec043879111ca11141288b368093034c047845b030e06240a982a1031600ec0c680bf130e03ec29e8151000e02f40248a87152a2aa432d8a8e809300ec29e814901a6008405c80a10246012456d40a1831a062c0f880f301410126069808f08b602e40c3818902a605340e0832106320c2c15880d1130e070401081cd0246066c02440fb811e116c0c3818902a60a840e08b67077a07f45a540d3811e116c2e7818b0076063405f814d150a03ec0698abe81f703444c381c11cd21b343608a7d156a061c0c4845b02a60a840be8abd0292117c15d8a3703ae0824173853903ca2adc3398675046a09ec11b40d3807600840c6818b0a7a0524556812301f5034601d818d0316034a047c08f0042034407f818b0076063405f8327030e0624195814903960bdc47489750102269a068c1490316))))) (q (q (q (ReplayFast.packedGroup 6 0x70a22bc04304fa115c09544d386d60d5a25dc62d09763202214c2fd085112362988b450a69099e133872488a7158c20c83fc88a31494759443d8b0a176a191c5a30c350c862c2851c861711442e7429d87de123430940cd863e033214dc29d02710a46178817a850f2c9476942158b62186a086c2f3021907661ea8320824b0f5c2bf40e785860bbc09140d59c923964302823507ea15d42f440a58dce2d540b18286813b17ac0ec861703ee0492031c29109c2035404e8063095e12a42e184c280c702740a682970522018c426829d0f7e0274052800905360c74192806902920f741ed832280c7027405280d50012136c14d829705220a740a483c507ba0f641ed83d70986018c1a6836306161e6c42e80e70a062142073c2151802039c0cc88388617191c00484530616099407a8211083a10f408e43638cbe0d8c3c744bb84d23aa2180c3010c8d027604e814901aa130c21f835a883f1e2c34d8ac2813b029414b829d083e02743de84d3008e1e6c1f38850883f0d5c14e82970536018c20f87bd0522213405280d509be0f942a384c30b6e047442c81010421039e75e808d01cd018e004806307ce01a204ec4bb07ce0a74148829b014a124c06a800900160c7418a84c3036a091411782b10f3e010404e44bb853a0a4414d80a50926035418e8315098606d411784bb008e197c43b83e91d060ac225dc00900161f0c04e804505621e3c1f48e8289271efc315804107ce1e7220fc29d0522107c08e80d508a60294270831d062a130c18486470422170c31081b104ca0ac431f8862883f107c06a85b70985114e1e08bf8883f137c19285470ab2270a1e0cc0504822f82052c0d5014a130a135c4ab0a8d029614b829b100a0a7406a8291063a0c94052845307ba0f02052c29b0012002c14e831d062a107c052806907ce0524249841f053a002414d80a500d20f9c0a4829109c210fc2e140a5883e029414b829b100a0354148829d064a09ac2db80cd09be12961f48546883f0a6c0528297100a03540048291053a018c13585b7097a107c2568149092b0f941ab441f8f2a0024031880f0f6e201c00581190fc202bc07e8095177909ae3db811d0c122f545ec824117bd029614d829d0f6e060c14b88050522201c13c831d062a125420f880f094a167c25d83e707be0f943ca880d102e086431a84bd0b6e204c304844d014a202411782d9056609aa052c2b10be617740528814897b137c2a344bb8f6e107c1ab44a581aa130a24ac0d509860a440a4831d062a10fc0a484e10016170c249c623094a12cc7704453829213840a98f250f6e201c0a48153096212a440e811901fe204c2d8842f99ce33241208cf8883f0f741ec8795079b010c40543c187ae07ac1d3c80d0f2a021440043238cbe2194438850317da063c0f58822860309a41328c06842308445ed4127824e0c8c108cbd503622f5a093c1b5024e330c0c5c1bb19ad049e0d7821081ab035409383bf0291049e06a83d90a89035618085d30ada138426d829b052e0a4414e8279062a049c24584b5096e05240c580d5100a203c24d8495091e20744098815085229cc2f685dd1012166c40d82b307f21cf430380f90ef61d2c345841f019e04a206ac1270916052425e84bb096a174c2b68297052209e418a80d5109a215424d848f10c2216c2148a730bda1774427885f05b20adc303877f06ae19bc1f382150f35035618a8279053a0a4414b829b0ada174c18081270316122c0a483c1074e126c06a43a78c8e0024434822f079a21ec0778147027e228c24987f081ab0c04148829b0ba6049c2458149062a09e414e82970ada062c1e08647097212dc00584df063a0c94247835707ce0f7c21780d507060854067812d0d1a07ac32b80c1011a0e9c04b8ebd0c622fa21e0c047008206d41e0849b091e10bc1f3862b1122222c1178a7310ed10be3ce87b10f5608bc539879e8783221c1f387a4842306cc1338d4c836b3b3c0d781bb1ae1062e25e84bb096a122c004800b0f7e1ef43db87c70936123c3e887cb085229cc2f685dd013a1f3c11782d90566191c3038ecf0efe06d43374127853a0c7419281270422062a1b1c0450f85084614e8127078208443e282970602138426d83630b363a4c1ab4363853a049c14b83c10f1e002418e858501ea0d8a1e6c67b0c8d0d9664381b3191d0d8e0af80810f65084614e878f063a0c94042818b83d61ee2093c3c106020a6c14b8279063a0c941ab8127100a203c3ca83cd03d6200415c821103160214406418b87be05241b8833f06b620440c584ad0956114c40a87e1103a11ec1b14127824e0d5c1e0829705220c74192831500821e743cd84e109b607ac3cb818f1d9e08bc3cf82b11d8e0d943d183df0bae3e441cf43658f2e0e2423b8e990f5a14646a481b31a11049e1ab83c10602174c270800909b6002c26f829b052e0a4414e8279063a0c9418a80d5019e03d40778419083616141b884cb07be0f945a98445070614c407c811903da049c34381410c9e04fc2fd84290a72191c33e8365085e21a442a822f10f50d964138365113910be1ba842e8cfb21bc42d822f110110be2178c270c2306c45f44539901e206c40688151012035e1ba8b6c81ab0c042e9829b052e0a4418e8325062a14e42c280d5100e2014408867b01ae2f2a06ac64701aa) (q (ReplayFast.packedGroup 6 0x2c2ee85f10ba20b7c04187fb0b460c8c3c287870f163a7c750868b06161f9c055811b0f6a09d407f8a99051233bc206812881570b3c201834f052a033c06f824f0fa615b43068181090a1cd420983c5072a0ccc1d187ee81071ffc3fa8051010616c43f482751542046a041c5390fce002c00485f10ba20144041811f0fd208bc67380ff15421ed2041c5dd0ffe1fd424b800b001217c42e882df0c361e2c223862f00a209d411582f880a31384004800b0bba167c2e18ea700c611bc02880ab0fea1ffc24b862f01061fcc223816f0be2174416f861b0f1608ae251825502921fbc1e283dd0902161c3c9416f888e1ffc24b84e109be17742fe87f705da11ec1f7826f08c603e45ac8726810702ac3ff87f5092e01442378ea700c613842e1859f0016137c2c280830bfa1004176842104de0544070811a8107161431785390fce002426d800b0bba17c425182550ba205340a487ef069a0b7c15983db07ba109430d87f90f261e3410c81850cde020c14187d301c21ed2055c05108de3a9c03184e10b86167c2ee80ab05ea09bc07c822b02de10f40ad88aa84570bd413780f909c2137c2ee83c50292128c2fe82c9047208dc0ad88bf07aa1ec20b7c4e10b863a9c03180ab05ea09bc07c817f08de167c26f85dd02de17f4164823702b622cc45c88bf088e11ec31a829c82df138475385c300c602ac17a826f01f217540bf805108de167c2ee85f1094609540a483db02b614644598883117e120422382dd0c6a1322055c05108de3a9c2db83db02290146753846f00c613842e184df00a217f4164854f046e3a0a028c4e10b86137c02882f50a9d029e41c880305ce085c10788490796207a028c46f0be23a9c29c806309c2170c2cf85dd04de03e40b780510baa029c055822a85cf20f41d788028457167c0058883114a21843ef881d05aa3a0c1e58237106e212c05a82e70136073c62240a780a211bc75384e10b86177411587df05aa029a115c4e10b86018c13780f90b3e056a028cea708de14e403184e10b86167c004800b0bba17443fa87ff0fa61f9c16f849705aa186c091878100a21f84053c22b1d050146103862f05be0ebc0c28051014e1e4c11687f882df13842e18ea700c609bc08d80f908de17c429c859f001217740ac816f086a03dc21ec063087910d6005868900ba1bba0b7c16f11661ffc441889109320b74224816b086a1a3c34f416f82de12e425a815b0fd912e60ad87f4896b0024005844902b6174416f87170c3505be25a84b9092e126c268888881570bac37b878b0d3605bc04680aa8a331fbc44f815b8baa0bac0ad445f8a32146c45e43c98792324422f8d5089a322843f888a508921342237c4df09c211bc2fa46ef815e02aa237c46f0a672d4c0a442cb876a052214bc20f0af9086e2b0860d0dde13942c982970a660b2c3ba821a8c4b0bf417785f68b070bb4138421b8c1a139437785610b260a5c2ae86ef0ac213943068593052e14cc284821b0596048c31282af0bed0d962c1871d06c9086e299821b0b6d1dde0b0842701fe04143df47758a1218342b08227024618a43b7c02b0bed1d56161824c8a6711dc28484e50c1a14cc1f087550dce189e31381488eab11dc28484e50c1a14cc1f0846f02911b863368c2103622fea288c6e108d311a40a44471804a3b4a1c0c51108e20e023a3c1e718911c3e120870f1c9910062b3840081cb0a54072473d89d6337207dc38f01f51cc6778876f1a011cb603a8f3c8c6304bc318472b8ace28f2394c0150e511c0e0f483930e051c760d781bb19391c5e3c3868f086918c600380648b0f061439a4539859e161a08ac11500c61574794814885cf18c40c787e3106e20a417385388e1b018c2ae466d97ce34c40d98d008b072f343368bc68afb18bc4d245238b0a130a228cd0b180a06ec6cf42639a2e34742048d12822b15f408a856504c60c7c22885230b69114608a857d0b062b5a131c1150afa114456b41158afa04542af82a3063a176a08ac11504c6148e2918b8a84c73acc18f8262822b15f42c1811509c60c7c29183908df713b4707457d8e1a1c5c28e857d09c6148c759831f0a1a1bea38bc70d064a3acc29184e30afa130a096c04702591c362c18451064a147237dc2a3072215f40594587852e161c12746f785d6186a377c56109ca3e42373c5610a123eba370c52d08011b4e1c68a4506f91b3e1ec83e7015d1ade2ff8e591c9214342b28621017617dc22d82a10d6e0fd2365c4ed18211b2609781188d8b13641fe467b850e19ec329453d877e14f235ac27705760d5a0e0c07f038104f63078f8681df04f407746a58bf21a0408440ab8a1a3a0c055854e8003000415385508d4715a474346918872174a346c2b3045e1cb433082a8820309f40808128830f0bbc0c341e58586079212ac4a304a91a1e2d585788b8f090c2e389d88cff0e3c3a3467d86260c7c10242bb89520aea33dc2c702bd197e14582710626093a220c35b0882052215dc0290575195e35685b88c5b054414881548c470c7c192824e8c130a9c70e447389b211cc30484008c271064485460989ae11cc03f82308baf13642e9c0a10801173e23883fe8647125c1914215892e0852115c22b051a048a2dbc6210a1a15222c4c589098515fe02e8138821b12ac0864539893e026c7b645258532) (ReplayFast.packedGroup 6 0x21e02884ad02920f7c1f2816709b6002c26f82e7088a0db414880b105f6151c17c810d055a04fc298808685f301442568445121611d40e3811709c2002c26f85fb02aa148c157812305e20a7c075858f04a50bc607081348523014425684e109be0bfc14889de85cf014425682e8822f0144256811704ea0b9c174c24502910b9e02884ad149e0b740a442df87ba020216ec3b306ad08b626f822d0a910b560c281830f1d0abe16a8284845b138426f83cb044e1dba0f6c00b09be08044d0405196a605240f68b5300a2138400584df0962129c25982af070e17d417882c9027e3adc26f8547045a0f2c0408527073d0b5e1b18795079a1eda161c4b102910abe27084df094e12cc2fe41ed864a0c5402884df0a6605e41028a46810f07b4040c081010e209a14ec4db09be3e8206fc3dd0539029e06f80a7115d037e06f88b30b4a21b2155c2ab1176140c44742ab8a02141444642a5984e18445fe429d87ae0e9a144c3df03920e82043c081010e1f5213dcc73071e31ba040c289010209ea144c791010a1f6a142c4e109be0a1213dc0870f45070e22f827a810f0d4c043879680b708a402d81c2850700241414285828204fc2fd4283853209f603281c684f720c428a8834820f1e743cd879f0566041a11cc867113221e411c885284df08742a5410785b2041c11786d10dae0aa211cc63505b21a3211bc5051b4108ae349853707520e4c5bc4215875611f430a42119582122421641f9907604143f2409b81361f9404b87928137026c04a879883bb00241f483e500cd073e40381050fc106ce27f83d08317136c26f83d707b614c2028cb5300a1061e10f820480a3189c028418180123e520b5ccdd020713ac66b40e58422040c072415b8eee03fc3da4103835e062a072c211198606cc66340ab870a2f8c0d98d18810717b40ab405180a2020c07280ab116609d42d7886c8203296c33a40e581060144055827501be1c3405340ab80a2046c08f828f09be13842c180aa81bf168c2d58874814f230c2d8887281070144115808300a2029c06f80e502560a8427083fd0baa177413a887510d621b437b878b0d362b0c08083ef014221ba080cdd302de3662072c0830baa177402880df0542096408f8529020a22cc37b878b0d360994686805902060b8c0bf8ac3003601d43208a371c9207ec080823481bf137c27080ab814217f2053c0830baa014427084df0bba02ac06f85f702b6047c43a886d0dee1e2c3c687810d36155c431816b0eee039442682b305d618bc0bf8ac3011a060413c82991d7a19bc0fd80a68303002c09b80e1029d05ae1528ce282b7137c27080df0bfa116c2fb80ab0806020c02885dd04ea03e429d811b051e09c419082d70baa05fc0ad816b1166212c44188c30d3a1a7c339863308961984750868f08660fd438c869704660acc1428675055617340fc82411a19037e02880df0257060408f40df854202ac04185d502fe01442ee827510ea21b431782eb0dee1e2c3c6869b01be1ddc072884d158604ac2ab816f80ea3ed2095c08d00b2343411d823d055e19bc10381fb040a20ea080c23b047a15f206fc27502b621d2055c08300a20964171811f015622cc0828cdd04b6037c15088b3080617540b589e50d3a1a7c6778ef31d4204ac2b6816f0b0a0404461416f89c2137c2ee85f5118a051c56087de8257332427084df19f210bc72e870f08b63aea06fc4e10016137c2fb8883045e037c43040ab8baa177437b87851d0202ac0ad410188961732055c40301fa041413287c91a1a039442c823f048208f425d8dab0832106c0708f791b0a1f7452484870605020e02885dd0fea1ffc05582750fd20b942d882150f0e1a2c0e7823701061ed407f844d04fa04040958cdd1992033c0d7823f0fc21f9c1498754810701443ff80830fe602ac0e782370fea177413a87e905ca08543c685b10c5e138426f80e50fce09ec0c3826500b234345ad8241047a02840b7866f0bea1b9c10381dd05921e0a0c3c2750fd209ec5848cdd199208f43378ce303f207740d687e50fc61f8414c8186846f1fd413a87e90b6208ae6bb8b5306b605242d083b71bd1073e3fa85dd0ffe014405582750fd20b9410a878d0b62020c3f9862f09c2002400584df0bee17440e780ff0f6a03943f382b304f608bc5c18d771b6e34b4337820703ba06b43f187e10796149402d87f904321e4a0e7c00b0012174413a87e919ce08bc3f380df8b1e094c075814e8157020c3f987ff0c5e1fd424b805109c2002400584df0bba03e429d811f02361f9412c828f05d2160c2fb85fd0ba20c8422d87fb0b46112c19187870f1a3a843478433015636dc0e787e307961522055c3f50e321a5c11982850566173459882410cde34340fc8d1e81071ffc3fa805109c2137c20183fd0156020c2fe87f707de037c13a81818e72160a06fc7f5023e1fa42d88ded1b32099467740ab8ffe1fd402884e109be17742fb87fd0156018c2c1811f0fd20b942d882150f0a1e1c779868b01be15b42ba8ea30fcd037e2c187e90ffa111c20184e109b605bc2cd82c3158209343e980cf01be04043da40ab8ffa100c3fa84e109b6164c3fd856f0b4602ac0b785b3023d05be6fb8dab04ea33e413287e88157046c3da827501fe33e2041c4e108060ff43fa84470ffe18bc24b80510012))) (q (ReplayFast.packedGroup 6 0x524041c3df06ad015604380510016137c041830500aa08940a4823905b901560058087010602d4101830503da01442ee83e90a7e052424584a1050a048c03180548107014426f8083029208b411280fd8bc20bbc7134083808e020c23b84df00160e0c04383c5092a3a0c2a3854b0c523af40c3827101fa04543f188290f2e20c44138823093a08ac17186a102d904560f0874681fb3114630842b18c9026e26f854b07d2026a073c1e103d23192051c61302bd011e028804701ce12ac05183250289039e07e8047010e014426f80e70a9e12a408a40fd808e021c10e80fd0146039c14581148147021c051805081fb011c10e808700a203f4051c4ab0c52028a07ec051008e08740bf81830252021c26f85dd01ce04540a3802b01fa122c2548117044a02342da852700a9060e023862101ce00ac031828d052105fe023831d050a051626f8149038a156c10e83b10a9504b6097815e8253018c28e41278be6054208ac00b09be052408a80fd055504561da84a5060903f6177854c81d70a340e240e7845a011c0a483cf0539028e00584df024e1512023c087022a011c1278ea3059a0d82023c11501ce094c06781e50c46021c02880090016137c18a827900c60a541488119031a03ac093804701fa201c05187bf0c5630042778c3081fb05fc04182e3025a202c40088190f6e115431980fd025228940a28311057e0ad440d85ef101105161098209102e14fc401412d81ca0c0407e81b50f9a1f0c1348265046d011e14a81190fc2011c3f4412782ce08e40a480af07ca3c52023c2950f6a1fb40728047060103ae004811501ce014414a818d010e079408c8063052209e412980cf0bba03ac25b81270fc21fec3ff87e90f6a169424d82e50c321fc43c381670d1604b43f64127852a127c40e88750fa203f409340eb822a039c18a862309be03ac04682050a92153c1ed814881d7177408a81e504a6033c13c8063052a051408a80e700a20a5404381e50232018c148827904a6020c27085dd0fc61f843ff87e90f6a083c17281830afa0afc15a82bd0ffa1fac3e985f101d60ffc2224145828a05b456182e310e9051634f869b0d161e2c26688c310ea1f4407e84590251039e311808700a2137c2ee848b095212842558117045a08942a789170a72039c17782050a4e023402ac0550fde227c20f84cc822b020c043805109be17742a28167028a132c24584a10956045c1168285044a153c2da82ef0442149c0918205022a09e40468055052e214a02ac055042a05b4350869b0d261e2c30e88a5075622e202ac7f10fee11f41d5837500aa1c2a10ac17f060e0bac17188a5118622e443a83c7042a0a3c22c87d0852f1fbc413889f101a05fc15c82eb052d0516028854502ce020c04384db0016137c0a48239078a0f7c36783e5048a0e0c29a85470a9618a433e8ebd0b6a09c428e82af059e0b543f7882710ce226c44c889d101a05fc17182b90a2e051216ac4e109b6070c1e4802106ce0ca41868241071e3822157c0830a8a08e40a483df055e0b3e410879b010a214a157c08300a2151411c814907be137c00581670706136c1f28535048a247c1b6841d05ce021c367854b1d7a147433e85b503ee0abc16782d505f213740d7845085f3385463f8e091db23772173c82b0f4e021444a42d584c60b3c69a8d51189602e400883990c750b3e2ba84ce855f020c18483a70c8e13b41e042ab8a920f6c2a7429d8106138426d84df0bee16d42ac854707ae14d2148c4e11ced0a2e04380510016187a142c117059208b20f2c05109c2137c311828b0cbe079412785bb059e17da135c63316bd08e61f38148845b014427084df09423f420b7c26502dd089e0a48225895209aa103cc1103fa2f0a0b9c2ab0981041e01187328107021c270800b09be07bc041852b0a5e045c0838149031602bc2a58625174d045e02884e109be1284328410783de020c29784e109be08941f183f10cce0522041c083044e0fc4065808706c1026e04d87f10f4a024c421408383de137c26d853105a607ac192848d045a021c00585ef0105021e083808700a212b40a4810d87ce0d5a083c051095a021c1ee8148810f021c2a240f180b207845f040a390e614144324043801201940e3880710161edc3ca84c1102e010c2ec8c01182e1d441328a2508ad021e02884ad09b6137c0b3814907ca0f7c126808700a212b40a483df0521021e02880870226028c256814907ca03c416a80f909be059c1ef81170bba05cc0b882af027e0a140af80cf053a07bc2da856d020e152c102821d040e043411c808505cd0a7626f84db04990a460f78080849b12342a540f180c6014436a8051095a05241f281670979028e028808709be059c256814907ca0a4403180a3049a152c0b8867c814701441488087022614e40318051014603c47ea429180a2021c08984df02ce12b40a483e500120a74148818d052609be13781c4853b021c0b8817300a2137c0b384ad02920f945cc8f1485230144256814907ca059c26f808702e205cc14886231e290a46067808700a2044c07c84ad02920f7c1f2856d053a07bc0e3810d05220b9c04287af0f2a11b43d642e79066200423688308523226c44c846d101904360f787b90f8a02143c7408780a212b40b38087062e07b40bd40f18012162c29c828501e1) (q (ReplayFast.packedGroup 6 0x170c43683d9008e002c0b181b30292016c2588309061e1fd42bf88470f5202b40cc809318b9058e4568047001605541bf83bd10b20b14164882d1162063c2ef8d5680c303d4270804302ce185c2e181630e1a029c0d9806116ad06ce45684e10c2e170c4368047036621fc2f28df91b5e099467d41b3915a124443682e5027e03fc51887f482c7011c0058155077a0c2418f81c481eb058c02140c990d603243ec40df87ba0a0a065c1bd0195010e02183588197052402dc00b094612c40ab40438952052402d82cb09b6002417084a9008e002c1ed83d707ba070c033822103660b5c02180df03de062c16981eb062e3a42021c05b07ba12a426d800905c20b2c1ed83d7038606cc16b80670442011c00584df01be07bc06582d10a26062c24683171752057c0bd82b102ae11e41fc80f50a72010c0b982b706160bea06fc3a501be0adc152801d071e01cc39141b38012019c26d804709c2002c26f8139053618dc18a8325063a0c240b9817b029e0bc40f585990a6a0a8c07b8c2d18ee383c6ea8d491db2380202dc2cb09b6002417084a9008e138400584df04fa0a640a483db07ae0c340e1805b038a0c5c18f822302f60ac429a8157029e0cbc23c8111041a03dc12581b910a6225444e889b1132113c24181b284970cac16a882080b70a641eb83db026e016c088815d0496011c27084db09be14d4197859b1761070e25483ad029103de26f84db0a6a070c1a2405b87ae0a6402d800901ee2ce4040430d89520524023800b019218b41fc83ad08f109f600484a902920f7413e430b833a30020dec309037906a60d48d7a8613011c18a831d05610b2e25482ca860f0a641aa415b866a21f207fc0ff02b61f22182c4e114b90c06004800b105a208c08285e685ff002403281c702e60b5c60b42fb9082211419a883e811f10ec04742f997fe30ac0d88bea8153009c05484d306d6019c26c83dd0a2105f617c8029082e10dc0be834a85f300a420b86c506a10bbe02386a285d70d64174c3df067e11a41fd42e783ce07846a342e383920de40a442dd86d20d241eb874a85b710fc0a4421f9da601ec2c080af043e28a20e8c01503a10b3e1b581c8856f1b8433682b7037635fa166c4ef18450b0600c801b00222f1a15fc2bf09da3e6215fce1b1b2505be153816e82d313ac60040b59e660ee405a8169070108c60f08230857b006c0088be68577008c00b8bea856f06bc336419b89da30aa08ac1af0b71039e08a80e7188905a61ab833f06ae0f7c0cd8169086e12ac1d186e708390abe36e86ba852f08fc781429380f20054380404580f207841c7804501f9064e1c685208113118415385ad054e118451185af0c05011600d86c10d7619a437886a70112298c02281928353361c2308d7c825f00940d440ef88120a5a034c12f0c6201a411481c5052603ba155c1f7146d0a76206875a852f0fd43888a3b0de908be0238ad68003090400041a989b63b4a03ec4390bad000e70c807d1e123bac78681a900060e3c79c88e70d821ab403e8f091e1a2d3c0ce80fc835301f478480731dd60e3c786802312d1041e03c838f1d6a2d3a03ecf3900e206a415782971e1a3bac01184db1c32041c79a807d140e009478582bb056d041e78681e1020e3baa0d4c29d1e1a3bac0118e3105563cd414e8f0d1dd6008c2fc8e6f0d6238ac70c81af03fa16e40d48e6d045e3c1215dc4d708162eda155c4d714f50a5e26b82ab052d0ade2398e1685570aac01a8e18855f30bc2728c2c85573c3477580231df10a7626b802d052f29ec79a42919cde183c73286f3122102f61cc81e9017a2c1a146c35705760d62145c01317c10a167c48cfc849f13b46a742379e9a3412116c01f04ee109c1164231846208dc5048575142d08de2b98571141508c64fd89f90ade27da112c36b0dc908861128037044108961128c3d00622ef2112c03500660892116c40d048e1d7c1158711035619e476b84308457292c374875e844f0f0c538411d88863d745d8811c844b00b45eb4221806600bc5df400183c6000471a421d88c2163210ac43904ed050e0a186cc8427178422242119e5e0ba43724195832a1bac356420b832a1ca435642098eba3c4204ac2650129080e2778d3683e30a8422d82f681b31d9c32480d883db13b46df41e5848206520eac0470ac202ca0dbc073071e3d0a0cac1bb002a06520c6c07109a9061e0168a68830701cc33f40d7891e035a0bfc40d0b8d05b60d5849281a3132c068414580e2196a094c2c10421049e1b586b4822f01e479e40fd80e60e7205ac5690b9d028e2b386908137008c1c681e300f2268c4b7845d0dda1bcc71586450d5e075c0ea85211c82065c16d820b056e181c14089ee812b09a46c24051872601cc2308e46808f02d4023849500a1021e44987ef012a1e8a02ac7e3105202543cb4051808e0154046805109be052407e822c808f014426f822702520db405a84cb1d060154046808701363af426f85470c5209c433e804700a2138426d855d014611140db8119022e02d426f8547010e002c093814e814702d40058055011a021c04d867d065a028c0234129816a0d5a08bc5c501c2166205ac54100a101560288541008e021c028800b09be015405a83e1029207c4255822d0bc208c437382ef0b7e08841828204816b015402884df044a) (ReplayFast.packedGroup 6 0x2410f40f18012052a076c0090e5503ae004847081cf002433d40b3801202ca072c009050d0386004850e81bf002425f40dd801228f206bc009144d032e0048a428193002476940c7801209ca061c009068d030600480ec8157002427140a78342069c73d4063804638cc0cf872480bb018c02e40a18012139c51e409f804e09dc1b582e106ad024e004876280ab01543bc408d8012095a023c43b008d021e1af80310ed1021601a8f9a81070e3c5c7408180122e12034c40900460904758865680cf009c1b5835906f20b6a032c241008101861b5806080c718c4031874880c318c43a4806100c708a407540618012289c012805d80d21b2202cc73b175d015621b84e9082a0b740a44047814207d2021c43b014238a2020c015035e099473d400d80120032005c1490a7a399a004c04100ba010c00484df0196002c1ef83e300ca019c14c826e8017015402080c900ba010c26d84df00b22104246800b018e030c030400b964e07bc021804700160204197889d00c602bc09f814110f2225c2f1832680c72c9c0648841014e017426580431cfe021c07340558086136c26f838900aa09340f7405587120164005804309be0e0c020803900ba011c26d853500c60fac040836f065e0cac41a88290f2e20c402a808d015e076409f81410ce22094417864f01ad0156064881f0016010c26f83890706029c02e84cb04f639fc02a406389be136c1c4853500b2002c02183830082032402e800907ce031c061834d0656207c030c6390409016602080a700ba132c023800b0a2607bc07b8391065e0b241898081029e030c0bd404180ba02ac0e3804300ba0434023805d0996010c26f854b0a8e10a405384e100160104090813905360c9418e827906120a541478ebd0b8202bc213816100c601640728083008e01c40f58085012600dc0304093810a011c08486830d021904363801b0c7e3b8c5f04085805e00443524083836a191a031c05d078a205c3ca880710122064402818504320b6415984f280830104031804309be152c053805d099639fc005854705fa011c33e82b102ae2e9c27084db05ae027c1ef8383012614d423c80e70722008404380f70655018e02184df0a8e152c17e8041174e19f4053805d008e136c03183df0a6a0e4407b8bc518322f746098c3502de300a020c05d0086002c26f804107060f7c03140418106010c00580af00ba021416b83df0086137c2a3854b05fa029c023805901ca06d406e826501820a9c020813f05620b1404040c1808e030206ec05d0086011c0b6871b06b503066d181bb1a1d01063cf80410f810216041804700ba132c02184df0a96151c2148617014e0a9402c80e50c8e01e41ad8439084e0be40608265010a288c61940c180f20324023864d043a3022042c0c9008e06c431f865c81070174046804309be152c1e288170f2a086404280c101ba1d442a98513010607bc1d340858f2a017426d84df05ae0f7c4068085013e12340f740cb80ba00241f283e903ba0f4c03240c983ee017402184df0a9602ae1f28062814f0174021849500ba132c021804709be151c2a5863d0851027e3dc879700822002049c043008e002c26f85470a9619f417e82b11425018e021835680bb017402180470016137c0a484ad094212ac0ab830f0a9d0186078864d10490176021835a80b708fc651404380b6017403180431726157202dc167029a016c03082c70086002c0ba84a302a10186021804702ea016c08f82ed0561017602e8043074a01840b0817102ea05241ed83dd0126044c1ac4093808e002403282ff038e05cc16b8c01186630445e18207054e00d404f406180ba010c0058061063a0c2402d814f02ae052409283db07ba037c055813102bd018602e80430012002c030805b029e055c0a4812507b60f740498067015604ec0ae80a681570024033817309b60d34005815708b6011c08d811905fe0b5c2138259186630446108e55054e30ac43b887907f2056a053c05d0012018402d814907ba002c0a784db07b6024c033817302ae049402384e10276171407085990546062c19880f71c3e35241188dd48127017402181c7038a060418f812c80c30184254814907b60f5c1ee804709be024c163814705620c3c17985488127011c04082c507e20c5c15840618086011c270811f05da160c15885bd058e0b140a983d705bd017602184e102ce0f640a981490b7a05d4095805a8087010c1ec80cb00b90166055805880bb010c0b384e100ba170c257814c80bb017402183d902ce054c053405d8e1a017407a804307b2059c0a484b100c203fc0cf8cdc80c3010c1ec814900b6011c00584b10946054416382b1062e0c24187805d00c2138426d8137022203842cc83f1012607e42178838812703d4030804302ce14a40cc8105060234340c787e680bb018402183d9008e002c0b18149094612c4182805b036621bc0a8830f0fd20c2402e8159107602b43ce80c901260fbc63a416380860f640b181490367010c0b384b101fe14a20b1c04307b204e40a4830900b503d602183d9058601840218167008e002c07a84a3095e016c0a882c705620c5c0b180a70a51058e07f8307039d03d60a6804280c3010c1ec816700c2054c45940618086059c27086170b860184053c70d014d0186021816700c2204c07a84e10c2e)))) (q (q (ReplayFast.packedGroup 6 0x396120811113ce335a06dc0a301b604a409f8d0d18ba35dc03b80471b5603941208d85041600ec60340e581ca3432094c0db0e7a04a406d813709d636bc6868d8518ba35dc03b80331f3a1d6402a8dab0c0209042bb84fb1c6504de09480db071a13ac4f48c5c8253036c39e812901b604dc09f8d0d1b0a31746bb84e71f3a1ab402a809f1b560794603413f89d6036a094c0db0e7a036c09b8129027e158c059413f89d634346d58c5d194601dc7394129827e036c26c84eb18ba01dc0198128827f141c06d80dd0ac63d142758d0d1b563174120807700663e741058e2f1c661d6460381db09f603dc7bf8576826f13ac6d340959b0e025449d4123803a054a043c017010d04861238e78821f00740c340ef80363bf205fc567017d039e274812081c7007415e408f88760d6c047835881b7036c6b0408f887600ec174817d011e12c40a640db81b610ec6b880791a0e368c15380e51afe1de40718d9e81cb3abc0c18ed481b735c406d80791886343c6618b13161e0a9c0198a371cd224ec0ff81fb0d821b3412e826903ae08d415c84f10ce9038e0f082411699036e6b8807919ae315c6d180331f360a9c49d86c10d9a09a40eb8e4d1b42078c6cf80811b39031613b891f0a5903061d9874a80cb006c27680c10382372406084ed027e019401b8dd113ce3382032c0c109da058407780db018a11d4485861301d603946708dd700ca304206dc0c109da058407780c50ad201ec23a8ca51c5201cc06d40c5818213b409f8dd08183030427681c1027e38342b4869102b50306276813f01de039c03d80c1006200dc0c58475121603ac0728bda818303bc03d80e709da04fc060810f08ea039448540c181ce03bc03d807909da04fc087856908ea2794485861301d6071c0648691086e073406080e301d209d42618149065a055414f817705420ab409180c5055602c2087c1ad0315039e2768161027e03bc08780e7026e32d2087c07909da05d4087803709de06ca087c16109da01e40ba813f01de01ec03c85dd1cd2001430786ad0d9a199471b8709038a036c6418a6701160614001818081b7190434180050cf2242c20189e5084e08fc13380db021e06ca0e2c9e5084e13bc0d982650e5e084465e41b382ca33d20bac4ed02c204fc676817519690586276813f1bd6028c0b040e788ea242c07280e6831b1b3c004413f89da006c0c6813f01de07040d981c50372304403981310126375a0e2c0ef044a06320d9c1cb1b91063600d818c833308fc2058eaa831b04fc0c681b3033200dc03984ed1eae090411f85dd1b7e375c1c78f1d011607120d9c18d09da06e40d941c58806086c6ea41b381de33847af81b2831b13b40e08dc9031a0664675418d8382078403881d1184e03bc37283c306da002209fc01b1e4207140e080ef03b20fb401b80791cde399473486c101f207840c681d703ee0a842868655027e084a0eccde500e2078448c41c5803603bc0e28f5f039f13b4672417389da05ca0e5c1ad044a309a0e2c167037205720e1c4ef1c0906f65c9863d03070d741d28182836713bc6ec40e5819203a4072410f82b20994087832c836301ec07841ad80e20412004c1710011066601b818f80e206ca0a8c23f014e05420bdc1b502a104de0cc82968253183c384838f08ce11aa080cce902ea32ba077c01b026e040409480ef09de063c03c81991cd21b342768e6302f6143408680f518f2299c620418f8382040463841379f4e04067de8137025203bc03b80850d9a00d42ee855501263e94120873f1c5e38cc12d81ad03622dac08041378252070403780351cd21ab42778e13011a04da094c18f038204a463881b9833201e40d9ce690d5a06ca0dac1a7034216520d9c18d033a2d3a0ccc1a503420abc07e418f82523e9a0a8c40b047e054472586ad0d9a38f2080c233046a098408041299f7a04a20c5c0d7185504a60e08f6903da01bc01a8f8a81170014332860f0e8a0e4c0f485211c5e022c1208128830b07841c781df0d7a022c5268a6308f6090411e8303089e1a6420840ef803603bc71c413f8a1a188420282f681df13b40774117880637bc0fe813f022e1bc42078de1082a105c1cb40ef81de07046f28db5010a04fa077ce3901de13b46f5816502c103be2768163030a159403b80a11bc207546f880ef01b906160e08f1e822f045c0f18b48830332bc04f8bcc82f708bc63d4175847e3d5a05fc215017d05be0b780d682db05b42e9416f8ad205bc2d340bf96fe10e405f83fc82e713bc67a416f8bae05b621b800a82cf13bc7d6416389da05862778df282bf13b4618415d8382056e2778e1280bb00a402e80d6827f07f4360813e826f00d404986fb03d22c1c71781b11c2209046f2412789da04da046c5650119019e093806682af13b46fe4153830e198c53541198c1e04620a8c23f00c5052e0088be2828f100c10d8262828313b46f0413f89da1cb46f7413b83ee02c209cc1e303a104de2778e2282630904084412d84821024755412b80363ef2092c41b0435040615a8100824310543a7411f804e003208ec1e10715046e2308e7082331c242354113805a01dc37c411184d200cc392410d89d2037a084c031098d04160f081d081ff08fc11940ed80fa03b207bc0d700da25a207ac443023a1d3413685da81df03bc22d81ca8013) (q (ReplayFast.packedGroup 6 0x3bc01a8d191cde05447328129071e03da094cca708c211aa080c01d1f15024604880211ba102c6001809100ca3462024c0030092040427681290162070a094c025019234c40958c6c820302446df40b1991602c469880731c0e0404230863d1ebe0e9463680351ce102c60108dfe812313b40014049800613b40328d30800704a400180e9025e0244024807901da368a024c07901da0122048c091071e01e419b84091b4202640588d9e812302441c78079066e102c7a54091804a03241c7801d00f225a405a80911cc504be0108d9300423e62001c12900063ecc0978073045e03b46b4412f8042357a094c0e908c9049e1c7807301da0cdc2058c92824301cc0768ca6822f1dac6a54111871e035c7b08c8e81f701cc076c461071e02544c580d281d707840eb4003800603a6794800a800b00cc7898f9d000a1c243608665012d000e0748003025e119403980eb07260cdc2058f7281d70e3c19b840908161d4a001c0e900061b0c0758393004600e4039871f066e242435687430812101c0f48b070d7a064c28f823d0476085c27b8d61037e075c35982a70e2903ae6c28d5b013202246c3400380e6119400e838f12d20cdc2048f3700063ea4048c073071e00744848fb3020e078407e84fd01221d5a074c02101d203ac03d812f001a003c6be8c9b1a0a0e3c039823f11ce1ab40cb81e11abd03ae0108d05004201cc6be8c5500460e3c4b48033037a3352057c07b004219641ad80af02f21112074c021057d039e0d381a50cb903966828d971b2a09040f4860b0036092206dc4ed00ca3512061cd75010235ca05fc4ef1aad02d603e86c28163158405981371b39013e00e80fa805705c403d80c906321724099804f04e20bd40564021805610ec32a80208057008479d802a815701c46ae40a3838236ea04ac01d01450156055823f017d00ae0158f470b9600ac2778f46805701540b98055005603b401081c10192003c04a40558056015407680210dca07041e1816b019201ec0588dab1b5e36441538079016a301c01784c51a1902d60758ca3028a3432058c2691f1e01e4275800f1b4602c415380530276197202ac02b01da00840e080550192003c0b9809580b60a9c05a40558ac602cc02a802103820324007816d02d602540618d91180e01e401780e6818709a427580b19b46362c0728c00805703b401080db005602c403d80c901d20a840b980210192003c0e080b59ea201e40ad40b18042036c372835d02d601ec064890b01d2003c20182a1016236ac05a86f30d2e393468640b18ec21b34378833b120d00ae13a82ef12161624286890b08ea0bbc2b4802100f6195421b86e50786184c061859102da08e409a85fb038e02c414f8201005503b60b38fb281d311d4485815501d2109205acd8500420324007890b016a100c6c8838f067902566bd8bfb005e0252072c02f1275028e1c78e3f08d500860e0802101ca028c7d840e5804213ac2778d8a818b005416640bf8486342a055cc870482328204ec01b1a01023e0b48c068043028c0104063981a005468940478e82011a02dc4ef1f55013604e8da6808f25c4680404380222fd2010c04300420314160817d01ca0d042a2404380860084023801b1a6d011e010801b09d634c2021c01d004100ee1d2835d147d0086010803b00ca059403e4021807600842b180430872011c229877900b6018c61f8c6918d630e421c83fd017e100c0268bc080c701dc01a84390ef2158c05984ed1bc20a446f7405b80b6394402d8021008600ec21c8453008e13b46208c3b04ca165405f8eac80b7010c01084390ef2114c0238563007602cc03b803500b613b469882911a91016e2768077006a04041488063047e32e2021c0431cc200ea021c03b09da00842b180b30076015403b803509de38841488e048043010c07680208087010c0b1803a808700ec021808f1cc6016c03ec4ef1f2d016e093824100ee00d427784ed00c63812021c03b1cc205cc03b8f5709de13b46a682411c450086010803b00b6159c02181cf09da33dc6788cf3198e0004670405b9cc6008401d81731d5e3b541ae83a5011e13bc2768e211c0a0e3402d40218222159c21c807d0156008412c8542804304442b384390076008471c84ed1b6a34a408b83fc8043044401d8021006e13b4631893b18f9008603b8567006e1c94276812100fa00841cb8d191276353a090c0770ace00dc09082911baa3edc6a441219c0234c47018e07000236fa088c03b0222398c2e58f9d09da1b346a68a671c450446277803a81cf0a440c840e5851a05f41b4852d05d5025e305839309ea025c4cd40db85de247c29685d681530e9404e405b94a20ce201dc0db02ca398c08880db01ca04a406d811101ca00ec02d80551ad5016e03b856909d6361407384e9180e008402d820a8077036c08880e51e8a01dc2758dab1b0a09041058c0700760dac66e80331c6606ac1ab80a904aa0622072cd071ae236846bf80e500aa367a072c07701c904467318111024204a62758d0c8243048408880db13ca10ec09480770ad20a4409bc4eb03aa369a090c1211aee13ac08841218222036c4f2843b024204a6019873c824301dc7cd80050d5a13ac6d5812103ca328c0b78c06822301dc06d85691a0e35c46d0811113ce335c019829103aa3672088c0771b3e) (ReplayFast.packedGroup 6 0x7040298113006a183c37980431a26346c68c870717c5010e01a81fd0086116c51b82a105ee01f2021c035010a183c73786c10e12190c05c837c8013045c00481c10226014c16080351f06093a019c4e9013d002601280330382014c081814b01c6010c15384ef1cda13a420d846100123e8c35f40338382044c0128035020e00cc37c8461017d00ce0e08053022600d404080850c1e39bc01986c10e12190c1d280970c7a043c1be84611a42354c07b8cca821f02e41c78d12820f07040128113006a165c1c4860f0e120df42768106804b045c0e0805300ee047c01a80e3004a080c08784ef1aa9009601281c100a6047c0718077006a008404284ed0d8204641508e6d1a26098c285411985ee116c08c411f804a070402984ed00fa2fb468c808d08fe079c6a441199a62013c6a5410f871e3b6a012c11706e613b47a78d4f1a3200940878e6a81730e3c05c409797c6025c5f7411789da070469d411380ea01dc68a411199fa026668680991a11043e0088bec820f353c2308d3a80c7008c03140339cde39941b9811b006502966e780811b9901fe03f80a4820700445f240fd97c6005c68940cd8e060e4c30086690e86033202dc2a700b503a6037801b01d1035e03f80d6809700b4037804a81ef01d4008800481df14f42204059803a00b402c40ed87363bba05cc0971a65012e05c804a811f0e3404740eb8382014a074c02d0686043a072c171029d03360f18520818b36cc01e8dc680c3018469340c3873201c43b4405b80e2016a057c6ad169d02b603880ea806f00c401b8bd4814f10347644061807a34e202bcc8708163402026c031005e330a022c28b190d00ce0198d42801300445f94003808a002401e800300f23eb2001c0650006005401884ed1f063892001c00302bd0116277800980c200246d08045007a01340538c5c809b01840048045007a0f0c32a8d67084e01e40568dab012636bc23082a7143a034c38980571c561db402640ad8caa109c6d081bb045606c47b940a7802a01dc089820b08c209046d780931b5501860048003180d0026004803d09d6368c0448fb280b707842a84009814e08fc2758061002a011401e891f0a1a016c20689610136040c73186e507860022053c4eb00c2011464e850d0052016c7d980a70192398a053c241005a3c0a04dc077005a0174392875b0eb21a1a02dc0c71b3d0116022803d013603ec032805a813701142778065007a000c0628c231c1600c423086f900f2370a04ac07301da3052047c02300ee2772045c461005a1be2022c003004201842328fb303c20e3c02286db03ee398c1e1865501a2160422240618006023a02ec02d1f3500fe1c78122805700ac5c9403d804200f47a680211a0a00f601e8061000600fc0d6805c807f008401f81e100062ffc00a8079011600b40178c5519aa01ec0b880f1193608fc0cb86a91c5603f40eb81f7054202462c080ad03e60ecc066408b83c239bc71782971c56090464d81d71b2e0a9c0928d9a807f0784010800317fe005403c8d9507262ee462a807b007e00bc66a80f102e2024411f873715ce1ab41508669133e053a01fc0211b2a000c5ff82931b2500f6030808b035a005403c80211afa0e3c0f0810712d200fc01e87568123326c09c8cb68117000c0108bff183e0aec077406180423e3202ec02103362ffa029c053004a00ec78f4053804a35b401dc025001a3c842768d29003606e2015c03b0c790036015802706d60094010800d00f635bc67f8d59189e006c04f835709d2139c1d28d751ae608b43058c970e1201747898cce805700ac012806100f2022c03d80d7001a1b941e18d6b16862d0467f8c9700a607841c7840b03a603b4057809b0185022e03080790056009401c8d6b16862d046278cff03c2041c1c788e70d5a1b0435e80fd03ae0a040fd81ff0566097c33a86d70552118427e809480c300946ac402b804a00846b74025800600ac7aa802b004a009c0018061001a01ec033c12b18e1012600d818e804b000c0158f55000600ac0308049004a13b40118cb1047e029c14b4025825600940648c7080c3000c7b4802a8093000c0ab802b800600ac0748d908057000c7c7400b88163ac2001c02b0006009c1b5804900162e4c06480611cc604ac05a4061804e0dac1ab8277074a109c006806d14ca13b414280651bb50126001836b004201245c982be8093000c015802101b6012403c809f1efa139c13282e70d2a13b43044049805600847a9402b8006009c1b580210056002c08f806117260d5c1df809f05c6139c261825300aa07bc05a81e1003627cc4fc86d90b5213e46d0400b8006012413b843f001500ce3058d52805700ac001802706d600840398fb300ce2e4c13b835709d2139c21383a5001a299403d8cfd189a33346b28d63003600cc116808a80930dac01086768057000c04f836b004213a42738357074a0392001c0f7012201240018111003a0e3c0dc84ed022e01e46a78c47054e034c7a88427198e3d7c01541179cd6353a088c0030092024407b84ed022e019403c8c4700f6044208bc38f003a019403c873303ce35240ea811681ef02440108049000600742768d4501df0e3c03c890901fa067408340b1803a0462048c091009202c400180ef01ee035c0908151024d03de276806d00f603dc0768c6681ef))) (q (q (ReplayFast.packedGroup 6 0x1d6016802f00da3d7c66d406f812201d4050800d180a00546b280790042365c0378dad1f0600b4017806d19b63d7c7a4406f8aca01ba006c00d01230704008407580ea03ac60240759aca070400880791b4a078c6cf8ec100ba336c03684eb1ebe36aa037c0031ae900ce0f08ef6802302746818d8b00a62ff42758d911ada00446c781e504821ab4037806d1ebe334c0128194802300cc0088d7a8067340c6c58d6d00a62ff40968d8f09d636440198cd3010236346ae80711d8100ce01984091b1e362c0298bfd037613ac6c880811ebe363405e806c8067362c0298bfd06be2a0c213865500da01d402c40119aba0784012803317fa00440dd86fd01be094435681f705421bac669810f00da05c403d80f10121043e019806f17f903e6120811c813b00846c4406d989e02740368c510382314c08880050102000a04ecc5900da31440e08c53071a315c00281e90b3a014c5df406d800a027462c80f918be01b461b8c4f1dce313204ec09d0102398a07cc093013b01b40878c370042315420681c10226314a036cc4f18ae03e461e80f100da398c5c9863d06d60e945df81c118a602740878597071200141bd81bb0dfe1b7462640f9989e03e404e811681f3315c087800501f2045e0e08c5281f30b3c5df801501f231347b88ec1022e31640928c5e822f008462a82211f0502762b6811118a200245df8c57000a0794356809d187a01cc37541138012313c5df8c570042315473180050482079435686ab1cb6192c768857b0d6e317a088c10f0042035c62a410f98f213b462d40b180e602c2066c0cd01cd04360328004820f004c14e41058806086c1fb407580ea3dc46ae41018b0229dc39040c780ca070468a809b80ca00141b9802100a62f8c01881010a1a041403080c701363222082cd1b06e6014c68980fd071a01cc4b4410180ca0dcc0298be30062012c002802103aa1b9432a81011a3a0d742138d13028e03f47c38a330d720ddc307410180ca075468e8061011a322468f817f1a3103de612806117a5022e07b8ccd009e335c661800d17ae000c0808cd901160a4a080c079009e330c0068bd7002a000c0108cd5011a337c7c1808b81160882027ccd1198603ac5eb804f19be040466c81c119a60e3466681e30b3a335a027ccd1004233540e08cd3009e000c66d808119b23334081c2a714210406075802119aa2f5c0ea8cdb081209047558cd6809f1184080804f19a1040666b84eb00ce337207bc1c119a503d6010803d1b1101be037872881df0e6457440e79e9e012603880490342069406fc1e10dbd03760078e690c1e39bc36087090c8602da06bc40900e63e1204dc4ed0caa026c6e88dd7084e1b8c67040d59242307449080131959034603880731b7502a673486c10c1e1dcc15384610152046a003c00700420f0c32a80d501a2111205bc00709ea0e4c30581f7016e266a06ac1710dca0f0c0c640cd80f20a9c07382a700f224ec0d18a36818b01cc08040c3871e01cc230801d1c8d030600e80c2817f035c02940b9838237ea043c38f00e6021a041c409010502ae03880aa80c30184032807f800a01f4060808d044e08ba030c02100c1019e794891f02910186030802900fe019c04b80610172141c08681630ada000c27780a48173019c04b80530d9613b406240678382025c03084e70a0e019c06f815d0006058a033c06100ce139c05c4067812e019c04e800904420122045c0c11e5e052202dc24100b501860e08053017e012c276808b1baa376c0308c10818b36d46eb80c5026102fe0628053012e13b405f8105185902fe27680c5017e165c144839e818b01b407840bf80a600a406481e3017e03340628de4819b078c00081d1185d03166f88c17019a31aa05fcc3308fe31f205cc65501ba247c16d856a815701cc0378c60813b247c07740618062018204dc4ef09da3d7c6ec409783620012045c4ed03823722042c1c11b610186008805080bf0704706405d802a09fa025c021018900ee008804a806b0084030402580e602aa00cc01d013900361b9800c80130dcc01d40059ca2008411b8009000a00d400c81c11a06015c03b805c8033321c00c81c11a0633f4643850d018e342c206807719fe014c1218be1004a00b438c872507e60964213809b1512343201ac009000a00d467e404580a62f8201ac1c11a06343c2308c87006a01146808b150e32014c01240459a1e0704681807700662f84022808a806b07046818d0f08c201dc6438d0b081a3c4410487110e320e9471b802509a60d5c680873114c100965f080451ee900160128009000a00d467e837300be340401d804717c200b451786f303aa34243838d0680bf13a4092822f022100160048035001233f46858075000a3404204805d9f0a3402002c00906e600ec5f08011001233f40128075016a08bc04680f51a1200146614043811a02d2012c009004a00d46878cfd00ea2c3c1b98461008633fc01d82a7008e2f84016805d0c8227b451b860f12761b343b88e590e1208d42f48ed100be0df2021c4610ada33f42748597083633fc1c482a706fa034c3828e490c0a3d8c75285eb0b623dba012c009004a00d60e08d02804b0024687846106e6342c67e807519fe00ec1538be101aa00b40088640801307047aa81c100a6009400481d5012600d404980e2806b) (ReplayFast.packedGroup 6 0x13b468c800700120b0427680cd1a6201fc12740018042001c00080030086004c00d8d5b193207040d482a7002201e40188d008027007404880030086004c03c8f6b009d0076010802a8027001c00e801300b20242009c0910042001c64d800300863254044807919463e7c040800c8007001c0e080110046000c00b80588007000c00081c10022005c0098d6300de33f2009c0230006070402980170022004c78b8c031a1206646ce4023800600040e080111a0201bc00b8d80802700840018001000e07040088105002636040378d008027102c02c40038382013c00840018026003400380550382004402980f5004a00045f08005190e02d47af840d01b2022a000c0070382004402980f5004a004c02a800d000602742cf80011c5e38cc73486410e4a3a6c15a8365041e1d6432482d9081a15e405384fb04d5000601081c10022000c02980f5002600340168bf700b60004014808d007d004e0108007002613a404f8bc91936325464380150382024c008804300f2019c00140138042008c01784e9006602040e0809f01ea004c03a8be08027070400880250026019a019c1c100fa0042018c14315b100be274809f17ee004c049804301220084012809f17ee357c7c1802d1f6500961b980248047024c0144007800e008c01781c10092014c2778005006a00cc01880371ebe2fca019c0050dca0d74038801d027a03140608d3f1a82020469e402f8382008c0038053009600bc0638033012a303a019c0310066031468a403389de06bc019804501561b94034835d014a01740778dca808b04c40e880a500b900ce01880c709da01ec058402f810a344460580650062030c6dc40238042001c011802b9abe07040194023838201840038045017e011c036802300220e3c0318bf9000600ac0174063871e01aa023c1e100e2008c0e08011071e242405682a1005e01dc329815908b6023a017c0210022013c04580c501f600bc0148bf9002e01bc6014045800e018400c80910042341402280d701f603141c7800d005201340ea802b0131001e03080631ad6018403181c1002200245fd801b1ab601e402380071b02005c0218089015200b46c2400780120e4c0f386db00da001c064802d0165018e0308063014607046978053035a3072031c06102820dcc030801b00a6020c0638dc500c63034230803106e6034437c408386e6014c2768061019e038c0668d3100ca06b407b401b804235f46de80e7007a0282000c02101f21aac120801b03c20e4c0008e9d0d6e00a2030c061012d019e7c1802d805a00bc0368f5f011501860308067038200440018f4500ce01840e08011000635c203dc4611bb501d67738c0280bb07840f48dca80b302bc64f4043804200a668781c1005201b46b4805d00b100a60e08043005235a2021cd871b36010c00681c100a6020c60440298192004403c8029004e368c60481e1003606ec37e825100ea1ab415081f70dd6337c0f9831f00f5010e1f68042816701cc06e407b80f60402003c0070191018e03180fc8143008405c409b8382395a03bc07b01c9010e0218d9a80bb0704008807703c201746d1408f8cd60df2041cd0f066600846cd8da301d201b42758daf03823d7c04080111ad2337c0418da8803f007c0da8f828117022c6674087805e041a022c373008901be289837300a6000c3a0808700f20e4c0f181ef0742071c4f082b702062424050806f181207c40eb408786e6014c3a080871ab60e34039806f8006023c4b4806d005e01ba043c37300a62fda027c021007a35ba01cc039002a01e4043804f1ae1021e0108f5f0c7a35cc6b7806d074a00b408d80171af1013e66781bb00f2013a01cc1e3007201e46b8808700ba3d7c0364087999e2fe47608d70810701e41b980831afe3404760805317f5020e03c838d010600146878f1901a5020e03c808308c20282041c38d00f20dcc6d18f4300b3014c60440438382035c00840178086008402c83bb00a6020c03280db010e02cc69d8d3117da026c00b803100f2075409e8d4a816713b404140878106019402c83bb00a6010c6918d291a4a021c5f2408380b20eec0298043010635c42758d770dca09141b840598042010c086808300da35bc6b58d7103aa03ac0e0800d17f20044204807700b1020e02185090176032c00c800d017a02fc0e0801101ea01cc05980d71a020904039808300da3d7c045802f032a04f46bf40b397f61024059408380e6082c01680831afd02f605d85090042032c02181050846094c02a81c10022014c07a8073038e3e1415b89e28177070402181d500220034232802101ae0afa059cf8517f501f600180b4808701f40468f47008601f40768011011a000a03ec08d00ca01f2057c3330e6202bc640838d06e601cc64e8f4300a62f22057cc87071a325c001802b192902861c68a5313161b4a04ec01f002a2f2203ac07101bd00ce7d98011071e01d42af80b319fa35841c780330b3a03ac5fb4075801a10247d981c1002203cc230845b1ad20bdc05d82a10bfe35643878cfc80df3d7c045403f9b3a01cc6b981910012300c0dd803f00de01b4105803b048208fc1ae800d0392327a037cf5f19b2358c027c6eb015d00fe6c0803f036e01b47af804e801b342c7a4806f1b0600346028015038200446b280791b3e0d7c03a838f0ed1)) (q (ReplayFast.packedGroup 4 0x1405a8f5f0caa330c2138086801f00840098d05000a02d42748093010203846878d0900220054007802717c201447af804c802b03240024013800e002c01080131a0200640e08011002a005c6878d0500f2015c3b240158016004c0e080111a0234241c68019000a0324372835d06721bb43218e2b1cca02da009c00900170a1400084ed000636d2000c00b0002070400880531e8e00e45fc400b80023562004c0e70007000427680070006004c6478005000e002c00489211e3600f2009c0010006002c01e817b0002019400384ed197e0004001800b000e002449080cd09da001c652400b803a004c0e08053000e0ccc06a84ef001632cc614823f0029002e00f81c109da001c5c9835d1962007400981c100a6001c19980d5047e102c005831b0d9a006a00fc01d0382014c276801f19d608fc2768041184d007e27680071961007600981c100a613bc0038be9000a32346a086551ebe3d642138cc50d0a0994085401b833e03fa00ac11500161ab2009c1c100423cfa001c021000213b4001803d00bd000e00181c10002057427680071a7632c4029823f184e06bc0208ceb17263d7c1ae803b0135000e000800300ca00242768007002630cc65f823f00e60422009c00100060024276800700262f3400a80cd1949004e039801f0007) (ReplayFast.packedGroup 1 0x60004073800a800300040058009000a03240058021002601c40138be1001e00340038c871a0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26037 : (runProg 6 (evenMask 217) (s26037,get4 s26037 0) p26037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h85 h89 h99 h108 h110 h116 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4254,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u119 Z1184 119),Z5472,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6812 u83 83) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3163,(R Z7754 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R u6 Z261 6),Z4534,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u32 Z1424 32),Z5923,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2359 48),(R Z7175 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3424⟩,⟨⟨Z522,Z4804,Z522,Z522⟩,⟨(R u32 Z1628 32),Z6274,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2646,(R (R Z7491 u82 82) u83 83),Z2646,Z2646⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1918 u97 97),(R Z6516 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2982,(R Z7592 u83 83),Z2982,Z2982⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1236 96),Z5561,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6842 u116 116),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u119 Z3248 119),(R Z7835 u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z328,Z4626,Z328,Z328⟩,⟨Z1466,(R Z6005 u116 116),Z1466,Z1466⟩,⟨(R u112 Z2428 112),(R Z7224 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3464⟩,⟨⟨Z565,Z4902,Z565,Z565⟩,⟨(R u96 Z1650 96),(R Z6373 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7511 u82 82) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3719⟩,⟨⟨(R u51 Z946 51),Z5189,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1975 u70 70) u110 110),Z6622,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R u51 Z3004 51),(R (R Z7621 u83 83) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4010⟩⟩,⟨⟨⟨Z158,Z4386,Z158,Z158⟩,⟨Z1316,Z5707,Z1316,Z1316⟩,⟨(R u99 Z2233 99),(R Z7062 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3318⟩,⟨⟨Z378,Z4722,Z378,Z378⟩,⟨(R u32 Z1535 32),Z6144,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2464 48),Z7284,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3524⟩,⟨⟨(R u77 Z648 77),Z4923,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1750,(R (R Z6405 u83 83) u89 89),Z1750,Z1750⟩,⟨(R u119 Z2823 119),(R Z7544 u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3814⟩,⟨⟨Z1015,Z5228,Z1015,Z1015⟩,⟨(R u99 Z2021 99),(R Z6737 u89 89),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R Z3049 u115 115),(R Z7647 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4078⟩⟩,⟨⟨⟨Z187,Z4466,Z187,Z187⟩,⟨Z1371,Z5834,Z1371,Z1371⟩,⟨Z2312,(R Z7110 u85 85),Z2312,Z2312⟩,Z3352⟩,⟨⟨Z498,Z4760,Z498,Z498⟩,⟨(R u32 Z1577 32),Z6202,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2519 113),(R (R Z7337 u85 85) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨(R Z1839 u35 35),(R (R Z6450 u85 85) u89 89),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2924 113),(R (R (R Z7572 u83 83) u85 85) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3860⟩,⟨⟨(R u6 Z1101 6),Z5318,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u112 Z2070 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R (R Z7691 u89 89) u116 116),Z3109,Z3109⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1203 32),Z5491,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2144,(R Z6817 u83 83),Z2144,Z2144⟩,⟨Z3182,Z7760,Z3182,Z3182⟩⟩,⟨⟨(R u6 Z270 6),Z4566,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R u32 Z1432 32),Z5964,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2364 48),(R (R Z7203 u82 82) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3433⟩,⟨⟨(R Z534 u9 9),Z4817,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1634 32),Z6285,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2712 113),(R (R Z7496 u82 82) u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5097,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,Z6542,Z1924,Z1924⟩,⟨Z2986,(R Z7605 u83 83),Z2986,Z2986⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4338,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1244 96),Z5597,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2192,Z6861,Z2192,Z2192⟩,(R u119 Z3252 119)⟩,⟨⟨Z335,Z4666,Z335,Z335⟩,⟨(R Z1489 u13 13),Z6018,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2432 112),(R (R Z7242 u89 89) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3491⟩,⟨⟨Z588,Z4906,Z588,Z588⟩,⟨(R u96 Z1654 96),(R Z6381 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2775,(R (R (R Z7516 u82 82) u89 89) u116 116),Z2775,Z2775⟩,Z3739⟩,⟨⟨(R Z957 u17 17),Z5194,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z2001 u55 55),Z6648,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u51 Z3008 51),(R Z7626 u83 83),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4026⟩⟩,⟨⟨⟨Z162,Z4406,Z162,Z162⟩,⟨Z1330,Z5778,Z1330,Z1330⟩,⟨(R u48 Z2247 48),(R Z7090 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3323⟩,⟨⟨(R Z403 u70 70),Z4734,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1549 96),Z6160,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2471 48),(R Z7318 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3557⟩,⟨⟨(R u77 Z658 77),Z4932,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R Z1759 u97 97),(R Z6421 u83 83),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7552 u82 82) u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3827⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5240,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2035 48),(R Z6751 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3055,(R (R Z7661 u85 85) u116 116),Z3055,Z3055⟩,Z4098⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4482,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1376,Z5852,Z1376,Z1376⟩,⟨(R u77 Z2334 77),(R Z7118 u89 89),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3378⟩,⟨⟨Z503,Z4768,Z503,Z503⟩,⟨(R u32 Z1581 32),Z6224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2556 113),(R Z7356 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩,⟨⟨(R Z746 u13 13),Z5046,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u99 Z1845 99),(R (R Z6469 u85 85) u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2936 113),(R (R Z7577 u83 83) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3866⟩,⟨⟨(R u6 Z1114 6),Z5407,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u112 Z2076 112),(R Z6798 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7710 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4286,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u32 Z1215 32),Z5498,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2159,(R (R Z6823 u85 85) u116 116),Z2159,Z2159⟩,⟨(R Z3207 u110 110),(R Z7805 u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z306,Z4586,Z306,Z306⟩,⟨(R u96 Z1446 96),(R Z5977 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2404 48),(R Z7210 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3451⟩,⟨⟨Z544,Z4848,Z544,Z544⟩,⟨(R u32 Z1642 32),(R (R Z6350 u82 82) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2724 113),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3697⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5120,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1932,Z6558,Z1932,Z1932⟩,⟨Z2992,(R Z7610 u83 83),Z2992,Z2992⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5651,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2208,(R Z6872 u116 116),Z2208,Z2208⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z349 u67 67),Z4686,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6113 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2436 112),(R Z7266 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3500⟩,⟨⟨Z594,Z4911,Z594,Z594⟩,⟨(R u96 Z1658 96),(R Z6393 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2781,(R (R Z7525 u82 82) u116 116),Z2781,Z2781⟩,Z3760⟩,⟨⟨Z993,Z5208,Z993,Z993⟩,⟨(R u119 (R u99 Z2009 99) 119),(R Z6672 u116 116),(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨Z3018,(R (R Z7635 u85 85) u89 89),Z3018,Z3018⟩,Z4046⟩⟩,⟨⟨⟨Z179,Z4430,Z179,Z179⟩,⟨(R Z1356 u89 89),Z5807,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2254 48),(R Z7097 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3328⟩,⟨⟨Z470,Z4738,Z470,Z470⟩,⟨(R u96 Z1559 96),Z6170,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2484 112),(R Z7322 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3563⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4947,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R Z1763 u97 97),(R (R Z6426 u83 83) u116 116),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2840,(R Z7558 u82 82),Z2840,Z2840⟩,Z3831⟩,⟨⟨Z1045,Z5262,Z1045,Z1045⟩,⟨(R u48 Z2047 48),Z6762,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3078,(R (R Z7667 u85 85) u116 116),Z3078,Z3078⟩,Z4118⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z4498,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5863,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2338,(R Z7146 u116 116),Z2338,Z2338⟩,Z3392⟩,⟨⟨(R Z507 u73 73),Z4773,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1601 96),(R Z6242 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R u51 (R Z2600 u35 35) 51) u55 55),(R Z7383 u116 116),(R (R u51 (R Z2600 u35 35) 51) u55 55),(R (R u51 (R Z2600 u35 35) 51) u55 55)⟩,Z3639⟩,⟨⟨(R u77 Z761 77),Z5055,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6476 u85 85),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2959,(R (R (R Z7582 u83 83) u89 89) u116 116),Z2959,Z2959⟩,Z3871⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5422,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6803 u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3141,(R (R Z7720 u89 89) u116 116),Z3141,Z3141⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4302,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u32 Z1221 32),Z5507,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2172,(R Z6834 u89 89),Z2172,Z2172⟩,⟨(R Z3233 u55 55),(R Z7820 u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z319,Z4606,Z319,Z319⟩,⟨(R u96 Z1456 96),Z5992,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2408 48),(R Z7217 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3458⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4875,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2750,(R (R (R Z7506 u82 82) u85 85) u116 116),Z2750,Z2750⟩,Z3706⟩,⟨⟨Z941,Z5158,Z941,Z941⟩,⟨(R u6 Z1943 6),(R Z6608 u116 116),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2996,(R Z7616 u83 83),Z2996,Z2996⟩,Z3994⟩⟩,⟨⟨⟨Z141,Z4370,Z141,Z141⟩,⟨Z1307,Z5692,Z1307,Z1307⟩,⟨(R u99 Z2229 99),(R Z7042 u89 89),(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u6 Z354 6),Z4706,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u32 Z1530 32),Z6130,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2458 48),(R Z7278 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3515⟩,⟨⟨(R Z616 u108 108),Z4917,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6400 u82 82),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2785,(R Z7539 u82 82),Z2785,Z2785⟩,Z3764⟩,⟨⟨Z1004,Z5218,Z1004,Z1004⟩,⟨(R u119 (R u99 Z2015 99) 119),Z6704,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z3032,(R (R Z7642 u85 85) u89 89),Z3032,Z3032⟩,Z4062⟩⟩,⟨⟨⟨Z183,Z4446,Z183,Z183⟩,⟨Z1360,Z5812,Z1360,Z1360⟩,⟨(R u48 Z2261 48),(R Z7102 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3337⟩,⟨⟨(R Z483 u9 9),Z4745,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1573 32),(R Z6181 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2508 113),(R Z7327 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨Z671,Z4961,Z671,Z671⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6437 u83 83),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2869 119),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3848⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5297,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2061 112),(R Z6768 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7676 u85 85) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4518,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1413,Z5871,Z1413,Z1413⟩,⟨(R Z2342 u110 110),(R Z7160 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3412⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R u96 Z1605 96),Z6262,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u51 Z2636 51),Z7395,(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3654⟩,⟨⟨(R u77 Z765 77),Z5063,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6488 u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7587 u83 83) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3875⟩,⟨⟨Z1149,Z5440,Z1149,Z1149⟩,⟨Z2110,(R (R Z6807 u83 83) u89 89),Z2110,Z2110⟩,⟨Z3155,(R Z7732 u89 89),Z3155,Z3155⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4258,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u119 Z1194 119),Z5476,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2136,(R Z6813 u83 83),Z2136,Z2136⟩,⟨Z3165,(R Z7756 u116 116),Z3165,Z3165⟩⟩,⟨⟨(R u6 Z262 6),Z4550,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u32 Z1425 32),(R Z5930 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2360 48),(R Z7182 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨Z529,Z4805,Z529,Z529⟩,⟨(R u32 Z1629 32),Z6276,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2647,(R (R Z7493 u82 82) u83 83),Z2647,Z2647⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1920 u97 97),(R Z6525 u89 89),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2983,(R Z7594 u83 83),Z2983,Z2983⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1238 96),Z5583,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2187 u110 110),Z6846,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3249,(R Z7840 u116 116),Z3249,Z3249⟩⟩,⟨⟨Z329,Z4630,Z329,Z329⟩,⟨Z1471,(R Z6006 u116 116),Z1471,Z1471⟩,⟨(R u112 Z2429 112),(R Z7225 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3465⟩,⟨⟨Z567,Z4903,Z567,Z567⟩,⟨(R u96 Z1651 96),(R Z6374 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2762,(R (R Z7512 u82 82) u89 89),Z2762,Z2762⟩,Z3733⟩,⟨⟨(R u51 Z954 51),Z5191,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1976 u70 70) u110 110),Z6626,(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨Z3005,(R (R Z7622 u83 83) u116 116),Z3005,Z3005⟩,Z4014⟩⟩,⟨⟨⟨Z159,Z4390,Z159,Z159⟩,⟨Z1317,Z5720,Z1317,Z1317⟩,⟨(R u99 Z2235 99),(R (R Z7082 u82 82) u83 83),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3319⟩,⟨⟨Z386,Z4726,Z386,Z386⟩,⟨(R u96 Z1546 96),(R Z6148 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2465 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3525⟩,⟨⟨(R u77 Z652 77),Z4924,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1751,(R (R Z6407 u83 83) u89 89),Z1751,Z1751⟩,⟨(R u119 Z2827 119),(R Z7545 u82 82),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3816⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5230,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R Z6742 u116 116),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R Z3051 u115 115),(R Z7650 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4082⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4470,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1373,Z5842,Z1373,Z1373⟩,⟨(R Z2318 u13 13),(R (R Z7112 u85 85) u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3359⟩,⟨⟨Z500,Z4761,Z500,Z500⟩,⟨(R u32 Z1578 32),Z6206,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R Z7341 u85 85),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3617⟩,⟨⟨Z741,Z5016,Z741,Z741⟩,⟨(R Z1840 u35 35),(R Z6454 u85 85),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2927 113),(R (R Z7573 u83 83) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3861⟩,⟨⟨Z1102,Z5345,Z1102,Z1102⟩,⟨(R u112 Z2071 112),(R (R Z6794 u82 82) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R Z7692 u89 89),Z3115,Z3115⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4274,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z5492,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2145,(R (R Z6818 u85 85) u89 89),Z2145,Z2145⟩,⟨Z3184,Z7768,Z3184,Z3184⟩⟩,⟨⟨(R u6 Z272 6),Z4570,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨(R u96 Z1440 96),Z5966,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2401,(R Z7205 u82 82),Z2401,Z2401⟩,Z3434⟩,⟨⟨(R Z536 u9 9),Z4821,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1636 32),Z6288,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2713 113),(R (R Z7498 u82 82) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3682⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5101,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1927,(R Z6548 u116 116),Z1927,Z1927⟩,⟨Z2988,(R (R Z7606 u83 83) u116 116),Z2988,Z2988⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4342,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u96 Z1245 96),Z5618,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2193,(R Z6863 u116 116),Z2193,Z2193⟩,Z3260⟩,⟨⟨Z336,Z4670,Z336,Z336⟩,⟨(R Z1490 u13 13),Z6020,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2433 112),(R Z7243 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3493⟩,⟨⟨Z590,Z4907,Z590,Z590⟩,⟨(R u96 Z1655 96),(R Z6384 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2776,(R (R Z7517 u82 82) u89 89),Z2776,Z2776⟩,Z3756⟩,⟨⟨Z989,Z5197,Z989,Z989⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z6656 u116 116),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z3009,(R Z7630 u83 83),Z3009,Z3009⟩,Z4030⟩⟩,⟨⟨⟨Z164,Z4418,Z164,Z164⟩,⟨Z1333,Z5785,Z1333,Z1333⟩,⟨(R u48 Z2248 48),(R Z7092 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3325⟩,⟨⟨Z404,Z4735,Z404,Z404⟩,⟨(R u96 Z1556 96),Z6162,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2474 112),(R Z7319 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3559⟩,⟨⟨(R u77 Z659 77),Z4933,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R Z1760 u97 97),(R Z6422 u83 83),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7554 u82 82) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3828⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5258,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u48 Z2038 48),(R Z6753 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3056,(R Z7662 u85 85),Z3056,Z3056⟩,Z4102⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4486,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1383,Z5859,Z1383,Z1383⟩,⟨Z2335,(R (R Z7122 u89 89) u116 116),Z2335,Z2335⟩,Z3380⟩,⟨⟨Z504,Z4769,Z504,Z504⟩,⟨(R u32 Z1582 32),Z6226,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7371 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3632⟩,⟨⟨(R Z747 u13 13),Z5047,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u99 Z1848 99),(R (R Z6471 u85 85) u116 116),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2942 u89 89),(R (R Z7578 u83 83) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3868⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5414,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2079,(R Z6799 u82 82),Z2079,Z2079⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7712 u89 89) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4290,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1216 32),Z5503,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2162,(R Z6824 u85 85),Z2162,Z2162⟩,⟨(R Z3208 u110 110),(R Z7806 u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z308,Z4590,Z308,Z308⟩,⟨(R u96 Z1450 96),(R Z5978 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2405 48),(R Z7214 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩,⟨⟨Z545,Z4850,Z545,Z545⟩,⟨(R u96 Z1643 96),(R (R Z6351 u82 82) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2734,(R (R Z7502 u82 82) u85 85),Z2734,Z2734⟩,Z3701⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5133,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u6 Z1934 6),Z6564,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2993,(R (R Z7612 u83 83) u116 116),Z2993,Z2993⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4358,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5652,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2212,(R Z6873 u116 116),Z2212,Z2212⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z351 u67 67),Z4690,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1520 32),(R Z6114 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2437 112),Z7270,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3509⟩,⟨⟨Z599,Z4912,Z599,Z599⟩,⟨Z1712,(R Z6396 u82 82),Z1712,Z1712⟩,⟨Z2782,(R Z7526 u82 82),Z2782,Z2782⟩,Z3761⟩,⟨⟨Z999,Z5212,Z999,Z999⟩,⟨(R u99 Z2010 99),Z6680,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u51 Z3019 51),(R (R Z7636 u85 85) u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4050⟩⟩,⟨⟨⟨Z180,Z4434,Z180,Z180⟩,⟨(R (R Z1357 u82 82) u89 89),Z5808,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2255 48),(R Z7099 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3331⟩,⟨⟨Z471,Z4740,Z471,Z471⟩,⟨(R u96 Z1560 96),(R Z6177 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2485 112),(R Z7324 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3566⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4953,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u99 Z1796 99),(R (R Z6427 u83 83) u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2864 u55 55),(R Z7560 u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3832⟩,⟨⟨Z1050,Z5266,Z1050,Z1050⟩,⟨(R u48 Z2048 48),Z6763,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,(R Z7671 u85 85),Z3082,Z3082⟩,Z4122⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z4502,(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R Z1409 u89 89),Z5865,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u77 Z2339 77),Z7147,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3394⟩,⟨⟨(R Z508 u73 73),Z4775,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1602 96),(R Z6246 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u51 Z2633 51),(R Z7385 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3641⟩,⟨⟨(R u77 Z762 77),Z5056,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1871,(R Z6482 u85 85),Z1871,Z1871⟩,⟨Z2962,(R (R Z7583 u83 83) u89 89),Z2962,Z2962⟩,Z3872⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5433,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6804 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3147,(R (R Z7721 u89 89) u116 116),Z3147,Z3147⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4306,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2182,(R Z6836 u89 89),Z2182,Z2182⟩,⟨Z3234,(R Z7821 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z320,Z4610,Z320,Z320⟩,⟨(R u96 Z1457 96),Z5998,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2409 48),(R Z7220 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3460⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4878,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),(R Z6361 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2754,(R (R Z7507 u82 82) u85 85),Z2754,Z2754⟩,Z3708⟩,⟨⟨Z942,Z5177,Z942,Z942⟩,⟨Z1956,Z6610,Z1956,Z1956⟩,⟨Z2997,(R Z7617 u83 83),Z2997,Z2997⟩,Z3998⟩⟩,⟨⟨⟨Z146,Z4374,Z146,Z146⟩,⟨Z1309,Z5697,Z1309,Z1309⟩,⟨(R u99 Z2230 99),(R Z7047 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u6 Z356 6),Z4710,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u32 Z1532 32),Z6132,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2459 48),(R Z7280 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3517⟩,⟨⟨(R Z617 u108 108),Z4920,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6401 u83 83) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2786,(R (R Z7540 u82 82) u116 116),Z2786,Z2786⟩,Z3784⟩,⟨⟨Z1005,Z5222,Z1005,Z1005⟩,⟨(R u99 Z2016 99),Z6708,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3044,(R Z7644 u85 85),Z3044,Z3044⟩,Z4066⟩⟩,⟨⟨⟨Z184,Z4450,Z184,Z184⟩,⟨Z1362,Z5813,Z1362,Z1362⟩,⟨Z2295,(R Z7104 u83 83),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R Z484 u9 9),Z4746,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1574 32),(R Z6186 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2510 113),(R Z7329 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨(R Z694 u13 13),Z4965,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6441 u83 83),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2876 119),(R (R Z7568 u83 83) u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3852⟩,⟨⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u112 Z2064 112),(R Z6773 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3104 u108 108) u116 116),(R (R Z7677 u85 85) u116 116),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩,Z4154⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4522,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1414 32),Z5872,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2349 48),(R Z7161 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3417⟩,⟨⟨Z517,Z4782,Z517,Z517⟩,⟨(R u96 Z1606 96),Z6266,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u51 Z2637 51),Z7397,(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3656⟩,⟨⟨Z775,Z5064,Z775,Z775⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6494 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7589 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3876⟩,⟨⟨Z1151,Z5441,Z1151,Z1151⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6808 u83 83),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3156,Z7741,Z3156,Z3156⟩,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4262,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5479,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2138,(R Z6815 u83 83),Z2138,Z2138⟩,⟨Z3177,(R Z7757 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u6 Z263 6),Z4554,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u32 Z1426 32),Z5958,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2361 48),Z7186,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3430⟩,⟨⟨Z531,Z4808,Z531,Z531⟩,⟨(R u32 Z1630 32),Z6282,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2648,(R (R Z7494 u82 82) u83 83),Z2648,Z2648⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5072,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1922 u97 97),(R Z6528 u89 89),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2984,(R Z7595 u83 83),Z2984,Z2984⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4326,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1241 96),Z5585,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6847,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3250,(R Z7842 u116 116),Z3250,Z3250⟩⟩,⟨⟨Z330,Z4646,Z330,Z330⟩,⟨Z1477,(R Z6008 u116 116),Z1477,Z1477⟩,⟨(R u112 Z2430 112),(R (R Z7232 u85 85) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3467⟩,⟨⟨Z569,Z4904,Z569,Z569⟩,⟨(R u96 Z1652 96),(R (R Z6378 u82 82) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2771,(R (R Z7514 u82 82) u89 89),Z2771,Z2771⟩,Z3735⟩,⟨⟨(R u51 Z955 51),Z5192,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1977,(R Z6632 u116 116),Z1977,Z1977⟩,⟨Z3006,(R Z7624 u83 83),Z3006,Z3006⟩,Z4018⟩⟩,⟨⟨⟨Z160,Z4394,Z160,Z160⟩,⟨Z1325,Z5723,Z1325,Z1325⟩,⟨(R Z2238 u108 108),(R (R Z7083 u82 82) u85 85),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3321⟩,⟨⟨Z389,Z4730,Z389,Z389⟩,⟨(R u96 Z1547 96),Z6150,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2467 48),(R Z7312 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3553⟩,⟨⟨(R u77 Z653 77),Z4926,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1753,(R Z6409 u83 83),Z1753,Z1753⟩,⟨(R u119 Z2833 119),(R (R Z7546 u82 82) u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3817⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5234,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨Z3052,(R Z7651 u85 85),Z3052,Z3052⟩,Z4086⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4474,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1374,Z5849,Z1374,Z1374⟩,⟨(R Z2319 u13 13),(R Z7113 u85 85),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3372⟩,⟨⟨Z501,Z4762,Z501,Z501⟩,⟨(R u32 Z1579 32),(R Z6212 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2553 113),(R (R Z7347 u89 89) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3618⟩,⟨⟨Z742,Z5022,Z742,Z742⟩,⟨(R Z1843 u35 35),(R Z6462 u85 85),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2930 113),(R (R Z7575 u83 83) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3862⟩,⟨⟨(R u6 Z1103 6),Z5362,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u112 Z2073 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R (R Z7706 u89 89) u116 116),Z3121,Z3121⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z4278,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R u32 Z1210 32),Z5493,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,(R Z6819 u85 85),Z2146,Z2146⟩,⟨Z3189,(R Z7797 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z300,Z4574,Z300,Z300⟩,⟨(R u96 Z1444 96),(R Z5973 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2402 48),(R Z7207 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨Z537,Z4831,Z537,Z537⟩,⟨(R u32 Z1637 32),Z6290,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7499 u82 82) u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3683⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5106,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1930,Z6550,Z1930,Z1930⟩,⟨Z2989,(R Z7607 u83 83),Z2989,Z2989⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4346,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1247 96),Z5635,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2201,(R Z6869 u116 116),Z2201,Z2201⟩,Z3264⟩,⟨⟨(R Z347 u67 67),Z4674,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u77 Z1502 77),Z6102,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2434 112),Z7249,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3495⟩,⟨⟨Z591,Z4908,Z591,Z591⟩,⟨(R u96 Z1656 96),(R Z6389 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2779,(R (R Z7520 u82 82) u89 89),Z2779,Z2779⟩,Z3758⟩,⟨⟨Z990,Z5203,Z990,Z990⟩,⟨(R u99 Z2004 99),(R Z6664 u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u51 Z3016 51),(R Z7631 u83 83),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4034⟩⟩,⟨⟨⟨Z165,Z4422,Z165,Z165⟩,⟨(R (R Z1354 u82 82) u89 89),Z5787,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7095 u83 83) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3326⟩,⟨⟨(R Z405 u70 70),Z4736,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1557 96),Z6164,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2475 112),(R (R Z7320 u83 83) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3560⟩,⟨⟨(R u77 Z660 77),Z4935,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R Z1761 u97 97),(R Z6424 u83 83),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7555 u82 82) u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3829⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5259,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u48 Z2039 48),(R Z6758 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,(R Z7664 u85 85),Z3075,Z3075⟩,Z4110⟩⟩,⟨⟨⟨Z194,Z4490,Z194,Z194⟩,⟨Z1396,Z5861,Z1396,Z1396⟩,⟨(R u77 Z2336 77),(R Z7131 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3386⟩,⟨⟨Z505,Z4770,Z505,Z505⟩,⟨(R u96 Z1599 96),(R Z6237 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7377 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3635⟩,⟨⟨(R Z748 u13 13),Z5050,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u99 Z1851 99),(R (R Z6472 u85 85) u116 116),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2946,(R (R Z7580 u83 83) u89 89),Z2946,Z2946⟩,Z3869⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5416,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2083,(R (R Z6800 u82 82) u116 116),Z2083,Z2083⟩,⟨Z3134,(R Z7716 u89 89),Z3134,Z3134⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1218 32),Z5505,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2170,(R Z6828 u85 85),Z2170,Z2170⟩,⟨(R Z3210 u110 110),Z7809,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z309,Z4594,Z309,Z309⟩,⟨(R u96 Z1451 96),(R Z5982 u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2406 48),(R (R Z7215 u83 83) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3454⟩,⟨⟨Z548,Z4853,Z548,Z548⟩,⟨(R u96 Z1644 96),(R (R Z6356 u82 82) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2748,(R (R Z7504 u82 82) u85 85),Z2748,Z2748⟩,Z3703⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5137,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u6 Z1937 6),Z6566,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2994,(R Z7613 u83 83),Z2994,Z2994⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4362,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5671,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2214 u35 35),Z6877,(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z352 u67 67),Z4698,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),(R Z6122 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2456 48),(R Z7272 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3510⟩,⟨⟨(R Z613 u108 108),Z4915,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1723,(R Z6397 u82 82),Z1723,Z1723⟩,⟨Z2783,(R Z7528 u82 82),Z2783,Z2783⟩,Z3762⟩,⟨⟨Z1001,Z5213,Z1001,Z1001⟩,⟨(R u119 Z2013 119),Z6684,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3022 u57 57),(R (R (R Z7637 u85 85) u89 89) u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z4054⟩⟩,⟨⟨⟨Z181,Z4438,Z181,Z181⟩,⟨(R (R Z1358 u82 82) u89 89),Z5809,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2259 48),(R Z7100 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3333⟩,⟨⟨Z472,Z4742,Z472,Z472⟩,⟨(R u96 Z1561 96),(R Z6178 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 (R (R Z2487 u108 108) u110 110) 112),(R Z7325 u83 83),(R u112 (R (R Z2487 u108 108) u110 110) 112),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,Z3572⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4957,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R Z6428 u83 83) u116 116),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R Z2865 u55 55),(R Z7564 u82 82),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3842⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5277,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2050 48),(R Z6765 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7673 u85 85) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4510,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5869,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u77 Z2340 77),Z7156,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3395⟩,⟨⟨(R Z509 u73 73),Z4777,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6250 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u51 Z2634 51),(R Z7386 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3652⟩,⟨⟨(R u77 Z763 77),Z5057,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1873,(R Z6484 u85 85),Z1873,Z1873⟩,⟨Z2965,(R (R Z7585 u83 83) u89 89),Z2965,Z2965⟩,Z3873⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5434,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6805 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3152,(R Z7724 u89 89),Z3152,Z3152⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4310,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u96 Z1232 96),Z5520,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6840,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3235 u55 55),(R Z7822 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z321,Z4614,Z321,Z321⟩,⟨(R u96 Z1458 96),Z6002,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2410 48),(R (R Z7221 u83 83) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3462⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4889,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R Z6362 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7509 u82 82) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3710⟩,⟨⟨(R u51 Z943 51),Z5178,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1972 u70 70) u110 110),Z6612,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨Z2998,(R (R Z7618 u83 83) u116 116),Z2998,Z2998⟩,Z4002⟩⟩,⟨⟨⟨Z147,Z4378,Z147,Z147⟩,⟨Z1312,Z5704,Z1312,Z1312⟩,⟨Z2231,(R Z7055 u83 83),Z2231,Z2231⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u6 Z357 6),Z4714,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u32 Z1533 32),Z6138,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2460 48),(R Z7281 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3521⟩,⟨⟨(R u77 Z646 77),Z4921,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6402 u83 83) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u119 Z2821 119),(R Z7541 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3810⟩,⟨⟨Z1010,Z5225,Z1010,Z1010⟩,⟨(R u119 Z2019 119),Z6732,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3046 u115 115),(R Z7645 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4070⟩⟩,⟨⟨⟨Z185,Z4454,Z185,Z185⟩,⟨Z1363,Z5814,Z1363,Z1363⟩,⟨Z2300,(R Z7105 u83 83),Z2300,Z2300⟩,Z3341⟩,⟨⟨Z496,Z4751,Z496,Z496⟩,⟨(R u32 Z1575 32),(R Z6190 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2515 113),(R Z7330 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨(R u77 Z703 77),Z4974,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1818,(R Z6444 u83 83),Z1818,Z1818⟩,⟨(R Z2892 u116 116),(R (R Z7570 u83 83) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3854⟩,⟨⟨Z1096,Z5311,Z1096,Z1096⟩,⟨(R u112 Z2065 112),Z6774,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z7679 u85 85),Z3105,Z3105⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4526,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1419 32),Z5883,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2350 48),(R Z7162 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3418⟩,⟨⟨Z518,Z4783,Z518,Z518⟩,⟨(R u96 Z1607 96),(R Z6270 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u51 Z2638 51),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3658⟩,⟨⟨Z777,Z5065,Z777,Z777⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6502 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2973,(R Z7590 u83 83),Z2973,Z2973⟩,Z3878⟩,⟨⟨Z1160,Z5453,Z1160,Z1160⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6810 u83 83),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3157,(R Z7742 u116 116),Z3157,Z3157⟩,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4266,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,Z5480,Z1201,Z1201⟩,⟨Z2141,(R Z6816 u83 83),Z2141,Z2141⟩,⟨Z3181,(R Z7758 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u6 Z267 6),Z4558,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u32 Z1431 32),Z5962,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2363 48),(R (R Z7202 u82 82) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3432⟩,⟨⟨(R Z533 u9 9),Z4812,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1631 32),Z6284,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5089,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1923 u97 97),Z6538,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2985,(R Z7596 u83 83),Z2985,Z2985⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1242 96),Z5586,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,(R Z6857 u116 116),Z2189,Z2189⟩,(R u119 Z3251 119)⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨Z1484,Z6012,Z1484,Z1484⟩,⟨(R u112 Z2431 112),(R Z7237 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3488⟩,⟨⟨Z586,Z4905,Z586,Z586⟩,⟨(R u96 Z1653 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2774,(R (R Z7515 u82 82) u89 89),Z2774,Z2774⟩,Z3737⟩,⟨⟨(R u51 Z956 51),Z5193,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1992,Z6636,Z1992,Z1992⟩,⟨(R u51 Z3007 51),(R Z7625 u83 83),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4022⟩⟩,⟨⟨⟨Z161,Z4398,Z161,Z161⟩,⟨Z1327,Z5749,Z1327,Z1327⟩,⟨(R u48 Z2243 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3322⟩,⟨⟨Z398,Z4733,Z398,Z398⟩,⟨(R u96 Z1548 96),Z6158,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2469 48),(R (R Z7314 u82 82) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3555⟩,⟨⟨(R u77 Z654 77),Z4927,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1756,(R Z6420 u83 83),Z1756,Z1756⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7547 u82 82),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3823⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5236,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2032 48),(R Z6750 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3054,(R Z7660 u85 85),Z3054,Z3054⟩,Z4090⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4478,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1375,Z5851,Z1375,Z1375⟩,⟨Z2333,(R Z7117 u85 85),Z2333,Z2333⟩,Z3375⟩,⟨⟨Z502,Z4767,Z502,Z502⟩,⟨(R u32 Z1580 32),Z6216,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2554 113),(R Z7351 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩,⟨⟨(R Z745 u13 13),Z5031,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1844,(R Z6466 u85 85),Z1844,Z1844⟩,⟨(R u113 Z2933 113),(R (R Z7576 u83 83) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3863⟩,⟨⟨(R u6 Z1105 6),Z5381,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u112 Z2074 112),(R Z6796 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7707 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨Z35,Z4282,Z35,Z35⟩,⟨(R u32 Z1212 32),Z5494,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2156,(R Z6821 u85 85),Z2156,Z2156⟩,⟨Z3206,(R Z7803 u116 116),Z3206,Z3206⟩⟩,⟨⟨Z305,Z4578,Z305,Z305⟩,⟨(R u96 Z1445 96),(R Z5974 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2403 48),(R (R Z7209 u82 82) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩,⟨⟨(R Z538 u9 9),Z4837,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1639 32),(R (R Z6349 u82 82) u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7500 u82 82) u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3684⟩,⟨⟨Z894,Z5107,Z894,Z894⟩,⟨(R u6 Z1931 6),Z6552,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2991,(R Z7609 u83 83),Z2991,Z2991⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1255,Z5649,Z1255,Z1255⟩,⟨Z2205,(R Z6871 u116 116),Z2205,Z2205⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z348 u67 67),Z4682,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u77 Z1508 77),Z6106,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2435 112),(R Z7251 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3496⟩,⟨⟨Z593,Z4910,Z593,Z593⟩,⟨(R u96 Z1657 96),(R Z6392 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2780,(R Z7523 u82 82),Z2780,Z2780⟩,Z3759⟩,⟨⟨Z992,Z5206,Z992,Z992⟩,⟨(R u119 Z2006 119),(R Z6668 u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u51 Z3017 51),(R Z7632 u83 83),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4038⟩⟩,⟨⟨⟨Z178,Z4426,Z178,Z178⟩,⟨(R (R Z1355 u82 82) u89 89),Z5788,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2253 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3327⟩,⟨⟨Z459,Z4737,Z459,Z459⟩,⟨(R u96 Z1558 96),Z6166,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2476 112),(R (R Z7321 u83 83) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3561⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4937,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R Z1762 u97 97),(R (R Z6425 u83 83) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7556 u82 82) u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3830⟩,⟨⟨Z1044,Z5261,Z1044,Z1044⟩,⟨(R u48 Z2045 48),Z6761,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,(R Z7665 u85 85),Z3077,Z3077⟩,Z4114⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z4494,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5862,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u77 Z2337 77),Z7132,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3388⟩,⟨⟨(R Z506 u73 73),Z4771,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1600 96),(R Z6238 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7381,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3637⟩,⟨⟨Z749,Z5053,Z749,Z749⟩,⟨Z1857,(R Z6474 u85 85),Z1857,Z1857⟩,⟨Z2958,(R (R Z7581 u83 83) u89 89),Z2958,Z2958⟩,Z3870⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5417,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z2084,(R Z6801 u82 82),Z2084,Z2084⟩,⟨Z3135,(R (R Z7718 u89 89) u116 116),Z3135,Z3135⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4298,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1219 32),Z5506,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2171,(R (R Z6833 u89 89) u116 116),Z2171,Z2171⟩,⟨Z3211,(R Z7818 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z310,Z4602,Z310,Z310⟩,⟨(R u96 Z1452 96),Z5990,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2407 48),(R (R Z7216 u83 83) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3456⟩,⟨⟨Z557,Z4868,Z557,Z557⟩,⟨(R u96 Z1645 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2749,(R (R Z7505 u82 82) u85 85),Z2749,Z2749⟩,Z3704⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5139,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u6 Z1942 6),Z6602,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2995,(R Z7615 u83 83),Z2995,Z2995⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4366,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u99 Z2226 99),(R Z7040 u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z353,Z4702,Z353,Z353⟩,⟨(R u32 Z1523 32),(R Z6126 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2457 48),Z7273,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3512⟩,⟨⟨(R Z614 u108 108),Z4916,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6398 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2784,(R Z7529 u82 82),Z2784,Z2784⟩,Z3763⟩,⟨⟨Z1002,Z5215,Z1002,Z1002⟩,⟨(R u99 Z2014 99),Z6688,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3031,(R (R Z7641 u85 85) u89 89),Z3031,Z3031⟩,Z4058⟩⟩,⟨⟨⟨Z182,Z4442,Z182,Z182⟩,⟨(R Z1359 u82 82),Z5811,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u48 Z2260 48),(R (R Z7101 u83 83) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3335⟩,⟨⟨Z475,Z4744,Z475,Z475⟩,⟨Z1572,(R Z6180 u82 82),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R Z7326 u83 83) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4960,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z6432 u83 83),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2866,(R Z7566 u82 82),Z2866,Z2866⟩,Z3847⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5287,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R Z6766 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3100 u116 116),(R (R Z7675 u85 85) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4514,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5870,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u77 Z2341 77),(R Z7158 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3397⟩,⟨⟨(R Z510 u73 73),Z4778,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1604 96),Z6254,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u51 Z2635 51),(R Z7387 u116 116),(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3653⟩,⟨⟨(R u77 Z764 77),Z5058,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1880,(R Z6486 u85 85),Z1880,Z1880⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7586 u83 83) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3874⟩,⟨⟨Z1148,Z5436,Z1148,Z1148⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6806 u83 83) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3153,(R Z7730 u89 89),Z3153,Z3153⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1235 96),Z5536,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2184 u108 108) u110 110),Z6841,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R Z3236 u55 55),(R Z7834 u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z326,Z4618,Z326,Z326⟩,⟨Z1463,Z6004,Z1463,Z1463⟩,⟨(R u48 Z2411 48),(R Z7222 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3463⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4900,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6370 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7510 u82 82) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3715⟩,⟨⟨(R u51 Z945 51),Z5182,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1974 u70 70) u110 110),Z6618,(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨Z2999,(R (R Z7620 u83 83) u116 116),Z2999,Z2999⟩,Z4006⟩⟩,⟨⟨⟨Z151,Z4382,Z151,Z151⟩,⟨Z1315,Z5706,Z1315,Z1315⟩,⟨(R u99 Z2232 99),(R Z7057 u89 89),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3317⟩,⟨⟨(R u6 Z366 6),Z4718,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u32 Z1534 32),Z6142,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2461 48),(R Z7282 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3522⟩,⟨⟨(R u77 Z647 77),Z4922,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1749,(R (R Z6403 u83 83) u85 85),Z1749,Z1749⟩,⟨(R u119 Z2822 119),(R Z7543 u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3813⟩,⟨⟨Z1014,Z5226,Z1014,Z1014⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z6735 u83 83),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R Z3047 u115 115),(R (R Z7646 u85 85) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4074⟩⟩,⟨⟨⟨Z186,Z4462,Z186,Z186⟩,⟨Z1364,Z5816,Z1364,Z1364⟩,⟨Z2306,(R Z7106 u83 83),Z2306,Z2306⟩,Z3351⟩,⟨⟨Z497,Z4754,Z497,Z497⟩,⟨(R u32 Z1576 32),Z6194,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2517 113),(R Z7331 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3615⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4984,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1834,(R Z6448 u83 83),Z1834,Z1834⟩,⟨(R u113 Z2921 113),(R (R Z7571 u83 83) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3859⟩,⟨⟨(R u6 Z1098 6),Z5312,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨(R u112 Z2067 112),Z6776,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R Z7681 u85 85),Z3108,Z3108⟩,Z4186⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4530,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1420 32),(R Z5902 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2351 48),Z7164,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3420⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨(R u96 Z1608 96),(R Z6272 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2645,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2645,Z2645⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6512 u89 89) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2978,(R (R Z7591 u83 83) u116 116),Z2978,Z2978⟩,Z3879⟩,⟨⟨Z1162,Z5455,Z1162,Z1162⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6811 u83 83),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3158,(R Z7748 u116 116),Z3158,Z3158⟩,Z4250⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26037 ok26037)
