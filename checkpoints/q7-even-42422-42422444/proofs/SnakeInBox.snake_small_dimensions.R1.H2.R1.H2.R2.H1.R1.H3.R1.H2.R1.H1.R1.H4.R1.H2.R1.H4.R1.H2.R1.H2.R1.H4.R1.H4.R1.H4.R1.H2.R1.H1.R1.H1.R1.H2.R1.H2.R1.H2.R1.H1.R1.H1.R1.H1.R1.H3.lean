import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s18939 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 10805690382) (lf 2113540) (lf 2113540)) (node (lf 16711622837) (lf 1071984264193310734) (lf 16711622837) (lf 16711622837)) (lf 121510733439179) (lf 3359023)) (node (node (lf 114908697043081) (lf 7231763262812585050120) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564849) (lf 135250265948186) (lf 1564849) (lf 1564849)) (lf 1777873) (lf 3252619)) (node (node (lf 1318945) (lf 9076437672385918910476) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 137455463219238) (lf 13893214411) (lf 13893214411)) (lf 139104933028069) (lf 8043492070646436053020)) (node (node (lf 130854635831471) (lf 9003056020057410568204) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327135158341) (lf 130855978221650) (lf 64327135158341) (lf 64327135158341)) (lf 1056895) (lf 9150566932148176764958))) (node (node (node (lf 9740205152083120300036) (lf 10804936742) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1126004373065261210) (lf 90170020102166) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6241869909) (lf 3506497)) (node (node (lf 100615985504407) (lf 945830694041731080) (lf 100615985504407) (lf 100615985504407)) (node (lf 1459212463588810756) (lf 909834887874773028) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 66528037642281) (lf 3539325)) (node (node (lf 1315079681447600132) (lf 1125984578633416716) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1504253957957607438) (lf 14093533234) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 1684415537923154006) (lf 8043600157037493141532)) (node (node (lf 11879653521) (lf 84671925010446) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 127557442535506) (lf 1761367) (lf 1761367)) (lf 3326211) (lf 9150422830154240180278))) (node (node (node (lf 15944059559941) (lf 137452108128324) (lf 15944059559941) (lf 15944059559941)) (node (lf 16980091067) (lf 13557219350) (lf 16980091067) (lf 16980091067)) (lf 16980353181) (lf 3162451)) (node (node (lf 32437673631771) (lf 1126007668109508616) (lf 32437673631771) (lf 32437673631771)) (node (lf 14362935495) (lf 134151425392676) (lf 14362935495) (lf 14362935495)) (lf 1117024664621220008) (lf 6862900443329807499280)) (node (node (lf 22542605918217) (lf 1098955282677284876) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781587041621250719886) (lf 13557596228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 113643749955257345633878072) (lf 6862945487022662680606)) (node (node (lf 1098981675520925860) (lf 891790796242960398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631447) (lf 135256305746036) (lf 122609976631447) (lf 122609976631447)) (lf 3490065) (lf 738678858701897736))) (node (node (node (lf 1171471) (lf 17248993398) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 891797393312727066) (lf 8523341855) (lf 8523341855)) (lf 17114587295) (lf 3514795)) (node (node (lf 10537361549) (lf 135249057988616) (lf 10537361549) (lf 10537361549)) (node (lf 128107668906183) (lf 134153975529510) (lf 128107668906183) (lf 128107668906183)) (lf 1153054011731607728) (lf 7895918115857467949080)) (node (node (lf 483373) (lf 1126007668377944076) (lf 483373) (lf 483373)) (node (lf 14027399313) (lf 1126034060415500356) (lf 14027399313) (lf 14027399313)) (lf 14020102025498824769596) (lf 7379535385880762466334)) (node (node (lf 1107989974287310998) (lf 1071965572495360014) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 5973286937) (lf 3490079) (lf 111061480079372)))) (node (node (node (node (lf 2483134469) (lf 10805755926) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 15973072910) (lf 1531963) (lf 1531963)) (lf 122610245066955) (lf 3277107)) (node (node (lf 12080873624) (lf 8559928836122088685576) (lf 12080873624) (lf 12080873624)) (node (lf 1548465) (lf 1126034057596928026) (lf 1548465) (lf 1548465)) (lf 9445732885817342951584) (lf 3375481)) (node (node (lf 270353) (lf 909809597496344588) (lf 270353) (lf 270353)) (node (lf 44535388872717) (lf 130855037599794) (lf 44535388872717) (lf 44535388872717)) (lf 136905641205941) (lf 9371657643955939688476)) (node (node (lf 3288719377) (lf 135249326424076) (lf 3288719377) (lf 3288719377)) (node (lf 14564368595) (lf 1108013065238921320) (lf 14564368595) (lf 14564368595)) (lf 2105599) (lf 7379508369780556333096))) (node (node (node (lf 109961364504713) (lf 15973228582) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094124077) (lf 10066640918) (lf 4094124077) (lf 4094124077)) (lf 6241820701) (lf 3195205)) (node (node (lf 963870386419859607) (lf 882780298319118344) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1026937276964864197) (lf 108862657576996) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1621361843598065704) (lf 3473791)) (node (node (lf 125906229502117) (lf 7305649320498383061004) (lf 125906229502117) (lf 125906229502117)) (node (lf 131405666967751) (lf 1108013059601662002) (lf 131405666967751) (lf 131405666967751)) (lf 140204444672183) (lf 7896044218846057807900)) (node (node (lf 168228903354419) (lf 7305649321597894688782) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426781003799) (lf 134154512400466) (lf 65426781003799) (lf 65426781003799)) (lf 3514795) (lf 8043699252721969889338))) (node (node (node (lf 42334217707533) (lf 17248600134) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992669) (lf 137452510691350) (lf 12684992669) (lf 12684992669)) (lf 6376087583) (lf 3342675)) (node (node (lf 1270046982769180699) (lf 1044946173352017928) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 57729259987013) (lf 1108016361223667748) (lf 57729259987013) (lf 57729259987013)) (lf 140203773255855) (lf 8043492064049366286352)) (node (node (lf 57727112224777) (lf 111060070055948) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 137452511068228) (lf 5436465225) (lf 5436465225)) (lf 9445854497302812229816) (lf 7527046288075924013086)) (node (node (lf 65424767508503) (lf 130851413573646) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 137455329984628) (lf 135804653068487) (lf 135804653068487)) (lf 3293463) (lf 1098966828892192776))) (node (node (node (lf 1215997190170869775) (lf 5534653800828964536328) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 17114325179) (lf 107762474844186) (lf 17114325179) (lf 17114325179)) (lf 761945) (lf 3309929)) (node (node (lf 8117414157133615939724) (lf 1126035155900612616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912455598217) (lf 15570108454) (lf 114912455598217) (lf 114912455598217)) (lf 16443662547) (lf 8043618169236979400728)) (node (node (lf 3020201997) (lf 945866981818122252) (lf 3020201997) (lf 3020201997)) (node (lf 1522266157846528083) (lf 130855441317958) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2089087) (lf 7896044219945569435678)) (node (node (lf 3825655833) (lf 945866981952339982) (lf 3825655833) (lf 3825655833)) (lf 16711885015) (lf 3309861) (lf 1044923633632083980)))) (node (node (node (node (lf 13745036271621) (lf 84671052791834) (lf 13745036271621) (lf 13745036271621)) (node (lf 4228341787) (lf 1099009160492515342) (lf 4228341787) (lf 4228341787)) (lf 138003407855819) (lf 3424565)) (node (node (lf 14228553884) (lf 1125984578364981256) (lf 14228553884) (lf 14228553884)) (node (lf 1515681) (lf 11006165028) (lf 1515681) (lf 1515681)) (lf 15638241477) (lf 3506553)) (node (node (lf 1319057) (lf 6051225687487578062860) (lf 1319057) (lf 1319057)) (node (lf 114912724033677) (lf 137452241600562) (lf 114912724033677) (lf 114912724033677)) (lf 139104664330421) (lf 8043555121041219354652)) (node (node (lf 7583703057) (lf 9076897039547911536652) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 16510435446) (lf 134704470319301) (lf 134704470319301)) (lf 3162371) (lf 6863008546213539004462))) (node (node (node (lf 1171597) (lf 108862456250418) (lf 1171597) (lf 1171597)) (node (lf 4094074909) (lf 10066739222) (lf 4094074909) (lf 4094074909)) (lf 14832853197) (lf 3211591)) (node (node (lf 10330573028833030774806) (lf 9127215112) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 125358554316997) (lf 130855441039396) (lf 125358554316997) (lf 125358554316997)) (lf 136905372803273) (lf 6715299469142098378768)) (node (node (lf 125356406571173) (lf 1071946880663191564) (lf 125356406571173) (lf 125356406571173)) (node (lf 113813078204559) (lf 2048050) (lf 113813078204559) (lf 113813078204559)) (lf 1144050661371822262) (lf 9297996768450533867548)) (node (node (lf 31339638579237) (lf 1071946880797409294) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 134155988795496) (lf 119311441748167) (lf 119311441748167)) (lf 3211529) (lf 9150566947541339553850))) (node (node (node (lf 10537279629) (lf 1654945) (lf 10537279629) (lf 10537279629)) (node (lf 4228341807) (lf 135249997512726) (lf 4228341807) (lf 4228341807)) (lf 8523603999) (lf 3490135)) (node (node (lf 14698127515) (lf 1107996568135319560) (lf 14698127515) (lf 14698127515)) (node (lf 57729259970569) (lf 15972319270) (lf 57729259970569) (lf 57729259970569)) (lf 1144046262788145326) (lf 8043618164838932889616)) (node (node (lf 101716168319113) (lf 130851279355916) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448525) (lf 9076843027138708570180) (lf 14027448525) (lf 14027448525)) (lf 1144052860663513306) (lf 6862972508620426952734)) (node (node (lf 65424633258023) (lf 909834886398377998) (lf 65424633258023) (lf 65424633258023)) (lf 9076798002144061571270) (lf 3522841) (lf 725164211797442572))) (node (node (node (lf 113811198713999) (lf 7231754255613330292744) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226783) (lf 909835986715328538) (lf 12819226783) (lf 12819226783)) (lf 1827037) (lf 3457393)) (node (node (lf 52228882915351) (lf 7231763265011608305676) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035209) (lf 16375513126) (lf 128107132035209) (lf 128107132035209)) (lf 2007157) (lf 6641539521041959993372)) (node (node (lf 103365905588364) (lf 1098989369148997644) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410953392339) (lf 127556637229126) (lf 120410953392339) (lf 120410953392339)) (lf 140204578889951) (lf 9297996769550045495326)) (node (node (lf 8120639529) (lf 1098989369283215374) (lf 8120639529) (lf 8120639529)) (lf 14564368537) (lf 3260711) (lf 1107974028415385612)))) (node (node (node (node (lf 40133852209157) (lf 90170758414372) (lf 40133852209157) (lf 40133852209157)) (node (lf 138001528610971) (lf 1126034056791621646) (lf 138001528610971) (lf 138001528610971)) (lf 9224371956933029675210) (lf 3375425)) (node (node (lf 47832447049751) (lf 9002749773083725561864) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734143692805) (lf 891802890870865956) (lf 46734143692805) (lf 46734143692805)) (lf 15369543845) (lf 3391869)) (node (node (lf 29140078338053) (lf 8559982881516640485388) (lf 29140078338053) (lf 29140078338053)) (node (lf 990906280989720716) (lf 134153975529522) (lf 990906280989720716) (lf 990906280989720716)) (lf 9298262528114529304756) (lf 6862999529118679597084)) (node (node (lf 16174686383) (lf 1125982379744346126) (lf 16174686383) (lf 16174686383)) (node (lf 16443449557) (lf 16779165898) (lf 16443449557) (lf 16443449557)) (lf 3227907) (lf 9371783754641110941742))) (node (node (node (lf 1663119) (lf 2105394) (lf 1663119) (lf 1663119)) (node (lf 8389107741) (lf 1126007669049032726) (lf 8389107741) (lf 8389107741)) (lf 16980353237) (lf 3342663)) (node (node (lf 14563877015) (lf 909834885995724808) (lf 14563877015) (lf 14563877015)) (node (lf 179226167328839) (lf 115459727441956) (lf 179226167328839) (lf 179226167328839)) (lf 1117024664621449416) (lf 6862891436130552741904)) (node (node (lf 161631833489447) (lf 111060069957644) (lf 161631833489447) (lf 161631833489447)) (node (lf 131405532684431) (lf 909835989533900868) (lf 131405532684431) (lf 131405532684431)) (lf 66528440393833) (lf 8855419025868775440412)) (node (node (lf 12416622757) (lf 130851413475342) (lf 12416622757) (lf 12416622757)) (node (lf 119311441649815) (lf 1126035162343063656) (lf 119311441649815) (lf 119311441649815)) (lf 3211535) (lf 88520216551438))) (node (node (node (lf 13758603405) (lf 1108000967859552338) (lf 13758603405) (lf 13758603405)) (node (lf 4228309023) (lf 909817295017377818) (lf 4228309023) (lf 4228309023)) (lf 17114587351) (lf 3408225)) (node (node (lf 1286173) (lf 9076743914961557405704) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 13288128550) (lf 128106595147973) (lf 128106595147973)) (lf 13577380161131920359472) (lf 7895909108658213191704)) (node (node (lf 828759099802157192) (lf 7748515293456293724172) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027432137) (lf 135253084520516) (lf 14027432137) (lf 14027432137)) (lf 1144052310303523002) (lf 6863008537417445982238)) (node (node (lf 135802102669463) (lf 9002893891570336563214) (lf 135802102669463) (lf 135802102669463)) (lf 5973401673) (lf 3391773) (lf 88520081686540))) (node (node (node (lf 9346855575561) (lf 1071933686255026184) (lf 9346855575561) (lf 9346855575561)) (node (lf 516145) (lf 115459056353306) (lf 516145) (lf 516145)) (lf 1826977) (lf 3178869)) (node (node (lf 86441664369572614550765582) (lf 8559928838321111941132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560226109437932765320) (lf 135255903092774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1675407239156768852) (lf 7526983236581629083676)) (node (node (lf 3154436111) (lf 9002956940865608237068) (lf 3154436111) (lf 3154436111)) (node (lf 133055538446547) (lf 135253218738246) (lf 133055538446547) (lf 133055538446547)) (lf 140204310388959) (lf 8043708244528061857822)) (node (node (lf 12416639129) (lf 115458251046926) (lf 12416639129) (lf 12416639129)) (lf 1794139) (lf 3457321) (lf 882794047180668942))))) (node (node (node (node (node (lf 872488965) (lf 130852689395726) (lf 872488965) (lf 872488965)) (node (lf 12416524441) (lf 9003056021156922195982) (lf 12416524441) (lf 12416524441)) (lf 138003542139091) (lf 3506479)) (node (node (lf 7674566190327676371080) (lf 7305550239107557474312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564833) (lf 16778477594) (lf 1564833) (lf 1564833)) (lf 2105561) (lf 3277175)) (node (node (lf 270367) (lf 1125977981563551756) (lf 270367) (lf 270367)) (node (lf 14698537163) (lf 111063828299826) (lf 14698537163) (lf 14698537163)) (lf 139104933028053) (lf 8855148809891132719132)) (node (node (lf 130853696299150) (lf 9076842996352382992396) (lf 130853696299150) (lf 130853696299150)) (node (lf 12544308438262711230546) (lf 15570911336) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1056893) (lf 9298140884738121613342))) (node (node (node (lf 9740205152083657170948) (lf 107762944606246) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 137451571470490) (lf 1071946881334280214) (lf 137451571470490) (lf 137451571470490)) (lf 6241869901) (lf 3522881)) (node (node (lf 100066162573463) (lf 9127116808) (lf 100066162573463) (lf 100066162573463)) (node (lf 1459212463857246212) (lf 107763145932836) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 66527500509225) (lf 3359103)) (node (node (lf 99517413531813) (lf 738667307253137420) (lf 99517413531813) (lf 99517413531813)) (node (lf 12322848423588720590862) (lf 1108000964973576242) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1684412239320891446) (lf 7379535384781250838556)) (node (node (lf 16174686377) (lf 1071941383239188494) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587207) (lf 1071984268756713554) (lf 48934106587207) (lf 48934106587207)) (lf 3350935) (lf 9371783759039157452854))) (node (node (node (lf 42332338626565) (lf 137452107866180) (lf 42332338626565) (lf 42332338626565)) (node (lf 12685058221) (lf 130855440924694) (lf 12685058221) (lf 12685058221)) (lf 6376087639) (lf 3195219)) (node (node (lf 50029859676187) (lf 909835985507368968) (lf 50029859676187) (lf 50029859676187)) (node (lf 14362984647) (lf 135250937036836) (lf 14362984647) (lf 14362984647)) (lf 140203907735759) (lf 7379409277394614468624)) (node (node (lf 57727112241189) (lf 1107962482066243596) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 130855441301572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905775554793) (lf 8043537107742221467678)) (node (node (lf 1499191) (lf 945833992576712718) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 16779214964) (lf 135804116164807) (lf 135804116164807)) (lf 3522833) (lf 88519813251080))) (node (node (node (lf 25840603766799) (lf 2048161) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325111) (lf 130852218880026) (lf 12819325111) (lf 12819325111)) (lf 9371950412022486253726) (lf 3539297)) (node (node (lf 14832345243) (lf 16778330120) (lf 14832345243) (lf 14832345243)) (node (lf 119310502125705) (lf 135253487173670) (lf 119310502125705) (lf 119310502125705)) (lf 1153054011328954544) (lf 8043492068447412797464)) (node (node (lf 483375) (lf 909835985775804428) (lf 483375) (lf 483375)) (node (lf 16174948497) (lf 1126035159927144516) (lf 16174948497) (lf 16174948497)) (lf 139105067245757) (lf 7527109338470707314718)) (node (node (lf 135252279746710) (lf 9002902898769591320590) (lf 135252279746710) (lf 135252279746710)) (lf 8120901657) (lf 3178789) (lf 111060070703116)))) (node (node (node (node (lf 4630618117) (lf 137449759227926) (lf 4630618117) (lf 4630618117)) (node (lf 4094124083) (lf 134149948997646) (lf 4094124083) (lf 4094124083)) (lf 138003676356819) (lf 3309875)) (node (node (lf 14228357272) (lf 1125977981295116296) (lf 14228357272) (lf 14228357272)) (node (lf 1548449) (lf 1126035157108572186) (lf 1548449) (lf 1548449)) (lf 1990885) (lf 3408249)) (node (node (lf 1319071) (lf 82472767504396) (lf 1319071) (lf 1319071)) (node (lf 114912724082885) (lf 137452107366450) (lf 114912724082885) (lf 114912724082885)) (lf 136905641074869) (lf 6862945485923151052828)) (node (node (lf 7583703087) (lf 16778362892) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 137454524383336) (lf 121510330785989) (lf 121510330785989)) (lf 2105597) (lf 8043618178033072422952))) (node (node (node (lf 109962438246537) (lf 135250735710246) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094124061) (lf 130851950346262) (lf 4094124061) (lf 4094124061)) (lf 6241755165) (lf 3293509)) (node (node (lf 117659959279767) (lf 111059801620488) (lf 117659959279767) (lf 117659959279767)) (node (lf 116561924391109) (lf 1126008769500200996) (lf 116561924391109) (lf 116561924391109)) (lf 132506789388489) (lf 3506559)) (node (node (lf 98967590600869) (lf 909817294077853708) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912858267791) (lf 1949746) (lf 114912858267791) (lf 114912858267791)) (lf 136905775308983) (lf 8043618171436002656284)) (node (node (lf 168229171789875) (lf 909817294212071438) (lf 168229171789875) (lf 168229171789875)) (node (lf 65426780905495) (lf 135254024044626) (lf 65426780905495) (lf 65426780905495)) (lf 3547567) (lf 8043708259921224646714))) (node (node (node (lf 42333143932933) (lf 1107994370789785670) (lf 42333143932933) (lf 42333143932933)) (node (lf 16980091053) (lf 9076743922658138800150) (lf 16980091053) (lf 16980091053)) (lf 8523604055) (lf 3391829)) (node (node (lf 1270064574955225115) (lf 13557104648) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 40136939708425) (lf 137454926725156) (lf 40136939708425) (lf 40136939708425)) (lf 139654084813006) (lf 6715371526736136437776)) (node (node (lf 89464347826477860678565896) (lf 945832893065084940) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465169) (lf 115461874925636) (lf 5436465169) (lf 5436465169)) (lf 9445854497302006923448) (lf 7895981169550786134046)) (node (node (lf 34638307680295) (lf 1098956382189010958) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 137455464202358) (lf 122609976533143) (lf 122609976533143)) (lf 3424537) (lf 1107974028146950152))) (node (node (node (lf 1216014783430656015) (lf 5682227753418909384712) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819292335) (lf 1071964473789022234) (lf 12819292335) (lf 12819292335)) (lf 1056857) (lf 3342697)) (node (node (lf 1302559) (lf 5682236762817187397644) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 130857453813798) (lf 128107668906181) (lf 128107668906181)) (lf 16846348531) (lf 6198817663272125448220)) (node (node (lf 846773498580074636) (lf 1044946173620453388) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823237144659) (lf 1098989373041311814) (lf 185823237144659) (lf 185823237144659)) (lf 1720445434923302974) (lf 8043618172535514284062)) (node (node (lf 3825639465) (lf 1044946173754671118) (lf 3825639465) (lf 3825639465)) (lf 14564384921) (lf 3162407) (lf 9395511308)))) (node (node (node (node (lf 22541129293829) (lf 882794047985975322) (lf 22541129293829) (lf 22541129293829)) (node (lf 3959840795) (lf 1108016359747272718) (lf 3959840795) (lf 3959840795)) (lf 120410684874907) (lf 3359031)) (node (node (lf 1237015) (lf 738665108229881864) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 130852889870372) (lf 1450145) (lf 1450145)) (lf 15638241445) (lf 3539321)) (node (node (lf 1351717) (lf 7231817308207136849932) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 115462277578802) (lf 121509793800333) (lf 121509793800333)) (lf 9298276040563618513108) (lf 9297933718055750565916)) (node (node (lf 11879702701) (lf 7305586271203111387150) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 2048202) (lf 14295916741) (lf 14295916741)) (lf 3187075) (lf 7600896323561772761134))) (node (node (node (lf 1269901) (lf 13557309490) (lf 1269901) (lf 1269901)) (node (lf 8389107765) (lf 137449020211222) (lf 8389107765) (lf 8389107765)) (lf 16980353243) (lf 3227975)) (node (node (lf 84628054252200188107210760) (lf 130851010920456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 1098989370759610404) (lf 1630279) (lf 1630279)) (lf 136905372803241) (lf 7895891089861657165840)) (node (node (lf 30239724216359) (lf 9076536751577721241612) (lf 30239724216359) (lf 30239724216359)) (node (lf 131406606491851) (lf 134156391448626) (lf 131406606491851) (lf 131406606491851)) (lf 1117028513516011702) (lf 9371783744745506291740)) (node (node (lf 64325524299827) (lf 891790796242862094) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415315) (lf 135255500439656) (lf 135804250415315) (lf 135804250415315)) (lf 3293449) (lf 9298140900131284402234))) (node (node (node (lf 11611021453) (lf 2105546) (lf 11611021453) (lf 11611021453)) (node (lf 4228341791) (lf 16778444822) (lf 4228341791) (lf 4228341791)) (lf 14967070935) (lf 3391835)) (node (node (lf 12550660251) (lf 137452510576648) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877768) (lf 13153894438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139654017433774) (lf 5829873772398985314328)) (node (node (lf 128105521160357) (lf 1107962482066341900) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448521) (lf 1126027463345635396) (lf 14027448521) (lf 14027448521)) (lf 1144052860663513274) (lf 8043564129339985739806)) (node (node (lf 65424633258007) (lf 8560172033800502018062) (lf 65424633258007) (lf 65424633258007)) (lf 8191327264458147414166) (lf 3244315) (lf 738678858970333196))) (node (node (node (lf 11745353871) (lf 909804099669688328) (lf 11745353871) (lf 11745353871)) (node (lf 17114325167) (lf 108861986488346) (lf 17114325167) (lf 17114325167)) (lf 1827033) (lf 3482023)) (node (node (lf 34636696870927) (lf 7305550241306580729868) (lf 34636696870927) (lf 34636696870927)) (node (lf 128107668906121) (lf 16509747238) (lf 128107668906121) (lf 128107668906121)) (lf 68727597867093) (lf 6715326497336932417564)) (node (node (lf 103365704188044) (lf 1107996568403755020) (lf 103365704188044) (lf 103365704188044)) (node (lf 119861130461395) (lf 1126027463479853126) (lf 119861130461395) (lf 119861130461395)) (lf 140204578824415) (lf 9371783745845017919518)) (node (node (lf 8120639513) (lf 1107996568537972750) (lf 8120639513) (lf 8120639513)) (lf 16711885001) (lf 3309863) (lf 725164211931660302)))) (node (node (node (node (lf 22541666230281) (lf 891802896977936420) (lf 22541666230281) (lf 22541666230281)) (node (lf 104466222637210) (lf 1126035156303265806) (lf 104466222637210) (lf 104466222637210)) (lf 8191345281055680184474) (lf 3408193)) (node (node (lf 1252047977422454807) (lf 9076536749378697986056) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 46734412128261) (lf 111061680668708) (lf 46734412128261) (lf 46734412128261)) (lf 1099005867796758692) (lf 3416479)) (node (node (lf 1315079681447624741) (lf 84671790792716) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1695823) (lf 135253487173682) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 8043591149838238384156)) (node (node (lf 11879686313) (lf 7231817309306648477710) (lf 11879686313) (lf 11879686313)) (node (lf 14832804037) (lf 1108019662308687988) (lf 14832804037) (lf 14832804037)) (lf 3260675) (lf 8043618184630142189620))) (node (node (node (lf 1663131) (lf 135250735710258) (lf 1663131) (lf 1663131)) (node (lf 12685107381) (lf 909835986446893078) (lf 12685107381) (lf 12685107381)) (lf 14832803997) (lf 3457353)) (node (node (lf 119307280507017) (lf 107761266884616) (lf 119307280507017) (lf 119307280507017)) (node (lf 118211393167559) (lf 127554355527716) (lf 118211393167559) (lf 118211393167559)) (lf 1117024664621449384) (lf 8043483056850111528976)) (node (node (lf 161631833538599) (lf 1044912086343532556) (lf 161631833538599) (lf 161631833538599)) (node (lf 131406606491791) (lf 108864805060676) (lf 131406606491791) (lf 131406606491791)) (lf 66528306077785) (lf 9150566931048665137180)) (node (node (lf 12685058213) (lf 1098956382188912654) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415255) (lf 16376512628) (lf 135804250415255) (lf 135804250415255)) (lf 3244303) (lf 16778535041))) (node (node (node (lf 112710479126669) (lf 2105582) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341879) (lf 90170288537626) (lf 8523341879) (lf 8523341879)) (lf 14967038111) (lf 3440993)) (node (node (lf 33537051025421) (lf 1071984263790657544) (lf 33537051025421) (lf 33537051025421)) (node (lf 110514274869385) (lf 1107994367903711270) (lf 110514274869385) (lf 110514274869385)) (lf 13577380161131920359472) (lf 8043483061248158040088)) (node (node (lf 1044936280432255140) (lf 107761535320076) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16174948557) (lf 16778821700) (lf 16174948557) (lf 16174948557)) (lf 2072701) (lf 7527091324072197799966)) (node (node (lf 135802505322647) (lf 9076680867865308987406) (lf 135802505322647) (lf 135802505322647)) (lf 5973401625) (lf 3440925) (lf 882794047046451212))) (node (node (node (lf 82209907429036952849072140) (lf 9076428662987640897544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 96718788214909369626001440) (lf 1126027460527063066) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1810649) (lf 3309941)) (node (node (lf 7010483411371519295630) (lf 78074720927756) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8560262138234951729288) (lf 16779165734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1675405039931916340) (lf 7600770212876601507868)) (node (node (lf 11142112670088899641358) (lf 9076743917160580661260) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1744981) (lf 16778838086) (lf 1744981) (lf 1744981)) (lf 9445881521099733975230) (lf 8043735266125826129950)) (node (node (lf 16711622839) (lf 9002956941965119864846) (lf 16711622839) (lf 16711622839)) (lf 51133398278171) (lf 3506473) (lf 891801246435426318))))) (node (node (node (node (node (lf 2483101701) (lf 1107974028549603342) (lf 2483101701) (lf 2483101701)) (node (lf 16711622825) (lf 9076842997451894620174) (lf 16711622825) (lf 16711622825)) (lf 121510733439131) (lf 3162419)) (node (node (lf 7674638256168252850316) (lf 909805199181332488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105535) (lf 1108016360552579098) (lf 2105535) (lf 2105535)) (lf 1777825) (lf 3309943)) (node (node (lf 270365) (lf 6051207673089068548108) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 1044942872669356082) (lf 119860593524939) (lf 119860593524939)) (lf 139104933028021) (lf 9150296715071022415900)) (node (node (lf 130854635823246) (lf 15973056524) (lf 130854635823246) (lf 130854635823246)) (node (lf 12544308438262711230532) (lf 130857454616680) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1056889) (lf 9371927861033094037534))) (node (node (node (lf 110512261243017) (lf 108862456250406) (lf 110512261243017) (lf 110512261243017)) (node (lf 137451705688218) (lf 9076536757075279380502) (lf 137451705688218) (lf 137451705688218)) (lf 8389369947) (lf 3547567)) (node (node (lf 117658348617879) (lf 1107960283042988040) (lf 117658348617879) (lf 117658348617879)) (node (lf 117111747322053) (lf 1071964474460110884) (lf 117111747322053) (lf 117111747322053)) (lf 1621361844068098120) (lf 3383707)) (node (node (lf 125905692598437) (lf 738667308058443788) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912858300615) (lf 15570108466) (lf 114912858300615) (lf 114912858300615)) (lf 1684415537855774774) (lf 7600896313666168111132)) (node (node (lf 16174686353) (lf 1125984578767634446) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 9076843034835289964626) (lf 65426781003847) (lf 65426781003847)) (lf 3449251) (lf 7527172402059630149686))) (node (node (node (lf 24740957921293) (lf 945864784204152902) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058205) (lf 1098989369820086294) (lf 12685058205) (lf 12685058205)) (lf 6376087631) (lf 3277139)) (node (node (lf 50031738724379) (lf 108860778528776) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 16778559524) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 7526983229984559317008)) (node (node (lf 26940786663433) (lf 137448349024268) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125265038) (lf 1098989372907094084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775456473) (lf 6420241643651337650206)) (node (node (lf 31339772796967) (lf 1044913185855258638) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 16779231350) (lf 118211661586583) (lf 118211661586583)) (lf 3211543) (lf 945844441561317384))) (node (node (node (lf 43432789811215) (lf 2105594) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325103) (lf 137449288646682) (lf 12819325103) (lf 12819325103)) (lf 778329) (lf 3178857)) (node (node (lf 12684861581) (lf 1108016359344619528) (lf 12684861581) (lf 12684861581)) (node (lf 128106595147913) (lf 16778870822) (lf 128106595147913) (lf 128106595147913)) (lf 16577896691) (lf 6715371531134182948888)) (node (node (lf 163831125229612) (lf 108861046964236) (lf 163831125229612) (lf 163831125229612)) (node (lf 1728595) (lf 1044946177512767558) (lf 1728595) (lf 1728595)) (lf 1153060609606779068) (lf 7600896314765679738910)) (node (node (lf 135252682399894) (lf 9076689875064563744782) (lf 135252682399894) (lf 135252682399894)) (lf 14564384981) (lf 3195173) (lf 945844441829752844)))) (node (node (node (node (lf 4630814725) (lf 738678859909857306) (lf 4630814725) (lf 4630814725)) (node (lf 33539064487963) (lf 135249460641806) (lf 33539064487963) (lf 33539064487963)) (lf 122610245066907) (lf 3326259)) (node (node (lf 116560313417880) (lf 909809597227909128) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105533) (lf 111061680570404) (lf 2105533) (lf 2105533)) (lf 1982692) (lf 3424633)) (node (node (lf 1319069) (lf 1071939184081682444) (lf 1319069) (lf 1319069)) (node (lf 121509793849541) (lf 13288128562) (lf 121509793849541) (lf 121509793849541)) (lf 139104664461525) (lf 8043537106642709839900)) (node (node (lf 3288702993) (lf 1108016359613054988) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206611) (lf 1949898) (lf 134705007206611) (lf 134705007206611)) (lf 2105593) (lf 7379508371979579588652))) (node (node (node (lf 109962438312073) (lf 16778534950) (lf 109962438312073) (lf 109962438312073)) (node (lf 8389107771) (lf 111060741144598) (lf 8389107771) (lf 8389107771)) (lf 8389369885) (lf 3342661)) (node (node (lf 1253401) (lf 945830694041829384) (lf 1253401) (lf 1253401)) (node (lf 125358017413317) (lf 945866983428735012) (lf 125358017413317) (lf 125358017413317)) (lf 136904835899593) (lf 3539327)) (node (node (lf 125355869667493) (lf 7748371178268217606156) (lf 125355869667493) (lf 125355869667493)) (node (lf 122609439695047) (lf 16375513138) (lf 122609439695047) (lf 122609439695047)) (lf 140204310421719) (lf 8855274910680699322396)) (node (node (lf 168229171806259) (lf 7748371179367729233934) (lf 168229171806259) (lf 168229171806259)) (node (lf 103367511432038939215052822) (lf 16778936402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3383707) (lf 8043735281518988918842))) (node (node (node (lf 42334217805837) (lf 137452241600545) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091037) (lf 1071984264730181654) (lf 16980091037) (lf 16980091037)) (lf 8523604047) (lf 3539285)) (node (node (lf 1270064576834289691) (lf 130855440809992) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 57729259986953) (lf 13556400166) (lf 57729259986953) (lf 57729259986953)) (lf 139654084812974) (lf 9150359758868735950864)) (node (node (lf 97318121808009) (lf 1044912086343630860) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 127556503011396) (lf 5436416017) (lf 5436416017)) (lf 9445854496202495295672) (lf 8043555122140730982430)) (node (node (lf 34638307680279) (lf 1107963581577969678) (lf 34638307680279) (lf 34638307680279)) (lf 135804653068439) (lf 3473689) (lf 137449759113224))) (node (node (node (lf 10671497359) (lf 6051162634893771505672) (lf 10671497359) (lf 10671497359)) (node (lf 12819292319) (lf 9076680874462378754074) (lf 12819292319) (lf 12819292319)) (lf 729121) (lf 3285391)) (node (node (lf 17044242358287) (lf 6051171644292049518604) (lf 17044242358287) (lf 17044242358287)) (node (lf 119310502109321) (lf 1108013059601661990) (lf 119310502109321) (lf 119310502109321)) (lf 16577880275) (lf 6346391615862070296604)) (node (node (lf 103365905588388) (lf 13557137420) (lf 103365905588388) (lf 103365905588388)) (node (lf 185823505580115) (lf 1107996572296069190) (lf 185823505580115) (lf 185823505580115)) (lf 14093889002893308837950) (lf 8855274911780210950174)) (node (node (lf 3825639449) (lf 13557153806) (lf 3825639449) (lf 3825639449)) (lf 14564368585) (lf 3211559) (lf 10805673996)))) (node (node (node (node (lf 40133315338245) (lf 10805788698) (lf 40133315338245) (lf 40133315338245)) (node (lf 11584834534455804051482) (lf 137454926544910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 138003407855771) (lf 3391803)) (node (node (lf 30238650343447) (lf 7231862342004387381256) (lf 30238650343447) (lf 30238650343447)) (node (lf 9445588753034933305504) (lf 1107975676205776932) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16443547845) (lf 3187075)) (node (node (lf 29140078370853) (lf 7305604284502109274124) (lf 29140078370853) (lf 29140078370853)) (node (lf 990906280989769924) (lf 127556905664562) (lf 990906280989769924) (lf 990906280989769924)) (lf 9298276040563618513076) (lf 6862972507520915324956)) (node (node (lf 11879702697) (lf 909809597630562318) (lf 11879702697) (lf 11879702697)) (node (lf 16443416787) (lf 134156392153204) (lf 16443416787) (lf 16443416787)) (lf 3195139) (lf 7896044228741662457902))) (node (node (node (lf 1663117) (lf 115459526115378) (lf 1663117) (lf 1663117)) (node (lf 4094009373) (lf 909834886935248918) (lf 4094009373) (lf 4094009373)) (lf 14832853149) (lf 3260743)) (node (node (lf 10330573028833030774792) (lf 1107960283043086344) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 179225630408775) (lf 1107996570014367780) (lf 179225630408775) (lf 179225630408775)) (lf 132506789159081) (lf 5829873768000938803216)) (node (node (lf 1324087980348211239) (lf 76969169698828) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 131406606491847) (lf 16779165746) (lf 131406606491847) (lf 131406606491847)) (lf 1144050111280234678) (lf 8043699236229295472668)) (node (node (lf 64324987412517) (lf 111060204175374) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 16779116648) (lf 119311441748119) (lf 119311441748119)) (lf 3326217) (lf 9371927876426256826426))) (node (node (node (lf 13758505101) (lf 14094180434) (lf 13758505101) (lf 13758505101)) (node (lf 8523341883) (lf 1108016360284143638) (lf 8523341883) (lf 8523341883)) (lf 14967070927) (lf 3318163)) (node (node (lf 14698143899) (lf 8560235080896750436360) (lf 14698143899) (lf 14698143899)) (node (lf 114912455614661) (lf 130855037599782) (lf 114912455614661) (lf 114912455614661)) (lf 1974385) (lf 6715317487938654404632)) (node (node (lf 128104447385737) (lf 137448349122572) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948559) (lf 15973515332) (lf 16174948559) (lf 16174948559)) (lf 1144052860663316666) (lf 6862999530218191224862)) (node (node (lf 65424633159703) (lf 107761669537806) (lf 65424633159703) (lf 65424633159703)) (lf 9076798002144061571222) (lf 3277083) (lf 1157515273583230988))) (node (node (node (lf 13892837519) (lf 7748263089678137262088) (lf 13892837519) (lf 13892837519)) (node (lf 17114325151) (lf 13557252122) (lf 17114325151) (lf 17114325151)) (lf 1827025) (lf 3506545)) (node (node (lf 52231030431771) (lf 909805199449767948) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560262142083443769540) (lf 2048038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 66528305913909) (lf 6862900449926877265948)) (node (node (lf 846773498580074636) (lf 137452510609420) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 133055269994707) (lf 15973531718) (lf 133055269994707) (lf 133055269994707)) (lf 140204578824383) (lf 8043681222930297585694)) (node (node (lf 12416639157) (lf 137452510625806) (lf 12416639157) (lf 12416639157)) (lf 14564270233) (lf 3326247) (lf 738678859104550926)))) (node (node (node (node (lf 40133852274697) (lf 111061681578020) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451705696443) (lf 7231862349700968775702) (lf 137451705696443) (lf 137451705696443)) (lf 9224371956933029675162) (lf 3440961)) (node (node (lf 1252047979033067543) (lf 882780298319020040) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11953868503918762827780) (lf 11006263332) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1908841) (lf 3473789)) (node (node (lf 1315075283132653572) (lf 1071941383104970764) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 44535523106831) (lf 16778870834) (lf 44535523106831) (lf 44535523106831)) (lf 69827109511255) (lf 6863008536317934354460)) (node (node (lf 11879686289) (lf 7305604285601620901902) (lf 11879686289) (lf 11879686289)) (node (lf 16443416773) (lf 137455329689716) (lf 16443416773) (lf 16443416773)) (lf 3293443) (lf 7896044233139708969014))) (node (node (node (lf 111061010333836) (lf 111063829061700) (lf 111061010333836) (lf 111061010333836)) (node (lf 12685107373) (lf 108861718052886) (lf 12685107373) (lf 12685107373)) (lf 16980353229) (lf 3359055)) (node (node (lf 7969822190145161576584) (lf 1071964472581062664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117661570236615) (lf 9076843009546522525732) (lf 117661570236615) (lf 117661570236615)) (lf 1080992018976014504) (lf 6346391609265000529936)) (node (node (lf 1384489) (lf 9395552268) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 1126008771647684676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 113643749955258445950812216) (lf 9298140883638609985564)) (node (node (lf 16443220149) (lf 1107963581577871374) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631495) (lf 16510730358) (lf 122609976631495) (lf 122609976631495)) (lf 3440913) (lf 725156514947497992))) (node (node (node (lf 112711552868493) (lf 17248977012) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243487) (lf 10335076378) (lf 4228243487) (lf 4228243487)) (lf 17114587343) (lf 3473761)) (node (node (lf 51129237069837) (lf 15973023752) (lf 51129237069837) (lf 51129237069837)) (node (lf 128107132035271) (lf 127556905664550) (lf 128107132035271) (lf 128107132035271)) (lf 132507192074417) (lf 6862900447727854010392)) (node (node (lf 1044936280432255112) (lf 1071964472849498124) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14027432081) (lf 1108016363371151428) (lf 14027432081) (lf 14027432081)) (lf 1711438235534524476) (lf 7896026205547059920926)) (node (node (lf 104465954168982) (lf 1126007668512161806) (lf 104465954168982) (lf 104465954168982)) (lf 5973385289) (lf 3490077) (lf 891801246301208588))) (node (node (node (lf 82209907429036952849072136) (lf 1125976881783472136) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564861) (lf 15973171226) (lf 1564861) (lf 1564861)) (lf 1810641) (lf 3342709)) (node (node (lf 8191075032088930599054) (lf 1071934786035105804) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769480) (lf 1108019656671526950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104664576213) (lf 7822131141761518780444)) (node (node (lf 131404458745999) (lf 127552744914956) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972369477) (lf 9076897071433748742214) (lf 48933972369477) (lf 48933972369477)) (lf 9445881521099197104318) (lf 8043744273325080887326)) (node (node (lf 12416622761) (lf 9076743918260092289038) (lf 12416622761) (lf 12416622761)) (lf 52232909905947) (lf 3244331) (lf 945844441963970574))))) (node (node (node (node (node (lf 4630585349) (lf 882794047717539862) (lf 4630585349) (lf 4630585349)) (node (lf 16711622809) (lf 1126027459721756686) (lf 16711622809) (lf 16711622809)) (lf 138003542139083) (lf 3195187)) (node (node (lf 14295670937) (lf 7748272096877392019464) (lf 14295670937) (lf 14295670937)) (node (lf 1548473) (lf 137454926643226) (lf 1548473) (lf 1548473)) (lf 1712289) (lf 3342711)) (node (node (lf 270361) (lf 7231799293808627335180) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 13153894450) (lf 1679437) (lf 1679437)) (lf 136905641205973) (lf 9297870667660967264284)) (node (node (lf 3288719401) (lf 134149814779916) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530437) (lf 1099005865984163944) (lf 119311307530437) (lf 119311307530437)) (lf 1056881) (lf 7379472340983537303592))) (node (node (node (lf 92369178460297) (lf 115459526115366) (lf 92369178460297) (lf 92369178460297)) (node (lf 4094124085) (lf 111060741046294) (lf 4094124085) (lf 4094124085)) (lf 6241869853) (lf 3178821)) (node (node (lf 117659959230615) (lf 137448080588808) (lf 117659959230615) (lf 117659959230615)) (node (lf 125908377247941) (lf 9076680879959936892964) (lf 125908377247941) (lf 125908377247941)) (lf 1621357445551554600) (lf 3408255)) (node (node (lf 125906229469349) (lf 7231862344203410636812) (lf 125906229469349) (lf 125906229469349)) (node (lf 131405666967755) (lf 130857453813810) (lf 131405666967755) (lf 131405666967755)) (lf 140204444672215) (lf 7822257242551085383708)) (node (node (lf 32439284441139) (lf 7231862345302922264590) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 15973630034) (lf 47834326425623) (lf 47834326425623)) (lf 3482023) (lf 8043681238323460374586))) (node (node (node (lf 42333143965709) (lf 13288128545) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091061) (lf 1107996569074843670) (lf 16980091061) (lf 16980091061)) (lf 8523604059) (lf 3293523)) (node (node (lf 50031738740763) (lf 1126008767621152776) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964805) (lf 1099009161968910372) (lf 48933166964805) (lf 48933166964805)) (lf 132507191861423) (lf 7895918111459421437968)) (node (node (lf 57727112241161) (lf 882782497342373900) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 1107996572161851460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445854497302812360920) (lf 6862963501421172195358)) (node (node (lf 31339772796951) (lf 9529868302) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 1108019664724607092) (lf 135804116164759) (lf 135804116164759)) (lf 3277079) (lf 1044923633363648520))) (node (node (node (lf 43433863553039) (lf 5239505895649074839560) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325087) (lf 7305793443383040573466) (lf 12819325087) (lf 12819325087)) (lf 778321) (lf 3211625)) (node (node (lf 14832607389) (lf 1126034056388968456) (lf 14832607389) (lf 14832607389)) (node (lf 128107132035269) (lf 14093533222) (lf 128107132035269) (lf 128107132035269)) (lf 16846332147) (lf 6862972505321892069400)) (node (node (lf 1417261) (lf 1071965572361142284) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 13557612614) (lf 50033618231379) (lf 50033618231379)) (lf 1153060609204125884) (lf 7822257243650597011486)) (node (node (lf 3825655861) (lf 1126008768023805966) (lf 3825655861) (lf 3825655861)) (lf 14564384969) (lf 3260709) (lf 1157540562351046668)))) (node (node (node (node (lf 1122313) (lf 84665751052314) (lf 1122313) (lf 1122313)) (node (lf 34638576115739) (lf 16778379278) (lf 34638576115739) (lf 34638576115739)) (lf 138003676356811) (lf 3391797)) (node (node (lf 14228553880) (lf 7231817306008113594376) (lf 14228553880) (lf 14228553880)) (node (lf 1515697) (lf 1044925280483065892) (lf 1515697) (lf 1515697)) (lf 16443580645) (lf 3449251)) (node (node (lf 1319065) (lf 1125982379610128396) (lf 1319065) (lf 1319065)) (node (lf 112713566560397) (lf 1098987168514752562) (lf 112713566560397) (lf 112713566560397)) (lf 139104664461493) (lf 6862963500321660567580)) (node (node (lf 3288670225) (lf 137454926528524) (lf 3288670225) (lf 3288670225)) (node (lf 14832804051) (lf 16376217716) (lf 14832804051) (lf 14832804051)) (lf 2105585) (lf 8043618180232095678508))) (node (node (node (lf 900812294652559497) (lf 107762944606258) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094074925) (lf 945838390623223830) (lf 4094074925) (lf 4094074925)) (lf 14832853205) (lf 3162439)) (node (node (lf 10330428900450345598984) (lf 1044909887320375304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 125358554284229) (lf 13557334052) (lf 125358554284229) (lf 125358554284229)) (lf 128108474212521) (lf 5829855753602429288464)) (node (node (lf 125356406538405) (lf 90169349013516) (lf 125356406538405) (lf 125356406538405)) (node (lf 131405532717255) (lf 16509747250) (lf 131405532717255) (lf 131405532717255)) (lf 1144050661371822294) (lf 9150422815860589019164)) (node (node (lf 1482805) (lf 90169483231246) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 15973810280) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178761) (lf 8855419042361449857082))) (node (node (node (lf 9887652997286160605188) (lf 127556906131560) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4228341815) (lf 15973138454) (lf 4228341815) (lf 4228341815)) (lf 6375989279) (lf 3359063)) (node (node (lf 10671595675) (lf 1098989368880562184) (lf 10671595675) (lf 10671595675)) (node (lf 44535120437257) (lf 409638) (lf 44535120437257) (lf 44535120437257)) (lf 131957436039342) (lf 7896026197850478526480)) (node (node (lf 128104984289445) (lf 9395650572) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965201) (lf 1071984267817189444) (lf 7583965201) (lf 7583965201)) (lf 140204578857179) (lf 6715398556030482104350)) (node (node (lf 30239992635415) (lf 7305793436785970806798) (lf 30239992635415) (lf 30239992635415)) (lf 135804116066455) (lf 3490073) (lf 725157614727577612))) (node (node (node (lf 13892722831) (lf 630578717978099720) (lf 13892722831) (lf 13892722831)) (node (lf 17114325175) (lf 1126007669317468186) (lf 17114325175) (lf 17114325175)) (lf 106390194915959185433296928) (lf 3408241)) (node (node (lf 34636696870935) (lf 639588116256112652) (lf 34636696870935) (lf 34636696870935)) (node (lf 128106595131529) (lf 1949734) (lf 128106595131529) (lf 128106595131529)) (lf 16846315731) (lf 6420178592157042720796)) (node (node (lf 96768634421388) (lf 130855440842764) (lf 96768634421388) (lf 96768634421388)) (node (lf 185823505596499) (lf 115462009143366) (lf 185823505596499) (lf 185823505596499)) (lf 140204578889967) (lf 9150422816960100646942)) (node (node (lf 3825541145) (lf 130855440859150) (lf 3825541145) (lf 3825541145)) (lf 16711885013) (lf 3227943) (lf 130852689379340)))) (node (node (node (node (lf 22541666164741) (lf 130852689494042) (lf 22541666164741) (lf 22541666164741)) (node (lf 138001394393243) (lf 9076897040647423164430) (lf 138001394393243) (lf 138001394393243)) (lf 138003407790235) (lf 3350935)) (node (node (lf 47830836387863) (lf 90169080578056) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 882795691481907236) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3219847)) (node (node (lf 29139809902597) (lf 7748326142271943819276) (lf 29139809902597) (lf 29139809902597)) (node (lf 990906280989769868) (lf 1654834) (lf 990906280989769868) (lf 990906280989769868)) (lf 9150688575524852891828) (lf 8043564128240474112028)) (node (node (lf 11879702673) (lf 1071939184215900174) (lf 11879702673) (lf 11879702673)) (node (lf 14564368581) (lf 135255903780982) (lf 14564368581) (lf 14564368581)) (lf 3219847) (lf 8043618181331607306286))) (node (node (node (lf 1269903) (lf 127554154201138) (lf 1269903) (lf 1269903)) (node (lf 8389107757) (lf 1071964473520586774) (lf 8389107757) (lf 8389107757)) (lf 14832804045) (lf 3293511)) (node (node (lf 10268893321) (lf 137448080687112) (lf 10268893321) (lf 10268893321)) (node (lf 179226167279687) (lf 137452510806052) (lf 179226167279687) (lf 179226167279687)) (lf 136904835670185) (lf 6715317483540607893520)) (node (node (lf 161631296618535) (lf 891789696731234316) (lf 161631296618535) (lf 161631296618535)) (node (lf 122609439662223) (lf 137455328985138) (lf 122609439662223) (lf 122609439662223)) (lf 2039929) (lf 8043708243428550230044)) (node (node (lf 11363716799950966136868) (lf 1044913185855160334) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 1108016365787070568) (lf 135804250415303) (lf 135804250415303)) (lf 3244301) (lf 9298276023513268551766))) (node (node (node (lf 11611119757) (lf 17248698450) (lf 11611119757) (lf 11611119757)) (node (lf 4228309039) (lf 137454926610454) (lf 4228309039) (lf 4228309039)) (lf 14967038159) (lf 3375457)) (node (node (lf 981886983952629915) (lf 115457848393736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 119310502125765) (lf 1107993268392067110) (lf 119310502125765) (lf 119310502125765)) (lf 1657395039200477232) (lf 6862891440528599253016)) (node (node (lf 128105521160329) (lf 909834886264160268) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448465) (lf 134153572876356) (lf 14027448465) (lf 14027448465)) (lf 1135045111048782010) (lf 8043591150937750011934)) (node (node (lf 93696104730989123407855638) (lf 1071964472983715854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9076798002144061472918) (lf 3293467) (lf 88520081588236))) (node (node (node (lf 927837191354318991) (lf 76974940848136) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 516153) (lf 8560235090792355086362) (lf 516153) (lf 516153)) (lf 2105567) (lf 3539313)) (node (node (lf 86441664369572614550798358) (lf 7748272099076415275020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7969930299079227113608) (lf 134156391448614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727329169461) (lf 7379409283991684235292)) (node (node (lf 1433647) (lf 115458116829196) (lf 1433647) (lf 1433647)) (node (lf 133055538430163) (lf 134153707094086) (lf 133055538430163) (lf 133055538430163)) (lf 140204578693311) (lf 8043699237328807100446)) (node (node (lf 12416639145) (lf 8560235084195285319694) (lf 12416639145) (lf 12416639145)) (lf 16711884953) (lf 3408169) (lf 88520215904270)))) (node (node (node (node (lf 9740205143287027277828) (lf 945846092506480676) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1126004373065261210) (lf 909817294748942358) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9224371956933029609626) (lf 3473729)) (node (node (lf 1252047979033116695) (lf 111059801522184) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1459208065542299652) (lf 7305793448880598712356) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 66528037642313) (lf 3506557)) (node (node (lf 1315079681179164676) (lf 9002704739286475030540) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 52232104501263) (lf 1044950569250865202) (lf 52232104501263) (lf 52232104501263)) (lf 69826975031351) (lf 7896026204447548293148)) (node (node (lf 16174686381) (lf 7748326143371455447054) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 137455463907446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3318163) (lf 8043618185729653817398))) (node (node (node (lf 1155085) (lf 137452107366433) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 1044946174291542038) (lf 12685107357) (lf 12685107357)) (lf 14832738461) (lf 3539279)) (node (node (lf 1269787) (lf 9076680864566774104072) (lf 1269787) (lf 1269787)) (node (lf 13826064583) (lf 15973253156) (lf 13826064583) (lf 13826064583)) (lf 1117020815994978472) (lf 6420178585559972954128)) (node (node (lf 26940786663461) (lf 130851279257612) (lf 26940786663461) (lf 26940786663461)) (node (lf 8191291231262545068174) (lf 1044946177378549828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643749955258445145505848) (lf 9371927859933582409756)) (node (node (lf 16443154597) (lf 882783596854001678) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068499) (lf 2048238) (lf 135804653068499) (lf 135804653068499)) (lf 3457297) (lf 725157614459142152))) (node (node (node (lf 112711552966797) (lf 16510099574) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341871) (lf 137449288548378) (lf 8523341871) (lf 8523341871)) (lf 14966972575) (lf 3490145)) (node (node (lf 10478164998020239958028) (lf 134149546344456) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912455614601) (lf 1654822) (lf 114912455614601) (lf 114912455614601)) (lf 132507191877809) (lf 7379409281792660979736)) (node (node (lf 385069) (lf 9076680866765797359628) (lf 385069) (lf 385069)) (node (lf 16174948553) (lf 137454926987332) (lf 16174948553) (lf 16174948553)) (lf 1711438235534327868) (lf 8043600158137004769310)) (node (node (lf 135252682408119) (lf 108861181181966) (lf 135252682408119) (lf 135252682408119)) (lf 5973385241) (lf 3359007) (lf 111060069916684))) (node (node (node (lf 82209907429036952849055752) (lf 639585917232857096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564857) (lf 134150754304026) (lf 1564857) (lf 1564857)) (lf 1810593) (lf 3211639)) (node (node (lf 8191210140627843104910) (lf 9002650696090946486284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443753096) (lf 137455328985126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104664576181) (lf 7895918118056491204636)) (node (node (lf 104465417232526) (lf 1071984264059093004) (lf 104465417232526) (lf 104465417232526)) (node (lf 51132995625029) (lf 14094516306) (lf 51132995625029) (lf 51132995625029)) (lf 9445881518900173848766) (lf 8855419026968287068190)) (node (node (lf 12416622745) (lf 127552879132686) (lf 12416622745) (lf 12416622745)) (lf 1558297154291458074) (lf 3309867) (lf 1044923633766301710))))))
set_option maxRecDepth 524288 in
private def p18939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfdc0474c798ae6132a63bc4fb0cb6181263ac3130561318e0d7812a98bf06bc0d54c5b85960ada627c56909a5308e002811c9833062c30e4c138496159a5f3c1a917ce0482399c4e70e651dce11e81708d370e041b54697816e022a34ac65f0d551a0624c82b08cf3191c1b5466d82062f4c15b466789ce304a2dfc52506de15a41fc855889fb0d3427e4107820e16fa2edc2310bb519960828c188cc70f7c63146618b0a1dca32ac58318b519462c68c228a8316142a0453f8b0a14fa2b5c5810ad514f62c2853c8abb160c2ae407f821201fa03dc10900f502d608380b48163041c05840af820e02ba059c107016515862c185608abf160c2af44d78b0e135a30bc6610ca1178633085e08003185c000460d8c2e18322dac6170b69175e32a85d68b9319542e445b38caa16ca329c69b0ca5185634d86148bab19b42ea45b78d0216da32ec6970ccd16c634b85b08cb71a5433c46598d2a1992237c66308dd195e32e846e8c43196c237461f8cb211ba2d0c65708dd09ee310827a8b2b187c13d40018b420002081c595000103de08180f680fb042403e40f9820603e20cec11103391a960888c5e8d47042462744db8b0e136a17bc3ed05ed034608680d081a7042c06940838222020a042c111010903a608680e889c3163c27045678b16159a2a6c58d0a9915fe2c4857e8a9716342a545498b1a15222a3c58d0a8d03f608580fc81ff042c07f457d8b1215f22bdc5890af515962c5856480bf092402f462384f611bc35186228bc7178c2f546259816047230cc61904f50d1e13d86250c450d0619c82c2830b0d1c23a83408307060c14081848c031a943004c578b16162462b47b78b16162420b84eb0aa113de27b87b698e714e42914c718b16162420885508d0719b43414c6f83862fba2f1c6950bc60472636cbcf0c5131ae09d859d800216742f94c69857218c600086310d2e1652633cc090275319603280670ea5318e08281ef016913f600e818d008a169217dc4fd0a1a12320cec19d01090be617c848105f531861ac8431091113662c384d898bf0d840424c5d8b160804282854898b708e42af4c3f892230fa626c47108ea0c5a215c46f189a03e206fc109008e10ac06f4bdf80022f7c0644c5989d20e541bb45bf83e60f8c23785bf0161315e275855298ab17d409c4c4198820a820f8c1f10295170633085c0989f06441a7807a8f6b1394610478585b60ab23b9c10703e60f8c0588c4f0a81177633085dc8e7f13942464733892a1232384c7730e7e1ccc06387088ee71e143b980c30f69314e152831898a313a45e84785818a03043c2468f85b600a2339c499055d17e633985f88b971a3c2e5461d8c3a09ea2d2c1070b4916f62e5868f0b79184e3528612989f1a442e7c6610b9d16a62d481070b9e02d2626c5df0cad16fe2e5868f0cb5169e2d385be8bbf1a942ef4c4b8a4a181c33fc6970cfd31261b58bf30351311e322836a8b37166c0004c45816e029a430c84910ae0e944304c43892e04ba61fc2ef0559170e61f811e8b5716ac2e145db820a176a607c497181d310661f811c8ce3169c338463b8ce618ea2d2c07f0b7a16942e580b497bb0adc34cc2a117ba18ba26dc191069e136a345c69b0d310e0e1c1864b0d15302e6058138987f17a4315c6550c5517462d585d0980f0dbc322c0010c8a19b42cd45af8d2a16ba2fac5f5180e0ada389c1cf17dd1c3e1e282c281a310d406880e881a7099c06980fe846f08dc11682290e2508de38782370e610bde1ac82f6987b0e740474c319862106a61dc493025d30e6273848c986f064c0b84c358476086a17bc2a505ed138e2c7835f09c524d60e981d5126930ce2c784e28c37186c13d416d824605b2618c37306ea13bc20f4c2b985609ea617c42f01151a8e2d586628d1b1694346405f821a10fc02f80e88c971a6c325465f8b52197c23745ad88de195c2d686a3183530b6239833e98571864614c6a50d45171634b85c48c1f1a6c30745d38d02174a613c491055d30961ce81c0984712dc2a647d58faa1f4c14a4c21891e1232308c4af0919176e06f81b70bb61a3c3084c1f89d6123207dc10b01f5098e131821a87e3022404883f117f502f608783f501792fee08780bc8bdb2fec2f645bb8d0216ea2b6c581089615b260ec56f0a69306e2c0856c9833160c216827b01be186c2ecc69b0bb1305e2c384d904f619c4339861e982b0e4c1bb4c13892e1232327c6a50c9d18f6352863c982313ac24c848c981f06fc0984c0d8be2171e33685c68c6f195431b45998b320002605cbe50bd52f7e5ef85d28b3f00042cec59f0b39168e2d185f4981317d415c8c078b4618e22cbc5970c620ae22dcc6970b7102ae1e280aa97df2fbc09d4c058c6e19542f94c038b1e16242654c0185722ffe1b78bfd8c622fee34b86428c4f0a8c2c9c6270b2616462c8800097f300340904bf7861e0ac2320cbdd0c812f560008bd50241191e32a864697eb19b43224bf38c8e19543054bf1828604e25f7c5ed0b2e181c0d64bed979e181a5f5c1a90c0e165c2f6813897d307440d64be78c0a2f9634a85e297c706d40d54be187260242304c66d0c112f7e340859897bb1a543134bdb842606b25ecc11f17af00045eac5e30d2a16425e9c6970c6117f634085fc97a30f141bc4bcf8d2e17b25e6c3a106d1) (ReplayFast.packedGroup 6 0xd1c349863f0cee14fc28d857f1ac6305c39c84c30e6e113c03283208abb07cc4318583021a044435d8101090e0a4c619873903220d3c1a38c170d42156c2ae853910be1c8627585568c3303c405841d78ab6075c309c55510c5075e2ad848508f20a4414181d70af61524273855683af08b42c1810b021a1c0412981110d761b6c08084870526043c28d85290a4e1c84054809503d2202c2b784e10e72064410986190c26075a3d4c11102161b040c8876c8e5f042c086876f01861cba36ec10b021a1ea236bc10b021a043c36b80c30db9358e088810d0d76136c1a5873909861cda371c0c1085a1e0a36dc10b021a043c37180c10db5348e2c281f307c6348c29f45a7890e0a4c2598c328b2b01f42d385948f531ea43b84d3987da0a52084c169023904166ad8d388197174c065404f820a04240274d61886a03a26afcc210af53576100850b0a99356e16083530585356621883169aaf12641c982b088c311842bd4c838702320a6aac2d7055d354e1c38c268b2f165c3214d518ade132a320c111021e00a21b4c3810c820da26a7c3a10149353616280289a9702c42e5861c9a9308e42b04d47998a06b26a2c37b011901c61ab80708d670b9415f419d804e00b41b0819c82e71b1c04a86b282df05bc14481729a870a3c14381f502e204aa2dec02d004e0f9c1b08294816707cc1f180b30b7a01f207cc06304ba03e26a0c1f7032a057269fc1f30a790fb61f683e505810ede29a8531076e153266ac36b0c83190415044e389c633546194d3d874e0daa69dc499025d34e617f82c09a6f09d423080fe9a6b0dec0474d33837204aa0cbc4970e7d01c60cb8071010934c62aa8d2f8ab2139c2b34d2d899634ae2698199186534a615f82c308ef114c23b4d1588b609c2687cd150ac133e60dc8151025d331e03c802087e70fcc2a64cc3886e0a52121c12d048604ba65fc3cf014d32de298853507d21532601c539180612a2656c2c90541329e2088ca688ef0f9c23b4c71861a0b5c14a423d833608f41124c61981e0e7a620c10d021e022a601c6370cd13006001810290cb116c07e48618ade14ba42ec00d1881216e0e78d1090af0fa42a5446d88d211ac236825519f1214e1e384ed06e9194610286509093093c0f3861a8abf1a2c2af466b828e12a43358138907330cc3dbc5650b1f30842b3458d879e0b0a069c45b01a5162e1fb854c89ff13fc2464589882232da27bc38f0122022c0ff8bfa850b0a1465f44f5850a331a244c2851985120e1428cac842f0a1410b4477850a318214ac2850911089614282948447088c13e8224851b00ec10d428590b62194601831b08ee214c63884830f6e163c1e884f5050a139c2c58589109220e4430885d0572300431a83f91a1e0a3227ac86510a631c442b428d8b1a162c3048bf503560dac27a84f6850b214c432858b0b120a3414285510aa6105c10d47a981861cc23bbcbf30355170e00685c305411d361878c3e8de704f409745ad88a209842d646d98dfe025436c46d58de6025c36a47358e6a1ddc06087a88e8f1bb43a680c50e8d349e0a381369a4b073c0d44cbb9976308a3d9c7b301821cf2691c68d0c4134861c082a09a3f18240d44d1d872a0dd2633c1d118cd346e00682a299c7050c09b466b8b4619aa62bc13d19c51ede146828518ae1edc10d45218a721482638c4ef18e1163e2c78589065e132a68cc3a10d35345e0af85e902390da61c083689a2b1a2c30f4d13801a0472688c59d027116d62da86389a1f08242aa4d0d8b9602d22d4c5a904f5342e005829e9a1308e4216869f0abd020e0428083034200b2683c0e9048a023a682c43b047e03a220fc42f083d340e124817084e309c407f4d0187da0f9415e4cff89de10541bb4cfd8c620ad267dc5370a450cf622e833c99f31584345861a994b070c6524cf783a204e267ac4ef182933ce0ea813899e30dec1ba4cef882a329a676c45f01fd33ae0e981ac997f090c0c982948fcf15642a98433197d1f963f387e5052933a60e881a899cf0d6c6194ce5833e1382671c1af025d33760e88139027a3372670c155025d337e34185f099bb32940974cdb816e023a66cc0b70051335e1d282b699ab0d5415f4c2b985615aa669c49909c6068c0cf812c99a30d740ce44bd8926055417284bc999f0dac16283a1058133361d082b899970e842924cc985de309a663c3c50e1e0b041a982c1194e0b846564cc58c12166a661c4ef06ee0dd41d88cac99830ca465042418ab215441208566997f091c2b34cbd83f6152265dcc9d0bd1079616d82c083c7079413f81e29973084c5f44cb789de0dda65ac391055d313e0bb8c4e9967051c09c4cb1871e0dda657c393184d32b6201840b091132ae2ab856704fa15fa654c39106e9329e2778378853f164c14f4ca5835e06a2651c5690a4930862738c2099430b5415f4c9f85b20afa611c14118453276002859e993705e464cc1d50275325e18d8c4e8cf319e43424c9582f204ea649c2d905813246248848c991f06d40d44c8d858a0dec15744a38a46128c09c4c8b85920ada644c5230a42160412d86950ad5321e05b802c990b0b3415b4c838a7213ea640c2ad05620b141bd8c7f856e195e5fe836a8c77167c30581a884330dec1b54217842e0862169c6570c760b4a63ec4990261086610c829498f7)) (q (ReplayFast.packedGroup 6 0x43406186b90e2a018c1a781910b0e112436b810107c603c432f85a108de180c33a85df0b5605ec26c80f900fa128404a81390022167206dc0c1018611e414180da80cb02cc06080c308f20a0c03280db8afe146c06d872f01e2030436b83e303e6044408680c30d720d3c0c8858701661124080828b08fe0a4c69186230cbe1284348870b0a7a13c42b386dd046e08cc0b6871881b7043406186d70216043c11482530e3a02a404a880880cb044408680c30d720d3c2c384490dae0404264872500ca03c406d872f0452094c38e8729012a0f6c21540db87c6036a078c10d051611fc21284210e621c9c077c2fb0acd036e088810d0d720d3c0c88587090a0404243865f0b4211bc33a863d0b561364191807d093a127c159800f05fa1c8a059c111021a030406186b90dae042c13c826101e603bc12e82590e121c5438e84c504521cb4397834f0166006c008859f0be604d4288882d0ade1572060c10b021a03043b580db0f5e03c4130825d0e1213143cb40f1821a0304395810b0ed6121c14980db0f5e138461980dd0f6608e4216810f0dd205d43d883e303e6063408886d1020203c438484510ad61aac356865f068e0d2c0c487ab098e1e5a078c4870526138408886d102161dac08084c509861e5c3d58189089e0d2c31140dd851611fc3db40db821e030437481750f620f8c0f9818d021a1cac08886d102161dac080828b08fe0a4c0c8834f01ea1ecc2b380f101ba08c411a80db0f361e3c2d2801b02da1e2a078c10f0dd20444368810b0ed6043413080f301de097412c870901661e5c3cf81d7001e006c6a0878a81bb03c41a781910c4609ec06e85c10b9e1a8c07680b081e3064407840f583220f8c0f98239020e03c607a80f11a95041e11c842d069e06441f181f30c4603bc0834175831a030408786e9021a1cac08886d102161dac242829102020a2c23f81f102ea07bc0f481ed0f161e7c3cd85a704521ebc384834f08a2063c2b385490ca21ecc28d87a7085a0f842d6418f821e1ba4086872b02161dac08084f10a1614143d687b308520f7c687418d8182042c3b5810d0516121c23f82930b0e160c3dd87af0f66163c6194175818208ac0f88175021e1ba4086872b02221b44085876b02020a2c23f827b0c36173c345818f0f16006c33187ad031a159c3d9842d0ca9063e060822b03e205d408886d10b4e063c1a787ae8457042c3b5810d04c2096438482290f3d07c608680c10e56042c3b5828b08fe08c411c879b0b521eca0c7c10f0dd2043439581110da2042c3b58485020209ec30d85cf0d16063c3d38651031a1eb421483df0c32188a0c7c5cf07c20c820c6c4f10a061ecc216856082eb0444368818f03221e2c2d387ae818304440858101021a1b6c0c680c104561b240ba846508d611a41ef83db07c20f8c3bd877d0eea1e040f882530e1209dc14e8347031e06443a184af0efd0a76242810b03de07b43a187570a16194213bc4850522042c35686a11836146c2a484f10a060e12129c48508f20a4414185270423152c6af854883e3042c086824f04aa1d7c114870882eb042c0c680c102221b2411586db0202043410887430036063c0f782770e120a743bf8587069e094c127875f04521e0425085a503de063c00d810b021a0a2c149803f008a1d1c05a81750b9a044c2fc81f084a707bc129429d8222042c3648101090e0a4c27084c3098a1de403b87530696319412887b90b2909de36d81ef0222042c06086c9045604042c0825504a50846085818d0182044436486db02020434145847f053a084413b81e903e607b43af87810eae169c3bf834f04521c24294851b0a561df42258c1b0d56197c37185a98a0a159a294c10b01820444364822b090a0a4462e854b197a1b8c3c1849d09e2158434e867109b508a6242847905220a0c294854b1abe32f2108c21104511576148828303bd14461498283030113162438293098a1382114c18d01820a74088810b0d920404086828b090e11fc1498229031206443a9877f09c212bc26384c50eea1de43848d31069a11342b2856b0dc61a521c2c5610f0508a60c680c1021608a43ab86db02221b24080829d045618742e5827b064217741a3864d0d420a2c23f855d0ace13c4288877b0852037a114c101031a030414e822b0c3a172c36d82290169037e05a80df070a004414f455d831a030408586e30caa1e0a257c487052612d46194321803a02d214ec10b0b0e16143bf85a70f0108a6085818d01820a2c243847f052608a42c385830efe20e43c14229831a042c06086db02221b2400880010c5a00743ba800f035e08ac2428101021a121c23f827b0bba037c39a82290ef60a74152884105fe12bc2468c2109de0e7a114c10d021e35120c6c10d051611fc087818d0e7a159c11485050a060232129c01b031e16a2114c10d031a1cf4085870104a61b6c24382930e760c8461987390aba08a4113820d0e221c6c31f870d094220da31fc28b052605b22aec10d02221aec1a7819103e6161408083470cee135a29fcd2f0ac90c8623f828b0aca159c273855903af11e414187b51abd0636085810d0e02094c08886bb0db6121c2ad822d03ae1cec43185550aba1274190818d0312064438887170e72131467243218ab615541f181f30b06043408886bb02161c0423c81010506) (ReplayFast.packedGroup 6 0x50c16485c283130e840e185370a6505d61098be282db107400d413597f602f4084c3eb0579041e19786b282030e9c62340f9858a0a7a07ac227109103ce16a8c7081e30f8427e40ef89d232a206fc009021103760fb8d4281b712541ce82ae81af0bac6a940d389d63072062c4eb10c1030613a84608167081c2c540a989320ab204ac00705a20a8203fc0b7188a034c051407d879e0b0203dc3a5190101de27683c306f1006e085810d01ae006c40a406582aa04b2031c48f0a8612e200ec3a518cd006e24282910222042c080810d051611fc08780c100c6031c06286d30d6a006c381858703220d3c00e80650e1201f412a85650ad61c1c35386a918521094116868b0ce216842b084d907c613c424e854d0e09019600e810d0182018c06381110216031435a801b0e060d3c2c38101051611fc03b806509b619d404a865e80cb030403180c7018a019400e810d0216006c381807b0ade218a03dc49d00ee0434085810f0da6121423c8291051611fc141857b0a961c140f9849f0dee01ec03f8095884a108438380ef0df901fe03b810d0222042c35a834f0b0e043c36981011a1a188203dc10d0222042c35a834f0b0e1214080828b090e11fc00782ff0e66159c3838425045a157c30f4065851611fc03285670c2611fc145856708f20a0c2bf87210af901de086810b021e1b4c1ed83e30dfe094c3824065803a04340608063018e044408580c50d6a006c381834f0322161c08786d3020213c40328707084a08b42b0869f0cbe0f7c1ed83e30dfa1bfc382850b04a61bc438481ed08d90196145847f0aca139c032850f09190196086810f05f6023200ec0c100c6031c086810b018a043c23c828b08fe0a0c22184470dfe1c2400e857f0afa14b424685570ace1434287808c803b04340608063018a031c085828b08fe007411682270e0e1bc42b3850f09fd007603180c1018e0314085810d088e1c2422286fb09921bbc128810f0da6110c37f82530e0a07cc23281110d6a006c381834f0322161c2428101090e305c13d849d093e173c37b82bb05fa003c05a401b8182018c06280c702160434243829309c2006c22384450e12130c37d401b8182018c06380c500f60194085810d090e0a4c2708c3301ba1c1c11684250b06044435a810f0da6121414881010cbe11bc34f85d10ac213c400d86f7003a01dc38285a70a9200bc3e6856f0aa901de085810f021a1b4c0f980b4803701ec085810d02221ad408786d300ee12bc38286eb03e6006c05a407b8216043c08686d307c20f8c37b80770e090196031810b0182031c062810d090e0a4c2708c3301ba1c1c116858302221ad408786d30202119c1a5834d0df61bdc03f84c700ee1c24377870504aa06240f98c2a80c70304088810b02020434145848708fe0a4c36b80630dea1b0405980650e5e07cc03d8467069e0d2c3b6876509c201fc26388390e121d4436e825f031208e4615407b8216018c06086d7021a1bd4032872f07c602cc213810100f61c24223865f051611fc29f8d090db901ee05980c10dae019439783e30216043403186f5084e040404a846f0ba216ac32f869103e6044436084870526037c3b280db1866131424e80dd0ea2150436e818900ce13cc190807b0ece02a43b040db8216018c05980c10dae019439783e3021a1bd42138101012a197c33a80da81bf02cc06086d700ca1cbc1f1810b021a018c37a84270202025432f867500fe036e3b687a909ad025606080650e5e042c08680630dea109c36b844307fa11143b4876500fe1db404a80db01e2218c2b780de81e3042c15d832f0ec2127c42740df890a11e4145847f07a213bc2ab80ef06ed036e1f1810b08f20a2c23f82830afe15f428d852d0aae12342b384f10a1a34fc1c18766812b018c08580c1088a1d9403f80948187159c2ab4095893a018c085876d0182043437a842702221b0406e84db0dba19bc345865480ff121c14984c309c10196059810b00c60304086809500fe019422184470ed2094c38440b38216018c086828b090e11fc14985870b02160c3b687090ee230cc0eb856680ff042c031810d0dea030436b848505220f7c1ed83e10ece1da43b082530e1201dc3d480a900fe152c2a68d5d0a56140c3aa87590dba08cc0f6825b0cc901fe03b87a902161db404a81110d82127425b8741003601fc2e0867509b102a608581110d82043437a848708fe00fc0238c530ec501de243829300ed025608581110d82121c149834f069a1db43b08077896230ca032c0c10216043403186f5084e040432f861f08de1a7c2ec864b0ba20304085810d00c61bd421386d7051611fc03284f10ace195436e406582160444360810d0dea0a2c23f8d490ee2159c28185050ece1d540f682310642037a031c111021a030406186b900ca1cb41a781910216018c38485810166112436b848505220404145847f0ad61aa4355867109b2127403e85650dba109432f83e30e5e01dc2a6407d851611fc698407789e21a9c34586ab0202043421285610cbe08cc1ef87190a161c9a032c063090e0a4c61980dd0c25018e088810d0182030c35c810b090e0a4c032872d09c21314261871500ee018c40040658166043406080c30dae121423c829102160a0c087806501b601f4397822904a61c740548095101615bc108407d8222))) (q (q (ReplayFast.packedGroup 6 0x301c06385c281b3041c06c829b09f5036606c829b8702040206cc3a702020dec2cd85c70072193c4dd821301da2f7c04d80d9015a022a046c5a717be02340d54107866e024c0f18107091e1a84005800d000e198c337829b0c262b943338a8c8c2730e401a894485370a6c610869e85373084109803903a6001c3098bef05360a640bc86a9111519be003800d091e024c0f1849d0d4a19bc0df8a948d4b00343528ab50cce2e7a352c1cf000e002c353829b05321aa401a887a8cc7123c61c86628d43041c19b864b0c9e3084580458b97ae308a191c0391365041e19b810707021a842c5800b000e19d41c086a5064619243068bdb039e2b8a191c38106d60c8c46846a58d4a1a9e0e78213035a182c323869d06d60c8c472458b8d42041c1c083370b1619d43278ae28b170e0433a83810c9e162c352c0351285162e32b858a8d43041c1c083370cea2de2083c33716ee1a9c3508b8f000e002c04981e30d4a041c356803512811ab624981d3000e187414d829911be1aa635982e506021e92083c899020e2b1a353c00d0d43192c35046a5806a2642351c49309191a863278afc8d27193c57f4663891e198c55543378d260cdc350849d0a56307a350c00d0acb193c56f44fb8c9e2b820c4c381036a13ec1b5818903510cde19b8c1f0aca124c35180350d42002c4984565801a0cdc60f849d0002162c1c086a30c9e1592351c32f1aa212ac15f46a18c9e2a4a2e0c64f15b10cde60f8493066e17045544337866e307a349cbbf0d262e4a34fc00d000e2adc46981bf0d2b055461d46938f6a2dec19786b30d2a0e0434946958d3a192410986948d3b0cbc1b583a105851a5630681ad039e229c00380008d272bfc47380070c9d0cc619882c28d23074464a468b8c6a18e430486798b46337228cc3a50a3119de1c08c7e8ad7003466a444d839e04ec0f7c163035902d605a81ee87b70e9c0e9864b0532197c21683830c1618d467580c78b8e031c04f420f859214a20f9c3db1a7a190c33f85c5074e184c0e9820f0a4a148c04e844d03e615aa33ac2130c25146613c836b0c8619245e7860d0a3233a2338c2c90286315228cc1af034e146213cc3a504f22fa2337ca95114a338457644e186b6068c2704665874a0daa331c1bf19c2231a32fc6370c8e0e0c14c8d3c8caf002c000451389ca150c2894655801624a2328c1af027a2faa327c2130b851936109857c8c970ea40e9859b180e171c304809f018e33aa31fccc519d5188610981d10af907ce0f986208c7b04f409c461d87520dac0e7861c8c63106c00d40cd81da0332311c3810b5116061c0858a875b0e042c0421f8c9e0eb20b6c28308fe0a2c10f816c8c3703b430d859a8b4f03b42d3859a840f32641d482068c4302d42e8c5d10d5918763218649179e183409c8c5719d1186e2e3809e8c330e042cb43b5800e0ed2309c3a904f233aa301c4e50c03150c28b45f987420d022bfc3390d651466379813884d309a42bf42018a32144c10088568bcf33ec28b45e389de12322efc1cf18d517761e783408bb3122c1e785328baf2afc24b8bba8b9b073c31d45c3839e351a2e0c00d031d16b64ff848f14150cde2478b7686570cdc1958294893f10cc20d446b893e06b21e4c3c9066a0b0a1b3c1b508d502360d780d906ce0234056809a8b57092c2a945a98002162a2d3c5d50199165e1d481d30cf231ca2cac6470d09164e0bf84ce8b1f09ac0bf458b8c9218b42c0cccf054111b6109846c8afb05e45f7456595d6123c57b4561834a068c015455f83f61532228cb4109322aba214c42909261142233c467092a12445d8455d813e031c0d6455b955e125c5c7417b8c0205ea0b0c161035514fe16483828a5b14fc296454195d2123c578453f8926125c5d8452d9582123c55d452b9706124c55745298c620e0a293cb83091e2e3a288c00d001624aa287c92f0932256a286cba9092e2ae2285c979092e24b2282cb25091e2cb2281c00902d22f52280c31b199913fe2b7855889fb050c06f44f38286178c67144db870234f226cc38317fa34f226bc0ed013d13261d383810cae0e0a263c0270d4a00b2262c497125d130e0cf8c3288a3114421444b7892a256a257c381195912860f68bed0889127e06685d70c1511be0e78c9488db05e4389446b824205845f144698282302c08f446796ae123c5a6446594de084c585444582861112230cbf306dd114624c8b4c82a3054469944498ade1332223c13d19ed11160e78138885b0e9c5ff8382885704f401344299546124455d442783a6312a212c2cb0569107e0a1814911410f862b78d2b1aa10f7e1d382b887b70e9c2cb8d3c876b164c04a43858ab615421c1c3a7056d0d362808552869711c423d83d2868f115420f4323874207c2190c1c1048a022a028c3eb07ce022c028802885f708042a642e183fe0fac5fd429d9a7a084c3bb42518916094213ccbf306d509de165829e84c3122c1d883ed06e9097e2b7855084bb18b41504259842633140d54255821e04340444253823e347c2f342518ade14c211cc3b1058108de17083b9058108d60ea81390467337c6394231815a172404e422d865e0b0a115c3b507120dd2114c42f052908465f2860517c5081e2f6836a83e30b9416041ef8b8a02720f6c1b51a49075e1d080d2831f084c6628be2831b) (ReplayFast.packedGroup 6 0x11e423f841d00761062300c111021a012c02186b68bf70a3440445f7828e136a2fac2c50ce5178601a88508ba7084c0b245a7851a204c3fc85a7100d0066088810b021e1b0c00c86ae89f713ec415411b8286046a2c7c0210b5e16422c0c7dd0012206a289c5f50275136e2ce813686e30bbc320428d851a1604419428d86e20a3220bc7bf056e316c162858f184e1fe2209c00d023d0dc62c083711066104c20b821c86e30dc426d80350b020dc441a83f90216043c3ec8513105e195c3248d4f06dd144e2c087d906e220d41fc811102160434087851310621a3c3e180030002192404580a506f62f32289c5810fb2174c40c85e10006144c3e145e18b0220d4086810f01160dec2edc64506d9174e1458291021a043c0898255184a022a289c5131041173e208828d851a006a2c0c5cf0b020dc6085810d021e0dc22e7c28b0506006c10d85c380762142146c28b05060a322e0c10d021e0e4c04545138222042c08780a3014a009c0e183a102aa144a2ddc00502822f622d9cc1f02d9163e3df82cd0ffd160642a810d021e022c12a837b035e042c08780a3014a070c1d08c48843b05b401d821c82db11e40b64565827a0b1462a455d8222043c013802905de144a29fc48d09da13ac10e4017874e0eac42c40138222043c00986cb00221b92009c111021e005c00986b08a5314e4335451385220444149810f027a05746a68c5489f7073c41d421d88f20a2c23f8283043a106400d44db88f20a2c23f828309b513ce0bc84f286e302941b8808a89b7086c31844a38382095212fc4eb04bd127e0bc813688ef1214086847f021e095404581bf073d113e1fc82090035113610d801a885b02e41cc808a87ff0e5c63a8d5505290e5e1cb839b05290f6e102819b02b908f6249823c876f0b245ee423d987608f409842fb87d20bea032c49300c90e361f2843905290dfe13680a701f90df61be861e833306642c7437d8ca60ffa067c0cf01fd02161b1808484f7066c681420b871a0c8a0cec67f179e2f4c1d281d10946335a0a2ccc5197103662d9862b0046036415040f7816e0672034c179000601e42cf8599018e17cc2ff85bb192a04dc0b2806b00d207140e581450426082c227827b0bc203da1a6c089011e10ec07443379a720d120d2c0b7014902160d28084864713a41bb42c7866a31e20fdc0c5183e034c0fd84910a990a7621783e508a60a520e6c1cd055d0a6e63d851684d709b40ef41cd856211dc1bb41c7855e0ab41f28cc2831700d40c580c7001602340e3803b1229071e32f85f30c1611320c5c035038e062c06380390016073c046803b11d6325449085f30cce191c48f83810d39071e01a80c70016023401d891c8317031c006800b011a00d401d891082f706fc621405187ca01420b1c48f0a2504261fa8108829705e42ef4101835e023a06cc0ad1a69031e2e181630bbd02d6046814b074e031c05a82c90a7e10b432f86350c16171c2ae81cf15bd031e046814b01b2031c1078adc816b052c05a808d01b22b72046c14b074e09ac089808d059214fc26c842d099218bc31986350c720dfc1be83db0cb2174c2fe85c70c12195c2ae81c7039e073410981ab035e176c5788c430192125c09e80ed0262129c25481670a7a0594344818b02f5023606c814b016a084c01a8039127626dc005808d020109ae0a5826b059214fc29486350c72003430485a3089a2a42135c2130296036405a8a8f001a04040468039136d07ae005892e8297052c0f58ade8297052c0f5846d03e700c44f641eb806a052e135814b001607ac49c80bf03e6052c01e800b039e0a6c1a083a1042606b44ba860b0cce191c34d89708537052c005896e83d703640a5800b03e609ac14d829d127e251433389410c32250c0f58c1e853b07cc0a5826b0072002c0e7829d08da240c1098667035a23fc30583810c8e1a7214ec46d11f90a6e49d81cf042606b44bf86070b8a25ac11680390742135c47c426b82960034005826b006a2a342368031135509ae491846d11da00e4495420d8262194409641f396ce052c00581f3006a24da0f9c03908da277a0a5c14b0ac906de24f8552830f068c271414b8296193c0c3864b007226f457c800104261924046869c830f193c0a58adb0752074c30d8322829703640a585c10c9e061c57a81eb1526125c000858115ed061e32785c1183e00043248afb0e7e061c34e414b81b2052c0db85c10c9e2bbc0f5c039091607aa046c59b0c12171c1bd80ed011907ae197856f1aa2134c0cc817f04fe09ac13283b7069a09420dbc64f15e9052e60f873f031e1a4a083c31b0609036624e8107016a03640a581eb0926001c24e80b5036e055445283db0ce907ae003800d152a0f6c0f982c709b1052e06c849d020e02d43258af2816b02d406340d9820e127406c8007016a052c0f58493113e05540dbc12f035e084c0db41eb893a02d40068a8c82971ed40a541b78356197c305414b893a041c06c80b5000e00340a588930926307c453414b893a041c06c80b50296124c0aa8c1f025e06bc14e818787022bfa0a5c00d001600d449140b5800e00341d381cf0cbe17cc305813b027206b40d48187041a07ac0a585fb0bee173c30781b709b6132432182c70169036608380d9091e139408082130b3e0dec3058c5f0c01031e0e783a70b36)) (q (ReplayFast.packedGroup 6 0xca62458cb0862b0aa4245837685d70cbc650838b070e01141de822c85cb13a468e429d85d6309a14ac3c506e50566143815885270d64022424b8b0e3062123caa902d225920acc289048e092c0988158847708ec132804285230e1c022428d800e002c436428b884e33aa142ca45143e06d4516428388b60f42137c16d055d0956194804484930ef4022423d8282001426d423786fe03fa114c21314e908964aa8213124108860b48ac4843b09bc29740118726004202bc0b70112015c124834c839b00e401a88fa811b1c3c5e883c5011a08dc22a81cd1ab6101402242198276303404f4217971e06d455741e989d613fa0f0c35105ce0ab20b9c457055a0d440b941cd86ea0d1c1bc405380ca055402981c985ca00aa0e3c3e507a1004600883748323302409b418186a60d7c6a84011802207320b9c011038d05b6008839682d700441c6412380220ffa088c0110539043e008823c821b004419b410b80220caa079c0111a5103c600885bc81330044079409780220a12046c01109e9013600884888097004424140478022085a022c0110529010e00882248083004416184551ab60dd413082288037141c1f780b30a9a07640534019874231ca00bcca30ab1005600583b68023170c0084013878633ba008c047008a2054428803900821214146847900260f5c4288047002a005c00d85fb0022000432485c1108a0ea400c401b8bf603b401a801107560234336861b0392042c08886c7021e1b84145829301e205c43a540178bf6005402380410026004442585c1002e13ec30d40198432310200ac5fb10a20104242828d08f2004c1eb80110ff620141d581030b3619b45e98bf5058a329c3fe836b06f617ec1d58111021e00a420b401385160a0c226804708f211fc009801508f20a34242804108220f541168039006a0a2c14981710fde205c4148019100500561458283002a006a020c043008101162e0816c80870a440238499051612542514041808e17042d9401985260a0c0c085fb0222042c08680ed02f21afc37780450e8900562e080468027170420d40118bc200440238013002a002400183710f81005600980470fa600141b887bc8027011c148828b05260a0c2e080130fb21f9400a804b008e19cc1bd84910bf61fc430e87d6802b0a0c14880470b820a2c14980130fca17ec16c87dd058a043408780150115004e00980470b82124400c80990b65006600187c50f8617ec146848508f20a4414181e107aa1f2c1d481d30085004e0238111021e0bbc0aa802e802306440088013008e17ec146848508f20a44088810b021a0a0c08785c1009a07841ea80190086025c36a80410d6102660238499007614fa026c0470b82126418a40438222043438f80410d9d00662fd81110216043408780990db201040b9401380321f74087804702221a3c3ec87bd0bf60a34148829305061f5c0ee815d039e004a00cc047032217ec148828b05260a0c2e087d90fca0e9c00c87d7039e157200cc7e90566011c2fd8485090e1ef417e82cd0ce600561bd84d8802306440218011008e19cc1bd85fb002a00643e385c1073a1f143e187c90b2e1f2c025c04d0439006602385c1021e011c088868f051a121423c83d302d6043c02381110d1e00bc0258254802b011c088810f0f7a170434781228023042c08780190022005436f412385060a4414582930fca17ec146848508f20f4c3ee83a703d1013660880468087011c0c884990bf60a4414582930506088402185c10fca0ea418a87f08087011c02182a51881012e0918047093217ec02583a7104e013441a404b808e12642fd8825009a20c2021c1110216043402586b500861be2025c1110216012c02086c484430644110816b008e1264146848508f217041ea83158b8616ca110c19103d2011c24c828d090a11e42e083d5062a16ca0f4c5fb051a0a4408582830fb207743eb81cf0eb9064602385fb051a121423c82910222042c14582930506043c1108009000a1fa43de85c10d1e19043f283d30b020b141d383830c5e18d432c85c7089e1b1c04f86e103d210ac25384a9069e06441f185a4889f0884004844f00721f82227c5fb0f9e03b43e8831580761f82110c0470bf60a3424284790522044414582930506043c3ea80030f821704347881f07a616041d3816b044200e440e42218bf61fd4076880d007620720b5c1110216043436380410dfd03e60bc84da819303e415f40478192011c243847f006a0c62065c5e901bd0326023847f090e0c52026c1cf0419011e023804d019200d43ed40c9809a00ec145828301920fe422640c98bf6011c026803b102603243fc80ed051a0a440858283105e032c41181dd039e18043ad40cb808e0324026803b1026084c2d340c980720132046c5fb0b361754064404d907a011e42888630b9e011c005800d006a11dc3e940478bf60a2c1498851009a00fc04680cb01da011c0b584770b9e218a065c85100762052046c8510076023401c87f2811b218c42885fb0072032c3fe808d0fed032e2088ca7060a0e8418d8803065e31a43fd404d8bc21fb2023c04d008d032607680c9089e032a026c1110216043402686f9008a1b12026c1110216043402680490d69006e110801a808f0444085810d0e921bb402386bc819703b4065859888330c6c634401b8036) (q (ReplayFast.packedGroup 6 0x3ac48d821308d5049604e8965059204040118877130e19dc26483a1121631144a781c312da00ec0e6864d1235036623d834e813b03644c4809d12ee04940934129851e131a04ec02310ee04a416f82e301b2262408082b3130e122c1cb8041077a07541d0804518e61a142e4809d015a0e3c6588435011504a606c8989004621dc1598101130e0b041d0812712ee0e5c0ea823518e604f434282310059049e08089870a721a6c321867f0a4607444a740d98b0625dc06c83cf121625b40c5894e824b0e8406cc96d045a2612011c101130e122c0a3800705a2008c2f985eb0c6e18ac32c80951a4212a41bd89770a720dd4294898907862592011c94f02020a5c24e849b004604a40938cb30386349c1688147001e33dc0e78989121602c417c815f0f0d008e65981c3028e1274080894f19ee073c4c4890b004602c665f80b30bb1008e08080231a4e0b440a3800f052e127424d82f90f1204940af878c8047349c659825703860b4400381470202261c3f5848b035e079c4a78cf7039e06cc4c4890b01b219a425384a9049614dc29d85cb0bb214cc05889650742008a0d8c1791a4d040608088fb007225b2080c4f10a0a24f40808877098a05240c6c00d01f1040649e810112ca06344a784c5001a13c4282814310b60e5c2d48976831b0dec26284f10a0a06340a1893c831b04044b2894f098a003449e885b121602dc04781af04a6070c0e88cbf131104060808977031a0e84172418d89e2141416484c5001a06341bd8558831b04044bb893d09e214142628671129e073c0e8890b10a62622080c4f10a0a0b24262800d041e242c49e8143031a0edc15b837b0c5e2f9405b8101023d06362788505098a24f40a1800d041e242c1d083a3074a06341bd80b7188a023c0e1894f035e094a0c6c4f10a0a13140a182c9001a1fac0c682a110ba18a41178bcf0cba253c67181390952129c0d8825704961a3429e44b7896e261a1cbc90b072e25922d6c2cb0ced027e07683a7013d0d8611583608b0b11fc61b4583878601022a0c97d092624ba293c5830b0a13e2282c52708cf150401a864508ce00e42d644678a5a05a4233800d02f2167c28185f30bfe325428281648b1705a42c54505834e1412322c987091e25f22e7c31105550fae1f585ce847707f411d405d80ba3342320c2d1198d18ce1c98395093518c6245824087c3125424883e1090207ea17dc56f01a6307c17d853084730b5c11c461f8666011222fc86501fa117c161461d82be338a301c3eb0d1d13861288205196d033610980cc836f122c0db446983a211a21e4c1cf0c0506de1e4856f036e07a2043c499010e06e405e82ae897312fc27084b88c33275c0bc8ad48c2b10040224613879e16340d280b708be08da234c00508d1142603a8cec873323dc0b489ac85f7142417d429b87320a6a127c475049d09de003827682e70b6c0b943ab80760eaa146c00d0519078624881e08c1f0ce415f4023859a051c0118c84810700e401480350105180e0e98ad687d30fa40224601935e05a447d459386be164a2fdc45708b2132a2fac35509a5019e1f28066849f120405b82df07a503d612780f48bc3292c0e88a2e8b4305e4575421b84ca11fc10d421f843e1682134c45904d1025e13280968b9f10c422980448b8f1604206c40d008916d61778cc90d2a05542da45c388220c122e0c62b0c8e0eb20c9cd2d09a61a540328193037605c22dec4ed06f116d6043802e8b4f11d42d342ad865a0c940b682ad01320ac22d9c4ed0919096e28f825a8b4f0ccc696456d8282050c46d425b84b615b22d2c47509020f4a2cbc30b00890446182811105850fb627683ec86470e441914517864a32821edc1bf181e05ec1ed85168b0f1244008458186f20ddc2bdc3bd0abb0e2c022454389d2150a2acc6991915150e24a80108a7f122c1ba83bd06ee0984180840105aa0112272c4e50a8614cc1dd83cd008914a624583a985920ea46454477892211da27fc4ef002113ee24a8cb4890704f426d4363816e028a19ac2af04eb122c1ba4255866a09520b9c1e502e60afa0dec4e5091e150c031853106c609d40228043037a120a04dc5c5013506666a8819909a513d61e7822c89bf001c44244d98592335a251c1d5043112260a7812c890f1204616430185560c0415f43ed8786089e1bc821586ea0b0c6ad8455085e0fb402240f5844e069c07a86150429121624881f119921e1435983e5086e115c0f080448907150c27286030872145223fc27d051205fa23cc37b0be911de6498c9f05b205ca227c1b5001205a45f34021804204da226c1d11965080e2b78d511a5a137c673415d84060572156c2ad055e0d440b6442b887e022a213c2c1034a029405c82fe804716d4011441b94e200d448a4361816e009e016802706c20bd2078c0b706ee0dd4047808b0782091421a81c103fa03c2190c321011d105e0a181d11816104a1ffc2d107c50356245837901aa06921f1c1d10a510f4624583c70a650eae019896c87530e8467882a0872f0f14020438d872633fa1bfc37f148e0f145b6437f87860f1c51d4371872a33fa1a7cd070115019e1f5808a8043019c0104041891601041bc434789a60b0c2b48cca868b00ec07f433d88ba0cf401c8344866f0b6c15f427384e615ea194c38b06520ac2195c2810af5) (ReplayFast.packedGroup 6 0x31b4693410b82160afa18cc3c305c90c561e2821517a10c461e7858d0c2601d40d2430180ae04c2105c40304150b7e022825505be0afa17fc2db060108b6176822c85f315bc06283ef0575016621f805901d10bd60b4800909e50bae0e881cf148d0b8e22983e882170ec408540a5846e0292170cbd709f90b66598821315050b5e16f8044857714bc2af853485530c14193861e84970cdc0f2832d049504261c9827505560b6c084424b864a0aec0b682aa8213092c1c983bd078a0aac15882d50576122c2c08109008909d61c982750561061e125818683670e2c0f3804503660de2152c4010651092e1c382d704c20aa20c3c5170496079c1968186853f0b04134c26906b20a9416b840d06e50a4e1c983348523095c1c9843108aa30c2144c621168d09ce21b829084d310c421b837284af0e4c1b9425386b20bd2127c3e50ab9093612683bd0762086419282bb0af6079c18a424d877a0ec410c824b8a2e079c182423f83361dca08fc47108ea11cc22b8035023d042621a810884031254274820108660c8a11ac3110151087616a821d055108c616a821d055508be1208269195508b6174804484430b6427d41c183020702075c1d501d508761a88ca084330c342cb410787f2041a107c4ef080632c20e0c3c304d106ce22984570609061e194804482df10841be4125893213fa073c4ef008a012c1e08378819313b4008409b85b6036a00fc039065e039c0c0809b01260afc27a82c3079600d416281b3074202141af81870192127435984ab0962049c0928b5b051a05bc4c58221141e2b14471856b00f230041c086cd0b62198400f40c989c60cac69640ad8016001c434409b806a039c064809b16b60cbc11682bf03820c1204dc3f901920604073832f007200ec11683a1041e02b410c833714de0dbc4ee8a390c8603b404d421981ce00ec0c08365045a114c20e842f086a0cbc084420f807606041b280e708a6107421a8c2e82130244084808a83f3002c0038866819300ec0738a8301ce0604064800b121e02d44aa40c983020cbc064822d060a0fe41d08c0681930cbc18380c8830f12d40c34127825a090c093418181ce06040fc8bac840b2b9c5908a79028a2eaa0d9c0e7065e133c26581b304e507e6102832f05860afc1d881f903cd0816073832f060a0c1c15f82c51a16080e01a898a83f311d4073832f06be133c26582c3078609ca0f3c4090c2906060c081e705d60cbc15f822d0a7e070415841e781ce2d6a0e0c125013211642d3418181ce2eb20bfc1d51932337c292411f808a0c64229830481e719fc32e85390a4212942b484d50995039e19780f300720afc1828407081e08b41f3804506be132c26780e705aa0b742e181810076153c246803505be15a40bb83a1058a0fe40d7811f0cce05fc03681c115ce079c44e8003180d07060e081e7180e000c45f88a908c233a20f3c00b06d107065d581c1163e29dc31089f68383148434385a31a4e235a0bfca7f15e22cb45e086211415047e1978039057e0c14203840f045a0f9c022835f099615d4267817f051e00d423f82df05ba153c24685c305aa0e841fc81af038213c408f8b4b180e07360e68009000622520e6c927000a21c208fc28d180e16445f281cd12fa047c28541cd97422b9c27e850c81e700d407941358c4222b208fc41f023d04260ff813481e703cc08480e7065e00ec11681e705c20406215834e81e7042418380e7065e00ec01c82bf05860f2c1dc8205006a03cc1ac81e7013210fc21e82ff184204042aa821b09a5040604581ff057e0b0c1dc82ff058a15d40e68557091604040dd81270912010a080c1f902022a8a0fcc28d053d07362ba8c34822305042094109865e1acc01a82bf045a0f9c1ac82db03ce16240848045087e080c04580b707a90426238831881cf0cbc0e6827d051204440478091021208fc12680e703f20afc07983590aaa15cc0224205857e0b0c1e5829283f30cbc0848039060a103c15f859300890446144827d065e00e401a82bf03ce164c08841e7857e0a940f341cd839a0cbc15f81f90a2e0a9408841f9839a0cbc6808035045a0afc162803b069a0dec0f385c3060a0444217824f073e199c0fc828d054218b4146800083f322ec5698aa312b607d6002858a83cf0afc1ac843706310736197803b012200d40748d61087e0c12080c8bb16ae29a40808b06836717ec1164127986e05c40cf84ce824b0cbc64f411b89ce158c28a4101800a063a075c0ed02f2086206ac4ad07e5034654d8a59155a02d450f40cf94ea290458b80b516fd02763168d2080db006c4a7402d8d36165463940238742322a00dc01b004625b200cc67f0031009e05b8cd9005a0684036815b04fe07f406780888037009c04e86070c0a2f3c5f280d1003606d4006895b092225f449e861d02350346662809d804e2f8c00d4027896e04044c34023842600ec48d401b8a82143c49e896d0036262401c803b11f6246c310894e8037008c43b849d12da00e447d809d12ca0b2401382b70c72168c092897700360f1c64a890b039e253a013c12512ee027424e802310ee0e8400dc01b02020a5c245837906ea0e2401380d10a65009e059854d040a009a068c0d5050e07d40fc80d10111035624581dd0a9a087200dc48b06f20fe41ba801b07a2070c4a781a501aa))))) (q (q (q (ReplayFast.packedGroup 6 0x329c1278459048101c600086390b3e1a141d28221188e335c63483fd07f60b141ee8349191214dc108402b805603940388189010a04d408e4085801a0634042800d05590626038802b001a03942cf8001020617cc31c85b1031232ec0108600831300342cf85e90312222427e88668313003400086490b3e17cc15384eb06d232542b78c1f038614d468c8372810b235417a887480e300ac00680e500e202140c4818d855a221a0c4c0e5005601c4042811d8596003413b8cfd023a092a042c085183e00342cf82ad06790216042813582820632042c00d055a04d446c40718056021400680e5020616c400086490c72167c33d860b0be6008403884eb183e0dcc0c488b080e33084038424b873232ec4434021801a050421282cb004100ae00680e50056092c18482ad001a0cd40c7859f0bd217cc169834c8613092c015800d01ca0ab40068309066a05e431084db02862e921a6c9f709fa23da125c02b001a039412587b5183e0ab4006834d0b3e0cf21a6c9c3031e27ea19ec5f306e6063c590424b80560034072824b055a0c264e1814513f9092e00680e5055a00ac07282b302f200342cf80f90be604f464a81c30612092c2f043098bbe3264591424b988a0d8c1258282855b329c2c483a106f631a4313811d86360c1c2e1402b801a167c2f485ff0c1600ac156830902860472184c9c511f2037e10980df02d20bfe0d6813302c90bce4e2814514090ab6015800d000219242cf85ff0be60ab424f8c950286070c18480d307421a6c169c373183d0ab601582a7801a167c2ff85f3093e05e40a182a70c422c92153cb291306084c0b48164805700ac042cc21001a271c0c78a0a8057039400680010b3e17cc1598c2100e213ac24f813d005501c600680010c9201c40c783810cca2cba038cb2d0c422f02015cc1f0c5a1924006859f0be60a9c2b7837307023484313836d058a00ac18383f9010a0c1403884cc854f18b4324800d0b3e19ec15383811a42189c1b682c5060e0fe40158211060a14dc1ab84f9067a0e12153c5f306e50846108802a84970bcc240808300560fdc108c085098102ee1dc80bb0149039601a8211003e00e4072800d001200141538351049621e2153c01f069a12441568c9e81cb03941088039003e0da4108803901ca007c61082a71422063c4e442a7854e063c4a881f511650396108824b042200e42cf85f3003e0bfc072861919c62d3a072c0e5042200e42cf85ff0be600043168649003e0eb41be8a1102f2338c4c0816905a50df601c84e7091a0dcc08e81430a090dce0bc8ce308cd0bfe0728211000218b4324801f16aa308401c801f075a2844153cc21093a119c60f8bc70c422cca125c17305fe0a9c12543698b3e17a41b4814309fa03e447e43698ada03e4500434d801a0d321a8c619169e338c2f9859f069b00244ae411d801a167c2f4860102390c260bc82d302d225fa169c16504262c9a108c035042200244b24247836a16ea108c039048d04861088120848f091c4ef80f902862dc2123c03518421274072830909d632441238cbb16ee2cec16989648613091c01c8c2106122c340da8bd486130d3458742d38702195c324862d0cfa1a6c1b68d1b1a42149c1fe83fb06120f6442382d2869b2df431089e2866b2c7c4a582f513850b460a180f88383162465384ef082201dc1de81c081cb03945b7811f803e2e9a072c0e51842104427785e31922329c2c482d1003e047c03b81c1845e10e42ab81c10aa10b4624e803512ca0024233818f1619039607282d1003e2e9c01c801f0286104416e8ca7006a01dc1d083351426265c47e81d5001205a4312433783aa186a19ac2f5131a03ac48642d181ca2dbc01c803505a2278417a896685a3178c2c48ca707ca00d401c841102860cbc168833513ca23cc4e083c70012216c4c9433585ea01b2168c37b00da0bd40a189cf09fa05a42f2885d179e0b141688cf31106009c4c9432f854e0e2c15440e596e2007c01c8ba31402104416e8a4d194e03b403b83a1176e168425140b984620132025c4eb07260dd460a83bf0766100c025822d0b9d016624a80db073a0684158835905fa11ec05c842d069e039402c4221874a301a077c22101dd0b76277831481eb069c408880f01e90a4602282dd014d03161ba85070189076624a873e81ab2f3c5e9856f027204dc0e1817701a6140426940b1879e01f405880c503b20352122c5e91a2508561e7807d095a0312100c3c701a5056e2478c1e804f056c01341f782120f14148870e804f0d8c622845b004d072624884fe81df080407741bd82862462085c3c50429029e08582c08147028c68a80a683470e9462d4025837e036c0128c3c8343125405b839d05621a5c047824500b1058e16d81a080c71264345806282af0e941668c031909018e24c851908f2335a014cc4507420d8c01482c505e215ac272837b02c6110434b4029988a116c1dd80b700c6321c01481a302ae06f2037c1d10c76167c0d785f3088e310a029c1550d66014c25e81c900de02120adccd902b6321a0d0ccd9190e0cbc0adc1a103ee056a197cc4506c60f2c0134105879e32fc08283f70a650cae1d285ac865313b43514325988a069413681df0372015c0a840f1872603c2100c3c3077a0ec424a839104020874022421589d208546284095812a) (ReplayFast.packedGroup 6 0x34dc1a9835f08ea09c4268407f817e008c03f80eb02b6061610b819081d705e431085df148d02be10784ef017e061407580af044e0e841d883bd03020b7c52141858b36175427780bf00fe06141d081810c420dfa0d0c143029628fa0c8c18f0b9a29120c2c37903e20fe40668a3a81ff069407f8027078208b207fc2b3034a0d8c1b083a1004e070c2b240f58742069205cc39301710206246826109de020424640af89de2f441e280b7015e102c11b40af878a0692040c041077a0b7a03fc20f09de08ac01e80e705e2020466c405180d6008c07a8191031a0acc00280bf03ae01fc31082130afa070c0e780af00a2232a057ca4709d615bc60f81b303b214c42d2834b05c618c2028cc4503420d8c01e80511a6e116c07f828304fe13ac6488cb680ff001405f81830c42084c0f088cd0afa073c0e281cb038605e41598185000a02dc1b1807f1a6e1e4c3cc86e7063e306c2e880ae83c315f40e78a4283af008c58b41b3983e07640fd848707c1028e15980bf0366084c2be81c3039e28d405b8c4506c6028c5a183cd1a6e11242698355067d045e324860d0c862f3c67b811719d106f62b784eb03d2154c2198566836f25244b58971094224220c8c19101ea001400680bf004604fc5b381bd03ae307c46582db036e086c224856109c5075e0118b17038f18845c841bd817e2c0c45c81b30c2611b451a413f80460014006813e83670a24581419180462e320c6c00d168104fe5b388cb090a2d0207ac0f500d504a62cf8d1709b504661688b8481eb008c2cf860b0bfe03e458b804f042604540d540eb85a22d92042ccb900ef063c5cd406b804627b2015c94910e6050460f802a8093050c67b402b99ee25ca011c0350072008c015803b14b5008e024802301ea13bc208802b06f2088410981190c4215f416981cf078e24140058a1c8093012407a84ef082202140118049028a03d4277841100560de409489a7154e05e41e385df1439012607a8221004603d4208802b00920464075862100ee0b4a024c023042600ac07a841109de00042cf8103027e18b42ff85b9049e08440bc816506ee0dec1518307009201ac2e14181839e186a09fc02b054d008e07a8221004502161bc8377074202140c6402380562a5c015802300162492011c02b00462a8c094c2ad01e903ae32a8a9e804704a407a84ef08222f44011818100560de403b83a10422288c0758ac8825300ac54c40f58056008c55c4079800601e416681470b1d00ae01c80350076008c015812901e9047600480e481eb04fc07a8221133503d6277841102f203d4489837906ee04741d0824d07ca106c2e181b3063607840de8190831b10642e14129807600ac0118129001a0ab409fc91701ea267a094c00d016604fc0728128827f26740c089a2825324540c0891c804700d401d81290046296a094c0390251020e17780b7187e0c2c0414129807604a4011891a825300ec01189a101eb00242cf85ff0be605a40bc80f9192a059409f80f50a0503960b4859f02f217cc2ff813b02ca069c5ea40d994ce007c53540b394c2007c531402386ca00e401a802b135e04a401180e50566081401580bf042618842be81c3039e0364059889700060622059c02b157e13ac6488c1f0ade076427080b281b324cc512800311360d8c62280b708b60a0c0e380d8825300d4102802b0b3e17cc3058145135e081410981ad038600ac0118297093e04f456184eb19222afc60f81d9085202cc0d88896816715bc2758251196e02cc0944023806a00ac0f580228233269c00588ec80470814109802b01ca167c0a2860b035a070c0c680010c72046455180010c722afc55d802301a50466553811915790636109859f0c1606b40e180010c92051424e81d7031a2a9a0ebc49d1586307c2968abf03ae1a6a0f5c1eb15450b4e553800b126501ae18d806a854f2a7c015801f1549093e494801f1261092e0a38640842326a400f89b0840b00ac54e418d8852307a08cc4d915850396072802b003e2afa072caa9005700d4015404f84260bfa015c039005603940278119031a081447c81430422088447b421191de01b41088c1f12010816004859f001217a427e89c505e6063c0ec8a02831b274c47884fd00122f5a08cc04f005606341028179049625f40a18ce30bde17c42fe860902f203e408c894e849705a417a800902f2167c2ff816504262c7c110c41119e90816102894712b21884109841112be15f42de81cf078e241a0c6c04f005603940c68179044225f467185a300da04d460f89888233084c0b28119035508860bc800905ea05a42cf85ff02ca084c592421199ee168c09a418d831a08160bc800905ea05a42cf8b050bfe174a083c10706d904d6324863900e319946468cd6809f013c47d802b009e00240388491183e30844e38145031e285a038c8f1137e00240a2818f13b61ed44ec404f826a013c0388491183e05e411e8205042213bc61f8085199108164bd8621129501c60048491183e02fc27f8204809f04d42488c1f009e01c2108c86f0c4221ea038c94f0c422622027c0e502f208f409a800902d2167c07c85990bfe04f42db8165009e084c4588491183e01c45974135805604d40c6c9470c42257c0c4c06d183d04d60bc800902d2167c2ff816504262c1a08ec4ef010b0c2c21b84110646)) (q (ReplayFast.packedGroup 6 0xcc0b04017819a01fc1f6810d003e2e4c00f8b9119de0e8420a81d309de167c31f86850412005a066c07f003e033453a8a8d07da058e3108ab4819b01fc00f8a7500fe04341f680cd0b3e182c00f861b191e0e8402082270bc613a45ce40cd8b36175400f81d3019a063c1fc8c591735043600f800d000a2d2402588b881e318845b1407f81e22cd40b7816300fe288c1e28d5b0e1e0cb41818295071e043203fc16f02c603c401d803514ae2a1c4c7810b042600240b4807f179105be0b180f107da00ec5658b5f17962a1c0068165842618fa0b1cb9901e3058c1b28589072a03c20b1c4ef044e0fb40a0803d06e2083c20a83bd09de08ba0b0c51112ae0024550415f936a00444d5415b943e00445134141806a2e3209fc9d1001a26aa09cc2d5046904061e480ed0e9d021e08b80031225017e24c8d5700be0e4c00d8c7d010e0402097c1f911e2000c440405f8932017a094c8af00062532045c20d00bf0e4c6ab801b00be2f84043808a82430484460800b10f90486001800712c104662748395005d045e447800b10d5045608a88bf001621ea08ac003000e257a051c4ef0d46028a06ec0dd04d50446097827b026103160dc8c3a8147178c27783c3018a028a014ccc10051042616082bf0762095200dc1730726042400d8d55043a092414f40818bc633040208081009903fe0e9861a814713b405183748097083c02540f1803e0702073c56f033103966ad8426803711ec00d40e38016092a06fc387065d02ee23980ba8163085405840a389d60be204dc4eb05f502061c3857a804b00940bd4077861a0a9202cc28d0399013e0ca823a8023044c008402f892e0f6a015c3b100ed00861e282c1004207da014c5c7080a1602010c3c504d2042200dc0e309ed0046008803700460044014801b010200340048005009e13bc01082b3005600bc018890912ae0164078402b812600c40db854312ad00860068009004200c405c89628037020401180110052002407281d7005600c401b8a750036307c4b9819d0c0e32e2040c0e7028604a2015c0a300520044011802b0012001401880808057004401881d70146026c06f8023005607d446540df805200440118031001e0b84040409b814600a4008802316ca00c404d896a8147028c06f40eb89d6041206fc0df0022008c07380210286136c2cf815f048900ae00d859f0be600aa073c0df0052004401180e481bf0b8406f40e5806225aa06fc02900462e0a04dc1f511922e1416d860e810b307c5a34077877a0a42017c03110e500a60088037005e00a4011801100ee13bc2c38011005e00340048023004101de004804f806225a2017c02314ea0044018859f0bd217fc3058c21162e063c06f8970805300a40028009001a075c0118a75002200bc0c6821311961244664803106f609e460f8972805300a424881d7004629d43998c1f028a01da014c1d7004629d404d8213028a167c08185ff0c1606ac0d681c3171a02bc014808501aa04540274029919600a45a040af9976057c11e402986ca033c0148b908137075c0118a750022193c5c68b671842063c52285dd028a2e6a03fc1b5024100be017803112c500be23b80218062255a00ec03112910046011801114ea00cc00e802f0012008c47a401d805e008c0088a7500fe00740198009071a25a200ec02f03ae008c0088a7502f20084019800903120072010c07f004200bc011801114ea00cc00280090103258c439809b02c606da010c02f03ae008c040807f004207245bf40218922307c5c8811700421a4200ec0090fc61f7c00e8972814700340118b40803b045c0e883a5003a19941b78513011b0c7418f83dd02dd020609f802e80ff00bc004800d0046004453a803312ad01ae27f89f6805f008c4f6802f03ae008c008806b14e901c60e882330d2101ae07280f90b3e050c2f9869100d613ac648803312d501ae019897280cf1674348402f804600bc4f64051818e2652017c1d700462d042cf860b0bfe17cc2f48179093e04ec0178115034e0592017c16117f1009e275856f0b5606f2010cc0500e1004603580230022008400288ca80430044028802303ae009c0178103179e01fc0a081390386216c67b85b1000218e401084ef00ce0e4c08c8375074203546428b8880ff040c5e788c9119a050c2228bf119ee22340e1820111a100be0818bcf0b62000431c84ef0046161c0178141004233dc09c885b0386019e51a8b4304022d1a017c0231195009e0eb801100a2008c033807f02062f3c0a08cf709de008c01383150b7606d4017844506fe0b94142402f97120c645c34027804600bc01388530c66307a03fc4ef02062f3c46488c3088a0c54446406783ae00440288103179e008c033814119ee167c2f484ef00fe02340118c21030901fe277858716da2ce40ad8111036a2daa033c4ef0b361824461808d111a06040f683a105ca233a02dc56f0bea1122025c4ef010101266108b9a805f28ec2228b64804f2db40248b648023075c02884ef0046083c013800d001201fc15980a3072630540088587092a0dd420580f1036e08b402582ab0b9e0f5c1f580670642023c02d81fd005d01fe0eb805109de008c5b382130c4215f40e7837f044d009e0eb8051017e008c08180af00fe046401380eb03420352013c20f09de08ac07f802701ce) (ReplayFast.packedGroup 6 0x5c16d805515be016400b82db017e017c03e81e5057e0e8401e802b06f60dac32185c513da29040e784d680bf2b7c00b8b9300be01ce24c817280bf00440b1815e80ab183c5c6402b88ae0b6c11882ab06860c4c02a860304a9005e00b8b168033344462b863a802f00ac02c80bf002e006405a807f00e6017c0408c1f06222922040c05300b202045c886211972182c323869b07420d044f64081816a02fc5218b8501022e5a02fc02b002e006403f807300b22adc558805f183e182c55a86470b82188434d85f9027d01ce0498073183e065c5ce407380e6199c5c9407380b202d45228b95173607443108cb913e2181c19c867f068e05f40398cf903be0d8a049c093091901fe02c802b002e006405a80bf0022292403f8311173d01fe0088b990c4232e44fa86050afe00c45f28b8b09fa25d200cc02900222d0c5508c1f0cce014c5a38b45167e07443108cb913a2181c00c8340802f00ac02c80bf168202d403f8213091a289c04c838115ca2a34275805315c62b7429c801718ee06aa04cc0990919024e55b84e7156501fe02c807f0125026657284e715c1024e5c9848d09ce2e3a03fc00d0b82182c0ba402b95be0164015807f0ab60e0404985a880bf02fc00980d11972017a049cadf005601fc2ad84f1017e004c0058b93171a033c4b680b100622e44045c62113d9020619281d1074200b203fc011172500ae015845080bf0c4455a405980262dfa026c60d0cf1005e0d783008027005c1e28013066201340098017078a0d045cc404d85ba005a025c007022d005e1f6801680570044014c109169100860868b92803b00445574017803a00a40108b930026005c1a04021803a00a45cc84ef0026005c113401d8096007c0108b1d003e2c6c009808106820e8430782c5003e0ce4015804d162a2c0c58c801d01e6002c081404d8022007c3338a9a8057007c566402180960084015801f149100ae00980370042012c00f8b9f0056004c026804a80570084025801f15c900860258021005600dc009402b8056016400f8a4080b3004c00f8b91009b0d041d0801f067208a4026402b8026016401b802a80b3007c513402b8026007c571801f06820e8430782c506722b7400f8ae114ea03cc109860719d500860258013010213bc1a083bd0762183c19c866704160084022835f099e05dc1b8802b0062004402c85df144100ae0258013010213bc10580210672183c1a083bd076201141af84cb0ad20e8400f8a750426289c145802a809b073c1458c4f17dd012e0148b8c8057229456b8aed076a0dec2c48ae2805300e40094021844e0ef41d8801305ae029a00bc20f0055004e00b801f0052004c1e28ca71429004e01080170026012c0c38099061e017a025c029002e007c4e48029002e007c4dc8997002e007c4eb803511fa002c3274029802e00a402580218042005c01d807e8097012c010804d09da0c540668016809b01340108017003e2cd2026c04d002e0f1401080bf0446007c0c1804b06ca0acc109808b15f205e42be8795038602ac060879908960ebc30b86ab04b5022e00b8621021501360108017003e012c5198a550c4228aa025c3ed0042012c00b801f1795012e1598017003e0084025804d0116024c059814b14bd024e00580351241022e00b801f0116167c2f9816519362b42045c0ed01420acc00b801f0042012c026800b011600d44aa408b8126078c025822303a6028c0458225018203f407d879d0f4611cc13f851d05ca15243d040a3806a005a050c021002e007c049804b10ca0e84159804d03c600d40508a650126012c00b8035003e00840f182b3009a0e8443280a11242002c16c863e814303b4045800b01fe0cdc568408b8446089449a8758809b186404981e30306088c0268465018221943cc87910a3e1e52025c03b002d0086010804a809b060c30c851b1612040406c404b802e007c1b281c08043199c009401793da013400b802100962922026c04b07da2e7c0258b1d002e012c009849902e600840e9808b15c9012e00b81250025005e5c98013002e124c2f140178096005c05c404b802e004c5c680a31721006e0508236802f2e4c5c68adf0026199c16e801b002e28b45228a3f07fe012a020c007001621ca00dc013171a178c2778adf0226114400d804104c20e841de82df08fa100c026816b0aa215a40bc817e80372c5c4658007018d004e00d8013003e2822009c01b002627bc04089f481df0a5c22885e28133061c126851705b60af402082af065a09ca00dc0130052006c04c80b987da2e7a04cc0b90025006e009801b005309340c382c105860cb404c401b81de056c0098021047200a4245801a82b703bc5cc838d002503be53a851b0026056c58e822304260084077845f14922e7411c847701da151c5c585390edd056e00980811719043600f8bbe8217007c57d4109803e2d7a066c01f14ad01fe00f8a86802701fc009801f162d004e03f8013003e27b2009c07f003e004c0668a1f003e0b7455b40cd80fe004c084801f002e2b9452480cd078a06d41f68b9f082e11a45c581f111a5042600f82dd02b5033600f8a4902162e72025c01f05ba012c4464017803e28d416e8b488027033403f801f002e2adc00f8aa109de105467f801306f62ad408680010c7e18b410482a10aae0b1421c8108821b))) (q (q (ReplayFast.packedGroup 6 0x325a041c18b178229441c0806511c20b2c0038277060e0302032c06502aa00d407b407780e60064249807717221464026863919ae0a6402a4077818a124c2b7802700fe0094224805b09a6137419f804708ae098c069407380e600e40274073892600440278c1f16b200ec4ea862114d1013e0088b40804f15bc27587e7004e04c2012c0c50926099407f804f012e04b200cc025003200e45b44019804a124c01e8073003200e45c0401980722e5400c8b9680e7004401c8b42807b124c60f402589262e3460f803b14122ef43108a7c80330e0428c401180ee004400c822101dd006600c804300ed006601e80190156009400c8b0c807b2c5c00cc03d019212640418035003e01cc5de81d1130a006446e4083810e074403b803d0106023424c8139024608345c684c3058d023604381d1007a005c0418499011a232c22685f30b3e000c4b6408d919200644b5408781922e42041c477007b0324012803d007200ec5bc89df0c4229ca03ec1d1003100f65b38025804a00e401e8b1680d7000c063403d80ee00f4021c023003900f601e8039004900f6064803c804b009401d8043162d018e04685f28087009401d808700ee004401e805e804b010c0128035162d010e03b801100be00940418043006a02a2021c035038e29d201ecb7f00c62e42012c077007a004402f8043004a03a405280db0121010e03580770086004402f849901fa307c059807d093202cc05e88ad00f2252a05ec499017a04d42d181b1116101ae03b803d0022017c043806b012202960748475066615cc0c9406b80ee004402f804301fa021c079806b0202221c05289fc820301dc008805f00c62832035c01100be12640358063140903ce03b801100be021c0798a8100c629e2079c0770022017c021808701e618844708079131103ce5d980630c4229da074c4990201036e2758471081e15c412040c9982201da03ec9c3139621fc03e89cc817b254c03c88b481672c7c59481290195029607689fa8087021c02180770022017c02e849914ea02940e380a993d2018c4f940a5962622ac4a481071635021e03b80838022304402f407f84fa06ec07f404380ee004402f808301e6103c238807f00ba12641598043026234ec0438c13047e0bdc2aa845d0609010e03b801100be020c162807f018a126460f80f308e615242078471035e06ec02182810aee05c4698812d0412099c09e80a50c6a18e430485a3026e06ac0bc89c6814b0adc15a83a10636118a048cba7177a018c595408782220242041c07f018a126460f80f308e61524207805d0152020c2078471008615dc698821b09720ccc26940438086053c096819f0975020e13e81bb0486056407f85550ae612e203fc4e701b618440bd4077810e020c6ab8077061e2e4a03bc0870106355c1c9867306b201dc0418499010e355c06483930ce60d6403f8039021101fe04180870726355c3398359014a01de5c9839300ee00ec1a780e9016601fc05e40a5810e020c24c83930ce6355c1ac80c9014a04261c98013021a042a052c0870106126402e83930ce6355c052810919a617ec5df410b852609d41ac810a81d30a1c1a780e903fe0242086cc4d062e11ec21f869707ad042e13a8d5904ad02ce1c9801301660a4c15782ab09160fac60a410987260424149825705da079a084c2e906160aaa07dc35d19b1021e043808381062e4c5628039141e2ed417a8202810703ec17780db17261d340418ac517862cc44c58a53039e113a07dc49117262b1407d839d17ee262c0fa88e281f72b145e18b31048e238a043c08702122e4c010849916f62efc5d68b3114a62ed401a8063074e262c5e28c81005603ec05288e2810f2e4c084802116f62eb401c8499177e2cc45078bb5006a018c4c58bc500f203ec04388e2821304245c980f309322efc5988a53006a0ccc063898b024e000c0aa88e282132e4c01c808301e612645df8a0f006a238c19981791316049c001848281e703cc054868105ce05b2083c00301950066001801881fb303c0bd80fd03360572080c0a501520ac41cd822c814b0c34185822d04dd021e05b803b014a0e841dd82191901017661f806500ba16d2025c087052e012a07fc0c5021d03f60df8c3c818b054c06240d78cae035a050c1d1033a136430386430c6a02845f4409f8bda1a42046c3a70c6e172432383df0706027c1b5808d06dd03ee2bc85a681e70c2c186816d053a0112076c2cd07c5037e0098b66817315bc27780b906ed035e3168639075103462a5811a819b00d403640a18d06082405040cb800204d2060c00119fa192408340b984be10e431840938b12024c65340b387ea0bf2058cb170157007c59540a78bc6104406f85888147052464e80ca81430e942df4099828e03e2040c0b7078e02040d28409046d024e1d0837b17b902061e385bc8057000c015407f995e035c1738077008a079c1e0825680bf017c557407d828e055a02fca9100b3008c562402b859a19b200bcb17005601cc02c801714ea00ac56f8b41006e017c5c883ab001601f403f8c1f13e901fe00080f90c9218b409e8c1f075a05ec5ce407d892e002c0638a41172602c45c6405f806e00cc0e8805f0756002c00c405f80da002c02ac06713d900ae557801714ea2b7c019802b002200dc4fa402b802204744ba4017962e) (ReplayFast.packedGroup 6 0x71c039805a804f005c27781130a560064036401b8bc6005a00cc00b01ad005e00c80171641006600c80170161006600c801700722c5a00cc019002e006c24b8493162e2c9458689c7165a0b240bc83810cee132404a83a1074a28c44588b2f034a311406d826d0689006e00c801700362c9458689c7059205e460f8b2f074a19dc63f8513165a0dec0ea84e7004e28c200dc019002e2c5c58689c71842307c0bc8b2d165e0e041958207116201945184019802e00445834017802e006408f8b7e802f006400b801b005a062c00f8a4e805b005c00c801b0072004401d801f0566186451b81cf17de084c06c40178032006c0168011002e00445a08a41016a00cc53a4017802e2d04020802f006200dc53a80b5028a291a018c04900ce0142017cb41002e00bc01b80ce805f01042c885af183e2e0c03689ed01c6232a016c02d006a00b4029804f007a0bac06288cb000e167c31d85f3035e30ec1f8813d01c233dc53a80b5148d00b62498011005a00e460f8053003e00bc0c580ad0b3e17cc52a8691132d00be029861916ba074409d8bcf117a30044ae402d80a600440168041007a0bac2cf863b0be606bc31e8c3a805b014c51a895700d622e200dc0190022006c0188033006a29d400b802d005e011c024862109be0512024cb8911a227cc0038098808f13ac2c683cf020a03940ed8508805f005c4e882130c4215f45a381c301d500b60188035002e00cc53a8011092600b401e808b11a2001c3118048805b27443108084803700b400c8011008e00bc01c801f0076015400d8311017601c40d7898d03a233a43038bcf192a23f200dc03b003e00e4008801b009601d44c64055803200b4023802f0076007c01c80110016015418880bb00e206bc0df807d00ce33a4302865b1402320c508407d8016167c30581ab04262a1202ac00b005e00ec00f80390022006c02a807580ce05144d14055801616442d788e51426038c5db402f802e01040088055006e29d4017858d079e01d40724055802e01042cf85f300aa01f44f58885089a27ca03ec69101f22e240a388d080ab13ac08281c3170632cc4654047805a00640088055008e255a02ac019002200e400f803b00aa0c4405d8071035e2d740e88ce90c0e2f3c64a89d680e302dc02b808f011210ec6304055802200e400f86190076006c025859f0be604ec0e88b5113b606c445f404b80960454310812e803700ec01c84eb079e065c06d810500360392023c017167e22e40a3800301f2167c4e885f3089a2d0c2ee8b46805b00640298493002200b4023896d183e00e400f803b1842015402581150c4207e2023c4930016011c60f8039003e308402ac623178e019c5084047801600f4023803700aa2e42023c00b14ea00be0a28b90805b00f4016895712be00e401d88f10c42244a016c053092600b401d88b900fa2d1a016c053005a29d4536804b0072019c4cd402d80a600b401c801f0c32084c5f781d116b900b645c8b4700060512013c1bf19b600ba012c0070bed006600c802d09ce125c607817b037e066c0128b670e7e0a6c01a8171050e0342012c02d02f604f40df849709ce006400880470e7e00940388b7f175633dc2f886091972009a038c4e701422e4401a803913122834026c00b01f100965d080251765011e24b873f16b22d2c012c497004900b600c8011009a011c5b38b7916de074459d818b16e22ddc51e83ff005a23141d08086808f00640268071010602345d58039008d02360c5808d03a20e9404882c9033a144c30381ee81232ec401c869b013e27fa046ca5117822ecc1c082c918fe0ed41d088e1010f0694622803501b9020e5bf8b9103a20e945c1802d171d01c6026801900222d045ac8b4b169a2d5c1d2807100722752026c04d010600e45b34083809a006401c8b7f0062004401c8b4117062e3c4b6807f85920e04005865704b9013600c804d16ce2dbc01a8b75183e00440368b7116762ddc4ef800b070205e42cf80950c1623140438082809b0064026814100e600d402d407388fe06f4019821a80b715bc275805b09a6121c19f84570575013660f801902260044039807f011a01e4036800b0ade13ac2cf81030be6182c02680d480f301b421489d500f222ea046c56f01b613ac043844900b6134c04184c318660c6c303815105022f4c65b8345057203d40ee40878ade13ac0bb847f186e06f40a8820918de32da041c56f09d6112402d84c3186605440a68cb7194a04aa03fcb55174e261400586570c5a175c2578bae80ef002c2cf407382262d045bf806d00160004316855b095e2e0a026c13d009a04ec0e1809b196e04ac147828702e1013609e81770266112402d81a90986318a012c1d10a320e94026837b0d0e179a00ccc21003200e4012401980322dbc012801900222cec0c5807313be28f40338065000e2312039c0190926307c5bc402596ce006600c802500722dfa012c0190926009460f8bab008f27e43108027807629e2012cb7f003301dc01c801900ee01cc2498025172207441d2804d0c721a1c66b81a30a460b1429b84bf02aa232a012c0c5092613ac2b7802700fe009422484d309ba0c6c19d804704c6034c29883a10a8a12cc2588c6907a6001c64388ca80ef01cc00c80770926307c04181d1074a013410686390d0e00d415c85250b0a)) (q (ReplayFast.packedGroup 5 0x195c32480b70112023c1bd8d050bb619941fc81e915e5006651480b5159d005e01a893d00160964567400995de00545698acf00722bd43998af1114600245798017183d002657a873315e2002400bc499152206d428180cc8013007c56c803500f6032c49e830d0616002400c805f055e05b402e8016802b2bbc00a8ae715a6029c57a401595de006c5738af50bc600d4036800b0b12329c1d0837b002a1414574849300be063c567401b803e2b6200cc2ef045a005e2b985a68027228c5798ae9127a0e94015400780422dea000c01b0062009c01a80170002004c4c540018002001c01c8017007602040198a0e8027002c0638a52800f001c00b801900262e4a00cc017141d004e01284930916000400b8011006a004c5ad898b00ee17cc00c88c703622dca00cc98b00322ed2012c025002e004458580250002004c00b8011005a04642d98b63167a23045b080ed16a500b60128001002e00445a48329007629bc07889dc804b00c4000802f023200b400b8037004a281c50c888b0b660ffc50d402582f2188401e80250b6623a201ec5b3177100de53d8a89112216cc1ff8a8a805f00b4000801700220ca401b802f007a1884507403d806a2e7a01bc121006626940a28a1a80672a0c3108bc4805f00d453a402d8076009a014c01116b5000600080171759001e01c80268003009c00b8011000200bc5858c0f037e00cc0168017002200e40148007167900ce00b8011161600d46078167002e004401c8961107e210c4ee8069118100be0178031802e2cc2017c00102f604f40df8c0f004e005c0c5802f005a00e401a890f009a2662017c001004e00d401c817b027a125c00b8011024203e439f806f143500b601d80568003005c008800116b5001e51c81cf108620fc4ee8063147211bc4ee4001802e00045988027002e062c52980270072005c01a8065176a00845e1898b00fe2dea000c027002e000459a8b37116e007c01a8007162200b44aa4001802e00445e1803502420e0401c818b0b52238c00089e7120600b61658657013900061c0800100ce189c324862d0cfa1a6c1b68d210a4e0f642218423059e0b2c426821e804f005c5c9401b80222d6c00bc113002e004c277820f004e104401c803b0b12329c62c83890036124c3188459008a00b45ba82a9064e0d6c267847f0436030a016c02d194e0e842c4838906f600d4208820f00da002c00a8627175e0c1c154402d841e16241c48ca7082231643188459008a00e401a801300222d5405c82a900f20f5c12980fa804f009c06f8016804f2c5c027801b004e07cc00d804f002e125c2498b8d004e004c030803314ea) (q (ReplayFast.packedGroup 3 0xc005866d19fa00e41d083a506362bcc07380d2800b00340088af5000a00fc0018009000e003c1108ae7002a2bcc0098491019500562758c1f1922126457480a300bd00160048005015e00540064005802e0032001c00d001200140018017802a0006006800100b1005601a893c801700345df800b15dd001e006800700162bbc006801f000e002c56c400d95be2e4c000801c801700040114009801200040218009166200045628b93005200340058039141d002e07c806702862f142cf8bb50bd2182c3da83671785002656f800900762972004caef002a00244518af5002e06bc00c801f15b202fc01a893d0016) (ReplayFast.packedGroup 1 0x2400180af0001000e00280030012001c0068af515a60b2c005809315cd002e003800915ea00340028ad30596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18939 : (runProg 6 (evenMask 217) (s18939,get4 s18939 0) p18939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h69 h73 h74 h83 h85 h89 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s18939 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z6150 u54 54) u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1452 96),(R Z7159 u55 55),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2326,Z3536⟩,⟨⟨Z392,Z6738,Z392,Z392⟩,⟨(R u96 Z1645 96),(R (R Z7481 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2481 112),Z3854⟩,⟨⟨Z777,Z6899,Z777,Z777⟩,⟨(R u69 Z1901 69),(R (R Z7632 u61 61) u83 83),(R u69 Z1901 69),(R u69 Z1901 69)⟩,Z2983,Z5068⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z7024,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2144,(R (R Z7799 u37 37) u55 55),Z2144,Z2144⟩,(R u48 (R u32 Z3274 32) 48),Z5304⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z6406 u83 83) u89 89),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1516 u85 85),(R (R Z7315 u54 54) u118 118),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2349 48),Z3618⟩,⟨⟨Z544,(R Z6811 u83 83),Z544,Z544⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7523 u37 37),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2646,Z3879⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6945 u61 61),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z2001 u37 37) u55 55),(R (R (R Z7713 u54 54) u89 89) u118 118),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,(R (R Z3020 u51 51) u57 57),Z5133⟩,⟨⟨(R u96 Z1244 96),(R (R Z7077 u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R (R Z7818 u54 54) u118 118),Z2189,Z2189⟩,Z3327,Z5660⟩⟩,⟨⟨⟨Z258,(R Z6566 u61 61),Z258,Z258⟩,⟨(R u96 Z1549 96),(R (R (R Z7372 u37 37) u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2390 112),Z3697⟩,⟨⟨Z621,(R Z6847 u61 61),Z621,Z621⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7558 u54 54) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2679 u115 115),Z4773⟩,⟨⟨Z992,(R Z6968 u83 83),Z992,Z992⟩,⟨Z2026,(R (R (R Z7743 u37 37) u54 54) u118 118),Z2026,Z2026⟩,Z3078,Z5197⟩,⟨⟨(R Z1355 u89 89),(R Z7119 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2228,(R (R Z7846 u54 54) u118 118),Z2228,Z2228⟩,Z3397,Z5974⟩⟩,⟨⟨⟨Z300,(R (R Z6684 u54 54) u118 118),Z300,Z300⟩,⟨(R u32 Z1582 32),(R Z7435 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2437 112),Z3763⟩,⟨⟨(R u74 Z702 74),(R (R Z6876 u54 54) u118 118),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1852,(R (R Z7609 u37 37) u83 83),Z1852,Z1852⟩,(R Z2890 u118 118),Z4931⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R Z7000 u61 61),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u112 Z2074 112),(R Z7767 u61 61),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3184 u54 54),Z5258⟩,⟨⟨(R Z1409 u89 89),(R Z7141 u55 55),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2260 48),Z3465,(R Z6070 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6274 u54 54) u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1466,(R (R (R Z7163 u54 54) u55 55) u118 118),Z1466,Z1466⟩,Z2332,Z3559⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6742,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1649 96),(R Z7487 u61 61),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2487 112),Z3858⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6924 u37 37),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1937,(R (R Z7693 u55 55) u89 89),Z1937,Z1937⟩,Z2987,Z5072⟩,⟨⟨(R u32 Z1209 32),(R (R Z7029 u54 54) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u74 Z2166 74),(R Z7806 u37 37),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u112 (R u96 Z3300 96) 112),Z5342⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6434 u55 55) u83 83),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1521 32),(R (R (R Z7327 u54 54) u83 83) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2361 48),Z3633⟩,⟨⟨(R Z563 u67 67),(R Z6829 u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1759 u97 97),(R (R Z7534 u54 54) u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R Z2652 u50 50) u51 51),Z3884⟩,⟨⟨Z927,Z6950,Z927,Z927⟩,⟨Z2009,(R Z7721 u89 89),Z2009,Z2009⟩,Z3032,Z5142⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7086,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2205,(R (R Z7824 u54 54) u118 118),Z2205,Z2205⟩,Z3337,Z5720⟩⟩,⟨⟨⟨Z263,(R (R Z6584 u54 54) u118 118),Z263,Z263⟩,⟨(R u96 Z1559 96),(R (R Z7376 u37 37) u61 61),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2405 48),Z3706⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6857 u37 37),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1821,(R Z7562 u55 55),Z1821,Z1821⟩,Z2833,Z4779⟩,⟨⟨Z1005,(R (R Z6984 u37 37) u89 89),Z1005,Z1005⟩,⟨(R u48 Z2035 48),(R (R Z7747 u37 37) u61 61),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3101,Z5213⟩,⟨⟨Z1370,(R (R Z7124 u55 55) u89 89),Z1370,Z1370⟩,⟨Z2232,(R (R Z7850 u55 55) u61 61),Z2232,Z2232⟩,Z3428,Z6018⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z6715,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1602 96),(R (R Z7448 u54 54) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2461 48),Z3799⟩,⟨⟨Z721,(R Z6883 u61 61),Z721,Z721⟩,⟨Z1857,(R (R (R Z7618 u54 54) u83 83) u118 118),Z1857,Z1857⟩,(R u113 Z2927 113),Z5007⟩,⟨⟨(R u21 Z1101 21),(R Z7009 u37 37),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7772 u37 37) u55 55),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3211,Z5262⟩,⟨⟨(R u32 Z1419 32),(R Z7145 u37 37),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2274 112),Z3495,Z6078⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z6307 u89 89),Z152,Z152⟩,⟨(R u21 Z1480 21),(R Z7167 u55 55),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2338,Z3566⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6792 u61 61),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1653 96),(R (R (R Z7496 u54 54) u83 83) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2551 113),Z3863⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6932,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1963,(R (R Z7704 u61 61) u89 89),Z1963,Z1963⟩,Z2991,Z5097⟩,⟨⟨(R u32 Z1221 32),Z7034,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,(R (R (R Z7810 u37 37) u54 54) u118 118),Z2170,Z2170⟩,Z3317,Z5521⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z6498 u89 89),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1531 32),(R (R (R Z7348 u54 54) u89 89) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2376 112),Z3644⟩,⟨⟨(R Z588 u10 10),(R (R (R Z6834 u54 54) u89 89) u118 118),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7542 u37 37) u55 55),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2671,Z4739⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6955 u55 55),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z2016,(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),Z2016,Z2016⟩,(R Z3047 u115 115),Z5146⟩,⟨⟨Z1309,(R Z7091 u55 55),Z1309,Z1309⟩,⟨Z2217,(R (R Z7834 u54 54) u118 118),Z2217,Z2217⟩,Z3352,Z5744⟩⟩,⟨⟨⟨(R u69 Z275 69),(R (R (R Z6610 u37 37) u54 54) u118 118),(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1574 32),(R (R Z7390 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2411 48),Z3722⟩,⟨⟨(R u69 Z653 69),(R Z6861 u37 37),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1834,(R (R (R Z7584 u55 55) u83 83) u89 89),Z1834,Z1834⟩,(R Z2837 u117 117),Z4854⟩,⟨⟨Z1029,(R (R Z6988 u55 55) u89 89),Z1029,Z1029⟩,⟨(R u112 Z2058 112),Z7757,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3152 u117 117),Z5224⟩,⟨⟨Z1375,(R Z7129 u37 37),Z1375,Z1375⟩,Z2236,Z3439,Z6042⟩⟩,⟨⟨⟨Z336,Z6721,Z336,Z336⟩,⟨(R u96 Z1606 96),(R Z7453 u37 37),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2472 112),Z3829⟩,⟨⟨Z737,Z6891,Z737,Z737⟩,⟨Z1863,(R (R (R Z7624 u54 54) u83 83) u118 118),Z1863,Z1863⟩,Z2946,Z5060⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7013 u37 37),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2110,(R (R Z7782 u54 54) u118 118),Z2110,Z2110⟩,Z3249,Z5266⟩,⟨⟨(R u32 Z1431 32),(R Z7149 u37 37),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2281 112),Z3503,Z6094⟩⟩⟩,⟨⟨⟨⟨Z156,(R Z6358 u89 89),Z156,Z156⟩,⟨Z1508,(R Z7171 u61 61),Z1508,Z1508⟩,Z2342,Z3614⟩,⟨⟨Z531,Z6803,Z531,Z531⟩,⟨Z1727,(R Z7513 u89 89),Z1727,Z1727⟩,(R u113 Z2558 113),Z3874⟩,⟨⟨Z900,Z6940,Z900,Z900⟩,⟨(R Z1976 u118 118),(R (R Z7709 u37 37) u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2997,Z5116⟩,⟨⟨(R u96 Z1236 96),(R Z7067 u61 61),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2178 74),(R (R (R Z7814 u37 37) u55 55) u61 61),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3321,Z5541⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1535 32),(R Z7361 u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2386 112),Z3651⟩,⟨⟨(R u74 Z595 74),(R Z6840 u37 37),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7547 u54 54) u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2675 u115 115),Z4757⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6963 u37 37) u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2022,(R Z7733 u37 37),Z2022,Z2022⟩,Z3054,Z5183⟩,⟨⟨(R u74 Z1347 74),(R (R Z7103 u55 55) u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2224,(R Z7842 u61 61),Z2224,Z2224⟩,Z3384,Z5883⟩⟩,⟨⟨⟨(R u69 Z282 69),Z6646,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1578 32),(R Z7403 u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2433 112),Z3759⟩,⟨⟨Z671,Z6867,Z671,Z671⟩,⟨Z1847,(R (R (R Z7600 u54 54) u83 83) u118 118),Z1847,Z1847⟩,(R Z2865 u55 55),Z4915⟩,⟨⟨(R Z1036 u83 83),Z6994,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u112 Z2067 112),(R (R Z7761 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3157 u117 117),Z5247⟩,⟨⟨Z1396,Z7134,Z1396,Z1396⟩,(R u48 Z2247 48),Z3452,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z354,(R Z6727 u55 55),Z354,Z354⟩,⟨(R u32 Z1629 32),(R (R Z7469 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2476 112),Z3842⟩,⟨⟨Z749,Z6895,Z749,Z749⟩,⟨Z1867,(R (R Z7628 u55 55) u83 83),Z1867,Z1867⟩,(R (R Z2967 u50 50) u57 57),Z5064⟩,⟨⟨(R u21 Z1160 21),Z7019,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7789 u54 54) u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3254,Z5287⟩,⟨⟨(R u96 Z1445 96),(R (R Z7153 u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2295,Z3512,Z6130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6154 u55 55),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1456 96),Z7160,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2327,Z3542⟩,⟨⟨Z401,Z6739,Z401,Z401⟩,⟨(R u96 Z1646 96),(R (R (R Z7482 u54 54) u61 61) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2482 112),Z3855⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6900 u61 61),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u69 Z1912 69),(R (R Z7689 u37 37) u89 89),(R u69 Z1912 69),(R u69 Z1912 69)⟩,Z2984,Z5069⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z7025,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2159 u10 10),(R (R (R Z7803 u37 37) u54 54) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u48 (R u32 Z3280 32) 48),Z5305⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6410 u83 83),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7316 u55 55),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u48 Z2350 48),Z3619⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z6813 u54 54) u83 83) u118 118),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7526 u54 54) u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2648,Z3880⟩,⟨⟨Z920,(R Z6946 u83 83),Z920,Z920⟩,⟨(R Z2002 u55 55),(R Z7716 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R (R Z3023 u51 51) u57 57),Z5138⟩,⟨⟨(R u96 Z1245 96),(R Z7078 u55 55),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2191,(R Z7819 u55 55),Z2191,Z2191⟩,Z3328,Z5662⟩⟩,⟨⟨⟨Z260,(R Z6567 u61 61),Z260,Z260⟩,⟨(R u96 Z1556 96),(R (R Z7373 u37 37) u55 55),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2402 48),Z3699⟩,⟨⟨Z622,(R Z6848 u37 37),Z622,Z622⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7559 u54 54) u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2821,Z4774⟩,⟨⟨Z993,(R Z6969 u83 83),Z993,Z993⟩,⟨Z2027,(R (R Z7744 u37 37) u55 55),Z2027,Z2027⟩,Z3080,Z5203⟩,⟨⟨Z1360,(R Z7121 u89 89),Z1360,Z1360⟩,⟨Z2229,(R (R (R Z7847 u54 54) u61 61) u118 118),Z2229,Z2229⟩,Z3399,(R Z5986 u89 89)⟩⟩,⟨⟨⟨Z308,(R (R (R Z6686 u54 54) u61 61) u118 118),Z308,Z308⟩,⟨(R u96 Z1599 96),(R (R Z7440 u55 55) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2453,Z3764⟩,⟨⟨(R u74 Z704 74),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1853,(R (R Z7610 u37 37) u83 83),Z1853,Z1853⟩,(R Z2892 u118 118),Z4932⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R Z7001 u37 37),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R u112 Z2076 112),(R Z7768 u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3191,Z5259⟩,⟨⟨(R (R Z1410 u83 83) u89 89),Z7142,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2261 48),Z3488,(R Z6071 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6290 u61 61),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1471 21),(R (R Z7164 u54 54) u118 118),(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2333,Z3560⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6747 u61 61),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1650 96),(R Z7488 u61 61),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2508 113),Z3859⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6927 u54 54) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1951,(R (R Z7696 u61 61) u89 89),Z1951,Z1951⟩,Z2988,Z5077⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7030 u54 54) u61 61) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2167,(R (R Z7807 u37 37) u61 61),Z2167,Z2167⟩,(R u112 (R u96 Z3306 96) 112),Z5368⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6442 u83 83),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1522 32),(R (R Z7328 u55 55) u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2363 48),Z3639⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6831 u37 37) u89 89),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7538 u61 61),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2666,Z3885⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z6951 u37 37),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2010,(R (R (R (R Z7723 u54 54) u55 55) u89 89) u118 118),Z2010,Z2010⟩,Z3035,Z5143⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7087 u37 37),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2209,(R (R Z7825 u54 54) u118 118),Z2209,Z2209⟩,Z3339,Z5727⟩⟩,⟨⟨⟨Z265,Z6594,Z265,Z265⟩,⟨(R u96 Z1560 96),Z7381,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2407 48),Z3708⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z6858 u37 37) u54 54) u118 118),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1822,(R (R Z7563 u55 55) u61 61),Z1822,Z1822⟩,(R (R Z2834 u115 115) u117 117),Z4787⟩,⟨⟨Z1015,(R Z6985 u89 89),Z1015,Z1015⟩,⟨(R u48 Z2039 48),(R (R Z7749 u54 54) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3103,Z5216⟩,⟨⟨Z1371,(R Z7125 u89 89),Z1371,Z1371⟩,⟨Z2233,(R (R Z7851 u55 55) u61 61),Z2233,Z2233⟩,Z3434,Z6022⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6716,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1603 96),(R Z7449 u55 55),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2466 48),Z3800⟩,⟨⟨Z724,Z6886,Z724,Z724⟩,⟨Z1858,(R (R Z7619 u55 55) u83 83),Z1858,Z1858⟩,(R u113 Z2930 113),Z5057⟩,⟨⟨(R Z1142 u85 85),(R Z7010 u37 37),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7773 u37 37),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3235 u55 55) u61 61),Z5263⟩,⟨⟨(R u32 Z1424 32),(R Z7146 u37 37),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2275 112),Z3498,(R (R Z6081 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z153,Z6310,Z153,Z153⟩,⟨(R u21 Z1483 21),(R Z7168 u55 55),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2339,Z3572⟩,⟨⟨Z512,(R Z6793 u83 83),Z512,Z512⟩,⟨(R u96 Z1655 96),(R (R Z7497 u55 55) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2552 113),Z3864⟩,⟨⟨Z883,Z6936,Z883,Z883⟩,⟨Z1968,(R (R Z7705 u37 37) u89 89),Z1968,Z1968⟩,Z2993,Z5100⟩,⟨⟨(R u96 Z1229 96),Z7059,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2171 74),(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3318,Z5534⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z6502 u37 37) u89 89),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1532 32),(R (R Z7352 u61 61) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2377 112),Z3645⟩,⟨⟨Z590,(R (R Z6835 u55 55) u89 89),Z590,Z590⟩,⟨Z1765,(R Z7543 u37 37),Z1765,Z1765⟩,Z2672,Z4745⟩,⟨⟨Z941,Z6957,Z941,Z941⟩,⟨Z2017,(R (R Z7727 u55 55) u89 89),Z2017,Z2017⟩,(R Z3049 u115 115),Z5147⟩,⟨⟨Z1314,(R Z7098 u83 83),Z1314,Z1314⟩,⟨Z2218,(R (R Z7835 u54 54) u118 118),Z2218,Z2218⟩,Z3357,Z5745⟩⟩,⟨⟨⟨(R u69 Z276 69),(R (R (R Z6612 u37 37) u54 54) u118 118),(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1575 32),(R (R (R Z7391 u54 54) u61 61) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2428 112),Z3735⟩,⟨⟨(R u69 Z658 69),(R (R Z6862 u37 37) u61 61),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1843,(R (R (R Z7592 u54 54) u83 83) u118 118),Z1843,Z1843⟩,(R (R Z2839 u115 115) u117 117),Z4904⟩,⟨⟨Z1030,(R Z6990 u89 89),Z1030,Z1030⟩,⟨(R u112 Z2061 112),(R Z7758 u61 61),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3153 u117 117),Z5230⟩,⟨⟨Z1376,Z7131,Z1376,Z1376⟩,Z2237,Z3445,Z6046⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z6723 u37 37),(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R u96 Z1607 96),(R (R Z7456 u54 54) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2473 112),Z3830⟩,⟨⟨Z738,Z6892,Z738,Z738⟩,⟨Z1864,(R (R (R Z7625 u54 54) u83 83) u118 118),Z1864,Z1864⟩,Z2958,Z5061⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7014 u37 37),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7786 u61 61),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3251,Z5267⟩,⟨⟨(R u32 Z1432 32),(R Z7150 u37 37),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2285 112),Z3505,Z6110⟩⟩⟩,⟨⟨⟨⟨Z158,Z6366,Z158,Z158⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7172 u61 61),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2343,Z3615⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6804,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1730,(R (R Z7514 u37 37) u89 89),Z1730,Z1730⟩,(R Z2574 u118 118),Z3875⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6941 u54 54) u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1977,(R (R Z7710 u37 37) u89 89),Z1977,Z1977⟩,Z2999,Z5122⟩,⟨⟨(R u96 Z1238 96),Z7072,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2180 74),(R Z7815 u37 37),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3323,Z5603⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z6526 u89 89),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z1546 96),(R Z7362 u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2387 112),Z3656⟩,⟨⟨Z600,(R (R Z6843 u54 54) u118 118),Z600,Z600⟩,⟨Z1796,(R (R Z7552 u54 54) u118 118),Z1796,Z1796⟩,(R Z2676 u115 115),Z4763⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6965 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2023,(R (R Z7736 u54 54) u118 118),Z2023,Z2023⟩,Z3066,Z5184⟩,⟨⟨(R u74 Z1350 74),(R Z7104 u83 83),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2225,(R (R (R Z7843 u54 54) u55 55) u118 118),Z2225,Z2225⟩,Z3385,(R Z5951 u61 61)⟩⟩,⟨⟨⟨Z288,(R (R (R Z6676 u54 54) u55 55) u118 118),Z288,Z288⟩,⟨(R u32 Z1579 32),(R (R Z7406 u54 54) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2434 112),Z3760⟩,⟨⟨Z679,(R Z6870 u55 55),Z679,Z679⟩,⟨Z1848,(R Z7603 u83 83),Z1848,Z1848⟩,(R Z2866 u54 54),Z4916⟩,⟨⟨(R Z1037 u83 83),(R (R Z6996 u54 54) u118 118),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u112 Z2070 112),(R (R (R Z7762 u54 54) u61 61) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3158,Z5249⟩,⟨⟨Z1405,Z7135,Z1405,Z1405⟩,(R u48 Z2249 48),Z3454,Z6062⟩⟩,⟨⟨⟨Z377,Z6729,Z377,Z377⟩,⟨(R u32 Z1642 32),(R Z7478 u61 61),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2477 112),Z3848⟩,⟨⟨Z771,(R (R Z6896 u54 54) u118 118),Z771,Z771⟩,⟨Z1868,(R (R (R Z7629 u55 55) u61 61) u83 83),Z1868,Z1868⟩,(R (R Z2970 u50 50) u57 57),Z5065⟩,⟨⟨(R Z1173 u55 55),Z7020,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2136,(R (R (R Z7790 u54 54) u61 61) u118 118),Z2136,Z2136⟩,Z3260,Z5293⟩,⟨⟨(R u96 Z1446 96),Z7155,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2302,Z3514,Z6134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z6162,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1457 96),Z7161,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2328,Z3553⟩,⟨⟨Z403,(R Z6740 u37 37),Z403,Z403⟩,⟨(R u96 Z1647 96),(R Z7484 u55 55),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2483 112),Z3856⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6918,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7691 u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2985,Z5070⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R (R Z7027 u54 54) u55 55) u118 118),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2162 u10 10),(R (R Z7804 u37 37) u55 55),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u48 (R u32 Z3283 32) 48),Z5306⟩⟩,⟨⟨⟨Z187,(R Z6414 u83 83),Z187,Z187⟩,⟨(R (R Z1518 u85 85) u89 89),Z7318,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u48 Z2351 48),Z3620⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6816 u83 83),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1749,(R Z7527 u55 55),Z1749,Z1749⟩,(R (R Z2649 u50 50) u51 51),Z3881⟩,⟨⟨Z922,(R Z6948 u89 89),Z922,Z922⟩,⟨Z2004,(R (R (R Z7718 u54 54) u89 89) u118 118),Z2004,Z2004⟩,(R (R Z3025 u51 51) u57 57),Z5140⟩,⟨⟨(R u96 Z1247 96),(R Z7081 u61 61),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,Z7821,Z2203,Z2203⟩,Z3333,Z5663⟩⟩,⟨⟨⟨Z261,Z6574,Z261,Z261⟩,⟨(R u96 Z1557 96),(R Z7374 u37 37),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2403 48),Z3703⟩,⟨⟨Z628,(R (R Z6851 u54 54) u118 118),Z628,Z628⟩,⟨Z1818,(R (R (R Z7560 u54 54) u61 61) u118 118),Z1818,Z1818⟩,Z2822,Z4775⟩,⟨⟨Z995,(R (R Z6970 u61 61) u83 83),Z995,Z995⟩,⟨Z2028,(R Z7745 u37 37),Z2028,Z2028⟩,Z3086,Z5208⟩,⟨⟨Z1362,(R Z7122 u89 89),Z1362,Z1362⟩,⟨Z2230,(R (R (R Z7848 u54 54) u61 61) u118 118),Z2230,Z2230⟩,Z3424,Z6002⟩⟩,⟨⟨⟨Z309,(R (R (R Z6688 u54 54) u61 61) u118 118),Z309,Z309⟩,⟨(R u96 Z1600 96),(R (R Z7443 u61 61) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2457 48),Z3793⟩,⟨⟨(R u74 Z714 74),(R Z6879 u55 55),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1854,(R (R (R Z7611 u37 37) u61 61) u83 83),Z1854,Z1854⟩,(R u113 Z2921 113),Z4940⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z7004 u54 54) u118 118),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2083,(R Z7770 u37 37),Z2083,Z2083⟩,(R Z3208 u118 118),Z5260⟩,⟨⟨(R (R Z1412 u83 83) u89 89),Z7143,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u112 Z2269 112),Z3489,Z6074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6294,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1472,(R (R Z7165 u54 54) u118 118),Z1472,Z1472⟩,Z2334,Z3561⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6771 u37 37),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1651 96),(R (R Z7493 u37 37) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3860⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6928 u55 55),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1955,(R (R (R Z7700 u54 54) u89 89) u118 118),Z1955,Z1955⟩,Z2989,Z5083⟩,⟨⟨(R u32 Z1215 32),(R Z7032 u55 55),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2168,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),Z2168,Z2168⟩,(R u112 (R u96 Z3309 96) 112),Z5433⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6446 u61 61) u83 83),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1523 32),(R (R Z7345 u37 37) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2364 48),Z3641⟩,⟨⟨Z565,(R Z6832 u89 89),Z565,Z565⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7539 u37 37),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2668,Z3886⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6952,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z2014,(R (R (R Z7724 u54 54) u89 89) u118 118),Z2014,Z2014⟩,Z3037,Z5144⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7088,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2214,(R (R (R Z7826 u54 54) u61 61) u118 118),Z2214,Z2214⟩,Z3341,Z5733⟩⟩,⟨⟨⟨Z267,(R Z6597 u61 61),Z267,Z267⟩,⟨(R u96 Z1561 96),(R Z7384 u55 55),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2409 48),Z3715⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6859 u37 37) u55 55),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1828,(R (R (R Z7580 u37 37) u83 83) u89 89),Z1828,Z1828⟩,(R (R Z2835 u115 115) u117 117),Z4810⟩,⟨⟨Z1027,(R Z6986 u89 89),Z1027,Z1027⟩,⟨(R u48 Z2048 48),(R (R Z7754 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3104,Z5217⟩,⟨⟨Z1372,(R Z7126 u89 89),Z1372,Z1372⟩,Z2234,Z3436,(R Z6026 u61 61)⟩⟩,⟨⟨⟨(R u69 Z328 69),Z6717,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u96 Z1604 96),Z7451,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2467 48),Z3823⟩,⟨⟨Z735,Z6887,Z735,Z735⟩,⟨Z1859,(R Z7621 u83 83),Z1859,Z1859⟩,(R u113 Z2933 113),Z5058⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R (R Z7011 u37 37) u54 54) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7774 u37 37),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3236 u55 55),Z5264⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7147 u37 37) u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2279 112),Z3500,(R (R Z6082 u54 54) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z154,(R (R Z6330 u54 54) u118 118),Z154,Z154⟩,⟨(R Z1489 u61 61),(R (R Z7169 u55 55) u61 61),(R Z1489 u61 61),(R Z1489 u61 61)⟩,Z2340,Z3591⟩,⟨⟨Z518,Z6796,Z518,Z518⟩,⟨(R u96 Z1658 96),(R Z7499 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨Z894,Z6937,Z894,Z894⟩,⟨(R Z1971 u118 118),(R (R Z7706 u37 37) u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2994,Z5104⟩,⟨⟨(R u96 Z1232 96),(R Z7060 u37 37),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2172 74),(R (R Z7812 u37 37) u55 55),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3319,Z5536⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z6506 u89 89),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1533 32),(R Z7354 u37 37),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2378 112),Z3647⟩,⟨⟨(R Z591 u10 10),(R Z6837 u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7544 u37 37),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2673,Z4751⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6960 u83 83) u89 89),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2020,(R (R (R Z7729 u55 55) u61 61) u89 89),Z2020,Z2020⟩,(R Z3051 u115 115),Z5160⟩,⟨⟨Z1316,(R (R Z7099 u37 37) u83 83),Z1316,Z1316⟩,⟨Z2219,(R (R (R Z7836 u54 54) u61 61) u118 118),Z2219,Z2219⟩,Z3359,Z5746⟩⟩,⟨⟨⟨(R u69 Z277 69),(R (R Z6634 u54 54) u118 118),(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u32 Z1576 32),(R Z7393 u55 55),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2429 112),Z3756⟩,⟨⟨(R u69 Z659 69),Z6863,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1845,(R (R Z7593 u55 55) u83 83),Z1845,Z1845⟩,Z2840,Z4909⟩,⟨⟨Z1031,(R (R Z6991 u61 61) u89 89),Z1031,Z1031⟩,⟨(R u112 Z2064 112),(R (R (R Z7759 u54 54) u55 55) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3155 u117 117),Z5236⟩,⟨⟨Z1380,(R (R Z7132 u54 54) u118 118),Z1380,Z1380⟩,Z2238,Z3446,Z6048⟩⟩,⟨⟨⟨(R u69 Z341 69),Z6724,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1608 96),(R (R (R Z7463 u37 37) u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2474 112),Z3831⟩,⟨⟨Z740,(R Z6893 u37 37),Z740,Z740⟩,⟨Z1865,(R (R (R (R Z7626 u54 54) u61 61) u83 83) u118 118),Z1865,Z1865⟩,Z2962,Z5062⟩,⟨⟨(R Z1147 u118 118),(R (R Z7015 u37 37) u61 61),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7787 u54 54) u55 55) u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3252,Z5272⟩,⟨⟨(R u96 Z1440 96),(R (R Z7151 u37 37) u61 61),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2286 112),Z3506,Z6114⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6370 u37 37),Z159,Z159⟩,⟨(R (R Z1514 u85 85) u89 89),Z7310,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2344,Z3616⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6808 u83 83),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1734 u33 33),(R (R (R Z7517 u54 54) u89 89) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2628,Z3877⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6942 u55 55),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1984,(R (R (R Z7711 u37 37) u61 61) u89 89),Z1984,Z1984⟩,Z3005,Z5127⟩,⟨⟨(R u96 Z1241 96),Z7073,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2182 74),(R (R Z7816 u37 37) u61 61),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3325,Z5657⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),(R Z6538 u37 37),(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u96 Z1547 96),(R (R Z7365 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2388 112),Z3680⟩,⟨⟨Z616,(R Z6844 u55 55),Z616,Z616⟩,⟨(R (R Z1812 u97 97) u115 115),Z7555,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2677 u115 115),Z4769⟩,⟨⟨Z989,(R (R (R Z6966 u54 54) u83 83) u118 118),Z989,Z989⟩,⟨Z2024,(R Z7740 u61 61),Z2024,Z2024⟩,Z3075,Z5185⟩,⟨⟨(R u74 Z1352 74),(R Z7105 u83 83),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2226,(R (R (R Z7844 u54 54) u55 55) u118 118),Z2226,Z2226⟩,Z3394,Z5954⟩⟩,⟨⟨⟨Z289,(R (R Z6680 u54 54) u118 118),Z289,Z289⟩,⟨(R u32 Z1580 32),(R (R (R Z7418 u54 54) u83 83) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2435 112),Z3761⟩,⟨⟨Z680,(R (R (R Z6874 u54 54) u55 55) u118 118),Z680,Z680⟩,⟨Z1850,(R (R Z7606 u37 37) u83 83),Z1850,Z1850⟩,Z2873,Z4926⟩,⟨⟨(R Z1040 u83 83),(R Z6997 u55 55),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u112 Z2071 112),(R Z7764 u55 55),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3180 u54 54) u61 61),Z5252⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7136 u61 61),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u48 Z2253 48),Z3456,Z6066⟩⟩,⟨⟨⟨Z378,(R Z6730 u61 61),Z378,Z378⟩,⟨(R u96 Z1643 96),(R (R (R Z7479 u54 54) u55 55) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2478 112),Z3849⟩,⟨⟨Z772,(R Z6897 u55 55),Z772,Z772⟩,⟨Z1869,(R Z7630 u83 83),Z1869,Z1869⟩,Z2978,Z5066⟩,⟨⟨Z1194,(R (R Z7022 u54 54) u118 118),Z1194,Z1194⟩,⟨Z2138,Z7794,Z2138,Z2138⟩,Z3261,Z5298⟩,⟨⟨(R u96 Z1450 96),Z7156,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2308,Z3521,Z6142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z6254,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1458 96),(R Z7162 u61 61),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2329,Z3555⟩,⟨⟨(R u74 Z501 74),Z6741,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1648 96),(R (R Z7485 u55 55) u61 61),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2485 112),Z3857⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6922,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,(R (R (R Z7692 u54 54) u89 89) u118 118),Z1924,Z1924⟩,Z2986,Z5071⟩,⟨⟨(R u32 Z1206 32),(R (R Z7028 u54 54) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2164,(R Z7805 u37 37),Z2164,Z2164⟩,(R u48 (R u32 Z3284 32) 48),Z5317⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6422 u83 83),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1520 32),(R (R Z7324 u37 37) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2352 48),Z3632⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6817 u61 61) u83 83),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1755,Z7529,Z1755,Z1755⟩,(R (R Z2651 u50 50) u51 51),Z3882⟩,⟨⟨Z924,Z6949,Z924,Z924⟩,⟨Z2006,(R (R Z7719 u55 55) u89 89),Z2006,Z2006⟩,Z3031,Z5141⟩,⟨⟨Z1255,Z7085,Z1255,Z1255⟩,⟨Z2204,(R (R (R Z7823 u54 54) u55 55) u118 118),Z2204,Z2204⟩,Z3335,Z5712⟩⟩,⟨⟨⟨Z262,(R (R Z6581 u54 54) u118 118),Z262,Z262⟩,⟨(R u96 Z1558 96),(R Z7375 u37 37),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2404 48),Z3704⟩,⟨⟨Z634,(R Z6855 u61 61),Z634,Z634⟩,⟨Z1820,(R Z7561 u55 55),Z1820,Z1820⟩,Z2823,Z4778⟩,⟨⟨Z999,(R Z6982 u89 89),Z999,Z999⟩,⟨Z2029,(R Z7746 u37 37),Z2029,Z2029⟩,Z3099,Z5211⟩,⟨⟨Z1363,(R (R (R Z7123 u54 54) u89 89) u118 118),Z1363,Z1363⟩,⟨Z2231,(R Z7849 u55 55),Z2231,Z2231⟩,Z3427,Z6006⟩⟩,⟨⟨⟨Z310,Z6713,Z310,Z310⟩,⟨(R u96 Z1601 96),Z7444,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2458 48),Z3794⟩,⟨⟨(R u74 Z716 74),(R Z6882 u61 61),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1856,(R (R (R Z7613 u54 54) u83 83) u118 118),Z1856,Z1856⟩,(R u113 Z2924 113),Z4968⟩,⟨⟨Z1095,(R Z7005 u55 55),Z1095,Z1095⟩,⟨Z2084,(R (R (R Z7771 u37 37) u54 54) u118 118),Z2084,Z2084⟩,(R Z3210 u118 118),Z5261⟩,⟨⟨(R u32 Z1414 32),(R Z7144 u61 61),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2273 112),Z3493,Z6076⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6305 u89 89),Z141,Z141⟩,⟨Z1478,(R (R (R Z7166 u54 54) u61 61) u118 118),Z1478,Z1478⟩,Z2335,Z3564⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6783,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1652 96),(R Z7495 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6931 u61 61),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1957,(R Z7702 u89 89),Z1957,Z1957⟩,Z2990,Z5091⟩,⟨⟨(R u32 Z1218 32),(R (R Z7033 u55 55) u61 61),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2169 74),(R (R (R Z7809 u37 37) u54 54) u118 118),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u112 (R u96 Z3310 96) 112),Z5459⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6494 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1530 32),(R Z7346 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2375 112),Z3642⟩,⟨⟨(R Z586 u10 10),(R Z6833 u89 89),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z7541 u37 37) u54 54) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2670,Z4734⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6954 u54 54) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z2015,(R (R (R Z7725 u54 54) u89 89) u118 118),Z2015,Z2015⟩,(R Z3046 u115 115),Z5145⟩,⟨⟨Z1307,(R (R Z7090 u54 54) u118 118),Z1307,Z1307⟩,⟨Z2215,(R (R (R Z7833 u54 54) u55 55) u118 118),Z2215,Z2215⟩,Z3351,Z5743⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6606 u37 37),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1573 32),(R (R (R Z7388 u54 54) u55 55) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2410 48),Z3716⟩,⟨⟨(R u69 Z646 69),(R Z6860 u37 37),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1831,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z1831,Z1831⟩,(R (R Z2836 u115 115) u117 117),Z4843⟩,⟨⟨Z1028,(R (R (R Z6987 u54 54) u89 89) u118 118),Z1028,Z1028⟩,⟨(R u48 Z2050 48),(R Z7755 u55 55),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3143,Z5223⟩,⟨⟨Z1374,Z7128,Z1374,Z1374⟩,Z2235,Z3437,Z6030⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z6720 u89 89),(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1605 96),(R Z7452 u61 61),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2471 48),Z3827⟩,⟨⟨Z736,(R Z6890 u89 89),Z736,Z736⟩,⟨Z1860,(R (R (R (R Z7623 u54 54) u55 55) u83 83) u118 118),Z1860,Z1860⟩,(R u113 Z2936 113),Z5059⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z7012 u37 37) u55 55),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7777 u54 54) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3248,Z5265⟩,⟨⟨(R u32 Z1430 32),(R (R Z7148 u37 37) u55 55),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2280 112),Z3501,(R Z6086 u55 55)⟩⟩⟩,⟨⟨⟨⟨Z155,(R Z6334 u55 55),Z155,Z155⟩,⟨Z1502,Z7170,Z1502,Z1502⟩,Z2341,Z3613⟩,⟨⟨Z519,(R (R Z6801 u54 54) u118 118),Z519,Z519⟩,⟨Z1712,(R Z7512 u89 89),Z1712,Z1712⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨Z897,Z6939,Z897,Z897⟩,⟨(R Z1974 u118 118),(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2996,Z5110⟩,⟨⟨(R u96 Z1235 96),(R Z7064 u55 55),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2177 74),(R (R Z7813 u37 37) u55 55),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3320,Z5537⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z6510 u89 89),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1534 32),(R Z7358 u55 55),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2385 112),Z3649⟩,⟨⟨(R u74 Z593 74),(R (R Z6838 u61 61) u89 89),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7545 u37 37) u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2674,Z4756⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6962 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2021,(R (R Z7731 u61 61) u89 89),Z2021,Z2021⟩,Z3052,Z5167⟩,⟨⟨(R Z1333 u10 10),(R Z7101 u83 83),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2223,(R Z7838 u55 55),Z2223,Z2223⟩,Z3375,Z5860⟩⟩,⟨⟨⟨(R u69 Z281 69),(R (R Z6636 u54 54) u118 118),(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1577 32),(R (R Z7394 u55 55) u61 61),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2432 112),Z3758⟩,⟨⟨(R Z667 u73 73),(R (R Z6864 u54 54) u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1846,(R Z7595 u83 83),Z1846,Z1846⟩,(R (R Z2864 u54 54) u55 55),Z4910⟩,⟨⟨Z1035,(R Z6993 u37 37),Z1035,Z1035⟩,⟨(R u112 Z2065 112),(R (R Z7760 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3156 u117 117),Z5242⟩,⟨⟨Z1383,(R Z7133 u55 55),Z1383,Z1383⟩,Z2240,Z3447,(R Z6050 u83 83)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6726 u54 54) u118 118),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1628 32),Z7468,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2475 112),Z3832⟩,⟨⟨Z747,Z6894,Z747,Z747⟩,⟨Z1866,(R (R Z7627 u55 55) u83 83),Z1866,Z1866⟩,Z2965,Z5063⟩,⟨⟨Z1148,(R (R Z7017 u54 54) u118 118),Z1148,Z1148⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7788 u54 54) u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3253,Z5280⟩,⟨⟨(R u96 Z1444 96),Z7152,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2287 112),Z3509,(R Z6126 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z6374,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1515 u89 89),(R Z7312 u37 37),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2345,Z3617⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6810 u37 37) u83 83),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7522,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2645,Z3878⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6943,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1995,(R Z7712 u89 89),Z1995,Z1995⟩,Z3018,Z5132⟩,⟨⟨(R u96 Z1242 96),Z7075,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2183,(R (R Z7817 u37 37) u61 61),Z2183,Z2183⟩,Z3326,Z5658⟩⟩,⟨⟨⟨Z247,(R Z6565 u61 61),Z247,Z247⟩,⟨(R u96 Z1548 96),(R Z7371 u37 37),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2389 112),Z3688⟩,⟨⟨Z618,Z6846,Z618,Z618⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7557 u54 54) u55 55) u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2678 u115 115),Z4770⟩,⟨⟨Z990,(R (R Z6967 u55 55) u83 83),Z990,Z990⟩,⟨Z2025,(R Z7742 u37 37),Z2025,Z2025⟩,Z3077,Z5186⟩,⟨⟨(R u74 Z1353 74),(R Z7118 u89 89),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2227,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),Z2227,Z2227⟩,Z3395,Z5958⟩⟩,⟨⟨⟨Z293,(R (R Z6682 u54 54) u118 118),Z293,Z293⟩,⟨(R u32 Z1581 32),(R (R Z7422 u61 61) u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2436 112),Z3762⟩,⟨⟨(R Z697 u10 10),(R (R Z6875 u54 54) u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1851,(R (R (R (R Z7607 u37 37) u54 54) u83 83) u118 118),Z1851,Z1851⟩,Z2876,Z4927⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z6999,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u112 Z2073 112),(R (R Z7765 u55 55) u61 61),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3182 u54 54) u61 61),Z5253⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7140 u54 54) u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2255 48),Z3460,(R Z6069 u37 37)⟩⟩,⟨⟨⟨Z379,(R Z6737 u89 89),Z379,Z379⟩,⟨(R u96 Z1644 96),(R (R Z7480 u54 54) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2480 112),Z3852⟩,⟨⟨Z774,Z6898,Z774,Z774⟩,⟨Z1870,(R (R Z7631 u61 61) u83 83),Z1870,Z1870⟩,Z2979,Z5067⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7023 u55 55),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2141,(R (R (R Z7798 u37 37) u54 54) u118 118),Z2141,Z2141⟩,Z3262,Z5303⟩,⟨⟨(R u96 Z1451 96),(R (R Z7158 u54 54) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2319 u37 37) u61 61),Z3524,Z6146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18939 ok18939)
