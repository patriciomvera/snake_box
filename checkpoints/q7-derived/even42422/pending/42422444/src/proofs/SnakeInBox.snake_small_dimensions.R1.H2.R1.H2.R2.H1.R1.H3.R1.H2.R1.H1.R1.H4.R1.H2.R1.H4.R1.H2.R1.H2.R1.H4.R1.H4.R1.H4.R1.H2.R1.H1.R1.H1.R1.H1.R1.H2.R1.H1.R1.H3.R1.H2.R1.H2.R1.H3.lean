import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s30403 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3260741) (lf 286731) (lf 286731)) (node (lf 1026919682362613892) (lf 7379481341585722294300) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 9224119709167897591816) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9224263839749136498724) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1417357) (lf 7379517376979811090472) (lf 1417357) (lf 1417357)) (node (lf 122609439662223) (lf 1098956382188765198) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200477232) (lf 9076843027138708570180) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 46731190542357) (lf 954876383787122766) (lf 46731190542357) (lf 46731190542357)) (node (lf 855785096552431766) (lf 88520215658510) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748167) (lf 1125984577425457172) (lf 119311441748167) (lf 119311441748167)) (lf 136905641238745)) (node (node (lf 837756402579759250) (lf 7526974227183351070744) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564855) (lf 13154394180) (lf 1564855) (lf 1564855)) (node (lf 6241820749) (lf 7748524306153106620438) (lf 6241820749) (lf 6241820749)) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 9297996768450533867548) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125705) (lf 6124958620587021942796) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 8560172046994641551398) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 107212047671312) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 9150539922645040398388) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 9224065669270903930894) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 118207768879251) (lf 7526956208386795044880) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 90170758299668) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 1107976775717404692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105067229403)) (node (node (lf 121506572230797) (lf 9297870665461944008728) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 945864778902454305) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 91269800181786) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424537))) (node (node (node (lf 1188989886728962057) (lf 3473761) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128105521160359) (lf 7527046288075924013086) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181393997) (lf 9224065668171392303116) (lf 7181393997) (lf 7181393997)) (node (lf 132506789159081) (lf 9076897053841562697766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 981891931351760920) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 10805583892) (lf 11879702673) (lf 11879702673)) (node (lf 8929188018558074372242) (lf 108861181181966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 134705544077493)) (node (node (lf 31337759301641) (lf 6715326490739862650896) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 738678859641421846) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1099005860212703252) (lf 14564368585) (lf 14564368585)) (lf 1139548161054572732)) (node (node (lf 87421577519247) (lf 7379535382582227583000) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857270853) (lf 6051171642093026263048) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 7748515301152875118618) (lf 778333) (lf 778333)) (lf 3195173))) (node (node (node (lf 7379454317793767399558) (lf 3441009) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12483674284) (lf 7600896314765679738910) (lf 12483674284) (lf 12483674284)) (node (lf 12249052440094493409292) (lf 9224119711366920847372) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980222125) (lf 135254024044626) (lf 16980222125) (lf 16980222125))) (node (node (lf 82209907429036952849055752) (lf 963877533244899358) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103366442524836) (lf 1044923633363648520) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704738771141) (lf 9076842997451894620174) (lf 134704738771141) (lf 134704738771141)) (lf 16712130775)) (node (node (lf 50029859676187) (lf 7896026197850478526480) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 747687708901818404) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 7305658333195195957270) (lf 138003542139091) (lf 138003542139091)) (lf 3252619)) (node (node (lf 1319071) (lf 7526983236581629083676) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 84671522357256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810641) (lf 107763145932836) (lf 1810641) (lf 1810641)) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1324083581899038754) (lf 9150395794262824747036) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 57730333745223) (lf 127552476479496) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876165) (lf 9224317882944665042980) (lf 1876165) (lf 1876165))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992653) (lf 7822320299542938452008) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 6124994650483552600078) (lf 5436465229) (lf 5436465229)) (node (lf 1974481) (lf 9076743949046417866822) (lf 1974481) (lf 1974481))) (node (node (lf 1243039678521868309) (lf 981901280086278228) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9076653869361651826838) (lf 738678859104550926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 891802890870751252) (lf 135804250415255) (lf 135804250415255)) (lf 1121531563521802424)) (node (node (lf 981886983952621714) (lf 9150287705672744402968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516157) (lf 15570575464) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 9076743922658138800150) (lf 6241755165) (lf 6241755165)) (lf 3457297))) (node (node (node (lf 10134610055) (lf 3359055) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 8043708243428550230044) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906181) (lf 747674506507747340) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 7748524314949199642662) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 878288798419763216) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226791) (lf 8043744286519220420662) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 7748371179367729233934) (lf 16174948497) (lf 16174948497)) (lf 68727329169461)) (node (node (lf 100615985488019) (lf 8043465042451602014224) (lf 100615985488019) (lf 100615985488019)) (node (lf 9150418326558640242840) (lf 107762944606228) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 14093533204) (lf 1777753) (lf 1777753)) (lf 16846119099)) (node (node (lf 8117414157133615939724) (lf 7895963151853741735960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 1098987168514752545) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 8560036932408750424090) (lf 6376054863) (lf 6376054863)) (lf 3244315))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160357) (lf 8043564129339985739806) (lf 128105521160357) (lf 128105521160357)) (node (lf 6107553803) (lf 7305649320498383061004) (lf 6107553803) (lf 6107553803)) (node (lf 8855486620552901755048) (lf 115461874925636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783713206245908614) (lf 878304192388087836) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879653521) (lf 725157614459142152) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 135249460641806) (lf 64327135158341) (lf 64327135158341)) (lf 9150688575524852891828)) (node (node (lf 84628054252200188107194376) (lf 7600770206279531741200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 891795194289332246) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1126035154961088532) (lf 14564270233) (lf 14564270233)) (lf 2023647)) (node (node (lf 105014031999119) (lf 7896107267041817853976) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 8559928836122088685576) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 9224263834251578359834) (lf 761937) (lf 761937)) (lf 3162407))) (node (node (node (lf 106507) (lf 3539313) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 9150422816960100646942) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 127552744914956) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554572898476) (lf 137454523727976) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 114908697059465) (lf 954870334929666092) (lf 114908697059465) (lf 114908697059465)) (node (lf 134153036538020) (lf 88520081440780) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269854716114) (lf 738672804676943892) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16577650871)) (node (node (lf 50031738707979) (lf 7822320286348798918672) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 945846092506480676) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 9076545764274534137878) (lf 122610245066907) (lf 122610245066907)) (lf 3326211)) (node (node (lf 303139) (lf 8043492070646436053020) (lf 303139) (lf 303139)) (node (lf 179225630408775) (lf 6125057697579801018376) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 134151425392676) (lf 1712289) (lf 1712289)) (lf 3359023)))) (node (node (node (node (lf 106662426886276) (lf 3342663) (lf 106662426886276) (lf 106662426886276)) (node (lf 127005875314855) (lf 8043600157037493141532) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 7748515291257270468616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 108862791794726) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3309947) (lf 95118293049477) (lf 95118293049477)) (node (lf 1360121175547961358) (lf 7600878309163263246382) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436448785) (lf 6051225688587089690638) (lf 5436448785) (lf 5436448785)) (node (lf 16175145137) (lf 9003056058540317540434) (lf 16175145137) (lf 16175145137))) (node (node (lf 30238650343447) (lf 1135024766928781398) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 891801246435426318) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 1107975676205760532) (lf 118211661586583) (lf 118211661586583)) (lf 68727732002907)) (node (node (lf 51129237069845) (lf 6641539518842936737816) (lf 51129237069845) (lf 51129237069845)) (node (lf 499761) (lf 891820483057057825) (lf 499761) (lf 499761)) (node (lf 16980353243) (lf 90170288537626) (lf 16980353243) (lf 16980353243)) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3277139) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 8855419025868775440412) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7969930299079227113608) (lf 6051207673089068548108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 9224263840848648126502) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863536651) (lf 702645107102547992) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719377) (lf 7896134307331279798330) (lf 3288719377) (lf 3288719377)) (node (lf 185823237144659) (lf 91268994875406) (lf 185823237144659) (lf 185823237144659)) (lf 139104933028083)) (node (node (lf 6715326495144419672198) (lf 5829873768000938803216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107355) (lf 115459526115348) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 16778215444) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 34636696870935) (lf 6715425574329711493144) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 1098993766457311314) (lf 1515681) (lf 1515681)) (node (lf 1827035) (lf 107762474844186) (lf 1827035) (lf 1827035)) (lf 3375389))) (node (node (node (lf 92919001391241) (lf 3309923) (lf 92919001391241) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 7822230222052832739358) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290627594) (lf 9224110704167666089996) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1007723) (lf 137452107808836) (lf 1007723) (lf 1007723))) (node (node (lf 927837191354310790) (lf 954870333855924252) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 738678858701897736) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 9076680867865308987406) (lf 64327672045589) (lf 64327672045589)) (lf 205616728432726)) (node (node (lf 828750302635278472) (lf 9150296708473952649232) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094009373) (lf 738678859909857306) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 6125057705276382412822) (lf 51133398278171) (lf 51133398278171)) (lf 1056893)) (node (node (lf 8191210140627843104918) (lf 8043744270026546003992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 891787497707831304) (lf 117111478853765) (lf 117111478853765)) (node (lf 729121) (lf 91270471270436) (lf 729121) (lf 729121)) (lf 3309863))) (node (node (node (lf 1155085) (lf 3342709) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 7896134291938117009438) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 9002902897670079692812) (lf 1695823) (lf 1695823)) (node (lf 1974479) (lf 7748524331441874059332) (lf 1974479) (lf 1974479))) (node (node (lf 7674638256168252850316) (lf 954870335466537012) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 747686058225090572) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 1107967979624251412) (lf 1761367) (lf 1761367)) (lf 66528440393833)) (node (node (lf 10404369013426501148682) (lf 9298059812248247402512) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 1107975679092113444) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 115458787917846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3514795)) (node (node (lf 10773132750418941878306) (lf 6641584557038233780252) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 127007486189767) (lf 7748371176069194350600) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 7748515306650433257508) (lf 1892581) (lf 1892581)) (lf 3440961)))) (node (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583082487942) (lf 7822257242551085383708) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 110514274869385) (lf 8560235080896750436360) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 135251071254566) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095555379332) (lf 3473789) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702695) (lf 7896026217641687826484) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 7748326143371455447054) (lf 14027448525) (lf 14027448525)) (lf 16846348531)) (node (node (lf 1252030385236410391) (lf 6198790635077291409424) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 1098966829294845966) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 891803990382395412) (lf 135804653068439) (lf 135804653068439)) (lf 1702428286225432634)) (node (node (lf 85837127537679366701088780) (lf 7895918115857467949080) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056825) (lf 1044942876494856260) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 8560027925209495666714) (lf 14832803997) (lf 14832803997)) (lf 3211543))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 6125012663782550487052) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 9224317884044176670758) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105863934074890) (lf 783709901133471768) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288670225) (lf 9150566947541339553850) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 9002758783581515202574) (lf 118211795902611) (lf 118211795902611)) (lf 139104933028021)) (node (node (lf 7896026205551489900678) (lf 8043483056850111528976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16845889723) (lf 134151224066068) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 1098987168514752532) (lf 14564384981) (lf 14564384981)) (lf 139105067245789)) (node (node (lf 52231030431771) (lf 7379517368183718068248) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 1126027460996972648) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 134150754304026) (lf 14967038111) (lf 14967038111)) (lf 3490077))) (node (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 7600878300367170224158) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 7748380185467472363532) (lf 1679437) (lf 1679437)) (node (lf 16980517037) (lf 135253218738246) (lf 16980517037) (lf 16980517037))) (node (node (lf 26939175837705) (lf 878300893987373086) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 9127862280) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 9076689875064563744782) (lf 134704738771155) (lf 134704738771155)) (lf 16712130803)) (node (node (lf 972878685320454280) (lf 7379481334988652527632) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 882794047985975322) (lf 12685107373) (lf 12685107373)) (node (lf 8255135827) (lf 7748371183765775745046) (lf 8255135827) (lf 8255135827)) (lf 3187075)) (node (node (lf 270367) (lf 6641539521041959993372) (lf 270367) (lf 270367)) (node (lf 8412670172896167502018) (lf 7748308125674411048968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827033) (lf 8560036937906308562980) (lf 1827033) (lf 1827033)) (lf 3457321))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 9150566932148176764958) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 9529622542) (lf 14027448519) (lf 14027448519)) (node (lf 1892527) (lf 8560235113882099269700) (lf 1892527) (lf 1892527))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 945844441829752844) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 891797393312530452) (lf 47834326425623) (lf 47834326425623)) (lf 136905775554777)) (node (node (lf 102814874558611) (lf 6346382606463792283672) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 1098969576328445985) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 137449020801046) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 99517413531813) (lf 6862963500321660567580) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 7231871349203642138632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 9224254832549881741348) (lf 1892547) (lf 1892547)) (lf 3547567))))) (node (node (node (node (node (lf 17314365450) (lf 3293509) (lf 17314365450) (lf 17314365450)) (node (lf 1026919682631049348) (lf 8043564128240474112028) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259987013) (lf 107761266884616) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8560235096289913225252) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474236461066) (lf 3449251) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879686285) (lf 7896026211044618059816) (lf 11879686285) (lf 11879686285)) (node (lf 13893165199) (lf 1107963581577723918) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161131920359472) (lf 9224416979728653418564) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 46732801155093) (lf 963883583041880142) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287311014) (lf 725162012908371982) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748119) (lf 747687700647411732) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238713)) (node (node (lf 981871590655615122) (lf 7600761203478323494936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 13288874054) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 9076689879462610255894) (lf 8389369941) (lf 8389369941)) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 8043681221830785957916) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 78074720927756) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9002893904764476096550) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 684626310546522128) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564847) (lf 8043744285419708792884) (lf 1564847) (lf 1564847)) (node (lf 14027432081) (lf 6125057700878335901710) (lf 14027432081) (lf 14027432081)) (lf 68727597867093)) (node (node (lf 100615985504407) (lf 7600743184681767469072) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 91270269943828) (lf 12416524441) (lf 12416524441)) (node (lf 9076770979996205891734) (lf 1125991174495322132) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139105067229371)) (node (node (lf 846764701413228684) (lf 6641584554839210524696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564857) (lf 945864784204152902) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 7231871359099246788634) (lf 6376087639) (lf 6376087639)) (lf 3473689))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 8043555122140730982430) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107537419) (lf 6125057699778824273932) (lf 6107537419) (lf 6107537419)) (node (lf 136904835670185) (lf 9224471006431507546150) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 1135014318682636312) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 134151224172660) (lf 16174686383) (lf 16174686383)) (node (lf 8929206032956583854226) (lf 115458251046926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9298276040563618513108)) (node (node (lf 84626873552489231146975240) (lf 6862900443329807499280) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124085) (lf 747686058896179222) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1108013059601661972) (lf 16711885013) (lf 16711885013)) (lf 2056439)) (node (node (lf 122606218076311) (lf 8043618169236979400728) (lf 122606218076311) (lf 122606218076311)) (node (lf 178125984563269) (lf 6124958618387998687240) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 9076680874462378754074) (lf 778329) (lf 778329)) (lf 3260709))) (node (node (node (lf 7379454317793767399556) (lf 3457393) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1425580) (lf 7896044219945569435678) (lf 1425580) (lf 1425580)) (node (lf 14027432133) (lf 107761535320076) (lf 14027432133) (lf 14027432133)) (node (lf 138554573095116) (lf 137453047332946) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 79724190736521) (lf 981891931754414110) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 1098966828892192776) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206597) (lf 9224416950041839468558) (lf 134705007206597) (lf 134705007206597)) (lf 16712130743)) (node (node (lf 50031738724379) (lf 8043600150440423374864) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 11007172644) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 7748380190965030502422) (lf 121510733439131) (lf 121510733439131)) (lf 3260675)) (node (node (lf 1319069) (lf 7600770212876601507868) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 7305604282303086018568) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 108862657576996) (lf 1810593) (lf 1810593)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 1324087979945549858) (lf 6863008536317934354460) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 57729259986953) (lf 134149546344456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876133) (lf 9076843009546522525732) (lf 1876133) (lf 1876133))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9150485872852442087464) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 82472901722126) (lf 5436465225) (lf 5436465225)) (node (lf 1974449) (lf 9224317901636362715206) (lf 1974449) (lf 1974449))) (node (node (lf 1243039680132481045) (lf 1080980471888609364) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1107989974220062870) (lf 747686058359308302) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976631495) (lf 945846087204503572) (lf 122609976631495) (lf 122609976631495)) (lf 1121531562716496056)) (node (node (lf 1286173) (lf 6198817661073102192664) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 16375881844) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 9076843001849941131286) (lf 8389369885) (lf 8389369885)) (lf 3490065))) (node (node (node (lf 11208351879) (lf 3162451) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 9150512887853136592924) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 9395404812) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 8560181054193896308774) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 954842291477176336) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745419407) (lf 9150548930943806783542) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 8560027918612425900046) (lf 1728595) (lf 1728595)) (lf 1675407239156768852)) (node (node (lf 118208171532435) (lf 8855121781696298680336) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 108856349040660) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 15570108436) (lf 5973401685) (lf 5973401685)) (lf 1135045111048782010)) (node (node (lf 990895282853224588) (lf 7379472332187444281368) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 1107994370789785670) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 9002758790178584969242) (lf 6375989279) (lf 6375989279)) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3195235) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 6715425577628246376478) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295627) (lf 7748371178268217606156) (lf 7181295627) (lf 7181295627)) (node (lf 9150634525732254580904) (lf 127556503011396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394321764486) (lf 900827138327379996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16174686377) (lf 88519813005320) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 137448483930126) (lf 46734814781461) (lf 46734814781461)) (lf 9298262528114529304756)) (node (node (lf 101715094462601) (lf 7822131135164449013776) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 945838393777602582) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 6125012669280108625942) (lf 16711884953) (lf 16711884953)) (lf 2023615)) (node (node (lf 122606218043535) (lf 9298059816646293913624) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840344261) (lf 693629111150739464) (lf 125907840344261) (lf 125907840344261)) (node (lf 761889) (lf 9224317877447106904090) (lf 761889) (lf 761889)) (lf 3211559))) (node (node (node (lf 1812062219) (lf 3178869) (lf 1812062219) (lf 1812062219)) (node (lf 1351112876781576228) (lf 9297996769550045495326) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 13758931085) (lf 134149814779916) (lf 13758931085) (lf 13758931085)) (node (lf 138553767592108) (lf 135256305746036) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 97316510998665) (lf 981891932693938220) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098981675520925860) (lf 725162012774154252) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098997070630109380) (lf 747680004065902612) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 135805189939383)) (node (node (lf 10404224882845128286218) (lf 7896107262643771342864) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341807) (lf 1044925284308811812) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 9224119716864478986262) (lf 138003407855771) (lf 138003407855771)) (lf 3350935)) (node (node (lf 319523) (lf 8855148809891132719132) (lf 319523) (lf 319523)) (node (lf 179226167279687) (lf 90169080578056) (lf 179226167279687) (lf 179226167279687)) (node (lf 999920078052524192) (lf 135250937036836) (lf 999920078052524192) (lf 999920078052524192)) (lf 3391797)))) (node (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 7379535384781250838556) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 8560181037701221892104) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 115459861659686) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8043618181331607306286) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 6125012664882062114830) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 9076843034835289964626) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 1135026965952036954) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 945844441963970574) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 1125990074983677972) (lf 135804116164759) (lf 135804116164759)) (lf 68727731871803)) (node (node (lf 33537051025421) (lf 6862900447727854010392) (lf 33537051025421) (lf 33537051025421)) (node (lf 499745) (lf 945863679390810145) (lf 499745) (lf 499745)) (node (lf 14832853149) (lf 7231862351899992031258) (lf 14832853149) (lf 14832853149)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3293523) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 9150566931048665137180) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 6124994649384040972300) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 8560235097389424853030) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863667727) (lf 878287699444989976) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 8043708259921224646714) (lf 7583703087) (lf 7583703087)) (node (lf 185823505580115) (lf 7305658328797149446158) (lf 185823505580115) (lf 185823505580115)) (lf 136905641320629)) (node (node (lf 7895918115861830975622) (lf 6862891436130552741904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845873339) (lf 127550328414228) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 891820483057057812) (lf 5973385241) (lf 5973385241)) (lf 14020102025499227422780)) (node (node (lf 52228882915351) (lf 7379508360984463310872) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 1108000967859552338) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 108861986488346) (lf 14967070879) (lf 14967070879)) (lf 3391773))) (node (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034123428) (lf 7896017198347805163550) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486246156383649802) (lf 91268860657676) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 16980517093) (lf 115462009143366) (lf 16980517093) (lf 16980517093))) (node (node (lf 1187857) (lf 963877533110681628) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 747686057956655112) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7748524301755060109326) (lf 64327135043605) (lf 64327135043605)) (lf 205616728432694)) (node (node (lf 972865490711134344) (lf 6715371526736136437776) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107757) (lf 10335035418) (lf 8389107757) (lf 8389107757)) (node (lf 8255152219) (lf 90170020102166) (lf 8255152219) (lf 8255152219)) (lf 1056889)) (node (node (lf 8191210140627843104910) (lf 6198817663272125448220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907571875973) (lf 1125974681820758024) (lf 125907571875973) (lf 125907571875973)) (node (lf 663585) (lf 7231871364596804927524) (lf 663585) (lf 663585)) (lf 3326247))) (node (node (node (lf 42332338626571) (lf 3162487) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879686285) (lf 8043708244528061857822) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 9076842996352382992396) (lf 5302181903) (lf 5302181903)) (node (lf 1974447) (lf 8560181070686570725444) (lf 1974447) (lf 1974447))) (node (node (lf 7674638256168252850312) (lf 963877534721294388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 10805673996) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 738675003700232212) (lf 48934106587207) (lf 48934106587207)) (lf 113643749955258445145505848)) (node (node (lf 87421711769747) (lf 8043708236831480463376) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 11141390374) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051418) (lf 127553416003606) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3547567)) (node (node (lf 1315075283132653602) (lf 6862945485923151052828) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 113812943986823) (lf 8560027915313891016712) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 8560172045895129923620) (lf 1990885) (lf 1990885)) (lf 3473729)))) (node (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981128999046) (lf 8043618171436002656284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035271) (lf 9076743914961557405704) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023655) (lf 137450094542886) (lf 2023655) (lf 2023655))) (node (node (lf 918828891648401540) (lf 3506557) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 8043618184630142189620) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 8559982882616152113166) (lf 14027448521) (lf 14027448521)) (lf 16577880275)) (node (node (lf 1252047979033067543) (lf 6346364587667236257808) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 1107974028549603342) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 945847186716147732) (lf 135804116066455) (lf 135804116066455)) (lf 16980599027)) (node (node (lf 85837127663781805736280076) (lf 8043492068447412797464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401441) (lf 1098986069003108385) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 9002749782979330211866) (lf 16980353229) (lf 16980353229)) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 7895963155152276619294) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107553869) (lf 84671790792716) (lf 6107553869) (lf 6107553869)) (node (lf 128108474212521) (lf 9003056034351061729318) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105864873598986) (lf 878300893584719896) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 9076545759876487626766) (lf 133605361361107) (lf 133605361361107)) (lf 136905641074869)) (node (node (lf 7896026205551422750854) (lf 6198817656675055681552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 138001528610971) (lf 135250735710228) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 1107994367903711252) (lf 14564384969) (lf 14564384969)) (lf 16980599005)) (node (node (lf 34636696838159) (lf 7896026202248525037592) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 1126035157578367094) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 135250265948186) (lf 1827023) (lf 1827023)) (lf 3359007))) (node (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 8043600158137004769310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448781) (lf 8560036924712169029644) (lf 5436448781) (lf 5436448781)) (node (lf 16174915757) (lf 137452242026566) (lf 16174915757) (lf 16174915757))) (node (node (lf 82208726765350394861289480) (lf 878304192522305566) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11363716799950966136852) (lf 882794046778015752) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785989) (lf 8560235084195285319694) (lf 121510330785989) (lf 121510330785989)) (lf 136905775538391)) (node (node (lf 1269787) (lf 8043564121643404345360) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 891801247240732698) (lf 12685107357) (lf 12685107357)) (node (lf 6107586587) (lf 9076536757075279380502) (lf 6107586587) (lf 6107586587)) (lf 3195139)) (node (node (lf 270365) (lf 6715326497336932417564) (lf 270365) (lf 270365)) (node (lf 7822338331541218279556) (lf 9076473698983914684424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827025) (lf 9002758795676143108132) (lf 1827025) (lf 1827025)) (lf 3522857))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417381) (lf 9298140884738121613342) (lf 1417381) (lf 1417381)) (node (lf 114912858267791) (lf 891790796242714638) (lf 114912858267791) (lf 114912858267791)) (node (lf 1695919) (lf 9002956971651933814852) (lf 1695919) (lf 1695919))) (node (node (lf 14161240211) (lf 981891933633462330) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1044923633632083980) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 1044919782924828692) (lf 65426781003799) (lf 65426781003799)) (lf 136905775456473)) (node (node (lf 120409073885339) (lf 6641530511643681980440) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564859) (lf 1098969579348983846) (lf 1564859) (lf 1564859)) (node (lf 6241869901) (lf 7748515298953851863062) (lf 6241869901) (lf 6241869901)) (lf 3178765)) (node (node (lf 810742502202318980) (lf 8043555121041219354652) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486430125394151096454) (lf 7748380183268449107976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 7748524313849688014884) (lf 1990851) (lf 1990851)) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 108860778528776) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9002956954059747770404) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270329483274) (lf 3473785) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12684992677) (lf 8043618178033072422952) (lf 12684992677) (lf 12684992677)) (node (lf 14966972559) (lf 1125977980355641358) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161131920359472) (lf 9076897070334237114436) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 46732801187861) (lf 1135020368882270286) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287310998) (lf 725164211931660302) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 11006148628) (lf 135804250415303) (lf 135804250415303)) (lf 136905641107641)) (node (node (lf 981886983952629915) (lf 7895909108658213191704) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564847) (lf 14094180434) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 8560235088593331830806) (lf 6241820701) (lf 6241820701)) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 7896125283639350624284) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 8559928838321111941132) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 9076680881059448520742) (lf 15503777959) (lf 15503777959))) (node (node (lf 43431850270731) (lf 702640709056036880) (lf 43431850270731) (lf 43431850270731)) (node (lf 1433743) (lf 8043618185729653817398) (lf 1433743) (lf 1433743)) (node (lf 16174948553) (lf 90169483231246) (lf 16174948553) (lf 16174948553)) (lf 68727597867061)) (node (node (lf 118208171548823) (lf 7822104113566684741648) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 1318932) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 13153894420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139105067032763)) (node (node (lf 990879889489084556) (lf 6715371531134182948888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564849) (lf 1044943972181000225) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 7305658335394219212826) (lf 6376087631) (lf 6376087631)) (lf 3490073))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 6715398556030482104350) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181279243) (lf 90169349013516) (lf 7181279243) (lf 7181279243)) (node (lf 9150666052579048063176) (lf 9224480013630762303526) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911367) (lf 711654505380560924) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686313) (lf 137449759055994) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056095482002) (lf 127552879132686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9298276040563618513076)) (node (node (lf 84628054252200188107210772) (lf 7379409277394614468624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 10805755926) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1126027458379579412) (lf 14564368537) (lf 14564368537)) (lf 2056415)) (node (node (lf 105014032031887) (lf 7527172385566955733016) (lf 105014032031887) (lf 105014032031887)) (node (lf 178126521434181) (lf 78074452492296) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 9224254827052323602458) (lf 778321) (lf 778321)) (lf 3309861))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 1523884) (lf 8043618172535514284062) (lf 1523884) (lf 1523884)) (node (lf 14027432077) (lf 108861046964236) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095084) (lf 134155988795496) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 97316511015053) (lf 954870334661230632) (lf 97316511015053) (lf 97316511015053)) (node (lf 134153036562613) (lf 1125988426656464904) (lf 134153036562613) (lf 134153036562613)) (node (lf 9003002018649834406084) (lf 9076897040647423164430) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775440055)) (node (node (lf 50029859659787) (lf 7896044212248988041232) (lf 50029859659787) (lf 50029859659787)) (node (lf 12684992669) (lf 882795697723179044) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 8560036930209727168534) (lf 138003542139035) (lf 138003542139035)) (lf 3293443)) (node (node (lf 1319065) (lf 7822131141761518780444) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 7748326140072920563720) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 115459727441956) (lf 1777873) (lf 1777873)) (lf 3506477)))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 1324087980348203042) (lf 7379517370382741323804) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729259970569) (lf 135249057988616) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 9224471005331995918372) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3244411) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189316623) (lf 8043618180232095678508) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 7305586271203111387150) (lf 5436465169) (lf 5436465169)) (node (lf 16175145169) (lf 9076843028238220197958) (lf 16175145169) (lf 16175145169))) (node (node (lf 1243039680132513813) (lf 1135023667417153620) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825655833) (lf 10805690382) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1044925280483049492) (lf 122609976631447) (lf 122609976631447)) (lf 1121530463204868280)) (node (node (lf 15944730714125) (lf 6346391613663047041048) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 16510099574) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 9224480004834669281302) (lf 14832853205) (lf 14832853205)) (lf 3522833))) (node (node (node (lf 13355835527) (lf 3195219) (lf 13355835527) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 8043735265026314502172) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906121) (lf 891789696731086860) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 9002902911963730853926) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603750411) (lf 954870333050617872) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226767) (lf 8043681238323460374586) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 9002749776382260445198) (lf 50033618231379) (lf 50033618231379)) (lf 1675405039931916340)) (node (node (lf 118208171532423) (lf 9150269686876188377104) (lf 118208171532423) (lf 118208171532423)) (node (lf 67624059232283) (lf 108862456250388) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 16375513108) (lf 5973401673) (lf 5973401673)) (lf 2072701)) (node (node (lf 1302559) (lf 7379481339386699038744) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 1044950569250865185) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 9076545766473557393434) (lf 14967070935) (lf 14967070935)) (lf 3293467))) (node (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104984289417) (lf 6862999530218191224862) (lf 128104984289417) (lf 128104984289417)) (node (lf 7181393931) (lf 8560027917512914272268) (lf 7181393931) (lf 7181393931)) (node (lf 9150666052579047833768) (lf 134153572876356) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927837190414786694) (lf 918841536836894748) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16174686353) (lf 725162012505718792) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 7748515294555805351950) (lf 64327135158293) (lf 64327135158293)) (lf 9298276040562678857908)) (node (node (lf 119307280507017) (lf 7895918111459421437968) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 1044917583901630486) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 84672461881366) (lf 1794139) (lf 1794139)) (lf 16577716415)) (node (node (lf 7010483411371519295630) (lf 7896134288639582126104) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 112713432342661) (lf 747672307484491784) (lf 112713432342661) (lf 112713432342661)) (node (lf 729169) (lf 9224416956638909235226) (lf 729169) (lf 729169)) (lf 3227943))) (node (node (node (lf 122891) (lf 3277173) (lf 122891) (lf 122891)) (node (lf 1351112876781576204) (lf 8043681222930297585694) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14832738445) (lf 135249326424076) (lf 14832738445) (lf 14832738445)) (node (lf 1974503) (lf 137455329034356) (lf 1974503) (lf 1974503))) (node (node (lf 114908697043081) (lf 963865983540641827) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 725164211797442572) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 10066509844) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9150697582724241866934)) (node (node (lf 10404368998033204142090) (lf 8043681215233716191248) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341791) (lf 1098968476816801825) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051474) (lf 107762206408726) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3449251)) (node (node (lf 1351717) (lf 9150296715071022415900) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 7231862342004387381256) (lf 179226167328839) (lf 179226167328839)) (node (lf 876579) (lf 137449960325156) (lf 876579) (lf 876579)) (lf 3350935)))) (node (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 819750800968704134) (lf 7527109337371195686940) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502125765) (lf 9076689871766028861448) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 127554489745446) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 8043708253324154880046) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 84671925010446) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 9224416987425234813010) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447000599) (lf 5756068777307456864272) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 945833995731091470) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 11140382740) (lf 135804653068487) (lf 135804653068487)) (lf 1702428837122228282)) (node (node (lf 51129237069837) (lf 7379409281792660979736) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 945863684692525124) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 7305649328194964455450) (lf 14832804045) (lf 14832804045)) (lf 3293461))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 9298140883638609985564) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 82472767504396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 9002956955159259398182) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961448981879765196810) (lf 711652306357305368) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288703017) (lf 8043735281518988918842) (lf 3288703017) (lf 3288703017)) (node (lf 185823505596499) (lf 7748380186566983991310) (lf 185823505596499) (lf 185823505596499)) (lf 139104664576213)) (node (node (lf 7896026205551489900690) (lf 7379400270195359711248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 138001394393243) (lf 127554154201108) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 945863679390810132) (lf 5973286937) (lf 5973286937)) (lf 14020102025498824769596)) (node (node (lf 34636696870927) (lf 7822230218754297856024) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295642878112) (lf 1099005860212703265) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967038159) (lf 115459056353306) (lf 14967038159) (lf 14967038159)) (lf 3440925))) (node (node (node (lf 110512261177481) (lf 3178857) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 8043591150937750011934) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486246157188956170) (lf 7231871351402665394188) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 16175112365) (lf 127556637229126) (lf 16175112365) (lf 16175112365))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 9127075848) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 8560181040999756775438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1684412239320891446)) (node (node (lf 972878685320454294) (lf 7379454313390888255504) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107741) (lf 10805788698) (lf 8389107741) (lf 8389107741)) (node (lf 6241869851) (lf 7231862349700968775702) (lf 6241869851) (lf 6241869851)) (lf 1056881)) (node (node (lf 8191210140627843072142) (lf 6346391615862070296604) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 5682272789415183171592) (lf 117111747289221) (lf 117111747289221)) (node (lf 106390194915959185433296928) (lf 7305658340891777351716) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408169))) (node (node (node (lf 24740957888523) (lf 3211639) (lf 24740957888523) (lf 24740957888523)) (node (lf 1450157) (lf 8043744273325080887326) (lf 1450157) (lf 1450157)) (node (lf 6375989263) (lf 738668406630416398) (lf 6375989263) (lf 6375989263)) (node (lf 16174932143) (lf 9002902928456405270596) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674638256168252833928) (lf 981891933230809140) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 882794047046451212) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 747682203089190932) (lf 65426915254343) (lf 65426915254343)) (lf 113643749955257345633878072)) (node (node (lf 102815008792731) (lf 5829873772398985314328) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 882796797234806822) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820241050) (lf 134150485868566) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178761)) (node (node (lf 1315079681179164706) (lf 7379454319987958022172) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 118210990497927) (lf 9224110701968642834440) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 9002893903664964468772) (lf 1876163) (lf 1876163)) (lf 3506497)))) (node (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981531652230) (lf 8855274910680699322396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614601) (lf 9076842994153359736840) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892551) (lf 7305793449980110340134) (lf 1892551) (lf 1892551))) (node (node (lf 918828892453732493) (lf 3539325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745419407) (lf 7822347327737772490804) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 9002704740385986658318) (lf 14027448465) (lf 14027448465)) (lf 16846315731)) (node (node (lf 1252047979033116695) (lf 6641512492847125954576) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 88520752545812) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 1044926379994693652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980599003)) (node (node (lf 85837127663781805736230924) (lf 8855148807692109463576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056817) (lf 1098986072023400516) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 9076536759274302636058) (lf 14832738461) (lf 14832738461)) (lf 3326231))) (node (node (node (lf 1188972293469110281) (lf 3408225) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104984289447) (lf 8043537107742221467678) (lf 128104984289447) (lf 128104984289447)) (node (lf 7181295693) (lf 7748326142271943819276) (lf 7181295693) (lf 7181295693)) (node (lf 136905372803273) (lf 9076843010646034153510) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96216999387271) (lf 954870333587488792) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 88519813898248) (lf 11879702701) (lf 11879702701)) (node (lf 8929206034056162730178) (lf 9224119712466432475150) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104664461525)) (node (node (lf 1253401) (lf 6346391609265000529936) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 137449758998548) (lf 16845856923) (lf 16845856923)) (node (lf 16711885015) (lf 1044950569250865172) (lf 16711885015) (lf 16711885015)) (lf 16980549853)) (node (node (lf 86441664369572614550798350) (lf 8043600154838469885976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 6124949611188743929864) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 137449289236506) (lf 14966972575) (lf 14966972575)) (lf 3490079))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550791341) (lf 9150404802561591132190) (lf 12550791341) (lf 12550791341)) (node (lf 5167947789) (lf 9002758782482003574796) (lf 5167947789) (lf 5167947789)) (node (lf 16980418765) (lf 127557442535506) (lf 16980418765) (lf 16980418765))) (node (node (lf 82209907429036952849072140) (lf 954870333990141982) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 891801246032773128) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 9076743918260092289038) (lf 134705007206611) (lf 134705007206611)) (lf 136905775538359)) (node (node (lf 17044376608779) (lf 7379508356586416799760) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091067) (lf 1098966830100152346) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 91269531746326) (lf 67626072694811) (lf 67626072694811)) (lf 3219847)) (node (node (lf 270361) (lf 6862900449926877265948) (lf 270361) (lf 270361)) (node (lf 8412634141899923931268) (lf 6051225685288554807304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826977) (lf 9076545771971115532324) (lf 1826977) (lf 1826977)) (lf 3375405))) (node (node (node (lf 42334217707533) (lf 3342711) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 7379508369780556333096) (lf 12684992653) (lf 12684992653)) (node (lf 14027448463) (lf 945833992576466958) (lf 14027448463) (lf 14027448463)) (node (lf 131956832059566) (lf 9076743947946906239044) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 115459056910483) (lf 981894683016511560) (lf 115459056910483) (lf 115459056910483)) (node (lf 135802505322663) (lf 1098966829160628236) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 1098962979258581012) (lf 65427317907527) (lf 65427317907527)) (lf 136905775456441)) (node (node (lf 102815008776339) (lf 6862891440528599253016) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292335) (lf 13153894433) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 9002893895968383074326) (lf 8389369947) (lf 8389369947)) (lf 3244301)) (node (node (lf 1026919682631073957) (lf 9297933718055750565916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466154191170060422) (lf 9002758780282980319240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 133056343867586) (lf 9002902910864219226148) (lf 133056343867586) (lf 133056343867586)) (lf 3195205))))) (node (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 8043591149838238384156) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 115457848393736) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 9076743930354720194596) (lf 2007269) (lf 2007269))) (node (node (lf 9887797121271134789642) (lf 3506553) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11611185293) (lf 7527172394363048755240) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378695822) (lf 5682272792713718054926) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974505) (lf 9224480030123436720196) (lf 1974505) (lf 1974505))) (node (node (lf 1243022086335823893) (lf 963886881576763476) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1107986675685179542) (lf 738668406630522894) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441649815) (lf 882795691481792532) (lf 119311441649815) (lf 119311441649815)) (lf 1121531563521933528)) (node (node (lf 981886983818403986) (lf 8043483061248158040088) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564831) (lf 15570108449) (lf 1564831) (lf 1564831)) (node (lf 8389369933) (lf 9002956946363166375958) (lf 8389369933) (lf 8389369933)) (lf 3440913))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 8043699236229295472668) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 9076437672385918910476) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 9224254833649393369126) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 711647908310794256) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 8043681236124437119030) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 7305649321597894688782) (lf 14027399313) (lf 14027399313)) (lf 66528305913909)) (node (node (lf 118209782161559) (lf 7895891089861657165840) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 107756703195156) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 13288128532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846315707)) (node (node (lf 990895282853224602) (lf 7379454317788934766616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 1044943976006484038) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 7748380193164053757978) (lf 6376087583) (lf 6376087583)) (lf 3522841))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 6862972508620426952734) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181393999) (lf 7231862344203410636812) (lf 7181393999) (lf 7181393999)) (node (lf 9150666052579048063144) (lf 108864805060676) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198828687) (lf 878288799225069596) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686289) (lf 725156514947497992) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 134149948997646) (lf 1744981) (lf 1744981)) (lf 9298276040563618382004)) (node (node (lf 84628054252200188107210760) (lf 7526983229984559317008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 882794047717539862) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1108019656671526932) (lf 16711885001) (lf 16711885001)) (lf 2056383)) (node (node (lf 122606218076303) (lf 7822320290746845429784) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521466949) (lf 7305550239107557474312) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 7748524308352129875994) (lf 761945) (lf 761945)) (lf 3326245))) (node (node (node (lf 1812045835) (lf 3506545) (lf 1812045835) (lf 1812045835)) (node (lf 1523886) (lf 8855274911780210950174) (lf 1523886) (lf 1523886)) (node (lf 14832738501) (lf 115458116829196) (lf 14832738501) (lf 14832738501)) (node (lf 131956697825452) (lf 135255500439656) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 97316511015049) (lf 981891932425502760) (lf 97316511015049) (lf 97316511015049)) (node (lf 134152768102564) (lf 725157614727577612) (lf 134152768102564) (lf 134152768102564)) (node (lf 990910679573217476) (lf 9224480000436622770190) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577880247)) (node (node (lf 50031738740763) (lf 8043618164838932889616) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 891802890870751265) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 9002758787979561713686) (lf 138003676356819) (lf 138003676356819)) (lf 3318163)) (node (node (lf 1319057) (lf 7895918118056491204636) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 8559982879317617229832) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 127554355527716) (lf 1777825) (lf 1777825)) (lf 3522861)))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 7527091322972686172188) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877768) (lf 137448081276936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 107763280150566) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3277179) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 7379508373079091216430) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448841) (lf 9076473702282449567758) (lf 5436448841) (lf 5436448841)) (node (lf 16175145137) (lf 9224480031222948347974) (lf 16175145137) (lf 16175145137))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 882794047180668942) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1098968476816801812) (lf 135804116164807) (lf 135804116164807)) (lf 2056315)) (node (node (lf 33537051025429) (lf 6420178589958019465240) (lf 33537051025429) (lf 33537051025429)) (node (lf 499769) (lf 16778535034) (lf 499769) (lf 499769)) (node (lf 14832853197) (lf 6125057707475405668378) (lf 14832853197) (lf 14832853197)) (lf 3178773))) (node (node (node (lf 11208417415) (lf 3227987) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826477860678582280) (lf 8043744272225569259548) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 1098955282677137420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098088) (lf 9076689888258703278118) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43432789794827) (lf 963849490866135056) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719405) (lf 8043699252721969889338) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846528083) (lf 9224110705267177717774) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1675407238955171892)) (node (node (lf 118209782210711) (lf 9297843639466133225488) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450011) (lf 115454224113684) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 16509747220) (lf 5973401625) (lf 5973401625)) (lf 14020102025499227619420)) (node (node (lf 17044242358287) (lf 8043564126041450856472) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 1098993765584617505) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 9224119719063502241818) (lf 14967070927) (lf 14967070927)) (lf 3326235))) (node (node (node (lf 110511187370117) (lf 3260771) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 7379508364282998194206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246157188972620) (lf 9076536751577721241612) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 9150666052578913616040) (lf 135253084520516) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837191354318991) (lf 927848736091652124) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8855234388183685070992) (lf 725164211529007112) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995510293) (lf 8560172033800502018062) (lf 51132995510293) (lf 51132995510293)) (lf 66528440148023)) (node (node (lf 119309428007049) (lf 8043492064049366286352) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 1044923634303172630) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978131) (lf 7231817313704694988822) (lf 67626206978131) (lf 67626206978131)) (lf 137455464071358)) (node (node (lf 8191075032088930599054) (lf 8043708241229526974488) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 9126969352) (lf 125908377215173) (lf 125908377215173)) (node (lf 1056857) (lf 9224480007033692536858) (lf 1056857) (lf 1056857)) (lf 3260711))) (node (node (node (lf 221195) (lf 3309941) (lf 221195) (lf 221195)) (node (lf 11068316686594672459788) (lf 8043699237328807100446) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990906280989720716) (lf 137448349712396) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175128751) (lf 137455463252086) (lf 16175128751) (lf 16175128751))) (node (node (lf 7674566190327676371080) (lf 878301994975412276) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 738678858970333196) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716100) (lf 1098960780235292692) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2039929)) (node (node (lf 10404369013426366930954) (lf 9150485859658302554128) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309039) (lf 1098968479837356068) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253867162) (lf 108861718052886) (lf 999920078253867162) (lf 999920078253867162)) (lf 3482023)) (node (node (lf 29140078370853) (lf 9297870667660967264284) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 7305649318299359805448) (lf 118211393167559) (lf 118211393167559)) (node (lf 23757406242) (lf 7305793448880598712356) (lf 23757406242) (lf 23757406242)) (lf 3408193)))) (node (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531660455) (lf 7600896313666168111132) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147973) (lf 9224263824355973709832) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 134151559610406) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907479523460) (lf 3441021) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1450159) (lf 7822239241346715402292) (lf 1450159) (lf 1450159)) (node (lf 7583965201) (lf 7231817309306648477710) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 9224471030620763357266) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 5829855753602429288464) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 1044923633766301710) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 882796790993436692) (lf 122609976533143) (lf 122609976533143)) (lf 13946297033705294348346)) (node (node (lf 85835946946058649289785356) (lf 7600770210677578252312) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 466977) (lf 1044942872669356065) (lf 466977) (lf 466977)) (node (lf 16980353237) (lf 7748371185964799000602) (lf 16980353237) (lf 16980353237)) (lf 3326229))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 8559964867118130970636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 9076743931454231822374) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067841052682) (lf 878288798956634136) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288702993) (lf 8855419042361449857082) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 8560036925811680657422) (lf 120410953392339) (lf 120410953392339)) (lf 139104664576181)) (node (node (lf 7896026202252887867526) (lf 7600761199080276983824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325083) (lf 134148203487252) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 1107993268392067092) (lf 8120901657) (lf 8120901657)) (lf 16980599029)) (node (node (lf 52228882915343) (lf 7896017195049270280216) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 1099005863232700520) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 127553684439066) (lf 1827031) (lf 1827031)) (lf 3473693))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 6863008537417445982238) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486246157188972554) (lf 7305658327697637818380) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16980517069) (lf 134153707094086) (lf 16980517069) (lf 16980517069))) (node (node (lf 26939175854089) (lf 1135014318951071772) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299813) (lf 10805641224) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307530437) (lf 9002902898769591320590) (lf 119311307530437) (lf 119311307530437)) (lf 205616661053494)) (node (node (lf 7969822190145161576584) (lf 6715398548333900709904) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 10335821850) (lf 12685107381) (lf 12685107381)) (node (lf 6376087579) (lf 7305649325995941199894) (lf 6376087579) (lf 6376087579)) (lf 3162371)) (node (node (lf 1318945) (lf 6420178592157042720796) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 82472499068936) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827037) (lf 7748380198661611896868) (lf 1827037) (lf 1827037)) (lf 3424553))) (node (node (node (lf 42334217674763) (lf 3252619) (lf 42334217674763) (lf 42334217674763)) (node (lf 12684992677) (lf 8855419026968287068190) (lf 12684992677) (lf 12684992677)) (node (lf 12322848423588720590862) (lf 747675606019375118) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1892559) (lf 9076689904751377694788) (lf 1892559) (lf 1892559))) (node (node (lf 10403111059) (lf 954870335600754742) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 891801246301208588) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 10334978068) (lf 65426781003847) (lf 65426781003847)) (lf 136905775554793)) (node (node (lf 120407194837147) (lf 6198808653873847435288) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 1044926383820439590) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868826) (lf 135249997512726) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211529)) (node (node (lf 1315079681447600162) (lf 8043537106642709839900) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8486466157489772093634) (lf 91268592222216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 9076680879959936892964) (lf 1990887) (lf 1990887)) (lf 3522881)))) (node (node (node (node (lf 882795696314450053) (lf 3260747) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 5682236762817187397644) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892519) (lf 7748515307749944885286) (lf 1892519) (lf 1892519))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433767) (lf 7896161325630509187124) (lf 1433767) (lf 1433767)) (node (lf 14027432137) (lf 9076491716680959082510) (lf 14027432137) (lf 14027432137)) (lf 1126035163149394130)) (node (node (lf 100615582834835) (lf 7379382255796850196496) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 88521021014036) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 1098969576328445972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980598971)) (node (node (lf 103914386186381) (lf 9150296712871999160344) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 1107993271278157892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 9224110711864247484442) (lf 16980353181) (lf 16980353181)) (lf 3408153))) (node (node (node (lf 1188989886728896521) (lf 3440993) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101716168335497) (lf 6862963501421172195358) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231051) (lf 8559982881516640485388) (lf 5302231051) (lf 5302231051)) (node (lf 136905372803241) (lf 9224416963235979001894) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938927759) (lf 963877532842246168) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 88520082333708) (lf 11879702697) (lf 11879702697)) (node (lf 8043744303020015894674) (lf 107761669537806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104664330421)) (node (node (lf 13745439023113) (lf 6641539514444890226704) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 725164212468531222) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 1098993765584617492) (lf 14564384921) (lf 14564384921)) (lf 16980549821)) (node (node (lf 86441664369572614550765582) (lf 9150404799263056248856) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 76974940848136) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 7305793443383040573466) (lf 1826975) (lf 1826975)) (lf 3178789))) (node (node (node (lf 7379454317793297612932) (lf 3408241) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12483674284) (lf 7379535385880762466334) (lf 12483674284) (lf 12483674284)) (node (lf 6241755149) (lf 9076545758776975998988) (lf 6241755149) (lf 6241755149)) (node (lf 16980418733) (lf 134154512400466) (lf 16980418733) (lf 16980418733))) (node (node (lf 82209907429036952849072136) (lf 963857187447529502) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702859460773) (lf 945844441561317384) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 9003056021156922195982) (lf 134704470319301) (lf 134704470319301)) (lf 16712130791)) (node (node (lf 32437673631771) (lf 7379517363785671557136) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 1107974029354909722) (lf 12685058221) (lf 12685058221)) (node (lf 8255135771) (lf 7231871356900223533078) (lf 8255135771) (lf 8255135771)) (lf 3227907)) (node (node (lf 270353) (lf 7379409283991684235292) (lf 270353) (lf 270353)) (node (lf 8412670170696942895236) (lf 6125012661583527231496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810649) (lf 9224119724561060380708) (lf 1810649) (lf 1810649)) (lf 3391789))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548461) (lf 7822230227550390878248) (lf 1548461) (lf 1548461)) (node (lf 14966972615) (lf 1044913185855012878) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 9003056050843736145988) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1135017070347386952) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 1107974028415385612) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1107970178647539732) (lf 65426780905495) (lf 65426780905495)) (lf 136905775325369)) (node (node (lf 120409073868947) (lf 7379400274593406222360) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 13154656324) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 9076680872263355498518) (lf 6241869853) (lf 6241869853)) (lf 3326221)) (node (node (lf 1026915284316102788) (lf 6862972507520915324956) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466157489704943750) (lf 9076545756577952743432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 9076689887159191650340) (lf 1908965) (lf 1908965)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p30403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e32093c1e5024d1f5e44187d68fef0e7c2ea8f2b0fed21262f78fc310913f961cf87f90fed3f8e30e8483005a0ffa763c0e301352ac60f58ec6913f13dc55847e9913e1fa27f0cea10f813b7e14e802b01a12ac62ac8ede94c7005c21b496594c62ac405489649fbf0a74015821c9fbb0cf41334fdb877617f27eccea507d13f5e34986c28f0b1fb43c247bf83d21efa7eac4ff07d93ee60138fb880c701ac0314fd3804a3b927e8c6f10da93f3e07c813a9f9b0fb436a880d10f3217443c41f783d207da447c85d111d3f2e00b8ed09eab0a041324809911620241f447bf83ee17bc7aa87be9f930b443624fc781f615b27e2c01d03fd3f0e44487bf03e53f0674d87fc841b07ac1064fbf8e323bf425a4fbd81ee07040c4484f909e12d23e5c7cb04153eee01481c101a1214e42985ee9f7300540084ef780423b924adc1eb1ded1e0e3af894f0166256a3afc0a901562922031c1af0176000c3af878280c3018c00280608d7b00e415b80791ee11ad635a86bd0bf93ede1b281aa9f6b0b1c0784fb38b6e147221ac4a9059a03ca219c4330bca10d27d8c49f0b1e17aa341c7550d0504960f2812503a93ebe25380f09f5b1afc7d5c5970e811ae619086b90e1106ae0f181aa817b02f47a34f9f86aa1cca7c5c6991f151e3600b86030f19049e09383191f3d3ea630483dc9f4f18241f04fa5805203227d1c1db06a201e40ce4fa185b2349a3c4c3130a6e17543c481449f3f14fc0aa4f9d80523d9a3e9c7d304150f7e30483de9f370a741334f73882e3dca7ccc2e504053e5e08085851d453e56433878b908a1e2a7c9c2bb092e03727c8c01300213e3e134809e9f1b1a4c3008f8b8c2a17f231bc6370bf93e2628881329f0f0ee400b841907b93e1644d87b9908a1ee27bfc6951efd3e0e30685fc9f03181c2fe4f7f87723df63038f069d3b0ee407c86971d393dee30386649ef312dc2734f77808a00427bac61107bd3dbe0ee858b01fe3dba3ecc8650fb13a8e0ee8ea28f43220c3d047f18fe20e7a7b9c6030c893dc60ee814901c21e963d088830f0d1a1642287a485670acc3424f6f86aa06721a7c6a5069d3db62ea80dd0ede21027b5c5d50f131e84441883e8edf1dbc3c447bb913e1eea751c1490f66067243ac88b10e9225630782008f1b10ac1ee47738ee61e32431cea30bdd205642485ee8f671ecc44a879e8c9f1dbc431464d8c9e17c432646cd90ca2052363c6cd0be61b1a7b4c0151d511f6e3b987da9ecf03dc0084f658d2e17f27b1c2591ec300cc3128f5f853e08727aeceb1100d3d6e15d84970d090d3e1a7873490ff21fc449c8951125200e3e287c79072200a3b5c7c70ed60f1a7acc1f905d51e9e3b987a69e033c0443f4f5787861fee2f787fb1eab2224424483180da114a3b1c003106221743b14f538c3a0ffa776c1c103051dd64448774841b1f2c10647d38fa63bb41f54f518a220ffa7a7c03107fd3d3607d80109e970b640fb4f498c7e1c324fecf4906920d144fe4f4993f20d4c51043ff87720ffa79ec49f1e79210e421819c9e8f05e400841a783c6069a7a2c3bb0a3d3d0e0f1835b1e830dd41da4f339e6615ba79fc6950bf93cf61e484309e6f0edc2d78f371e5d3cee57a83b49e730f242ca846e9e6f16342c783e09e6b2c841da47ef8fde0e7a797c49b1e5e17aa799c4bf09821a742b94f31876e0f7a797c415090d3cb62fd80109e571dcc4234881841e0c023b6c76d1101210e2ea87b3112a20f23efc8950fbd1dc63b888430ba9209e1a988269e53176424348278b0e09bc23087e5108a209a793c7e310ca22623ccc88b0f313c962ad8e088fd70e7c3f588950fdd3c8e2a3870a8f5321dc3d44f218c060f7a78fc4ab01f9190e321870c9e3b2684352899e95df2bbc1da4f1b8d3217f278cc1f91e2f0d7c1714f158c3217f2789c5ff0bf905460f28150839b07840e64f11879210e2787cb2307693c360f081e51315055e0f281569e1720744174f0981763c0e781880a9e0f18742fe4f058c3617f23e6c7cd1e0721dc3c143f787720fda780c8950f653bfe341839f10c621943f94efd905e223643b888c9df709e404b4ef98c1e17f2414c89f10513bde3e582089097212c2f74ef58f9e1e6e42e879a901f20e44074ef39d7e1f223b5c76b10093bc63b587d29ddf1f4c1f68eed8ed620423aec75d10120fb23c0c88b0f013bae288803102753ba600a81fe9dcf1d8c0014ee5802e0042771c45108b2198a770c4f71dbf0fb476ec4b51db72024445882c903b21dc40e4ed9878e1d663fd87590eaf1d5c0014ed78ed61f1a76aceb110553aae0338eaa9d5b000c75681f68f1f22243c74ed380ce06340b74ed180460042419c8391065213e42785ee9d9f1aa4766c5ef0966213e4278ecb90ba20c2764c4170c891f2e2f787cb1116212a763c22504153b1600d80109d8706340864ec1909e17ba75fc8890f7d1dee444877a8ebf21dc3af4ebd81c600840664ebb9d3e115a410c83910413ae601680108ec3115440e87611d6f1d7c0014e9f9d3e207275acea110353ace40c8eb191121fea3b3c5ef10a21d963b3876500053abe01480109d5b1efc44487569d5706340434ea980420042753c3ed1d4b20243ae875b8eb6000a751c84b1d43222c4044e9f8ec2213642685ee9d3b14442624e9b91161f2a74cc1eb0419) (ReplayFast.packedGroup 6 0x82288bc23703fd445616c81f4a22708940f98ef39de60822888c33d1ea9443e0138f90a21b03fc751510b88b20f62884d0fd0cd1441e0f490f2a20b3ac41e251039db60fb2880c6f10da143fe10f90fd84d207ca87dc88f0e3143e60358764a12b42541e250f7804e0ff287ac28104c543ce3fd83c4a1e3182c2fe47f591261fd2877d0950c6543b62ac84b49fdf01947f750eb83e643a63e08e9b0415439e140846ea1cb211c319445388a62026404881aa1c708dc870c0250431437e201905ea1bb3d741f4505f87d2417c4034f5788063d5a86dc31b0e1543662cc835b0351435e2c68572a1ab00741ee50d380660872868c38303a5433e02b832302b1433658785eaa1971a742b580fb09854326378862ea18f100432450c581a2032c16080f4810b034c0424b4f969e0ed2861c4fb09614306263854d098542fe179820aa17b13c485dc4c7098142e630290b78c2617f285ac4f1098e12f2859c56b01f64182858c3ab075e0b927a6c3bb1e9942be1af82bd076942b630e83fa95f32be41da50ab8de218ca854c4c91a3d429e43c87cea13f186484f50a5997e10145e250a38eda1bd2824c4fb2091428627b83eaa13f08e410c509d863a096284dcffd10b9426616680cca12f12c484ac40109e20ff281dc42b2075424e3e383c6a123004c078508f9d6e417440e8f9ea11b11e4209508b8af20f1a844c01300bd421e18d8708a10b11e420d83faa1070f0c445c80303e50c2e239888a860f0c2c1d183069117222c1f4508188060f0a83fc6cf0c6541f61458e98a0f7089c10550798c06105c1ee50778c1a137c1f04f9f88023e7a83ac2f3191541ce1928708a0e3093c384506f88221b3441e506da0c6130a835c5610ace17aa834c01b07b9419e75f903ca0cb1304831c00707c1418634e84c481cb039404b505f9d620f0a82cc61920b141763ac83c2a0b711cc40783eca0b3090417a821a9d3f3a7c229505788ae3c2c2594299901e0faa11ec619053208f410c50558306078c0d085eaa0a7133425850518d2a413e30085fca09b0f8426384b2a09700cc817504985e60472823c3c3010a41163bf8804a087005c20c8f30a0830c4c3fb441388260fea81fc617082e0fea81ec22303e540ee00b8f20a07312641ee502f8c2e40ba81bc2f31d3140d63de839ea06711c40d680d0a06310042638f209d6b3ad422b502f882e0ff2431c86307d540b622c84c707c140ae29e8708a0530edc30185fca04f10042638f30a04b088c4ad502388060faa810c40b07d5407e37886ac9f2f3e5c2f7501d88e6114c75a83eca0370f741f08401098e40661f58edb9db612c280bc13f02361e6c773501583823e9219dc31706090cd619a833a912b0b7411a8894a027184477c433b86760ed2808c71b0bf9403e30f829904660862806ceb1078111a623483e0a01711cc753500985a21b22803cde310ae3292802c40507d5355e27b84fb1aad3e7e7cf83fa9a0f13242668d06a00737d42658d0ea00308ac0f94fff843e07ca7fec4f108e20ffa7fdc55b07f60ff423884f108ae3c2c42e4ff990661f127fbc2ab04313fd634a87390e553fce33f867c9fe3132c4404fef81aa3adc3be80849d67114c75983c29fdb0edc0084feb876e1a547c14fe990ea1b527f3c3b90c3a21b27e1c64f0d013ede308801d07c1219601883b910c93e7e23884529f2f20cc2584ef9803a080a445c453080211641ee48898eb6220e75083ea910312c443bced5078d21b634a8ef890d71064013805a90cb00647b3485d8ab612d242bc47307d9215634088458c9e20f2421c1db10851af624a86bc87bf0edc1ef478983ba1e2241cc5331f2d205e3a88f9e869f1d4c1a742b38eaa0aca3fcc31711011bd63a986f48de71d4c379419b83b6066a0cbc1db032d06660ed8198833b076c0ce40db83be036a0f9c1e903e507d60f481f483e307a40f840e183be038206ec1df01b905260ee8148828b07740a2414383ba050a0a3c1dd028d1cc63a887308e6b1d4439a472f8ea21cba399c7510e651a063aa86808fcf1fe43f347ed908a205a3dec8450f79000e3f680028f5f1fb43d7479d8fda1e723cbc7ed0f2d1dfe3f6877e8ef31fb43bc47ad90721eb23cac8390f29209643288248fc721943f14837910620da409c8831025214642e886c8f5721743d5479390ba1e4a3bec8770ef9211e44588568eef222c3bb4841911221aa41fc88910a917be42885ee8bab211c2ea483d9082175241dc83f0ba91fd641e85d48fe720ec2ea439f8fea0e7a3b4c7f3073d000e3b480029f6b0edc76241bd83b206f206fc1df01bd082e0f5820a841307ac10441bf83b206fa092c5b9024902460488fb69f5f079c7da4fa983ce3eba7bac01d1ee93e9e1db8fa89f270edc7d34f5b83be3e4a7a8c7551eb53d2e0f48f4a9e7b00c47a84f398a823cf2795c49f1e713bee00c8efa9e430edc7904f19863a3c6207ac1e701e903be0f380ee81e7079c07943dd876e0f72078c1e701e106960f181a48347078c0d141a983c606a20eac1e103a907460f081d087b70edc1ed43e1876e0f82260c3bb098112fe1dd84be897b0eec25e43d9876e0f621fec3b907f90fe61dc83f887f70ee41fd44c38776130a262c3bb098905660f2815882a707940a9415583ca05520e7c1e1039d074e0f081d2886b079c21a478d876e)) (q (ReplayFast.packedGroup 6 0x17dc30c86250c4608446f38de31bd60c5418d84f707da3f3440686f11d9637a425884c70d9123b647681e9021207ac6e8802b053a228410c83170fd123b60f481eb1ba223b40844f0b8ab23c2a46fc1e9114207ac6e88109053a46cc46f50078a92433a46fc8a103d207ac6e88109053a00ac46f82fd0c460bdc8e248df83d2378c45081eb1ba2042459f829d0056468c6f588df042208643f488ed86ea3e6a108c21104c6229c10a82c70769237e59f81e903d63744084829d0056034423882ed062e0c5417a831b0432354c2f885f70c323f5427f8de7100e3f343788eb11bd21b2426f84c71bc222e620183c4915f0a74015861f23723e6a084c1e903d6374445081091aa600bc17d82f5053e471a453c26706b2098a084d1cb03d246d46f18ca5167e07ac6e888a10212237c27f8deb05fa188c17b88af076a0a4c13187e9058e09cc87088a7188a03545f548af967e07a46f188df09f237940f58dd1115e364445c8359118b0a7c13148b9967e07a4132827d06ca3114462818d1a0922be59f80fb111f0cc40abc8190301042608791cb03d246d46f18ca5167e00042f681af1b22207c0ab83a107520cc4182810908ae15340c2881986ca0992084c1e91bc632940d78d9106622cfc40d88191d421e3c80384f90226379407d869b09820604263818b0212341240fc1e92391055e0f48ca5035e364408791cb236a378c17681eb1ba2228400085ed115e23b427c84ff1bca37ac07d869b09820bf431182f7098a0ed42a6856b1bda115c40f888f239e0a4c45c854502ae08ec87051cf8bda0a2c8c7c26706561c62476c3ed231e046a457c1e9194a472c8da8de305da07ac6e888a102260fb4406887911da0a2c05388af0dae0e046f582f7076a0b1c13151cd8c3e473a476c1e9239607ac6e8829f11d9472e0f491b51bc613c48e583ed101a21e48e651d1827e34128e7c24321c1473627882ed03d21ba436b8deaa39707a48da8de3239311cc65251c78c3e47163f482189f6314ec7d84f0b88ae3c2c25a51c38d2e3e028e0c29f043146fe14f8fdca37b09fc8ddc33304c91ffe3ff881d106146ce3128033236546e610c91b784c60dd418b91aaa36b07a40f58dd100661894450829f2367086418b826706ea1fa63f48266a3630dfc09791af8b72075259fc1e9114207ac6e88b3f235b0a7c30f85bf23260de40ea8263005e087410c82f5235546a613e8264967f07a445081eb1ba22cfc8d447e9a356098a3eec7e90fb946ae1628359076946a60f481eb1ba2469614e802b22c3187c10c4b3f853a187c7cd82631fbe0d641bc91609333134c1e248b18c32192a10ac21511570dd413348a584e2098a450c1eb03c607840f38b7313323bec45a8af315ae228406a8b0d114700ac8d148a1916207ac5b98999116a2b5c59285e703ce07840f185e303ca229445188a1020204fc4558b45005e03dc0088133030600747bc48b183d62dcc4cc88b515ae078c0f38efb15e62c945aa88b1031a469c45280d5161922d60f381e5004a00548d448b183ce078c015802f004a22c45818b1d167e2bac566818d01aa2292458c1e703ca22c458f8acf160a2bb409f80d5114522c60f181e5116a2b9c5648b01031a04fc45848b583c2078c0d788c5116a2b1c0c68aca916b07840f281af116a469409f8ae8a35308dc02c51a783ce07848d151a583ce07840d780d5114d466e8cd83c6a3470a7406449f18c4227c28d0c1e703c6467e00d846b0131467622c83c6a3373b5425950678446082483387c8939b01a41408af2933307a45b1492783ce07840f289cd124e02a44cc51998cca199c1b191978b361d028cac80f10b1464e14f8266a32304741f6918f8f3a20427b3c0231ecd4636328855f08ad462e74d8ea107d61b3c105518981c6004c763809906ca069a8c3c0f50dcb0b0413146dd8636421c38686dd0dca3c4a8c2c53d0e1512de29c84b70a41460e3099050a30303e4289869b0981190e1928642a2ff1f7c136517d824605528bdc5b707021ba43a75179859a03d231dc54b02a918de31d8636a2ef004c0d549f18062146c1ff47b38f6605124d1c54b0e1904e64d18a7f020227c209ac135001604e28bac6991e0945ce14f90f4a0d311ac834517184c60ddc132516f8c261a1c33e516d8b1e1654261516b8bfe11b48b4c6870ccd459e3c0879901763ff408e42e99ae213246b642e785d20ea4173516584ea098a8b1c263043208748b0c275062e0ed28afc759078945761958266a27744ec53d4a2182c228828adc0650ec945663e3886ea2af20cc43751559ff212ca8a9c3c522a3200c0fa514f899222023fdc7fb078d45365138a6f02be2aba521c0fb0ad6060a51fc9d51486058c51f514b81c6016a8a4c4430ecd451e19e8264a28b1dbc3db47fb83d21fea3e5c1eb0f95450e1138208a283004c7a647d383d613fc17987d2950728dc5418113134944fe20083e8a27b146c181513b9576057c51a51398a22131289bc78101713b1e0098ec6a26b3afc0fa51338ab612ca898c06f08ad44be26483c4a25b00cc10d488b91160f12895c28b04c544a60d6828b01a1449e0178218909f13ec427512580423d32891c0250021202623988091061220e441882ca24300cc1fe511f84f200640ff5117802a445a88ec3b90bf9446e34e85fc909307a44245119844a) (ReplayFast.packedGroup 6 0x3724d3c1e103c6060c2b58b3d0ca215340f289951142028c0548eba8e63001c0f181e101262c7c0c0818303ca25fc5448b290bce17742f18b3109ce271c2c284c903321ee444d856d0e1e1c944e5810386aa1cc2049caf300262a2400285e70bba079c0f085e90bc607940818995149e028c04989a723464332049c1e503c2040c4ca81e312fe2a245798a4f02ba028c00c8007000a0ec41d6809316a22c240c191051ef22d040f081e3030607944ca83b1074e2ba44e481171372469c180409395e6004c56b81e503c2040c4ca81e312fe2a245798a4f02ba028c00c83b1075a2a3c1e287fd100a1ddc3cb804102160ae41a681ef1356024c4e285890922066c8a280dc949f00645bf81e503c625fc4508a4f020a457a527c3b1075a0794527504f8c32413a923d2410435491645087571d7e079c0f1905d03ee1164921c269013949062f385dd0c461894292510583ca078c4bf83b103c20eb40998ae91ef3271c547c105149f0b844d9410382062a245bf4103800a001c57980190026040c01b8ad68207293c45083b103c2078c1d981e515de040c4ef89f504a2096c30c8a8f041e04c450681110eae028c7ef8b02951f078c0f089df03ce032450080a71619293e1d881e703c2078c1d981e515a204fc01b8b410262293c4ef89f504a2083c06491051401293e0f281e115a204fc5a08131006e0ec40f383b301fe3de453e8a4f04a2083c0648a8f220b029c5844f7987620eb417041039d623afc1e2810303e93cee0f381e5043e00dc0308ac696cb44144034aef820203fc8a94ae98bce178c7bc4a8183ce079454089b9006e257a544c01b15e5269e1d881e3075a0ecc1d381e51512007400d8aef04a22ba45638af1044627d44d380ff05c229f2544c007000a179c1d881e103c60eb42f183b3074e079479d8b7515b600645b282511652088c4fa8a39134e057409f810116b22d1c54481831ef204ca56ec40d08062b7291fc31d062a086a91ec5f306be0d8c335523b881a1bc41e292190c6548e600c8287040548de20287d2a46b157425a52338b2606aa918c423004e0fea359c64706421acc172522f80b2017c2538faea45b17fc85b504788ba411a915c05f00b214ec25385eaa453003416482bf01991e962fd85f50d861b241b1831d0769149e1898537028e1e9406f45238a4e1764291522787760ee429d851ca44b0edc1dc85db0bb210ba911c317057e083c12c52218b7e075290fc023027548762a0853907f9486e2588ed59daa0f127d6c3631f5948663e38858a42f188c78d52158eea00fa17dc02f05f60872909c4f9096148463cb8804a41f129c079520d8b3e069a905c21b06fa0c5485752098c220802903c43907f948161c385bf03a5472e24e80f48003000414f91caa0bf101482f520384ca099c13b827105360ed27e7c61904721814190831b1f9e08028eac27923a9480633a91b4a3ff09ec3058666a3ab475413151fd8d263c128fdc4c9233547e62d887290e9d47de1c291f586f6099a8f9c5470a863dd28f8c37d115547be00e861123ad47b62dd91eb87021d3a8f4c5bb23cf0dec3a751e5899a34528f1cd5d01ee36827d8c5ad1f61042622e83c2800304243058000a3c316e486851d58546099400c8279223e473c8ea8202a3bf156425951dd8d0e19928edc00523af099413181ff04061c541ab91d6a3ab0d5c8ea51d98c3a19f28ebc37723ab0afc1da51d18b3a06aa8abc59903551c56101831d03fd0b7600a824703fd092625981fda2ae407a000d1cb052e228400082a3076a19cc8e881fd04f604220fec265065604240f585ed0cca199c396871f0b36386c3a0871505ba224410181fd0f8e005400e824917ee383c70a91d3881a0f0a8e8c10908b209ec33351cf84f2006488f831d0405472e08491b584f6098a3d7c00b0052418426185390a49000610b810904ee46d400081eb0bda472c195833106ae0ccc6d082031c36157c00c801d18a63454707845d1da611543d78822a3972cfc08451c981aa00fa80ec015046e40728e3c02b0c3e0aac10e51c59caa101472551b58c160422867c5950bd540760ff835f04013f3e002821a9dbf00cc1ff4b3f84ee099210bc29f114d04260f481eb1ba2042459f8623042e3d7a40fc35b04c91de63bc8804842f07a40f58dd1006600946f18beb042e101480e8de0842f07a40f58dd102122cfc3118fcf0066378c76f881f07da201c3ba8217043e00945f5802f236a354a80ec1e903d637440848b3f0c463f7c65285ed1f9e00cc6f18001203a11640128beb000a100420583dd0c06379a7e7cedf021207a40f58dd1167e188c10b80331bc600bc6a988a109e213e46f2869b0dda0c94133837b0fd13b7e0f481eb053e374259fc1e903d6374414f81e903d6374408488a1167e187c8c98263042e0dec8d54b3f83d237ac0f58dd10212434c6f18b3f103e433a59fc109167e07a40f58dd109e213fc27b8d531bca00bc7e7481f83d207ac6e8810921a6378c59f84711dbe207a8dcc3230261433e0f481eb1ba204248698de307da187c403877503d207ac6e8810921a6378c10e8217005e009410f82411aa6433c5f551b5a3a20102869c62521a5433e6f38d05081623b609f804091bf1bc48ca863282132cfc0f481eb1ba22284176810900560a7406891a308e2237c6f288ed0be2))) (q (q (ReplayFast.packedGroup 6 0x79c0f08a7312e6029c54a51458c36272289fc69b0a1e131289ec2bb0d01215615d849710a9410629b9040a20b10c404950cd8c021bdc32250898c021bdc323503587620eb41724f7583c2078c0c28b548a5f078c0f088c703ca25d4297853713ce2a3c4f64f5b8f4e1dcc7ba4887910e1bd2559c373146719cc54941b3956619d454941918366125c15d87f7073e06440ca878b0d0a3d6c0d7814483670aec0d941b9857614dc1898355206a06ce0dc81b703660e7c3c58685146540d61aa858b092e0aec29b83130fee17540da81b10ee63d6c0c68788a00723ec0f08a6506e23e045524ff58d0a1e2c29a8f78951f179c2ee83b1074e1b843858a8f0e113e260f088e306d2296c7c0c5e70bba0ec41d386e30e162a3c8434f79807212547bac149031a0382389c1e103c6059c0b1871313dd3cd60f381e112860aec5334a3583c2078c5348161143d28860f081e31441264e0f381e11286125c2468a670ce229824bec1e103c607944be8161132528ce7ad818d02890cb60f381d703c6079450d8a35146624e44c38a31065a0cbc3a883130576125c787cfe510d21a0253cca3302be29e277ec15f0b1629ea776c1e103c607944cd815f130d29ae088830d206a06fa510ca2114d5341e27b905296cb280440883e8848703e400580070486186410d805f0c960c6431d4b598b1e3fd25a0c00b07f60ffc2008b3d89e2486a598cd0720051d8e3b184b2963f272c9034b1d83b6077c0ec893100a6277a577c5ad0a3d2ba63d4816c90c7100c4314acf8a8a0562560c1770b2606a2547d1830e9d2a260978a718b720742527c0f1211203ca04ac09523a11aee19086bb0e1928e616380f4941b01ac0014a0183d6000a4fac2ff238d272e1fe849b07fd27263498f80938f2d941f349c58d2a1cdc39549c1908e1f024dcc41921ed26ce4118456935b001c77649ab8b7e1d3a4d3c4c9203d0a861508295076911a600d8468932f1b0c19086ca817b0a0487a8f55076e11ac00d809b017a027a4b8c60b23b525be20a8f3092db0f0c21e83e892d7132c259495f876e3dd24aec7930f8525660098ea88e2f19442ac84b31dfa1c5a49ac6152051247e34a86070cf217f2458c02d019520de1528fdc8fe3185c20b86030c911eee00380988f6744fc1ee475d8eba20b23d8c1e703c2228a398c3b103c20e9c0f28031026244f409946c18d8201940358aec8d832b9c0338b048d7f0a2c8ae46a98c3e0a7c33e45cd8c3a0fda2e1c1e103ca265c08a8a7089ab180485b4229867e0992107c223210506f60de806d161906f615289cd04c506ee202809283330a94064419783c2079407c8f8882830a9413340a38c361a6c2fe40938bce079c0f081e30bc60794002800715122bcc00c8013012624d448f89450146040407f896912ba13bc35d86bf0d821a844b78971062614dc1aa858b02822ba40c1896d02c2066c5ac8acf16a21ed4577876d04561bd20a0c1e703c225140f2891f03c624d41d883ad07660e9c099896b02262d045668b4715de087c1158223169e22c45a140a383ce078404981e5123e078c49a8af3002600645448007000a0ec41d683b3074e2b2c5608b291e6a028c0cb8ae9028225a458e85850a6604c40cc81bd163e06ec0c041bd83ce07844a281e5123e078c49a81d702ba170c922831104520d340a287a10fe106ee37491f883330e241c587b30339065e0f381e1128a078c49a818312da058458f4141800a0ec457983ad074e0ecc00c8f3500262b2c0498a891652065c1118f0f0452079c0f0894503ca247c0a0800701462b040f1893503ae2ba44b48585033249141a6819d0f720e7c0dd85cc8333024c5448af3000a0ec41d683a70766006479a801315962ca40cb82231e1e087c1158b350c32086403682ab1601065e0f381e1128a079448f811112be0eb41d883b3074e3cd44aa85c304a2083c0648959015a2c02051c1e703c225140f2891f026625ac0898b1c81272bcc00980191512001c00283b1075a0ecc1d3809315962ca479a81bd006e13540cc85c90b0a454c445834d056e1aa42e180a302ba03748a281968d532b2c01b83ad07620ecc1d38f35165207843544199800a001c57980190026024c0de819909ab2b2c01b83b103c2078c1d981e513be27d412884d5041e04c45068111163913560f181e113be079c06484d514010666579801301262b2c0de8037075a0ec400c83b3074e3cd45448b29000e00140f081990d5328e412885c303ce078403685cda3462c020cccb29075a0ec41d983a71e6a079c0f081e30b86028c0ae8b01163e066406481810f6e1f8c2e6908306a20adc13645cd83ce078c22c825d0139170e45081e703c61d5c82e8ebf08b2490c0f941bd95e6024c5448b2903ca078c4bf81e1132a06f40ae815f138200142e188a103ce097404e845920b9170e0f281e1132a079c06489ad09ab029c58041bd83ca078c4bf83ad15e60ec400c83b3074e024c79a801315962a2400284d50b0a06f226ac1e503c2265459488a107620eb41d983a7078a1ff475887770eae010405182231602469c78741bd83c2078c0038af301262c7c0c187310ad600641d883ad0bc607940de86a105d61d044d986a9139506f604981e503c625fc0cc87b70ede1ed441b87b10f761cc42558b1f03c2265400384d50b8617344d381bd071a) (ReplayFast.packedGroup 6 0x5760f181e101b627a40f38939032628a40ae80a70cf6280a0aec0db03c6064c514913b02ba160c51681e11eea161c8a685c114360d243a8814513d20db40f2898703ce24e446a81d714d628447c08a5706261da41cf876f0f7a037c0df80350072044c5118a2f07de3ce20c9c1e301b644ec0ae8583145a07847ba8587229a170450d83490ea205144f4836d03ca261c0f3893911aa075c0548a6b14223e0452b83130ed21dbc06f80dd007201c47958a2282bf0a94067415d83c6036c50d913b06921d440a281e113d20db40f2898703ce24e446a81d702be064451480a90b5629ac820815c83231c3c2ee83a703c63dd406d874f0c3623542f383b10ce22724196818f8e1a1b64916415f83c6036c50d83490ea207844f4836d03ca261c46a81d70e6622747f2830d062605760c78a10828b078c06d8a1b03ce24e47ba8497091a28c43388a2881b73dd445081e703c20514776815f129e06440c9815d07160cbc1b58f8914ae14dc0ce913b1dfa205c44b8899113a1e843b781b102923d6c0a3818d091a018c06d41b19eea05140af81e103ce253c7768191032605741c5832f033a3bf489d881711363fd453688990c9e0dac524836914b600d401b8a3d2446189c3208f51146106767ba81451dda057c0c8819302ba3e2452b853703c2078c1b58a4906d2296c0f3894f068e075c3398a31092e067451f866114de01ec2c481b110ce1e2c3b880dd08ea19ec53941b183ce07844a784972279067624b807904da1f943ef878b10be03843418035006e189c9118a3c8327079c0f08f75028a057c4a781e30eaa1d445188a7b0cae1964537809d00f62afa0c8c1e703c23dd40a2815f129e0ac415d8a490ce628c20aec1e11eea05140af88e31dda05741868313031e296a0aec145068e075c3b487ef0c9e05740c88f75028a057c0f081e7129e1a0451886710ce61d7c539419183ae05141a387ef02ba1da4327876f03ce07847ba815f129e078c06e807900f628fc8a6865b227a28c20aec1e703c23dd40a2815f129e0d1c0f18491092e4534518865b147e01e48bf414591f606cc0f289c303e2295c29b8753032605740f3896703c2299447d8f7503ae0eb42f18145156e06e415d849703222aec0da81b106e60dc43a085271526282c38d8035006e00e45428aad0c6e488a0a2c1e114ca2acc0f88a570ea6064c0a2815d03ce259c0eb81e303f23f940ce889d151a01e457e809d0cae44ec2c5873483f3079c4b382b1146507c60c9814502ba079c4b381e51386179c1d881d7200607c4561870d0c4e3bfc55b8f490c7a2a14030803715c507c647d81b38c0e2714925419383ca270c47d830d0626282c0c7cf8114ad05160f289c311f6179c3508145061a0c4c50586dd14ad051635081e51386051407f9035153505160f38967031e2a3415b815d03ca270c0eb81450b9e171c29b8fa314ae1ee4801839e828b0eb42f186a103262aec3a081e712ce063c5468079056e07944e188fb1eea179c0f081e30bd21af455681450b9216242c28f71229a2ad401a803707922a1421c84e50d3a18da0a2c1e712ce07944e1818f151a1af45568079056e1a840ae81e114ca3dd42f381d71f463a8c3da87b9006e1e8454281450c8606c452b8753073d064e0c98a570d462ad43528a9b03ca270c18981b303ce259c0c78a8d00f20adc350815d1eea179c1d883ad0bc60bac27781ed079209bc5568ff50fc9064e35081e712ce063c54682b703262adc3a8815d03ca270c7ba85e70762075c38690031e9218f45428aad06223fd41cf41b38d42079c4b3818f151a0adc0c98ab700f207944e185e70762078c557809d0366295c3868f490c7a3cec54241b383ce259c248818f151a01e415b86a10bce0ec41d685e30d4a1a8c54d8ab505d613bc0f683bd104d063e35081e712ce179c1d883ad031e44ec0ce82b905762a1455b8f4914ae1a947ac8a9a833b063c89d81e712ce07845328193156e196c557849100f606743b780dd014e02a40d9419d83ce259c0c7913b03262adc32d8aaf00f607944e183b1075a1edc7b791a31535064e3a8815d03ce259c0f289c303c2299447d8f750bce0ec40eb81b914ae1c3480186271ea221a47f2830d1f02282a0c7c15d03ce259c0f289c30cb2198455b8aaf00f616240c787b7033a064c07f8a9a83270ec41d691a2831f079c4b3849705763f0a0aecf7503c229940ae81e712ce07944e1838f07220d440c9834d031e0d545468a9b1576196455b81f9006e07c454286a11e3107e60f38967092e07944e185e701c23dc43c585330a6e219c55a8a570d06189c35d41f1951a2a6c0f3896703ca270c47d88a107620ecc01a803700722a14556876503f21f1412d81f10c6e1adc5b74eff8576125c77f524d83c6079c49c8a1b1eea0adc15d89fb0cb228c2925c5dd074e47f43a74845892e21147a84ab994ee27140f188c9157129de4e28f7503c2078c0b18167118e2ae2518c1e103c628c40af8a76957317741d3874f0dbe272252bcf7514ae2ae289dcf7503c2078c89d524984f60982552cec30f1e1d5a53cc15f140d295e0f081e314f1282e7ba81e103c62a9452b81611415491642086aea02307840f28005000e04ca32ec65d2021490e2ff8687245a481e38d8662a3b7184c81451a384f60baa8aec71b20512a562388eba92e7)) (q (ReplayFast.packedGroup 6 0xeb42f1857d0af615e44f789e113ca19e432e86b50e81050e0f081e31eea036c06b80d902c607940b389750a6e079c4988753028621a40a28a3f068a0adc07085c90afa15ec4f789e10cae1a044f540e1913a07840eb81e30baa1ccc07089ee828b078c0f381e11262075c0a285d50922125c4f0865b13d505160f081e30291050e06d8f7501ae03640b181e103ca078c0b389750626079c498875303ae051451f8143029315f42bd89ef0cc227820a1cf7503c6078406b80d902ce075c06d875302c6079c49881e512ea0c4c0a28a3f0a6e050c4f781478cb221544f54145868a0adc7f2414381b63dd406b80d902c607840f281e302ce25d4189853703ce24c43a981d706921ccc7f2889b05760adc3b889eb147e124432d89e081c3078c0f381e11262124424b89e10cae27aa06cc0d71eea078406c8607138a03840b088db249503860f180d90c0e2714464924a81bf198413240d983ce078c06b8f7502860584499816512fa0eb42f180e10afa15ec2bc8551144228643a080d9006e05144f940d99eea035c070814302c2078c2bd8a150af228640f3893301b2287424b82bb01b625f4189853701be06bc0a38fc30f4505160f18a151192079c49988a100720514509905d0c6e0f2434e8b9481bf079c0f18933092e0aec2f385e301be1e2c4338f510c5213bc1e48a12828b079c0f189330bce17a401a80391e22284a070c1e703c6035c7ba814302c224cc06c8a1d0b4e036c4be85370ea6051206cc1e703c6035c7ba814302c224cc2d380db12fa0c4c29b875303ae052406c89f302ba175441e87710ee6209444d816913f20adc0708a150cae27f43fb83730ce627fa0b4c14903c60ec41d6865914420d3c7ac8a0481c3079c0f189330bce17a415b807d01c2118401a8039077a284c320843882bb035c7ba814302c2078c0f3815d126503667ba80d702c205240f381e31266169c06d897d062614dc3a981d701b205762468671142d05260f1857d0af6288432b8a1481b300dc15c80d90baa1dcc06f414383c2079c4a181431e6a0ac43398a468287035c0f081e313ba15fc0f3894301b63dd44be83130a6e1d4c0eb81430292189c343884514cd05260f081e313ba079c4a185e703ae17a40a28a670ce2264c3398a610fe6175452388290ee61e9c7ad80ab08ee3de401a83e3086e297a0a2c1d710a9050e7ba855701ad036e06b8f7501b605840f0816311b606cc7ba80d701b6058c0f0816114d2236c2f383b1031e1c2206dc0d71eea179c1d881e703c6051455c870d01b605244be89330286057424b8495143a18f4509415d83ce078c49989f3006e0ae40ae80de8287079c0f1893313e600dc15c831103c227741d885e70e1a189c0eb83ad035e06d43438a1d0eaa3d4477f886710d21a143ed8143046207b416a82eb140905760f381e3126627cc01b82b903c227742d383b10bce1c3431381d70bc607943c3878b0ee6204c4338683143a18f40308a13157a14d420885d5077a15e42778a1882930ec42f380d715721c343138f7503c2078c0b388c702ba274c0a4868713d505260f081e503c63dd406b816712ea079c498803705720c440b488a103ae1d5424b8f5110ce21a43c587db01c208c47738eb70f261df4297868506221dc40a4857b0af23b0c0f7808681b73dd406b81450762179c55c870d0c4e07840f180db0c8606c40b388c7032106c645081e703c2075c0f1897d1266277450e8a1302ca169c3aa84971ea214d401c88670fda1dc4208857b0af23b620c8c3b10bce035c55c870d0c4e3dd445081e703c2075c0f181e502d2059c498897513d6277c3aa84971ea214d401c88670c9e1fb42088003100a057441e857b2115057606b81e103c6168c54789e6828b07840f18a3502ce27b206dc0d70bce0ec40f180db143e2ae47a440db81ae3dd42f383b103c2078c0b389ed14ee3d2206bcf750bce0ec40f381e301b6235450d8939028a0adc15c82bb13f627dc518865501ae295c7a4863f23fa1c2a06bc0db028a3dd40f18a1b03ce24e415d8a3101ae0ae44fb82b114060e540f089e903ca261c1d3853702ba051c08781110ff228420aec0db028a493489d81e303ce24e415b89fb1eea286c15d8a310cb6289c2c3849107220e740f089e903ae1e7c3d0889310761ccc2d58191145103660d781b71ed6051a06bc1e303ce24e415c89f70562280c15b89fb03ca261c1d883b3006a00e406c80d71446190412d8259050e0aac573414583c2078c06d89e903ce24e40a280a70152280c33d8a28828b05740f180db11aa0eb42f181450e1e064a0a2c1e503c6036c4c3815d03ce24e40a2803713ee00e4511803511aa179c1d885e9076606c438d8637086e096412d862521e106c60f180db11aa06761d685e303271d04303924a828b05740a281e301b6286c0f089e906da079c49c85e70762075c06f878b033a06c452b870903261ae44e28a07158a0d0c1cf41b183c6079c06d8939028a07844f481e5130e0ec41d38527021e04441828a10833b078c0f380db1272051406f878b03c227a40f28987033a295c2938111022628443748a2e833b05740f180db143607844f4836d11aa075c0c981b1073e0d144fd865f0db206720d8c1e301b6286c46a8f750eaa2b14518871b0ca6067636f85fc832707940f180db130e23541868f811421) (ReplayFast.packedGroup 6 0x2144356471b853e11d2389c5f11d7e21040fa81f70d5e087c134872d043219d433446df914e0ed236ec11f00211b6675f8eb1108207d41e2862d0d591ad613488c48d570a7c07046a383d2214c76b8223207a18fc4ad465d880a0f1232ac4f71f2d110e2f788530f8e3b341e384430005173e018841f0a0e0ff22bec7c503e90366663857d01b115ee112863a8aa3169c41a885c81b3331c2a88ca501b2173c2bd8cc919620ef42f985f10caa17fc32e8c8b01f200c435a84c1243a2c7a32ec5111915195617985ff0caa201442d8871078e116466282250de2082c86486ab0f9219fc3968ebf221119560f48ef10b4e082c11182251792326c00980271e99169e03780028af7169c32e857b198e330c27884fb0be217fc32a8651191600c41fe8401078a1ff440088471d961b6467191110d451b6611290aa8d4731fc64d86818ab625aa2bdc4f10be232e465a84fb191200c41fe8401078a2004428857b203e17fc65b465d8b4e13c466e86550ca2339c7aa82810cba0cf44008c9f1d9644ca32ac1e90bde1f1c140865c8b4f1a043518cc70caa17fc66d822518fa0b6488a85a7203d1a8e65c8cb5096220ac42085ff196e15ec4d3468199ba19560f486531f2d173e6598cd719b217fc66a822524762f1c2e78cd30d0217fc66a822505e6082c3e48ebf0ca91a0635a8c8c8c770bcc10590a71fa1173e2ff8cd521ea0a2c34045799632134c58040d9994a154406c85790afa17fc31d419d8a06130206cc5cf0bfe1a8c06c8cdf044a100c1e287fd108e07c206cc5ff198a089420185870b92222c0ce82d705e2036235ec403078a3d7485046a399ca338435185868d7743741e246b581f21ad235cc3c51eba0faa35ac5f50d67004c76846a585b231e2329c1e90ca612c2351c2d91905197e111903d041218fe134912a8b9f32ec65c85ff196e100c1e2880110a2407c2bdc2d918ed15462e7857b0aa215e42ff90f5051618fc1128cc709a61d0c4ad8651190918fe66f84d318fd15e62bc8cb88aa3154432f863e8cef16342f5465f8bfe43d41408cc1051619dc32f850f198519de0f48cdb0a1e1d0c32e867719c5197e32e8fc1223118fe2a885ff196632d465b850f0c7e1f1c0f487430cbe32f2342c1e90ff645247664681844a07a488c895b0fa217048494655a22a31ea2a8c5ff21ea0a0414585511962330432a865d10023b2c25985590e86332a32ec5370be20f1c1e2845908020ff41fb8005004e11e4079809a8cab13c4258882d1d364464662463f8be206c41e28655178515ee6518ca7195a18fc654857b0a1e17fc65581eb0e86197465786778f8e197e32885ee8cbb17c40d883c51782195620090f68c7f132431f81eb09663b34329c82b1d6217041e3464f804e108c1fe46478a1e1302321c3c7088612ca320c51b09db00c41fe44eb89da177c275463f8ab21d0c65745cf8bfe173c65c8cad0c77337c11284030c7618f614590f48c77256c10487d10c6f203c3e3896c8c5301bc44445d583ea1a9c31945cf996217fc87a828b194a15f466285c9880644647e083c48b8f280442945c5889a47ea2e0c441088a1d8a2d3c8510f8516963288cca8b1315643288ecc8b0f089420191528aff331c2bec4d318f115ee2698c748af3134c63b457784fa46ea2b8c57101ad15d60868f4b03163e3a2a8c4c90996320229bc273052e098a185c06d0615036615780d88423079c108453380de3fea297c069208d149e2fb86b2896f01b48054497805a1eba248c1e90ec90aee3a98788831f184c0c74169893205a20aec69702b9037615d80dc891b004c7b342158536085223bca39230d11d68d990d285270a4c45244618026452a208c61521990e7e30a90888207162c081425780563fda12ac257075e09521cec27b12e10e5607c913887230c648be438f915e471a1c6c5ad096d0e2e0f091ac871301bc8c643738c3a42121b8c58b102d0db61be87f881c300bc070436b8c16447a1b4c37f151102561b28094832f00c40cb43498c4a3b7a1a3c61724610d0e3059238865f0e1c4d5432d870e4882189c62522410c4619389a2861b0edc8f942d5895245e215cc60920d10ade193863a85230dec8fc426f8c2243520fcc02f20b102462cc809083e3100c0dfd18b0c6506e626481b5a14213dc76d41b38a9a13c426241b1881a0f120cec1eb0806082c3e88e9b101e1f1c42583e9087a0f020c9c32302a9064624e80f0831f1a1c32341698bc2179424d83dd07b6059630684e882bb137c26080071e6105261d283af0601037624b80dd1f2a44f20a3c5770bae15d20a2c4cd1d99050e27f83ea81c3188c17f821c81bf16443a040db86ba1c8c3a040d985221f7413640d783c2078c7ba80d701b2058c0b380df01b617042e285a513c603844f783490e66226432781e303ce07844988671227a27aa070c1e103c63dd406b80d902ce058c06f80db0b4a278c33b88c7033a1c6c2fe865f04c9037e0f081e302c6059c46383ad0bc61c3c0c9871281b707840f18f7501b6035c06c816303ca059c4ba853703ce24c43a981d702860e241b589d7028a037c4f7873311361dc424b867313d5037e06d87531eea035c06c816302ce07840f281e312ea14dc0a1838906d6275c0a280e10fce0e340f3893103ae037c4f08149028e28fa0a4c07d04d905160f081e3118e)))) (q (q (q (ReplayFast.packedGroup 6 0x10841fe48a1906a201442f4867899617c400587c71066217e84b83c48f5f13ec7cb42ab80163f8c15591c709060da406847978016120c0a08fe3054a03441bc8a708ca7107c28283fc8797182c1e5457f80021d9a1e5c3cb0afe194c340cde501f2354a329c57f0796264c68286070c1217fc6f48de11bce194c45c457f8afe0f2c0008de50c0e18242ff80fb1bd237846f38d911a0a134c201806f22bd15fe1e586070c1217fc6f48de11436379a1e5c3cb0afe181c2ff8ab7156a1a04304875d9ada03e4724468195360b6452981e909a6100c2c383c522a62014400821f141a214480f868101f2384c66189f51cc11a066ae91a5191515fe1e5857e8ca7200476586808aff07a42bf8a4d14da18244508a9c8aff07a42bf84cb14de17fc2bf8a99114228f22bfc6070bfe34b469588b910023b2c53489b68797194c1e581e90be2002c5268a6d0c1217fc7248e4b01f62aec03787571d7e445410f82251c1e08641458a7913f632fa1e5c3bd0ca607a4003875d0f5e100c30383cb09a60b6443383c50d76161c40284730f2e3b5c2d38003021a3d2c034818b04d2288450e809701f623ec0718c068797100c08781e907c6397c55280fb00de169c3ab905d102220143ba845d07d20f1442f8c6b08e211cc2bf83cb18151ebe0f48a3d09a617fc556806f14463b9c3ab8ed918d21e4c75f8a068ebb07a454685ff0f5e34aa329c1e90ca62af452684cd142e21543ae88350896000a55ec65314d92aee3048db094db182469246538ca607a45364a4b8c0e34b2329c4f903d228f43048a4b0992194c42a4ab9899a12ca55bcd7501f2397a55acd7301f239724d9c06f08e628344d949df82b6277a559cebd0192099c2de8aaf86f20742556cdb701f63972552cdb901f6397a54ecd6d01ee36c2529ca5301f603e46a64a9b9a5203e46764a999ae603dc6db4a9389f2453a547c4731d6a215a42ac4f910a92a3669480fb19ed2a2619c826690ab17bc407883310aa12d42248766943328646754a85888e12d253dc4f910b926d60ad89b494f311cc03147138e262a7253bc403102529ce15290f494df100c1e288010f8e3b2c2f7896b088e1aea536c40309f226c4535844d10c529ae752881294d31324899489d913a3b0a533c80f13e529963058c4494c30cac0a04a5f80023b6252bc4d30db12956822808694a735c407b8db4949b18243038e4c949717fc7254a498b7a0742523c5ff18d128fe61d80fb18cd28f630385ff1cc928d63058de0946714ec02f4a318c12318a516c59d0349270e26589c2945313249094a27998e27ec70b4a2380ce07a416c8aa493af275c6ba4a219b4227ec64a4a1f80ce000a50ecc5313f6308a0d1c1a310330d6c40c4a1b8806205a4eec4cb13b9286607b8cf4942f133490948b9899222e250ac0670ec9284e1768f5e816f1e0405b4a118a82151423047cd9e120fa205ac0b50f9a3a62505c7d11d3119a61408f5521ea19d43344a0788b215d2502ced91dce1f1422c87930ae9280e87481f493ff01ac3b349fd8dde18ca4fdc00b134d27e611281f493ef00042f749f3844a1f143e889ef83e618fc88c435186a2066a4f5d1f7067d27a610e83170431279e071805893c7038c04b49df821e03f24eec4c91a81275e07b8db89387132469649b799da03dc67b42f785ee08724dac10f1e3d264e4c98d90936313e476e8812935704f408549a7a34e17c414e8fdf04ae46dc7cd49a388062fca4c9c0f71aa5261e10c821d062e096a4becde7044e37424b8c2252229259e14e90f48bab08ac2ea495d9bd2134c682494380e2036249cc40d0456420a499c6011989236e16c84cd11b523ee03880d9199915f6248857c91c73fe488a48db8216257488a48c98f1e3afc758919d0ae922be202899890533b5c88a455189f2154240bc4c9102d0f2e41485d70bb617648c48193079617fc217419381c6002c0038192914b10141f447638ab601bc3b148a18ab601bc2668762832711840c9805c913b48441e3489b82a20162445c4050d75222626987fa90d334ec60a84cb10cf08ac09f840d03621de40204829801620a242fc40b045623b242ac4f907d915d600382d90ae921167a5826910770a94131475d89f21d7490947598eb206c2414c0e31d7a032c1c181d0904f0a0476348258ab6169c41a84ae902f0f147ae88128b93100c11285c90c7e222a409c4f907d505460a881550a9201723fcc53909cd1fce2eb85df0a3d1fbe04b809b0b3a069a236c46d0bd51f9e2d790d68fcb14441fe47df844a088c5e447dda2b21ab23edc37d04cd1f2600580070846017a3dec1e303ce025a3dcc18b02dd1e861b0835f0f420eac1b0835f01e6025a3dbc40321e51ed67f083e88f5f100c03785a70ece1e9e408880512d91e8e40883ea8f43027c251809681b345cc06c416786ea1e8a0b1c5f30be21e820b0c16102ce27640b18a5482cf059c53c4161940a2a6c0b08a4c8f470ddc869479f86b6069a392c7250f3d19a6334809f06ba48323d0c501243a13023cfc35d0e811e2e115923a8f1300bc17a91b904351e1e54c8a4b022626c23b9c02522811dbe3b78a53022226da3b8c31902a91dbe08b811513211da64da811314a10a26260828909891d7e0a989b48ea711e434491d88e6b07d4352c6a5198d0a262c684ee85070a2414183b48e67) (ReplayFast.packedGroup 6 0x31d62648ed514d115c61d385e3075a0cfc2b84c1585ca2fce13d8202978f19446914bc38f8e06c25e0c55908e2415a5cac621001e3c6a546cef11dae27ba37bc6f7151a1b142cb84e68f431e8417049e78016001c4f34b3980d606bc55f8ee6963f107c3808644949b01ac0d78a4d1dcd2b166dd80f71aed2b0e3779008957f1e6c08e4abd96164754610452793ea08e41d68527040123ee26588fa956f2d0c8ea8c3293ff22d44ff4aa580da01a46104a9b89962d0254bcd7901ee36f2546c6f70d91292e0958cca9143132c4504a3f881a089c0d8877911d9289e0f58a1d8996002c56285ee940b092c2118a050f911ce636486c50e72139a50dc00f20a1281615b864a93ff40748718237222e086c10082bd06fa48fc1da49fb847247024fad09f0472080490581fe92bb48fc85749338d3a3c1a433d1d504f21ef223ac00b08db469c14e8474825704ac23647978d961b0c19091848ecf07ac4ff457580de1d9a085c26904bd030e1e5810b1a4e0f2c0858575018603dc6d940c38796030c0858d6e8aeb042c1e585750bfe39522bac3cb0216030c6b780f91ca6132c2f985f1001e2aec8788de305b21b644158a688557210480f410b8186042c4db80c302162a6c30389c30f2e07a43b1410b8216030c15585ff1531146e13491468557030c0858a5309961e5c005893301ee2b0c16c857510ce08944378da1203e0aac28d8dba9267030c0858a5309961e5c30389d705b21b64433882b10de25ac80f85591aee1d0c6bc410b80de2574085451b8be2481428d410b8f2e030c49980f90c0e2adc240810b18cd15d63cb91151dae15d24aec4cb13f61e5a085c4d303d2042a499c79702b603f425580c30c0e2adc16c84d30bfe2ad40f4806f15791e5e3cb860b1a091e5e06187970c16264a3cbc0c30f2e2276265881580021d8a3cbc60b0d0119a6758864380022052320c6430bdd04ae005812a8a370bfc28d86690c8104ae24182a51fc604ac06846698436401c09a4575899627d206cc1eb1db1030e30580c301b22ce2061c60b0186000407d80d90be2002c0038d910b4e181c402895d078e0f1422c845d080215d462245c586ae0b92061c0d90186182c6f245758cd20fea25cc40d20b911b650e879688cb1194236448185b2134c2ba410b8eca281206cc0d909721204037810a8903120449984b902b6043c3cb8c788aeb117444e410b89a6288c26982d903d2002c003876500061d5c76c87c5100a1e3c22c9115078a042c2ba821f080204f409f85c4890312e406c81e9141a01ac40287650902286c2ff89f31a55286e0f487570f1e1d943e2800b000e0b642698a23222a3b641e2810b043e088c22c8401027a15d42e2c05f177d12060f484b900d61d943e2875b035e24cc2f88a1b1a2a120410f81f304d2171250dc1e9097201ac3ab878f0eca1f143ad8a0d100a06bc49980d90be2002c00382d909a644541e2810b043e100409e813f0902017c5fb4933897203641e58d2700de134c0f483cb14463b643b2875718ca11643e2878f0ae912e606c86a103da030c08783cb0be22a3416c84d305ce24cc5138205143603ec51f850f097236ec18382f3152d28fe00583fd0802454c111822517c2193c5564a1b9b6a2a3450d83cb126601b450e8cc2944f030c51f80fb16aa289c6d04a3f81862e147098a2787961c6c4994a1b89a60b640f487650eae3ab476c87c50f1e1164086857500fe28fa499cdb301f6394a389c13f0215036606c81e9021e1c4c50d8a4b1266289c4f9493382b61e5c4998cc694971c4c10280d903d207b45528a2780de1d92510c40d11d9286e38980d903d201ac3b28bc08e271c4c3038a268e271c4c06c81e90be201ac0d787650eb61f142e2826903e6087c24086071c2d1c4e1e58aba8b8b07a40358ee70f5606bc132826306560a2c0b880630876111c50d44818016086c10c82ed144111ee240847b0bd505e63e388211f3e0f0a06ccac301f6030c3038e5e8187000406184c901b2190c2e285ee81b3000406184c9157d030e303860b1bd2292c2648b1f0c8601a40378b950e26181c3058bc313e62c7c03486070c162e5452584c90bfe01bc06c83cb0be2001c6348e551b6e3d5414090f5168205e4061809697872f0c6d08a1d01b12f0e1e58e10963f292c26481e9157d292e3898607163e385c5258643178327cc51e4b95972a13240368001157f2afc76c4b958c16181c6f4806d03d2000c41a8b95099212cc76c84410d092e560368b1f83d2292c001860713ea2c7a536c45d078d27ee0f48a6c8e27181c305871300da01a44fd80d88c871f1c41986428e270004303860b077a1c4c5988a6d0c161c4c59cc3cb1bc52afe00185c110a51c4e55f800100061d5c76c8459106a12ac1de860709d60f2c00589f5096610ec72b860b0c0e0b9c7d08712963f0f2c72b4abf8c0e132426583cb157e2ce438d45c58b82171257ec1e90ecd2b9e00080029497132c5254ac59f2e1f1c84a49ef844a27ba561c6071b712afe2648aba957b1b643ab4abb8c0e395a552c3cb1c22395c6f1860113e6395253cc2690516444a538c7d1041527360038af3139a1ef2537c0e3013129b600189f481b303646114a4d8f5605c2510c28b22cd28760058141054a120c0be80d0943717c4005806d211d27d62f888fb80162282282c5050843)) (q (ReplayFast.packedGroup 6 0x17aa672cf3107ba14e48674c81a2a20f0a63ec1810b66061a109c621139108461098210842b009410a4a8f80da2a3a24bc69d092d1ee630387b893ff00944ff41218c2e048258fc617163d0a9e30282a6943b181c65649f58c1631f24dbc3bb22351416310850490d7187c7af46538c2e194a0aec60d02b9063e2ff818e88c3008423047b1802e21aa2e7c6170b9d193e30b864e871f1ec41c749a78026038c010805c90ef0ee475c433b853e458212bcfdf04ae3e6c125837506750a5e14b83b490cf181c79f42f7881a08ac8e4424b8c4600ac14e91a705ee092a324c22521d5157600c88668a4f00ac4d344758c0a27d2236c03308d90906015861904810a9e004800d13e9092e12b829d054e1fa2114d00d1055000e1148003136e132c1258a1d0aba030c00784751532100c1e288011d9645d450a8ac488eb08a400189b70996092c50e855d0186189c6408ac509ee12c44158ebf1d620f1420086130002192429384750996110c43b8a0099671cdc3354c81818631de0078f8a93871a1c32242d585aa03323b1c45d080631a2114c0c304521d8a3dcc73718ed1d8e3dc889d00021574061800f1a0a2c943b18d15242e34bc27b885d106a28341c78c788ec701bc2ae800f0ec61d944e189f3230634aa3dcc24b000e349c2ad84cb0f7225aa63bc2810cd51ee6037882f10561ea475883c708b211746328f5505020cac3dc809e845315740ad84ab01fa09ec63b8c81045132a63368662990319bc1314c7799022a5613d87370cc92a4e09e813494d7003c8c148558992100c80c472d9d423a6c1f48cb3041117b626490188483469c14e8f9b04ae098c19c8241235508de39682690cd5085680e88b5046e445c1388214800729ac26588550bda000c27c85c11fe129ae001855d10aa17b45498a951a56100c535844d13612a5600791831a592a4e2f684c90b822a4a42ac00303d7000442a40038496349c0f585ed10ee000a0f5c24b1a4e132c0f58e5909f629de2588a29906627da0f5c24b1a4e132c2ae80c3001e07ac90b8e1083d707ac2214a1f84f6451a440c24f065117be0008a1e8abb15742f78881152d21de265844d088a21da440c5ef1a62132c1258e5b09f2000444085c11f2d275e377864a8bdf17bc358c4cb0b1300042c446498186003c30985fd0d0e1924322821f222a07cc4eb82690d62199250ecdb301ee35ba17ec5390dd90a9e17e82a70439085610a83b48bdf030c2f78d05164a31f22f7c00b145234bc2f78d150c3e287414f821704ce2c9463b45ef8aba2a544db84f90ca226dc1798001018617bc4258863101e3a6c69583eb0416184c3438cb2945315744db8a950186003c8a2861b1a5a13245148a93105a20ac22c8ea11d7e3ac453b83c51a561004343864921fe199a63bc33722c52d062008812942b13dc258455d8aba000469884cb0ec5281e1df83e508a115766548651140e15740008b4118ee00040618b251a0a17bc50a91d5185531de2ae8001168215740078d1518ee3b0442588531a5a3b2c74d8ed7246a13dc4f78d2f1f1a34aa654c15b14392d062658ecc9537000463b49f58c3227d250ec00b042e0a7c30f8267143a0872503ca07152b092c6934a4b854a0504513c8a713d528761ba833e94270e9c19f4a078aba25ac76580010ca23b0247dc61f1425092e255861d04951ebe4f78e668d0b1cdc33146419d363afc4f7453389f618ea001c00308eb132c41a880510a625ac22083c6849711d4299810f01fa092c32084cb11f604ac000800300da332c65286510d091906061800f1e7e451c640826911f63b5c09587af00da19023d7ccc71e963292299c533113a11d2299c4750002092c4c98533143a2a5a299c8fb1dae2a6c061800f0bfa3cfc4eb8f4b04d2099413187230cea199223ac4750002030c007800b0a663cfc54a8d308a6700044e18d2d0a6604ac6548c7888eb11d44db80c3001e281c2648d2d1e7e34c432887ae940f11d469789b709f6000444085c10f5e26da450c27f06620992320c001114111d6061800f139219040008f1b08ea281c328855918ee289c70b4a0799ca028452544758186003c4e486411902132c78d847519ca15644b5882b0f1e3afc5a0806d00d2331c6528c23140e47ea5a0c651168133960008ccb00da2282320c0c3001e00044e48f1b1a6234b426486510c822d0250ec6511439213e16480f28f5f00040618d2f109e1ebc2ac84c91a6232b46964ce38ab620d4411909b2261335e25384388a4f003c2fe89931532149c8f14ccd8d0e1922659c21f218d32be18b8302952b194454a4cad801e3cfa655c7370d9508a607b800f045121de43b896a995301b42e08ed8940b0a2c8b7411b827e046a3e4c7230cd5092e06183bd001e001c63e827b0496320235bcdad01ee35a2125c5fd0bc617a410187bd08de1adc3354121940a193c12581210f912a562f788331529329e41990ec845331f413d8c8110da0e9c1d68228952b21742ad806f15291bde34986f69903001c6404ca384f62312642c28122d51d7e0878035027e1d7a450c00b1141320663e827b075a0ec47cc45278016001c34385269143000c4504c418ca23822299c00b0a652f063288c4096832f045a049fd85a227f4364485f8992217a54ac4f1152a0ffa63ec00704f6475a299cc75080214ca63bc4c91d99) (ReplayFast.packedGroup 6 0x267c4c885d30b960e6c1cb8035023208c43ea87d7112621841a782b3134219644ce411983ba07644cf81df122e076c4ba88b70c5a18ac4ca899d009a011432c8f471e3a43643638b6c820f07740ed81d912ea0d6c0ef8917116e172c1cd8397072600d40f7826b0fc21f8c3eb889904620d3c31689a1132a167c02680451e8e06a205ac1dd0086076c0ec897506b6077c48b839b072e0e4c0eb82ed006a01c407180eb011643d47a18371131a0a2c18b8991068609b44c587e103de1f5c583822d00da02d2023c1df008607640ee891703ae076c4ba91f104ce3d54132804706360c5418b898b03b207744c8899f03b625d42e885cb072e041c4d08f1d069e225c3b686f50c5619cc4ce410786ca167c0d540f18ab605b2025c2c70dc9011e133826505820d941da40438632010c1bf8391024617640ea830104960c12021c31903b60764021854502aa008c08f80471eba012c463801080a712a4166404f87ca2e92025c59900a606940d5835b02ad011e5b280910b32207c8bb4043824e077c0ec8043000e005c009804f00962d944a5894d128a068c0238049097e48cc0bd8156808f077c0ec894b16ca005c00380f10b263b7c02340f1903245da023c1df03b216742c98947129e0efc2568b928087076c0ef81d9008e252c4f288dd0086041c18c8011023e05542ef85e5034a06ac7a383a107560d9412f8301053a03c2083c1d9008e077c4a581db13ca0c64029c0eb01163d0c1324047808e0854093814900920eec083812700a6085402381490092046418c81db03be076408f81550bbe0544028836d12621e7c77e81a682a305542ef82b70016076c0ec8151223e0b9c1088245048627b2122c5df0f3e022c132424383b6076458e89d913c21a9c1df8b9a8423076c0ec8f5f011e27b44e989d913aa1a9c0f78b6c82930c641db8f5080a7011c10a81270632014c08c80490dba3cc208cc3bb01f6041e00884c12246008c34d830680a7011c10a81db03be07640838049077604644988b1d00a2014c4e981491d52047c15b89ed0c5a0844121864b045f186c1834211972e2ed42698b328293077c0ec81db023224c40288043063208bc122811f02aa179407882c10292084410c42458776049c25f85b11e6508be02881270632177c2f0815501e2047c8c083a50582130418185f721c104660938319034a177c2c98155023e12fa083cf3107c210045168b1c809301245c98b2f09a62eba024c049164e13345cd40498992132c59b4047824e17cc10a8107098217d418c81d703be07640088027004601240238043056e252c4a6894512a224ec31681190c061934117894907ca2e8459584cb172108be33a868f23e21b7a08ccba5169a13e45d641078be2049c18c81dd03b60764176800b023e0f2c0aa854907fa08bc5a48b2b175218445b382d9020e04643c84215824e0c647ac82150be217cc2fa8601048a002c08f822f08420552122c1df03b2004426080230092011c02182b7129625144a8893b0c5a2ccc5cb84cb175908be1e580c31721085618c81db03be076410a83a1045e24c446380430022047c15b829b06c63f5c182422f9032085618c81d7042a091411787db0356177c2cf81550d96008c796422f83ae08540ed81df03b21f6418c822f110a3d0c7aa488584e603ac04d47db83b6077c0ec87d99262231c7a0424583ae0c64170824507020ed2122c271048a07fa10ac319023e0adc14d82e1042a052418083710fb50a6e36486970d2603f4183830505360d8619b8266845f3d6435083190ba20e6c1cb81db03b200d47ad83611152047c0aa82b70bbe24fc0288f5f163a274c4f6862d0dea22143ec822f046208140f68f6705c21b2434983069ecf0e841804f5f811a474445081a4927f3d643508f5b06c222a408f81db03be0764498805d012a0db41314361863217441cd839703b6077c0ec80350046011c02182b7127624c44a28951012a18b40ff893d0dea22143ec823103de24fc1b082e09153076c0ef81d91ebe0044463808d11513d7e0ed81d91eba128c237859d0b36231c7548faf059a19927aec1df03b222a40084f5b86321b760ef81d900a6015c02488a90db93d6618c83b70c1a3d46798805300ae012436ec6dd02a129c68ad8a7082331e6408c4f1d83ba076478e89909e83010c00844dd89ba3b7a5b2c1dd03b6077c0ec8975009624c20f4c1e90806437c1f48ea116ca11144254f27844e102c3e94371862a3d021a9c68b23310ad626691151e963b0c08686af056a0d4c1368f2706e10aa615482fa9e9b0bfc017821a9e9304ac00847878c2e17f23b7c76f0f0d3cfe2c685b10bd53bce77981f4852f0a8c14b4f3b9e4a367c2ac8d969e4b157c7924d579aae13e46ff4f39805e04c279ac01d24113c7e78f8e390abe369a78fc5590ab636ba78cc58f0ae53c4600991229e133c2470f8e23099a345a784cf092152346a784c4d3099638d2524c0c91492033277fc59f0e813bf61b28260859b0b340784eed8d2e002c26080050c1a34ea76fc69709853b762a387069db71b2c361854706421c2a4e1c5ff13851ede0f487b69db317fc3438ed58cce198c1b38faa9da31a5c26f84c09d73102c7ec4d3b9a763cc275ac06908ba1152752c4a50cc53a8e382854b026e04cc1bf83029c130d5c1704d3b87c23ec42614ce78b5e))) (q (q (ReplayFast.packedGroup 6 0x5bc2ee85e90bc6056c2b78573032e121c2a68197170611cc34e83bb245a2e240b8880b10ae0fa42788401081640443b58ad682e31a741dd922d032e2e0c23980690bce0ec40f381e30f522074228845d16fe18245928f05136e06341088b8d0e16187c14d816d126e28ac3e88b730d9e029c74c416f80d2043c0f381e103ca035c430832b16aa1cc45b9802f1e720bfc451813305da2e3458684f10fb2065c5c2855b10ba20b441788750f522074769816f02e206540db829f0c5a11c4228845b00f61b5415d89288fb307940f0873116e600bc09984f103ce228c58680690fb22e0a463c1e703c20a947d24731840a1cc45c1886116aa0e9c1d680d7067e0cac03483b103c207945928a01086220442ad8b8520c2144c278830310ae04c40148b0c916f156c43141fb87620ecc10181fb0c0a0962459cb5b165a063457b48a9915208bc5bb48b1901a21e47e848a98446089c5b5489995ca48b42058bb8912f08443e8476583ce07843b2489390c62c4a01dc03b1245221e1088a0a910b3a84159487f89e2065c5478b828377179c2f483e30375218e3f184b488633b4c3d4836c837710c40dd476b83ce07943b5486183c2078c0c1485389e212da1eac3d5098521360de821090970ec41d6801d0c22257c26f8c14904b088c2be481f844608222b8d1750ae1206630683b723f91fb620b8f208fc72b9c41a45718bba15c23d1cae70f451f8622e86dc8fb71a6487847d988e60a6a3ebc4f909fe2eca3eac61f21e11eee27f829a8f230bcc5c6478388e62c6a3b6c3e915ce20423b5c02300b51d965488957015229123b0c1e703c2120c45845c3835e07842e18a588eb7079c0f187ba8c5b079c0f0878312e504e61d883ad05d6078c0f2840d15a22b8c565875b05b22a8431681388eb7134c565822b081a29f43538a8a8eb311cc1f4475785b208ac09c46f58bba07840f185e30306060419e856c8dcb0ec41d683b3074e2be41168b128dbf08443e246dd89a6297a365cf4b09a61daa363c1e703ca08541c884011d7e3ffc0304001800229c2347c00122b51a0e0008eb88cab000432a44438002110a2e3c0010b8d15d600085748973000425c467580022ce232cc0011365195e0008f568c9b0004756462b800243e2314c0011419174e00087588ba3000441245a78002169a2a8c0010aa1172e00086288b8300044314145800205122cfc0010b8112de00084b689d3000476644a980023aea21dc0010ec11086000908e8737000474f43978002405a1c9c0010eb50e46000875686db000475b436980023b9a1b1c00110a50d3e0008ec0859b000442642b38002212a031c00100c50a6e0008ea6852b0004767426d80022932135c4050429097e1de82458bd2178c87342438d4a2c22118c3ad142508be115822716c108b60008fee842b000482e421180021d920eecadd15c210145d341d78a9a0cac06b41cf858a09620e6c54502a506a62ca84e8834f16d42904191861a1c2a0bdc40b0c6646541f541758b321e7a0abc78f0e2505562a3908682a30dfc09b81ce829307440e9812f805204da094c71f0e9d049e0118130823f1264083c46f0b361992060c5bd03a902d630581fe809f17c4331404b894211ba024c8dd0021011e30881fe808b022c7d74043808a0dfc02181d7008e3d541338265057a09fc1da831b062e012c0278049158207740ef8929012a06ac49085d703aa031c21d89228093010c0ee81df008a0dfc0238f5504ce099413f82bd03ae0ed418b831b0096013c5608315004604a409780590356005c048859f0d8e12fc0248924809f02fc7d785e10355012e15e837f03ba076c0ef8915017e3ebc7d485db009e008c0ea4047808a010c0ee81db03be011c14080b50096245205ac1750345012e022837f008e09d40eb827f076a0c5c18d837104f6010c0ee81db116625ec4c4897700960da40838021018202d40088129023316fc0e840b583b607744c189850ba617441cb8035009a25fc1fc862d07ca2cac2078b6705b21fb4443404b83b60774022837f008e09d40eb827f076a0c5c021897706362624459828102fa012c002804d12fe18b402781c1170e17fc3258619045d013e0ed81dd131225dc4bf862d2362014c0c889850c9a260c1fc804e8097004475480231f5e176c0ea4047808a0dfc021839b072e0e4c0ee81db03ae00d41318047009602fc05a88b312f2041c0be88a106e20ed44bd831b062e26244bb81ef04d61f843eb82310c5a25fc0268f76820f0dfc0e681d3004604a42ed9091002102d605f837f02ea0d6c7a181cd03a60c6c18b80230252175c2ed8a4f22ee063c91280108097010c2e5839b072e0e4c0ee81db03ae077c01a8915123605d41ad8f4306e20c6c18b891d125a24640f7826b0fc21f8c3eb889904620d3c315892f1256167c32b9177013606a2023c1dd03b6077c1608295122a05d40e985d70f3d011602181dd03be076448b8047009602d40ee804303b607644ba835b03be245c45b81d71e860dc418d83171322267c4c58107131a097413d898f0232047c316862b044a26544ce804d008a3ea432c8f47234a3c7486c86c716f1047e0ee81d9133e26442e885cb072e047c4d08f1d069e21fc37a411f83ba076c0ec89750ba617441cd83970b3e19640d4899d1fba1a0c3a088610d42428a08cc1dd03b2) (ReplayFast.packedGroup 6 0xcf40de84590c75024e0b7807916fe097c2f185e908de0f4403885e70762079c0f183b31df61ef41228231032e3c4c433843904b61c345db84ef0272024a0cbc61d032e48b40ee42318bc617a403c846f04623d52122c5e90bc601e42378f55075a0e9c19f8695171505be2f485e300f211bc0b78b7e83af01e42f385dd03ce07840f185e90bc611bc1229055000e025a04ec17f1ea901fe22d83690f5601fa03cc07916fd01ee27c829a80c709b435f806280f3079c0f1807900f6075c04e8aec8613187421041d780f60fcc1d881e103c60eb41d983a700fa290c3ad86e880fb07840f18a430de901ee0de845d07e600dc1f9807916aa01c40f081e3228e0cf452182690302000c13d86e480f30fcc22d803b076207840f183a703ca192c033803708ba01f403c8b01031a1b7446689e113022c64089811110da28945079241061101e622d81af00f209ec03d407f835e05ac0eb876480fb019c1c8877b0bde201403e8b01078e06342bc808704d21baa03ec06708b607840f181af00f22784116818d15961b1c590407983ce07840f1807d13c201e44a3407d83ce07840f1807f00fa24c2372cb690dca1b1c56f46eb8c0e32ca0afc47102bd0c2637583089017157c136476b89f6218a03dc1e703c2078c52089d500f624f23b2c1af15d20db21f9c1bd07e51ba60018af887e70fcc325c1e703c62bcc04ec28101390fce1f98b7f08ba18ee1b6881d0b872e3c328845503c2078c2a68559030603ec5c245338bba07840f185e301ae3f1c0c045218ca23c2a272c47109510fd627c886287e70e9c1d6833f0bba178c117c57301ad05be009822f02dd0f4600487bc83e308940f84313898e440a144c06504a3117452f422f84be1ef20fdc40112bd06663a1845b16e6066430e80010772179c0f385e903ca07ec278806107ea184421c801500b2004410f80c317322e7431d8b9e83f72dcc3c8803b07620e9c18085e70e1a07840f28b8917162e343788a5d137e044c555419996e600ec5a283b10766094c01d83a706020664117874303f508be01d85e70bba07840f18a430e8614820ccc3b100760e9c18085e70e1a1874128879103320a2c74c884d0fa107ee3c885e707621c340f0822f05122e240fd8b54851307845b88b5116d61bc40d78a5c845f07845db8b6f16ba07ee11281af146d066630e85e707621c3401d83a7060209447ee81fb03322d520fdc3b10766094c7ee861d00020ee42f381e70bd207941f9822f0bfa182421c805903f61392117cfdd0bce0ec4386803b074e0c0412881e703ca1a7427287b117122e2c56b8b8d170a08bc29942518d321bb20fdc5e7000e13041e882888333079c0f087910b8606bc3b280ab128100061d885e700020ee430b90510e861c240cc83fd000a193c18983ad07660b9437485f30c96094413d81fa8dd30ee430b8f1289cb179c2f184e507620eb417181e116aa2e2c5bf8b63170a2c940d784c905b229420ccc0010772185c2ff806080030004189803b07620e9c0cc86e9060906667b0800080c300ec2f385dd1e361daa000c1e703ca06640308ad70002116c0cc88a900760ec41d3830110162dcc3a187909017079c0f28a8112a600e44d240018332000400280b584f602d2000c199077200dc43f80110002184445b400183ce078c77d81e50332018440588dd122a245c48c8001118e2dd248cc8c715b500061138000922f231c5874915918e2e62000c199000123760f381e31df62bd4463c0c3116f09ec0ff400183ce07840f280d51276246408880009017079c0f2806100760ec41d683b3074e2b345a18b4f15d62c0c4058227116d21fe0f381e5033201841dc803700760ec41d683b3074e007430e83fb10da480443f8acd16862d3c5a388c7160521fe2f385e3003a13bc0f381e31df60794030887f11ba2b4c5bb8b2315e22c2c5bd840d01aa134c4b448dd83ce079403088dd15922c5c5808579147d23762f385e3003a13bc0f381e31df6079403088dd118e2bec59a8bb701aa04fc269892491bb079c0f18efb158e2b2c57180650dba11648ff48c783ce10341138093116f03544aa487f83ce079456d8b0f17322dd457a8b2901aa089c09f8918901700ec1d883ad07660e9c5668b4f081a2d1a0ccc3b103ce0ecc0f2825904a6009c00a805a806f079c0f080370042066201bc761006d1f6630b83b90076179c2ee8603205e3e2c3b5c9b70a411cc6034870b842227ca36ac069042100de3a180368c5b079c0f088a300760ec41d38300806f2b5c5c181e703c2228c01d85e70bba149442687d108b600dc3c88b72806f116c0f381e111460ec41d3803b06122e340f381e509fe25844dd8b73006e082a22dc03b16890aee0f381e1033106ee75f9114836f019c108419780e2179c2f4801b2209065611181f482e3225c104416f83ce078c0098098807700ec5798171170605bc579801300362b5c0dd8b7e82e3231c586806d03c207940cb8031170a05c409986f509e222dc5aa417180762bcc003816f85021ef201dc5dd0bc601a401d80f701f22c945aa8b850ade156c06b832b086100ee01d88c7161900ee0b7854d00d217740f381e103c617a40f280a102e22d540c086f5067a065c5c78b83090e1944239887f08ae04d4099881b05da00bc0118ea11d362dcc56b820b01aa00ec1f441718142)) (q (ReplayFast.packedGroup 6 0xdc600485fc866b089c91d4001800234ea180c00112b90a5e000829685d7000467242e380023bb215dc00106e10a9e00082a6854300042324283800211d2136c0010e35097e00089f484b7000423d424580020a0a121c0010f4908c60009202845f00041ce41e7800248aa0f2c0010541078e00087e883c300048d541d7800247ba0dec00122c5066600090ae832f0004835418580020cd20bfc0011e6d05be0008f2e82bf00042f5413980020ed208bc0011e7d041600085f107fe16bc4e584c102c619da06bd049225240da047c08f147102a60e390c4810f19a41e3407f800218842c684e70a1e272c67383fe80f3156c21d4061826600ee18c8158806f000407c8017083214441fc83fd0be217dc03f8f31072a45b424c84d719cd000603c81e303ce467c579803708b206f422d800115ce0db441a877d02be13e401d832b01ae09942a6826904f612bc592808716c60414326403b87c617742f4806109561bd400582bb090e00ec2f3851f08b613e40de8ae7104602a40f381e112ca2c32000c001006e06f403081e103c615345738823030a1164054c33d00c206f42e140a788e620c201bc139014e04e405480370a9a045a01bc061006e218209ccb0d00c202a40f081e3027200042a68185067a057c2ac8b8e82bf02a45c2413980c206f457388110dea001c03c83cb08e61eca08bc1bd08b62e1427c8138815301840de81e103c603ec52188610a9a2b9c0548823161a00040de8b8f08e6194422b40a9837a2b9c40881bd00c203ec430854d000201e415d802106da20740f081e31486116c1db80a91faa115c32883e917761a6c44c40a983c2079c0af403780160aea000c001170613c422d80370226045408b861d03ca01e40f387b100c200ec2ee83b103c2078c1d685e3074e0c044ed8a5b02de002c07d902f0ada02a47f582e482df018403c845b076207841d681e50dea3b4459282e501fe1dba08bc0792096189401981e503ce1ec41d9829f1946261a03fc5f107e20f7201bc03700c2079403c81e70f6213c41db803b076207840f183ad074e01fc002800b00661bd40c183011da20b9405486030c2e1fb425d85fc815301e41d883b304b20b8c79a83d480ff018403c84f1205e01fc30e8fdd1fd60a7c0cc407f80f213c4817806103ca079c3d8803b07620ecc1d3853300fe189414f886b130e0c14373819680ff01842788079076e116c01d83b103c20ecc1d381e50602096417183d5003a00440bf899b022e26f201bc1e500f2079c3d884f100c20ec40f083b3005a03248178037114618b4299825904ba0b8c1ea807d8c223f12000c06100fe06f4592807d0016116c03c83b103ce0eb40f2839317061ddc3d887d90c3a000456b8feb08020e5c17288ed05da087c79a912d115101fe0538b8300fe2c9403080fb10c206f41b6881d171e079403c81e70f6206f4328845708aa11c422c8ad7037a116c09f839705da02a45868b73124e143c3c840a983ca01e40f387b100760ec41d981d700660d24923903f071a3edc12d40a78ec22e0a03fc03b0bce177403f851f0ec205bc2ee85e30ada01840f081e3014e224c03489cd0305029e0f381e5125207844cd80a9014e273c33d89ae82df079403c81e7007617742f3807f0a3e1ec422d8b25027e2b5a03fc5dd0bc615b422d803b076207840f183ad074e07944e88a75145e04445548301164a04fc07f8aa315ae22d417040618bba0eb42f183a7045e01e48d0806102de116c122807f16be2d6c27f829b08e6097a03fc07907a209140b7845b04620e4c750803704862bfc58d8b3b031a01fa121c1430802212c118845b09fe00dc1228061007601e41e883931d4209b426f816f0bce177429283b103c20eb41d381e505d60c143b78857048508c6122803704610f46122826d098e01840b7845b07a22eac5d18b5b09f617421e8c16f08b61f5c1c983691d423b2c2588857006e2c4a136c45b02de179c01d85dd00c2149413683d1006e1b041e987d707262c34750885687a71b0411843d18d3a12f2136c06102de179c01d85dd0a4a01e41db845b0bc606f4799800707be100401b823107263a840a1878307d108c60308b5b116601fc588406184620e9c01d816f07620c142ee83ad0bc60184117c33f045d018603c801d000a07940f387b1076e0ec41d9861d00021f641e9825b00c244b41ea82e2846301e41d683a70462035c19f826d082e0002136c3a70462079403c81e70f6200ec0b783b1060a0ecc1368f63016909b630e81e500f2079c3d883b10766096c1d683a701ae0cfc01b803b02de0c147f5912d033306645864231874e00ec0b783b1060a079403c81e70f620edc2ee85e3076615cc2b7869d04da18747f585fd0c22096c89683d505c60e3411842e385c60f42136c26d00f10fce1db86090bf90b8e171845a87ab22a45708ad1044a2b4a1e8c45b03c2079454142e385c6045c08a8f0c85c7116c0f081e51352044451d426d8c2e40a212fc0371609091601b86c082df01e4304816e84630ec41d9825b075a0b8c0f181e515ae2d8c5c48b8b0eae2c920b7c079076e15c403c869b02dd077600383d483af143c1a4419780f218440b7c3b71e0904e64318b84813b100c10a409381b6199203cc1bd01262dfc03c84590dba2c92049c09303c2078c2f185e900f211bc0eb809d0302) (q (ReplayFast.packedGroup 6 0x12844c883b9076e21a4006800903fe014c3d046bf8012181c39b86650d7e2582434c547085d014e02e805f00a6152c15047a193220edc00486eb0c0e1cdc33284a10d2a1b0c4a6832110d2163c3d0846e90d3181c39b86950d8625341908e0913891f9e3f384f909f6355c73b88691d191f9e3f384f71add1f9e5ed8d5b1b161f9c6bf49918c0e1a544c885fc909b13c434a8a1d0982181c1b886eb0e6e199425084590d86253419082d10b62057c380854b0a8e1be44b0805f1e620ff4751884d1ca613fc60d8e071d261f9c73e484d9ab2358c6c08d7b109a2f624cac94d0d2a181c39b86c30cca0d5c190868b0eb5264630387370cda19924c7c6210a1e0fda14cc29913ed26364a4898b8ad2057a4c4c29704cd03864f8867b01c12616009887690bf1f1c419885e93071a6c2624981a2aa3d2a03cc06f00f125fe305855c92fb11748fd497b8776358c4bd85891ad625f46a583b71abe4444619825180d209424bec97b077620546b1497b8776358c1db8d5f099633aa24cc40b0931023e1528263011e03324bcc02d2159200e01080e314911e96034845d07351bee45788032229191630b84170c06191458f86fb0a861e922dac4170b690ece39b8f7a81470eec05143838c1a0eca062c3bb01220cf47ee8011031203141c191ae92ef0ba46778d7d0996361a4bac22b07f125ce09a813701ee074a4b4c27f027125960078c7c8b730eec006800f0772148c2dc813092c30b2c129495f910a050a4aecddb17fa08ac71d419b9a5234b42648d248207040c0cd4283803a0a0a4abc53b0a7a270a4aac5db0bca147a4a9c069087521c616c901f044a20a4438495180d215fa4a7c40313311c1e76e870709ae3cc24a6c6950c0e32aa4a5c4df1dbd04162f9810492931314261850b128f136c0af47d98fb2407a4a2c5f10bee1b224a0c49b094e032a49fc0c30be624f6201887f204516d630183fd07f60f4c30185b4834f0ff40d383fa83bb183426f869707b207747984457887a0aca1f3c40512da0f9c22b84f10a9a0f1426384be83571ba47de835b035503c60ed81d901e10e9e32883a6927700a47da447988fe11e249bc65108e60e9a498c4c90b111e767e8811d0f3a21f2497c54d151d24b62d685729257100c24c443588064282079c43501e6128c33349298d3a0eec85b492793ba39ca23dc47300da11ec1f049258bca3ca2491c06d042102de03280d5016e0e4a218c06708612486260891d87fe272c2d7858d243a057a48dce5f0996393215dc357057524662a38708922f0afc1d783a503c516d62da82ea922b180c00b864f20763e1c1a385390b2a16d41e9815e82ff105c30b86030a1e1a6c1fe83f7000a002c3f6817f09890a9e30282a71e291e1e1dc878685fb150c17e48ed8fc612c23c6c45d1d651c4e235878c83f700743088ef903fe0b4410f871311da131c0fd48dd8de2439415948cd8ca2157c21d40ab8156082235fc5f50d7d231e13d80b50d7f099413182030e2a0afc35f48b78c3a1fa47a784150a2e057a45ac29704c51ed620587b5200122ce8a38a791fb922a606a803c914748f4101489980be0164253842e8e37060c38d818691272f0c4f947dd8fba0f1a43fc4f121760f12096c12d0311218623990de8123432c2b59147067a02440c3484d880a088c640484b854a3eea3f4c03107f51f9e206822b19011ef628887bc8fcb1ab43ecc8410c85041608284c48faf19442e040ab815600fa3dec5f3098a00c4082416582ca139a325c06706d10fbe160920e82330e1c08c43558a760fbc325419b8b160d540cd47b3867e0ddc13147b18c1a1a5c83643db870a1d3a07ac4db07b61ec42f085d707de182423483e120da001400b869d0d36121c15285e107de175c2ef8525090e1ecc07a83a50e9d1ece06380c887b70f6c1ec80070be6130a3d8c4bd097e17cc83147a58c061fb476487f1000a0c94815902e8f230f8453183d88f07187488e43758a76057a0f0c37503c10d761ae81388efb0eec2d8856c8edf003400785bd0b6a04ca3b2c06914bd1d8619281388eb70ce409c475780da12a2390c5b303a51c6e1bc81d48deb048c08c46e9935a3e72372c49f02bd023e251808e8d8f152c193870882530dec09446c19e261c8406f46bf86ae0ddc09c467788ba437a180c55908750a4e14f82670c3e21ac1ba81bc808f00740198625043244b479a804706fa0c02118c29302720cdc118464b893610da171c8852141072626f82e2818f07240e080c704ce229c19f463ba1f60d3a316c6130bfe33322f5c61d1e7917a64be8223045638522f3cc03080630122f1cbef13462fb22eec5c3180630142018c088b8747142bcc40b081a391a2b8c225181114ce2dc851c89df35846b484f71ac5126644283e888f711641cd447988f2057a23ac46b07c105460a881d288cb2cc46f88e0509a6342a22dc2d918550fe669582d91cc90d261ac818682073e14081425b8c4a0d244e585af02bd05fe2d7858d09ae096c0af817f207100ee099813b0a8a00ea1f8c029038204ca1efc0310fc908fe74c8ef5023908ee11d823f02710f5660582d9179d0f4e24c842507b90f462da83dd09320baa1dac4c10fce13121d9c69709be00021d8c3bb0d3a3c4a1d6c5390a390e9e2ac84a8873b11cc881439780da11cc2904001800213021c6ceef0411) (ReplayFast.packedGroup 6 0x3b2c7588391089a12ca3c5c80503b600cc5468c528c8f03042f984c70992191c63347018c12181c52380a5018217cc6358c6318da1c04633885f177e10343c58873098e1304278910090bf31b4523860718d60294304870118ce0304013810509e2318c61582d914ae21cc880470198c631ac2f884c90f162efc013885f18d6318c264886f08b6407a2eac2ed0e01103641f8ebf081a08ac2ea923a90ff19441b14817a17e248c3e846e389f623b2052ca47014a28c217fc6e31fc24082052c60718d6319443f80a511a6319c20185f30be2132445c88170ffa211c6368c351e9a0bfc10f86330dde2cf4376487f98ca28c40528607080631ac0dc8c668faf13f43fb46bb818217cc40787c710fe0faa0bdc22b02f5029651888d3014a15e60128292814b1f5c1de8a4718ca2efc2bc822b03621aec3fe8777108e00fc31885d3014a03723ebc4c711ae17cc06084c109e2291c63287d718dd235e2f980c1098213c48658c3b148e319420185ca91a7291c62982251462319446984578ffa420422b81e891a73a6c104828b108e3a842f8840307d218c42388ff2919f04e414b9164919711cc036876c918f03042fa80152245076e06081da918708941798a02913f0eec7c64887a2f647b41ff486989ee1334476484f88e6227a426ced1129613c449741db8a1e04120ecc1d903b605b241cc06d08e610143b6479b80da03042f984b7217a297a251c7c50fa2197a1bbc6df20790d761bb835c847f00a4068423b87723d12077c4a301dd047629d851e816717fc8b440b184764382057c60f1ec902b6056823f023a46443cd80b106d102b6056881107da02cc0578886815b3bc450080ad1d311fd623883f6810309a406980808fcf105428083fc8f7b1f8c55c40c18c1203023d0c4cd10291dc60378c928ed319442bf4739a22a3fe48294193832618e629f84608a8f01bc38543a58ab6157c731421d843a27a44c383a506090f2e0328368856f088c53f40c391c62ae2060c0c301821ef465f87e71c9203ec6d8806b03c2383c38585ff0e7103063f380c30f7a32fc0608e4d0c021ce40f08e0f00da1c2a060c0c30f7a32fc0608db100d61f8c3d080c301821ec46d840c190721a8425587e703da1ef41e580c31c8e17c4005815b01ee2a743d084eb03320b9c16c87f5096213c427d83fd1c9e1dc42a382b70c721c343b483a301811dc627885f30be21bb419687690a921dc23fac0c30f7a1fd465f484380da2b9a41cc4ab0332030c3de8cbf0796391c00585f107fe13c425887f59d9601b41b447e7818628d23dec0c3079604ac72347b383c2383a3d8c55b15711e860618d248f1b002c071880306f203223a8c5a719c51ce60618e4a8e5f156416047258f660992380c6f121de3f420dfc40b044e211c0df46f784ce15dc0f246f582be139c23184138d12198a12dc58d243a096a0b4c169082512e6034845d09711b8e11581f4873b13241ce46e18c021bda0ccc6a1033103162b580c48bcf01a43c643018ca20c022bcc5790bcd02a62ed80a88d7f00b47a44387870e404a338c4cd130103c603780f08527085c149425b8066096a2f2c61312ad024600380908b6b137c3d845b18c16231a2c2c37f0de90f4e30183d2806f009c01b45838c3a42322b7c6131385152e2d78f188a5300544ff41218c0a0482282c48312f113be07c87bc8943164439242a98c3e0aa2237c0270a090e2e1c7838a87e31a5439c43998b6e1bb202ac4a700aa213a1c3c01d0c223e4c7d6866a870b002c00382198c2e16d20f0c61f001621ac14f88c5043227a40f082668703000c707435f8c3a13b2170c2e10d910b0651484b483ff0b6448d40bf8196121405f4199833613342698e48830b132c32a41779cae3e846f141038e6e1b12080ce5909f23982079c4ef01e638bc27c8e3681e713ec27f8e2881cb065c83040bf88fa057a021c5b10e5500264a680090d2a181c39b86c30642010a029c5df0bca11ba021c35f04ea04e419c8267070a0662004c6950c0e1cdc361894d06421a8438786eb0cca12844c8800907720edc007800d077607fc02980bf0ce216fc1c389950e562d64237815f0ade01c4294854b0a8e056c1f8817712e6025c34580f3027200d4021834101ca040c47f890d120a244446188390b0a16a424581010732210a072c8d111ae234c46588cf0ea2160c39785a909161fd205fc0531322003430387370cca1a54361894d064219c408c832d017e06141619098817f014c08c815b0d2a181c39b86c30dd61994250899107720eec0ff83b70d421c3c3958b5902ee11bc03880bf1222040c46940bf929a014c1c386950c0e1cdc3618321065a1bac33284a113220edc5ac846f00120464395817701ca04e416f85f9001a0b0404b80bf043a16fc0af80e30df21c041dc845905a21f9c42642c186420dfc35f40538d2a181c39b86c30cca26441dc83bb03fe0034007894d06420b0402983810d7f1b8c18242c1827604cc2a586e30d0e436a0ffc53d0dc23eca029c94d0d2a181c39b86c306421bac332899100a607fc25083b70b1e11bc1dd800d001e19c42d88729019615bc046818083ff00344e2867106ae0dec06880cb058204e2029c6070e6e19943a28687132200342fc86070e6e199434a86c3129a0c8402986bf0ce60872029c6950c0e1cdc36186eb0cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cec31b46e789ee1cba31bcd9f0ca20d3c765896b19e502166dd8da1010a36d41448d910dce0bb4514898b0ca237345178dc90fa2100c31b498b931628a651a83bb14560bb450983071e7a00c42388a2514621e9451446e785121b9a3bfc45d1875021614480851b6a36443bf8a35131707c4159477f946a1dfc4c54a3185663a6c4fb806d02f21f2c74c845d044a0a2c87a8c3e931728745128db68eff3cf44c58a3108e216f4868877f0f4a43d45128c3e810b0a240428db48da70bcc369488993ee208464c8473014e1e9422c8888946f116422e8889987a0a040594085946a364404282b310ea3a6c1dd85ff0bfa1a5c4448a1d0da522264fb88210c863ac41598ea1077603e44448a3701f20eec6d98be108e6008c3d28f91187528de0368db308e60f9a444c3631dae0acc74d865f1b7232545f08959187633dc22e8888810b021451ac6511b7902164fb892301091dfe50e8f3d131611c42de87a521a243d461d4085946a32541b1877f05663a6c0168e99051643d4453826704c60cfc13483791876032422e8069010928d650e8c9514633cf4063898a945f2ac46e641f1908e36dc0f88db2945b117484046e7877648b4373869706fa32bc0aa4a2b81f20c1a369c20b043e063c37786d2943b0bcc6a649e58a222792430c45d10c1215622e895321821fea35dc45d00d202722e4c4c907390a261448dba88870e742658cfe873b110c2cf8a5f089a466a144c2891b421aec1ce89d31b6236cc27b85c91b6e21546dc45c98012131c2e48db693a7364c6cc8d9509ee274a1cec6bb1b6228746d984f71b7206e41ce8401192a05042b7862d054a0ce419281e2943b00242638db309ee40642008a1d078e1ff443a86d0943b116422e87b918751aee6d88a1d1b2228ac6da89b71b6636dc11284030d7621648558db89457219c1dd8db4943b0ec46da4289851228746dd8da11b6236446db83b910ce36e4264887119ed287650e8dba924300c4288839501f2248250ec289143928a664d8c3f12b22f9a512c2250f9528766d083b910ce36446dc8db71b6a26dc2778d4d11860b6467b42899b62287451283b91e2636e4264872702823d5464a828918751f2614087c91ea928964b08db4943b0ee48284a1384461f2a507c29f0dcf1b9c8b74a0d8c3e3faa505c13123c204da4fec40b05c51d267658a1487a71a1c354874907a6121a0abc157105524be27b892e8a2b006c235901a85d70d8c32191071dae20fc26389fd03e905563168155031d05a600b86210832009c1fe81690a2a0baa501c3b71f19237e0fa87c110ea440239cc4f70816237c810473380620862367c4cd05b2445439c8a030f861b3c399411b89f60bcc08d8ef5217d05ee27b817a93ff44bc90c90aa915f19a445745b38b6600ea13fc27f04c127d634b83bb209d27c60bd8ac305fd270685589c103e9278634b8797098600244f049358d3624d24f6c6010d2e3f6a4f2c69701f200c44908e9c815f0eec05749e18b2215ca4edc60f0ab9238e34d88e293b318043c349d5898e15344e246d18ade1bbc36849d38806170480c85ed0ca2131c6cd80091b3d15862b084dc883b009c0af8479083a42b24e8c0c10a1e44fc06085f309821d0c3a490d6939f2a144fb49cd9ffa218a02dc5450a82016a4e5c35b0e3e3bfa4e2c51101f212fa4e1c403119526fe328855912a502b617980ac86eb16b41ba41c7838e032a4ddc473193d26ce2ac855f1b6926be1f283c482a3054409949ad898e2052373c5bb0dcd1e6630f91c281af13ec0058ea10f323a6c1f6847101ad231e46385289353144407c803100c1054e0ac81530632262a23fc47f1ea526965fd8c19044a2fc24d1c01b013d037e333866306ce037a4d0c0f90a1a00a40e5803a8873176c21c498b81f23baa1eec84721910e1e00380c107b904ee13d838680c3018409d43c981f6266c24f83c9082a262c25f499f81f200a401d499d803a16c24cdc58f0b2a12fa4ccc017224926562a084e6897b137c34b84bc932300148174987804e005c7f645c5a0261c542e24981818217f24bcc49f085d251e29c89468b6b183434b87970b3616442da446989b611a24bac00701823cc20eec41703b925ce30b905092c3185c1d8495781a22abc133442788c6109c4a6c0171f4d24be53b902705c5246e1db8fca922309ec809490d89be0022482c6090d3a119c26d856120d923fe26992450c8523b634e815f032e1434262425b8c4a130412d84c490bf185c4e5885f07f9238e311913f0a1e096c2604229845212ca1a9c35321391b9e37391ea91af165427344398bb216b421c83f691a7132c52f48b185e640dc85386d690e729541e147e989a6021a1eac97507a91b9611386308a2f1fa47a785170dc9217e20f815e9087186c1974233846608d409c41a99e6206a41ee4813874a2a5c2ac8db48ec30b143b0478b9026409c909470189ee215a36cce270ab2387a323c04d08ed12c6037806d183d076e01381da81cf04e40f2802101ce292212dc03304b502960528a6488b70bcc27f88b1204506c64538138814b181c6358701148e02943048c630c8e06c45df802703b6319c013860918c617c422d84b109e20ff42008fe30f16308a22dc60918c620ac22d86d88f170f14421880483631824631864703621e2c633860918c606c43e389f71002) (ReplayFast.packedGroup 6 0xc12015c02b007236f464a841d8ca209821a5c29f22de47a48c94039871e00e2015c02b06961ab46c8802b083a00e2185c80f10420c2a20ecfeb083a36cc6dd8db91b6a13dc2368db70de205ec5f08025071e21ac64a82ed08e63f32236c4f70482108625b8c94883b1a741f942fb89f21cba16dc0f907f50a7682d89f684af1bc41158632843b1a74490402b843a00ac12b803884b72b9c40883911d62100c4b6857e84af1d2c8c98217067d08f60368473095108763a1802b807200ac10e823d1b8613dc05284b7192d08f611e803904ae373c2ac8651071e327c4dd875684af13dc25b82570ca20e3c650425789ee27dc32a883309961cca11ec039047a36ea125c02f052508f627b84b70496029464d84030d7a06e411e424b8482325211ec4c70012327210ec6ad1b65073622e895282f31174210402b805636d2042c06d04d500ae6d88085007200ac0e68d91043a1a6c1dd89c90bfa092c0bc421d8d360eec4c082db1b6507361da802a837b3a844524085805636c41da80390776485c06088e30a4e02144e48db302f307346db816788062bf43b6843d042902161da80850776059c90b402b805636d2052c1bd04ad00ae6d88039005602940bc821d0ca237346e49173071e2f044308ca0843b27dc407821d1b6d06f6017829d05f6229c0de421d9b66100c32b875908ba32544b38c3a83f3181c260850d13c105e60528a35007227dc2368033192a01b48b9877f02f1065e10f85d482c701b457e40a5805600e46d883bb0d3a17f40b18db71b66149c64a847322e6437c22e80a482cf149c6cc8d95138632420b1c29f0d3a0eec2fe80c104b6142c01981631242434c10e875313d210740cb83050e76059a015c039047a1ab40158dc11b9619446e389f7104228dc1c7872a83c71004368402b8d5a08f401c802b1b8636fc6e2865105663a843548d4f005e07e414f82a903c64702354c4ff10ae0e3c64b402b8d5a08f401c8dbb07763c4c6de86510c820094017802b1b6627dc40788290d0e3f5423886a890532f5464384731149145e23c85168fe31a5c4ec47139fd20aca11ec23d07621c4c6e0472b814e3262389cdc70072090464c8473146e0a7c8e6905f17c9098649189f6847b00e401983b91e2608f414f87270e8e27a44b4826082cf059c39546ad84da00e2320ca0f10d510e62658cf482170b6432640399b42042c01c84390d5a190401c810b0956366c6cf8f3b0e250d2e34c83f280730d2c1db80390fd71a4c7c146419b6a0d2c31b8038887319041a580390872280c2558dbd136619446dc814519ed1cce8768d008c830d2c01c89351b6918de34d83f28873180c1db8f1a869736c41a5810b1b7a1564328834f1d9625ac67b43fd80da24da1a5cdb1021600e41a58db5021600e41dd869b0bfa030416d8dbd0ca236cc15986431d423ac449f8db686970d2c1da8dcb1b8e19445258888876b0eec34d8f12869717fc3c3869b1b690b6e287869b227e0ed4260891d21ae009c21c42898566190432141cd80da01a44a184b082171d0c01c408593a226da01ccda11b76042c0428d91051212ac01c869f07e500e625581470c1a00e40e6834b1b7a19441a78ecb07fa005c16d434b9b7a19446db89fd1b65073630683d117c2088c6de86511b6e190c1a78a13107e3b2c50e8031069643b4200907e807300e40e68dbc8887194439741cd8ab219446d984f7039a006c1a78ecb088507362ac81cc807324546de8be10ab200e400d86370fd900e601c8005205e13c40e6c86301df01a461d4039882e24543f682190e6641e40e6802d143a0c1c0778963137a00e455343fd87fa2f8a221c4f7053240c425742899b22042c042828908861ab651a854b86c63b5c6db8db912e233da221cdb508860212144c2890d5a10ac2a546ad9b7a19441a7885110fe3b5c301854b2076131c6dc8cf705b244543568631843e275a144c2891b69152e6de8be1044636e4318887e83bb105c30181c909be077481f854b07b11c4e328814519e51b9e3f88f730c8a41ca32fc4f710c5110e1db860d1ec90fee26f8ed1129616d449642898d2e40a206dc46b08d20a047aa80db0cd5042e6dd80851b22042c2218feb1b6e08941448db8832b18240ca43d1802e009c4dc841907a20fea221c08508860fca318c82919ed110e34e8db48217042c6dd419588d61f22085c0851b22042c0ca42db925e36ca085c3b720a23c4c085871305b636cc6dc8c3b00d221a467b438d8c5a41c42b7410b97c2088c16d8db309ee1c9c0a08c950e0211cc403838d1d7e0a2c085903c85b724546dc8be104460a263678cf6832b36d430189b6810b36c404284430512021425581951b5e3c7c328834f1d9625ac67a4195851202140ca863105b518de26385888c631564328834f1d9625ac67c840d8ca21b9a1fec4f721d90b6e68082af89960e720cac637051202141578dbd0ca215641a78ecb12d6190c41f8eb11d7e06545e58027069610041e1845919f608940f9863104d219fc16d86070ccd065675f8195081a36da1a5ca2907f90b6e4ff8cfc855f36f42ac8651069e3b2c4b58a2b179621fc77886510c863afc32f41958446284c0ca903d12b60bbc178834b05b60abc5ab8b530fd528ae3278a2989e243b24c5c6870bfe088c81e820904d20a2c059811f22dd18de14480850956)) (q (ReplayFast.packedGroup 6 0x8443e28223222a0e4c3bb8cc70b86322c662850f14423b4465f403b8d3a00c41ca85110ace13040a8803b159e0e8c390407f820a2f14296810501e21a74267807f00de1f8c2e1ccc9198a322c1128897217d14b608280f108bf2584660436f9ae642fc733434580761302082c06b15ce20443b0810501e20dbc1f184730eb20d1434188251052170a1b7c06b0ec203c41b7822303e208443e283bb1a56395488a861d147a446a1b7c761020a0d160f88c0883b3131c2a683c508020fdc238806280ff01fc287862113710416078810508e61a743ab81d9096e13c426281f10a9a018c6b941d98776008c7c8875708e601ac34e8a0106d20e4c10884b71196208c3d587c509e214b420084c50a9a11440ec8459091e1d8c4a68e9b1c9634943a18c631702089455891191da6393c22f81f306de0bbc14683450fad1fb61dd922c83d311cc0f4449589fe0bcc3ce410581e21d8424a87e30d3a07c401383bb1ae63b9401383bb00fe399c11584f1020a3c1a3f1c61d043912563b0849480ff009c89f850f08de01fc26047798c0624a23b0c75701e11d561db886082db116482640f182da03c4661430b861627da384c5ff08e63a8438484010eb103c6078816d123a1d1e465872b88021b32384c61307c618b42b78687064a1c24396892514091b36316856f122e0c948de862b8e8e04e20b6c0f102da1d0c31546a780de171a315c06f0ab6197c66443ef87de026a0b6c0f10c5618a4408816d0e021d0c39546598c120f620b6c0f100d618a4411881108e61c04465855b02da100422884590b3e131c1df87430bfe0f64727416d8ab61962078c16d01e2330a0cac70b19b503c60b680f11ca60654491868f8946301a317c1f11cb9133e037870b19a905b60b680f1099e173603785ab8e163312267c5ff09261e1c66041958772443a0b6c0f102da125426781950aaf18741f944cf81e205b403583691d9607c44b388ab14d2399224ac1f11ca905b60b685ff0f0e124e3938f5482db05b400d846b135a3e4a0b6c06b06d23b2c1408e4714d21a1c1d98e5681e303c40b68e5300de3dfc16b821113e6397216bc531051f185c26740f180de03c41b48ecb051e3dfc1b48ecb18d61ec4615428f902a131c0048c710f6230b2078c16d0c1201bc078828f0a62156c7bf82d3198e18741e887df198a332410888630ed621642788c8b215610041af42d38fc61552147ccc101e305b4037849512ce0da476585550f5603c434788590fa2155c3d888151a56089488c857d051e0a3416982d70d4e18cc31784930eaa3c3a2abc9f31cc9155640a885d098e13c44c887ec8a631a6431083f2899f1a1c373449580de0da47658815098e0024245ce570f62349a0b6c16d1c9205b4037896706d23b2c207cd250f62393217bc62d0ec215ba0ffc2f70ef2474a0b6c5cd18ce01bc22e821514be131c573882306d21eac10887c5081e0764228848b1a52063424084cf02da16ac0ff440f88ba297c263821507221dec10887c50aae1554694818d0902020c0ef849503ff00242988bb103fe20f4366840e8b9b01bc1b48ecb12c6156c53485cd12d63dfc61745cd95ce208c1b48ecb0422117410a8451139e100423884f10b99103e41289f9081d259e4d6800892c7319472989539a4e1d9622e84cb0ec921e643c86d0927f03542058227126f48541c849358dba34a2496c0f71f9524868ba8ce0923b39740f88cc291db203c25148df8746074a461d1751d0122ae65f81f11c9522266368f8d18d5221614580cc90c318248ba4829921a0fe23d7d1751ccd1dfe50a902721411d5e2ff89288e97131c81d40ab8446229420280aa8e73297c85a829a8e571f143e887ae8e4b13fc115454b818224a221cc3bd0a9610e231ad0371cc1152e82885f70be2002439b84c70a961164375804f04d218d47e4864c8d5b1c2c10884a3179119d63f184b28c8313ec45840e781ce0794544454b80d6297a28ac897041510e66338e5f0332288c694442180ce1c2a115c2f30ce907c6035870a82f700ac35682db01de36f4328874b07c617e46cb8d991e76152c4e9884f09ee32444fb82e31066100420584af17ba131c00b89751d51040e03484a881df00ac08187330e9605ec6c88641000617c46d8861b1b7613dc28a89f301de08420bdc2db1b69040e16d802b0bf21ccc6c881f10e56108430d861f1b5a13dc08184b70e4a368c21c86bc820713dc2fb85f1045605ec39c82ff0dde36ac16881028843187c6d341f18e6600ac35682db1b221d4c1f182250bf236d430d8dbb03e213dc6d8875717c2005c75484208eaf13dc2fb85f105fe05ec39c82d10dde040c6dc475380561d2e30e8db286270c4c004454b8c36367216dc2db0c3600aa16dc02b0c8236ec3a58a350d5a1d2c3998d910ea61d5c11282b30a963a6c16d90bf1a991d5e0f88db08ea71874015474b8056115c320472597be3bdc64946418c3e368222bc02b0c361ccc0158d9108ae12ac2fb8dbb1b6233dc320872505b2230c529445780561ab43998d910c3a07c66dd8db303e2115a399c6ad1b6d1cbe07c88ec8e57187c30e8da48e4b0b641128871217a237a324c2ed0c911ab6309802a8d5319843924641921a36e22eac8851149149e32881ea88db0edc7e943d3871e476c1e980050c810c162ac875680730a7c43589e91156) (ReplayFast.packedGroup 6 0x3ba04ac62f11660254077806f095e1592317c03b012a010c72585c3895e19322b5c4f7058115962ad865f0aa912be2ad806f095e15ac4314095807602542bd8565005a3ed415ac02d054a120c2c182b48acb010c72a85ab1809025601d80430aca02543178d73186a170c2d5c8b3078f16ac0774095808618bc6b68d7308ba089467684cb23360f1c2ad880501de3b5c04a462f807600b41dc80110086174601682a51fc6120c2828507019a013466b45658076391c2b28c6514e600ea2b2c45d054a3f74077855b23f6159472b45c3930a2f5a021c03b0c9a010c0608929007618d42e145cd8e4e476a2e1c06f0b8600ec72485cd0c5d170e2e1804300761744326c83701dd17462e88635a3b61c9c0a045d1800639343d08d2481af035c4168a7a83f313e42e585d1080207e22f6c6c7031d170e5358043808620dc01d419b833606642658e5e8a5b24ec225c6e90b3206aa222c44b088a417a021c52d0ef200ec296857b0086170c077452d8eae17b2209c4a30a5a1f1c20945ed8086392402180ef00de17b4317c2110d1d17b6077806f0076010c2e6c5cd0e5608522e6c45908ba209c63345c3980e16ae0378566846f116411b459f95ce208c22e8eb52182297a2bdc3b71ded15ae0378a01100a208c408855b0b8e281c4b644e9877e114215ac4770199040626584e880870404077806f0ab6010c15a865f0aaa0edc3018f8b0aa235da15ac55b00de15ac1db86031f1615ec15a8ced0ed634ba2bdcd6f0ed639622b5cd25056a391a021c89d0086169c300883514d234b22b3c2110945159600484c72336116422e87b918c9152e26488148a5b23b48024101807600a4077810100de156c44e82b50a5a280432f883515720b4c2a585558e86393a2a5c3b71f6a2222169c55b14c210c215ac70f077225cc16987b105b220ac3c78ebf10820ad2169c06f05a63932296ce47076e180c7e58f8b180a396411186cf12ce395a267c223018512be8cd8a010b3e12a441a8805135e12ba107c5770eb61bda080c5ff0ab601bc01480431a4a0edc7da8f8b185634bc325865f1d96155469340438ab601bc02183b91a4e197c3a18d2e80870ef47c58d2f0ab601bc255865f102a349c4b9819a807700ec0778101041e040401d80ef008603ec6618043020200ec077800301ee0304007800b000e322c65f82191fba33047c5828b09f222c46644101807603bc021810100da133a080c03b01de010c08080fb0182003c52989230fa23f747c5828b0c69040601d80ef008601b40018101070a185c6928a1b228e3934134810a899f08443e880f70182003c3858fdd1ae60a2c81b87ae820308443e88ae7102203dc07d80c1001e3f747c5828b099e1c0425b81011589133e6b790371cb1124e27c84b6885311342258ee0812b43f48a34043812a00ec0778043041f22cc6624043812a00ec077806d00861c2c0488e5c80871d0c0368095007603bc385833d1fba451c0218269041d0eb644b9036841f01b40f8c3f90c99010e73384ab0d2a3dfc0048737123e3954021847309ee19ec1d6890281e30edc4964095807603bc2ff89290d0e02540f88cc3067a3f748a3911111420a2c15182f7080204b43a180f083e31d0c34385ff067a3f748a3911111420a2c151826905ee100409680f11992331c27b85ed20ce32fc2158bc481e31a1c2ff806d08e61f3438481ad103606242a6871d1dc5025601d80ef0d0e184c2ff8929012a03c47298f7f0dce39247ee914722222284151826918ce0bdc22e84010846083c6034095807603bc34385ff067a3f748a388a105460bdc0f887450836107c0af85650e76061c04a866283e317fc3438fdd0546451c45082f70c261d140ca8e4722ba10a4212866308ce057a0cac2af1a4d04b600487371e56198a078c5ff0d3218543c383b11ca5031648f8fdc81230eec2b590b301220cf4062812d002100ee01d80f1032a12ac249806f0b5607c4060800f156a1c943d744938076065407885cd0182003c0f8840f926639520cac0f100760654207438788d643d414087c907e619bc333419580de0e1c0ca806f0182003c2ad865f0e1624821c3c62f11961004239806f1402208c40880c1001e000c2ad870108a211641c3848ba2ea393a22fc0c11729103e01d80f100de103c0ca806f0182000c3858cd5199e01bc40a84c720861ab221cc61d07a1103e078862f007603c420744278182003c3d7440f80de2b9c41a81f11a561ec40608e551cca041630e8cac81e300ec2a5803b01e21d1c661806f0ab6197c08241f9898e25d2082c0c118ee3322078c03b01e204141c2806f15ce20d40078e492306103a082c06f15ce20d40078e532306122a078c0031986000c72980030c2e003c789806f092610e201dc0f1020a00ec0fc876100de109c65f845f0d4a209222fc69d0c1a3b4426f84f113e23312213c06f0d3a101457387a3100a104e27890bb0cb90e5627f857a83f304140fc876100de1d0c2e141f9820a03c43b081f9077632fc7e58bc48003005c34e8609084e241400084d70e5d07e63a180f1020a01bc10887c502b601fc35289f918fe01bc108886f0f8a056c03f8cdf09a6120416c86dd1e961abc6128459128608da03fc69d0ac2181c0fc8737098e136452f872f08b2104a01dc10501e201fc660803502b6117c01d806f18f2))) (q (q (ReplayFast.packedGroup 6 0x5643288e6f1cda270416c8d3082b30f7c200864304de20fc72790ab1c99054e73481971c9503d603680f50ed237b207ac0f5044a09843288d79102e39ba07ac06d0ed239a2070c1dd01c23cf42e780f90a2217fc1dc868708f2266c0598ed90cc60d9c36089c481c300cc34380e101ea354c6bc865102a62f5c013842308320e320a9c3631de23b5c812863d131503d601980f51992332c328887f05663bc443a86d281eb00cc036857f0ca239bc49187d110f61b4a01bcf3d07be00c407c8511006e1f9c07a815102a6237c0ac4421879234ba20cc5df0bb2140442f433b8b4e21fa0cbc65104dd00ce136803280730cec0cb886a806732c401c869d00660ee41b7c61d21e109be4fb87c707be3cf42008471078a2754254417f8ffe0f0a0bcc60f02fd00ce0bc80330d3a155c7074033996237440bc8f7f006601b470b839106e63452019c0331c2907ee3288e1a82ff1a5c3c14179996200e620e8e1a806700e401980390c0a185c4db841902f200e40908cb117ee383c036817f082e09bc20d81c906d20e441b787930eea345432d81fa883300e421086171c36357479e842715ce11c46d08823071105e601c86050c2e106470d865112fe08bc0bc8c52806700cc30b89fa884f185c79e89e50b9e03e428884790ac6266c76c89c4884301a40368c21191221943b8441f88b202ca20dc01d0431104e036877082430484209441980d201b455e441387723ee2207c77b072100e6313896100710ffe30885c4879301a43f0419b877a066a096c60702590f1e032893e81b717cc06d43b589be16d21b9c2d914ad000607c800086df185c3734213894e191a0fcc6071529077630a83b483170eec3cc416980d212c208bc3b9042500ee0f6803a807300e434380e1870a05fc30b86450dce07240ee869706e60dba01cc61701c2144427684011e9e11c42e7803908f2386c70786510bce321462940e181c200e465840e18072386c036865101c205a4399855f0d36143c3288617095211c44c783ff0836107c0058983022e13020b4c50f01f6260c2a6856902d213944c740e18ca200e46ae8dd11c1e0384399855f0c52202c411832b1d6a3d5462940e18fe2383c036861701f60e443c780e1031612fc2a68569095205a43fa418b898e297c22c8ed881c31fc4285818b0ac603820c5c50b01f6385c38d8d1503160b64269810c82d3106c20f81f881c3185c280847902be1a340b44039807203840198617110e21aa01cc0330c2e0784471803886df26342b1894881eb00c428880370fce0f244d485bd01e905be07d816e83f3057c07d8563097e166438d416f8ac613720b4c3db0cf903d60b7856301e9013622e8656805b18741dc86bf09061414152802d0cfa033413184a5009a022451c4095818210e2048c095007605a4048868082d307e404a80c100760204001836f194a37840368169208637ac26386e286df32942498de283f3025401d808103f202460018de1132603040488de3135a410a048c99300de156c060800f0cbe02420fcc9df0c99025604a803b1a09025601d809517d5041601d8bea812b00ec04a89930d02156c0378ae7106a1ec46f481051bc6197c06cc7431bd5025611380c1001e00ec040811b012345d46f540818076379203fc4c71355010e07d809080770364060800f001601fc0878095008600ec2e18aad1a56056c037821107221f443bd81f918d206348de836f0446302407383a3084e40dc1458263010229221b7c10f056a47f41b741f9955a01bc10887d102b6001c2bb81f90446302407182810fdd07e608782090516099c131878d04d207e21bbcc6312b2300a15ac3f90af903662e180d9081e0eec021803b095e02441e341f986ee302206cc40f03f2036403f810f008600ec72580690af6302411182110fa21d0c1b740d9881e07e42078043012201a422e80ef01b234ac26384810ac907e6048842101dd01fe04a8043056a010c03f85c31ae501fe2e1840f0d3a0eec0fc804300760244077807f18d212bc49d84131c9501fe03f8e4b0af630246958223036e1f1488a890d1cc901fe03780910d3a0eec69584811cca28f4782807e881f025402185c31cb907e604a804303f20ad6529806f0e162ad20fcc03b03f2106401682b51fc6120c2858091054a255a15ac3bb0086144427790b3056a103a20cc1f90086395404882b58a8e03ba0fcc095008600ec7298d710a0a0ee435f85d10036106415a412b98ca256460240d7983a2564639409580761934095845f012a010c01d80d70b86000c060800f03f2230a22fc5c30256025402189b501de3f7472a828b08be1904733412b812a010c01d85c3153201bc248812b1ca9124654c855b0cbe109a082c0c10209025601d85ab0af60254087862f0b8600ec02185ab076e12bc251849100de1932317c3b7008601a4108870b0fa23024111886106dd16ae2d585c38e1622cc03780ee8b5700ec0218e4b0b56170c72a45ab808600ec04a85ab077212bc6958223023604fc73388db0d32188451e85fc8b5701a422e80d9098e13242b2c0091cc912be6348959181101e603c902d10290b4e00980e31135025601d80950af612bc16985ab17ad0b4e257803b012a15ec49d88b30b5603bc5df82d3179d12be01d80950af6010c6b98c091276088c6348d2b00d205c41458fdd05a6) (ReplayFast.packedGroup 6 0x394c28bc6090a1511b6136846d180a145c28ed1bf1b65145e660806d076e156c1c988630eee13c430f838b053e1d5472c876b1ade00bc09991271d8a04f410f88a918c9144602180ee8a1f34940c5810b1c99096e12d8de68a17187c4db45018dae21d415943d589f227dc53b880f0a0107de0f983d503ed14062638b4112e913be30f802a8133163c04c40a98b5e02a2276c06f0cbd076627f87bb2066076214cc40b05311396071801300b101862eb85df0a3a01820b5c7ad02d513762328588883303e420c44d98ab610c2258c01707050f7e032822d0c7e0f7a253c5930ad91276037818d08ba21ca234c46908d60a047aa879f134512563788a088923127423b41b380da12dc0d984a887df09cc13142b9803611ac15c828107de43d2241c06507bd117e201845e88ff2044411880507cd117e1598ea107d642f4057419d89b2067222bc6190761112e1dd844b098510e685990cb09e2131c35c4427898e153476f44218ab6197a20cc51313050fde304921687bf035489b839287a313dc14d40e589ae03921e7c8350efd06d620184cb03690dbe35e8d1086cf06bc24a434788e2034c442430988161e8a15ac06d03ff273425441cf80de08420c9d0f51895041e34381070165040622e81fe812b145c05940398202025401c4101930e00e601b8038816315647284039839e00e41f18753020203dc05880031bc200ec72886510ab20ad4001864f08460d1c278847110c6040c0368c63032632fa15acde104ff00ec72886510512392a058c1010066379401981cf0076398c328803914a6030413f8aad0c2e193c211878709e203d40588e6084ff00cc01d81db81c2398a080c1cf020201a40ed827f08ba0c0422e8069056a00ec4698d04856b117403488d31a6109fe08080691bc200ec3b48e508203076c01383b91f22318c622803b18de19442ac81011855076e0198e49004e0ee47c880331bca00ec731865118ce11740348308839f073c04a8987039f076c0e7826f80061eca0e7c02d004e0ee47c881cf03b609b47078c531a2a117446941cf80da073a0edc03304da384a0d3c45d060100e601c861d0c120f4201cc02d0071048612f8f688073009c1dc8039002a09bc2ad82b5034e187409087db03b5048630e82d1004e048401987510ca209fc1b3855b099229a44be882b10820dbc80f897f18d10dbe4bf8c6c86cf25fc1a9cc6b0336094213fc55b1fce09fa15ac03904de009c1dc861d0ea20ad432887db1ca10ad672783b900720054137861d0242392c2ad802700661d443288e5110da069c72682d103320922137c03900663924019806f0aea1944731897f1efe319c72f845d006624d20d3c60b17e500e60198039034e0e94136826f004e076e0ed827f80de2b9c41a896b1a6109be0198e131cc6330c3288766845745cc63341a78072009c0d38e5103b7194430e875081631b6c2b740398e8600e40ed80b10c3a08ac1dc88670a9637a2058c1db007202c401d822b0006156c01383b91efe385c7c8897d18a502c630e80b1007108ae6f0803b0c3a02c470741db807200cc6f2803b1c261894058c29f055202c4199827e834f00cc7244039806600e432780270c2e108c0d3853d0add00e601383b91efe08ac01c80030ab609bc6ba91fb1f22076a137c55b00de152c3b58e6a80733dfc30e80270066397c6f28e5d1986398401d86291c26216c43e803884573dfc01380331c9237846b68e4f1c9632fc726803b09f606bc70788fb0f39087610887c52001080620080f483b32afc1b4415985b223fa019c02d0065054e113895a81eb0d8c77882f3217e18c438940e1951a21fa031c3db22dd00de00a85b0806718740318033040a182c3c189b70d2e054c01b80e100c6322c0ac85ea81c303841dc80f481c300cc01b806303b23324070806f008632520ecc0370b4a018c01b857f00d225fc61141cf80d2308a0bcc201039e080a01bc063006e18741dc869d21e102be33483c4806f018c0bc861d015e018c01981d90a2200c479e847f006e0566305815883b308146bc8d7503b2054c6b641d98ca2190c75881d90b61076e22e8c3483b300646768c3509a629b20acd201023f09ec4bf811f23fd02be1dc80af01eb1a6c1b78062815f00cc03180f50c3a01b410280af02a6393c070c89701c1054e13d822f0c16187448883d108360d4c03e40f580c603d41dc861d0d3643c207ac0630c16018c2ae861d015e00cc07a8c6d084239aa07ac9230fa2038681b828b2369018e07080330076329401980e100761d0c30e821d0d3a03d403183f31aa9018e3a1803b0086115c0a9861d136e030401d869d20c213042a6806308e20fdc1e78de081eb00cc070861d043a00ec6a9803301c200ec021845701ea054e278822b1bd503d631488050c3a26dc060869d20c2076426040e181c20ee434b8f7c81c3187401980e101ea33146658ca50ca208941b18ed70e6903d607a869b0a1e028c1f980c103b61304263815302b237b46f08beb0ca2065e5e189f682b3143c34d80c10982131c0ed803304c219447288893181d054e07a80a301c2076c0368033040a379c60485e9056903d6070803301ea33246628ccb194a331c112865110fe23747788401217e0f7c64540f581c200cc03680f50a2200c423f803702a637b40cb8de082a7054c1ef8401044a)) (q (ReplayFast.packedGroup 6 0x2b9c0ff8835104600140b68454807b01ac6f1803d03c60004232806d15ce20d4259854d102a03bc7ee828b067a0e4c3c08de1000606240d680bb088e15fa01ec26103c600941b3803905ae14c40368ae7106a248c3e88beb1bd2379c6228d05062637ac10b907b20a6046c22384f1007a354a1b3c20703c50c4e2f48bea842f280441a8ab883c7078c10b800109b9085e70685c91bf1078e20e81e304b61874706806d18a2344c1e58ae71d962ae482984f113722fd41b1844708820f7a0f1c06b1c0219440f1406b800201ac6f240b78c021cdc3438665050204b4366406b816e01ac10b84731bd613dc18943058ab603bc33c8fdc842f1d0c03540d9866246a205bc0011bca02dc06c8216840f18241c340b789ee1c044068ecb1bd2414c682406588e6120a01ec2ed00ca0e443ba80d5090602dc10381ad152600f212dc609003611ac7aa828107c2268c335859906b61d0210bc0011bca01ae1fe8dec8003096c03580250c12028c10b869d23b6010c4868de705b611a46e88deb1bd231141b383c71aa600045f54217860a085a14ec54d08a1085e304806d08e60f3c185829d073612a4003801709e211642a684bf1db2085c5f543cf8c1a137c426800708f5096e0198de280d700cc6f18de1077e0eec34e922d0a2201ac12d43bf860a09821a5c10918a10c163288dec840313fc100895e81271a1c2f98f550502321404942ff8ca206ca0f1cd091bfa15640a2418b83d610a43b5844700f502568b585cf0129042e408887d03c50096085818b194a009417f8ded060a379c3288473053e47342ea8bea860b37b4328847312550bfe012810b194a062c17f847308ae45cc6f386771889062e012810b194a062c17f42179bda194423984991bcd062e239806d1bc20db440e83051bda085c6c8818b05262fac01786831aa61eec6f381dd1bd50c1628b8de085ff00940858de5052600bc6a984f9096e3292136c805102224f2125c92b18d108ae3288d3083e32b9c0f842158ca239b20c5c3b70a8d042e2bc8215004a042c5e2822b0316429465f8439199619448b9829f118a308c13485e708ba24e4238916f1989062e115810b178a0854012824b19961944304818b0146331c66482b3108e095c1a58cc48497283428590b30c0613c435282ff198908ae0858cc3042a46fc6658651004a07ac1258c8a82170854012810b08e60c141df83cf04da17542028651114a45cc403822b18dd09b62398c0f0ca224ac1368c08879f0f8c85990cb08ae13c426385dd138d0efe2398c0300863944328849904da392a182c025060a0efc41c806d0ed2303a182c02508e601b408582151c9246fc1d38e5082170094085818b08e601b41db9145060a39843dd8556860b0edc8a28a0d09260f3c239806d07a211cc18243d187a239ba1e7c651052600bc6bc41f190220f3a085c3e7004a0f4c0f8810a87ef1a240af41f188e601b41fb88c504d20d2c3da81f087ef188c31b410b981601b45e786b502150f9e1e98215004a214c85943d3877e0f4c20e8e6287a70efc012847300da0f8c30f83f3118a0a4c34f8269005e0f4c1f384930f6a35ca1f3cc0f17ae13e429041b388e606ca0f1c4f703c642821dfd1bf042908ae7588108842b13bc115802500de0efc8528cbf042a11748b98c22877f00941df8cc300de145c3b48cca877f01bc2ad85510cbe322c3558cc88457009411583e7077e0eec03586291022208c239821707ee1a0c4528e512306392a1fbc6291046085c21e43bf80d618a44088823042e0efc1fb86ab0e8635e473183a507e90fde23988a51c921c0472743bf88e618a4411806b180e300c2ad876d08a20efc1ce43e787ce072414943e7876e01ac3148811104611cc10b83e70d0628347318e690e0218644e48e6e87cf2834607422b804a08ac1fb806b0c52208c2398217087a0f9c72881e108fd0f9e239806b0d0618a44028823102207841f384571c9510f66018c0f0a161e6c22e9173177d0fde115806b004a18a441183f708e6085c341861f0c6e187c1f9869d069639a212bc40b04ad0fde3148823042e145c607422b804a0fdc3148835100a10f42878e49080a0424115450f8c5220d4287885d09ee13e42af86ab05d220522afca691c9d10f66058c0714d2300a1fbc3b700d600943148811104610f41fb8473042e1a0c7318e5d0c06485c7308fd50aaf092c6b843f7804a18a4411806b0a1e155c35583f70ab60fd410b8d7887ef0edc1fb45578c52204441a87010f6234ba287c6291046204438082171cd61d0c736443d904620446038701042e30343a18c0e84db07741a5422d887a1db210bc473071104062af8ed2804b09b46f1826d198201b42ab81011a4e085c0128773180a2314134821d021639544fa8e56804b349c0368c6505262314002802504d23014116810b08b2117472b90770a1d085e14f821713d6099a2abc26d0202394c6608e5b0ab219444918891053e463a2a5c65112a1151e07d8fd28a3b152421b446d80ca11b223cc479116d11d600d860908e911b606a893684a3301c0018c0282030784136846d04a2394c08086a11576142a080c2511ca60eec6608de31c8e14440808c051e22319472b84811a4d0406080917318c9040608084571ca90946723851d001245cc263825118c9147672b84c9102a1472236c26d08da) (q (ReplayFast.packedGroup 6 0x87c16c836b03bd092630e861b0c26187c12480191e1209641438d1f1a36346468e8d2111721d2440042878c3e184c30d861d0492096400c8f09050e38ec7208e350d7a38b2143c61f04920064709861f0c3a092412c80191e12384400c861b0c26187c1438c5b1c7a13dc22e8ff0850f006430d861f117220047658a151c31096600c8e0e8493187430d861304920a1c12c8def1ce20b767398d33049639d2143c249050e0b7417282f189a60e72172c2dd09a6187430982e51c0637ec20180af01023102172c61d0c360b7c3098e5c85bf0b6426988710b0e3a2216ec2af1cbd0a1e30e861b0c260a1c16bcd411a72351c69f8d0f14ce10d2143cd290c3a186c30984c9050e34241b78d0c850f184c01d8287059324c46a242878c3634bc112861d13fe100c69342599a4a39341248e490c3609646238df700d221a212cc4cd0c36184c01d824b1d023a0c328865484970b6401d84cd044a21c488a80c31d0e1f0c75f88510c861c4435741fd85b207f468342498c3e184c30d861d045208be30d86130c3e06d2114cf091c52375470e8e2b1c5e38b468c82d90de209243ec84410fb906d67078e131a2a38640da8e1483f30eac16287ee83b302f415c41ab8c420ee43f541a9925610fc32b41a7a222314a030c0f700c106762638e2d001238c20c2c001077a100c2f18959189905be2f28fb281d30d6c4f140bf89fe42fc3e987cf080221e2054c2ad06f23e92030c029038201840d580a90ad902760b78697070e07042b4819d0042057c07480be807b0bcc108803d03b101f62bd8029070e07040548563068a140c0af847d07b608fa031d1810a2610644d0899f0382435a025ccc31982061465f401992fe0274019801900fa26740258c2b1a52349420e8d30803306a41dc807d0032185c433897f045e106c031401992fe006403481a9006616c400e82dc803325fc00c81a9006616c400e8c691cba1d947254019835200e403e82050452069c00c834306d60a1c43281f8834f06a401c803300fa183c13d85b1003a098c22a828b09062efc6038c03034e303a114c1a900fa09ec08b8263051606a401c848317ae0eb460641f985be427416487ee838f1a2c12c41bd880a15648ef82290cea20b421f81bc835302744ed807c82f3038c0108485038d047e21d8427010d02764ce809d00fa3194723811f0096396a08fc45d00d20c04729807d0d2e194422e8069119a167c07d8db2820f0704212409d813a267403e827b1076012c0318107184631bc1fe8178820f11740d481f880c709ec30786870166041c08f85db093e104403141f99cd233143288809080a16c400a8c088353117486f865708e616920bccc67184631bc1dd869708e61944916824a809709ec004804b08d102764ce809d18c601a450088111c9209ec41d8cbf07fa1c042aa8e50813b01f434b899d04f6097c41d8cbf013a012e12f827b03f2158402586ea813b0bfc728408587261ddc20582270d06450c1a3803e80fb0214019809d040a34b4694807d0b92349203ec27b0c1600e4019801d035224440bc807c810b25fc01b809d1a4e09ec146883b013a30ac5e78d2518f21174042419980ce103c755409d92fe0a340cc809d06a639320ccc28d05ca09ec04e81990922162416b42ef9c8e00e460142d787920b5a172c28d013a0b7663182af18cd0b5e728881507bd0a3600e861105ad054e3089239239e0364172409d92fe00cc1dd899d02a631ac72b8e4d00d211741468db9119a02747368e650d3a42e2146cc6b1c9a11740198e570086085413d85b104c60054605840510120a946634153933a00cc0a9828d18ca0f24723428d84be09ec19d83d100d2182c1dd89290fc201a413d860b16fa2e046d8848b1c9628041c981bf1022300c00a812105ba3ba41018cbf043e0b44172875910ae14540b8844b0682102420384fd05de0bc414684d10fed0f4634e8c63187601bc36e8ae708b209b40598c6886770cec2a580690fc2394219dcc6f067630ea0a9c99d0066010c0a98c651c8e11ec72d415384f6098c2d880150086182c4ce84a705160a940a986511ca2303c66584d308e6222a0a9c15308b2117405983d082a71fa46018cbf02a611cc4188e4b1036184c343872c894f318c6378bbf0ca222ba16bc27b12220b5c38a8b3f05c912660b4821082f342741d790b102f112461e48e488907225c8a1430d81c6008415680c9038a1fba0d4c611003a105c0d4830d0add055e2668157142d11fe8ab91d107c1112e225864a88f7117432887e882030cac080446980a61baa035c74500d5115e2ec853b0ae612f222ac69506e20024029866d0d090e0e00e838280a7014c46b444b8f263b0a21ec06d00d2309a21cc18903021d342534425847e12447d2441d88ba26fa1ffc7410cc90a7622e85ef0e72208c14e43e7895e33121efd1471b610f4e3168919031d0f4660181531c950f3e036806918490f2e2dd916e878f118c2128fa6877f00c430e858308f248744b7434f85660d3c7658ea10f15025630e809485a70084169439b8c1211a21c3c0f708950d9e07b852c862705b44d242d7803a0ffa06dc69701b5085e01084e4814b029401241e3804228420efcdd702db0e3c012416583be3db2035c1650de900f63e8907c800332940008de5004a37440358de3007a3dfc1df40bb8ab2) (ReplayFast.packedGroup 6 0x5b407f8017040e0edc30491751ba238547088d151c32314c0c6812d121a241438382e71c2e069416c8494825b02047098867030a385a07fc16d004a015c02980ef007204b470a8e111a2a03fc201883b04d20a0424e8c52825b05b470741059c1e03fe70a8e11138632c2069c1b502ed014e0218fdd2222034c004860700d6014c339868481a73f74152816d008600e406980f10e8603cc70884b71961034e01c816d0086034c3a181b481a7010c0b687430451015e0b68bf6804b009402b8bf700ae0412012c241004902de2758092814b22fc08888e08127148c78480f3120d0116173800d02da004c10b80590002011401d8f0911e222f446880ff1a29015e3a180b7050e00e430983b10e8605bc06980a5025a008c02b8135000e003c8de922d0e4e024c1328267245e093c14b4057829a015c1c64135804604cc09b837f02aa093c181405780ae17b2096c0010076184c1d884eb1e120b9c000803b0c260ec401c816f01e62a7c0bb84b70d49034e30985ff07621a1c01c80a5004220ec152814122ca46f413482811fba1d0c1e583390b9a1c9c094813901de05bc17b90b706e2198c1278401025a003c22c818f02aa1b1c0a48059026a034c1538de10076387407985ca854f03bc1e188051dae0a9c155852f18ea312a155c03b1e963452153cde90076385a11cc2a70d320a9c11c8695031e3f3c1e940e58d3a03942604287a07610ac2b785430719096644190ec849300ec0704237a3ba465c059422f87961d3a0fec01901c1030e7368d31181e0b64061844d1049076e3988e68837324546078417037214142518923199506e600c85050001038601680008103013400c81b900020384040861b028237ac2068ded067a0c14276817a837306e4026803b0102038430d86131cd2103473341b9809a0204070861b00760a240dc86511cdd06e6214870a81c301340dc86130c3a395401d80e11cb506fe11282488373187402681598032378a026c61f02b201346e84185899a07f203cc5f11951013630f861b009a01e404081590372081c0df8c5300d2061425b8ae709ee20d47208305157234820c2c04d0c3e01e4103861b037e314c0c28e411976348403486df108906fe026806b00f1061604081b902b201e40c281be80d70024271873709c201aa0dfc4f7060a0b020c2c081037213dc0ac807908520c1443140798c3e18747088081009a186c309861f00f2006c00b81851c8a152c62f4185830a13dc0df8443180106fe27b8236830b13dc71f8c5b0ab201a443140798102013430d86130c3e17e42f881bf045e061471f865100f20bec0ed418589ee0614600823793fa10a4184422f9c7a2ffc722840b0ab219441fe89b10aea32ec35b8eaf1ad106fe040804d0c36187c2f881bf1c8a19441fe8079069e32ec35b857a83b738fc6b28da9109e3e7465b41bf8102013430f85f11c360616328892e82b3267402640818c3e384c30980191cba379404081da809b01341178159046e05ce01d8e5082b30564026822f003221fc5468de082b301343098e4a809b184c0c28e5d009a08bc30e818502b200ec0b980e11d1505ce11285f70be2100c1758403151a1e9a026c185045e006430e861b0c2617e46fd80011c06100c0df824b009a312c0b9895884970064040404d845e006430981851c0618746fd8c41009906fe30d8185045e006470386131c0618746fd8bf1037e020462082b282e700647038e03000237ec125821f044e05cc189424b80321f4c34041738016001c4f389a70a9225e42178a6f0bc225040b99188830b092c0c2822f0032186c30982590002382c15286bb21ea313a12cc22f0496061430d861304b2100c54689f3102220141f49081087e084212cc2af1a85092e0c2822f0c3a186c3098e8d003237fc01d80e11d1d065601d8de2830b18740c281948493088c6094185845e056427b8185080610d480c8807098e3afc41f824913f2089416886330dde2512124c185086a203476588071d62100c27b822f0032000441d82a504920a04206834a849300647ee885d01dd061611780190c26061401d8de6830b184c0c286511cd1061627b822f0032187430985f90b82061401d840d1cd106161718405000625440c2423780323782117c61d0c3e08bc70841b98c3a187c70841598c3a186c309861f0492096400c824b02b208dc0dc8d3d1a1a00ec16441b99a52349c20181b91a5d08de00c82d682b300643098159046e0abc702803b01c23a5a11bce9113ba0e720acc6130be2134c14382ab00760bc474a887f0ca23b5c0ac8087046e3d2a155c4d30032184c1ce8e02850f134c00c861d0c3617e4143800105e2381c6fd833508b62fc43408958850f134c01d82df05b20894438858701861564747424b8c26187c30d861d0492096400c85f9049639c46f88e791cfa34d473d8395044a21c417491150eba1f040df86b31821092e309861f0c36187412482590032092c16e8dee8497184c30d861f0c3a092412c824b050e34942668e4c8497006469b8df71d0a092c74042879a4a006450a882d10563a6c75f82871bea27bc73f42878caa00641438df30076194474142878032092c6f042599e120a1c7118e251a2e387470f8e2104b2341c6e9882b05b20aaa143c39d1c5238dc7198d1b1c6a100c4a787fd1002211c42890ab203e))))) (q (q (q (ReplayFast.packedGroup 6 0x118c03380b3009e116430483b700f602140418065005e02d400e8d1a805f346430f81e107160a7c017816d0f12492480780fe80cb33d407780b90666019205ac06f0ab60db4210881d08a211cc05a91751a4102d690b838f1905020e4ce8085009a119c2318067016611ac22c83b700f603bc040886702da005403783691d96020c62c87b118b9020e03783691d960e443bd818d0332020c13480d5107632d43d88cb8816703e4397850301c90216033804f0c120edc03d8019007603bc00080290152006401d806f010a28048c18929106a37a43d88de4815300ec00c8d0480cf005401a804d08d6118c03d84770152019c00c804d08d601ec00081690215019e00e804d08d611640598bc700ce01ec3288dae80cf019c00a8199031a0e44134877b1076020c06a813481671944630401d82da182400e80b9050a080c1ab8065853e4922027c04d08c6119c30483bf08f20f34283835e809b18241db8015006a013c7db865907c200140b6813b001245d40268583082e105423c80b50e7609a4331867f049203840fb87c10bd2385470c83dd1c2d013602683b7248604ea026c07b009e3edc0c2806f027618241f0816d019a00ec00d8015009a0994133814104d20192026c13b019a00ec02780090cb2182405985f7009a41b4482906509423a941ba40b38656013c7db816d0276002430483b7019a00ec1f0801b18a6001c03d8185000a196400a80350bfa04a439187910a3a19ac29d813304d206b405940cd8276182402783e1000e006c32c8213076e45d47db816d000a100400a80350002050415285cd019a11c424d835501ca07ec6ee8dd503be10a43b6413b809e3edc0b6807b0c120f8400d80050cb2100400a80350426068c054800102ce04ec5e3813506d23b2c0aa81490066160c20b8415028e069478f84790b422ae439e8c5d12ba11b20aac07b009e3edc30483e10036196410980a902da000409d81350802232a054c14110760d64054413b809e01ec7db818501b701bc085404f81b6013c09d40db8ca2013c06d84c700f606140b68ddf02aa20540d24155809e036c263807b09be0e6c5e38e4314463182059c015006a07dc68a87c5031a05aa027c4c701b6013c059816d00f603bc40a8e128253129490340b58c12005401a86670cd61a2439d8479086d02ce1db8609002a00d400e815504f647fc05a87150166071a027c4d7120a1cbc34e83f30c121a24027866704d204a403d81ed01de005434e83f30c26243401a806f0dbe07da094c6090146176c13d80010252050206dc0db03d20204019861303f7006401d8001005201ec077806f010b005410887d1003200ec0008de3010a379a0f4c0db0102182426f8ed509ae136c07c803301b617dc00a80350c261a2421b815f1f4e143400285b30989036e00a801903d218241db85fd0d3a136c26b86971daa07ec06d84a300f6005401a868902be268424c41fb802a00d400089a107ed07a600c807b0056131c0f48815049507a600c807b0056131c03781e9021631020f4c0190cea042c792416780f6005401a82b902d102a6054833e82ab182c05c87d5050a228a085c5670029041e1c08e12817300bc80782a902720bd430f82a90466086a03dc21504ea01ec00a80b9044609a481e87c11d3608241458281006a059c251803b03d102e60aa80b880f7055403d80b9800208541408015006a0a94083406585162a94032821d1c55019655282110f8a400465b806518b501ee00a815502da08540fd88a10502010c7ee833d18a6384c1458141054601a465880d504523844239807b017238543c2874302163862114c01501aa01a40aa816d042a09a47bf87430452087470a422984d20a3c17b8e0f080214ba10ac155228e098c152800102da005413182a503f6128c0f4c9230b49076e3288e50834b194471c41679f76472c80a415584f6451c651801903f505263288e30826b194465e407b802a11cc20580b91e061d6201bc405045a09aa00ac015034a194401b80391cb500de0ed8651034a00dc09a8001002a01ec1148e51029235e42498e6303d239a40ee8154829301ec00a86511ca2052473182af1a6105260a488a100f600543288e51045211cc0d28037026a00041dd848d18de34c422e90df1cd2184c2ff89ed046e085413486ca8293069401b8135000201ec00a865103b63944114847300da06141178e630776052407c86b318de34c424082150d2e0a720a4cd790292059c0ee8e68845f11cc036855b0c522054465882309d108a632881a5006e04d400a8cca80f719440d28037026a0054665847300da076c3288015045235e403d8e630c12028c0aa4229834a076c3288037026a000400a810f123603c407c88130e16398c33a874b1cd1076e00a816f03f506d614b802504cd069600a8651181d061616d8081005505be651816c82ab39bc056c4ff015905266658dbd0e4a39ba09ac16d002a050415288a721ea19446078ded18de386c0ed802586f6233c1278024825b0dec1174025831e1bf41174015826a00940968015048e02d2096c12d004a00645fb4135804a04d459f8988826b009419980ff04e222d2096cca3004903fe199875a804b009401d8001054a3f74077805782820cac41d82690502014e6228d05086211040cc402380460be45054025804a015c02980ef0072) (ReplayFast.packedGroup 6 0x34009809f01ca016204fc09902960a2c00785fb0bea004c076815f0342061c12e809f0b2a166c089c99705ce0ca4072c21f014300544ad40998026026405080f9022604a417690f505160392094c0150772046401b83af07460eec00683b70bf617e4376839912aa1fcc2b684870476053c17e81e704860d8c4bb8ae7121211244804113802a004c04c80a102320eec00685fb077217e408986ed07321fcc11d814f03ce087c31e895a8227005400980990142046407c8001001a17ec2fa82ed062a0c6418b805f065a04a421685410a761b240898135944a0fe2094c3bb077204a42db851e82530edc00680990632004c18b805f00b203b41dc842f014203e41968401062a04a4089800107760edc37088cb0d4904a600980990142046407c80370002003408282ed062a0c6418b805f026a0cb40944135802a0eec1db85fb077217d421685410d9205dc7298a25124e23c2094c01301f2041418c800d062e0164076805f062a0eec1db83b9085e45ec3708177022723cc46c81131175041608c832d0209046600683b707720c9419386ff0dfa2262082c3af07460eec00685fb077217e437683990fe6147c29f853903ce090c18e817711de236408888ba81f30eec2fd83b90bf2037406686ed0732147c08e863881bb0c94193821681430eec05a83b90a460c1c07c80a101f20eec6b883b91ade037401d8d5281f304146ad803b01f104161dc81051cb2042e00a81ea820b0eec7304099813203a487a40f987760edc6c68d7f1b121ac467840dd881a35e2050c3bb07720bcc47c84ff09f6394a04cc01501ba0eec04c80a1016a0c1c1dc8523000203e447c8a25002a0ee4082810b023213dc2bf806d191904661dd8d8501b206d2085c01507760ee427f84fb04c2334a082c01507760414085816319b9042e00a83b909f2058c66c410587760ee46c18c8f1b1a0ff46c440f987760ee407c82f320ea35c46b7884f1af103e61dd83b91cc2396473783fd199103762fc802b01ba0412073c06f01b5037600680e301d22aca050c03701420374074880281bb028401b83a101cd028601b80e3001a02840e282ad0191028601b803b048a038c05083bb076e004c0388ec713c616740cf82d3061a04e491482cb02f211f40af81e30766119445680dd12150266006810b023203e400080e3019207147ee80e3001e004c04c40f98232042c006800f002600ec09480e30192071404cc09901f214dc09c4129807604640858013065a04a409a83ef027102663be81a1013104d6007819f0302060c1ac809f0b1e1df2094c3bb065a00ec08c800f066e10e208cc10b023200dc0944119801a038c08c80c88253042c5138266821703a408580d9052d03a600981e504fa03a4132410b8bf200ac082c06f01b6000207cc19f0692278a077c8f511ce07bc47540e5802a083206dc01515f9035600a86a6819b0c6418b821681870c7c18e8216817f00341be837f019102e600a8260816b17d42fc852902d902ce1a6910c8153005415940959d7e021600a8642810700544fb407b802a1a8a033c0150399019600a87be80af005426987b680a700542ba404d802a117a01bc0190076000200ec57f002b05bc00a8037003a357200ac04d006e384c03280371c1e0054016806700ae00dc1038531154a2b9c41a90c300a5019e00a80571efe00dc8f28e16802b005401b8e1080cb013400a8651006e019471485c9033a0e72032c0571efe013401b8e130b92385a02bc651006e05bc70d404d8066005401b816f1c210056026816f0ca200dc70d8015006e007402b911112fe03bc2a882071abd015e00a8037003a015c6af8c5509f201a414d844710c5015e30483b7006e00748ba8d5d006e062c70c4015802a194401b8e1a802b005401b801d00ae358c6af897b0d3a010c48682070c1248b46a58d67186645d46b281b71ad2216412b828d1aa1015e00a803700ae387c1dd869d008648b46d18e210b4e102c40881430e86389202bc0371c2618241db8015006e010c486828d01de01bc8ba892900a613fc1848e1480a7386401bc03700a600ec1154053806e02a400c86511a2600de02b8019006e00040a0832b10760a0413482a50ca2013c02982da80af006401b8de5003200dc0008141065620ec14082a5005a0074328804f02f601bc2ad84d918920fd4618404f9fba37b201bc037002a088c01d80350ca2013c73180c3055e046c0ed88191cdd013e328803b003a35e201bc033009e00dc3048015044600ec00e80a30ca235e47378f27017e39a2027c03b0ca2396a01bc015044600ec01b86511ca21bec7364037877645143288015044600ec00e8e511af248dc737401d80f6019400e8019030a036c000401d82de013c0198065003a01ec328841300ae38c401b8e2680cb013c07c83bb003a005401a883b1d5e09ec140801e80af013c1dd869d245a05bc00e80330209013e0b7801d00f60054027805700ce020c68d8da71c3e01bc01b8e291efe38d42e983c91c66019462c405780f6006401d818500ae0002041c04f02de0074033816f003a01ec40a839d1b45019e26380091e1101961408094809f05bc00e804f0ca2019469182af1c4d019600e865100f600640c2881500de042c68984cb1bf1013e3288e62809b00dc2228014806f00dc00a402f8bfe08da00ec04d08ce)) (q (ReplayFast.packedGroup 6 0x541444103802a06a207fc015023d03e600a823c81eb005414c40f3802a1fa205dc015017503be00a820081db005418540eb802a06ca074c015032d039600a850081c700541ea40dd802a15aa06cc0150569034e00a81fe819b005451240af802a02ba065c01501e9030e00a884c816f005408140b5802a441a059c01510a9029e00a87e4814b0054509409f802a029a04dc0150f49026600a863a810f00540434097802a1eda049c0151535023600a845280e300540a2405d802a1fea02dc0150599016600a8fbe80af00542274055802a1c62028c0150529012e1fe8cb0801b00343594049802a1752022c015069d00ae00a8668804700541b1401392b200362fa855d008a008c1dd85fb077217e40098a73005600340a58319064e053c02a8aef0dd9003601183bb016a384c05a802314e632c4022800d0772004c024840100be0c5c025897b00aa124c082404991963842015c023077602d45398cb1008a00ac00683b7077217d400980510092052c36c804b00be100402d8059078a2004765805723be486c71884f71c89016e00a8e2908e624ac0bf8e3308b20a048b44059895a132c68c83971a45012e0228a7300020e8c0118013064a0c5c02d8099013e012a02bc013008a04642fc85fb00920be4376814b004629cc00083a30096027c0c7805c80970eec05a83b707723c2417384eb11e2026c1fc81771c1e385c02b8d14809329cc02283a300460eec05a800d001e0edc2fd83b90bf2004c4bd80550232012c3f987f900b20cb41cc851f023a14fc02f809f1e1222f447b811100910166015917a8097004c022802314e6012c02a81190776003400783b70bf617d42fc86ed062e0cb418a831900b2017c0c481830342022c046899504c61b2433989cb0cc501561dd80b507720c1c29180f311f20ee41dd80b501e6148c4bd83a3001a01c40498055063a0c7c45f805f022223840ea818f2449024e00683b707720c941938703012d01c61dd83b7077202da02ac3b9077603cc291897b076e17ec2fa805509d61b142cb84e70bb215140ea80a480ab0eec1db85fb077217d4364809280a301140158023077602d41dc805501c603e4291805080ab008c022800100e23d541d783bb016a003400785fb077217e400980550502030c07782bb0642063c02e80b281870e8c1dd800d001e17ec1dc85f9064a0c5c04f80b3826e1bb4028405587760edc02a40978e0a2262038c31f06460a0407740559e1213ac484405181e6243a025c02b008a0ea41d1833f1ea9011629b83bb016a008c022802b1e3e051c0098071006a012c13e88a7019609941ae800106b60d5c489809711aa23d4077858b00aa014447e88c10a6a0c3c059404b82720a5c8fa404581b214dc14b8361027100ae01585770a6e18aa015c7430056052c025800101320c5c18d8315001a004c02f83bb076e17d402284eb0a820fc2022c00d002601640768023077602d41db85fb0bea1b24784804511e223940f788e88133052c1d783a300460eec05a800d001e0edc1dc8013026e049c29985b90bbe14f429c81e70486093c18e8f0901a623c2015c023077602d44bd804b19620ee42fc832d222200ac0d780990e86148a04cc3bb07721d0c07988e08097008c1dd80b5077202641d180c301ba0334025897b01f2148c07988f901ca085c23088bf049e044491288e1106e0742072c3bb016a0edc1dc85f5029e0fc405b409981d20fbc10740238132008c071804b828214dc07f814b0e86012a071c2a501c63af40638fa481970ea407488a6817f00542e3404b81c602d4006800f042e11840259227026e016c05f8302809700340e5876f0195008e011801513ee248c664801507760edc1dc804b18f1017600683b7077228cc44c405b801a003c0a58317026d008e011828122e1008e04c80130046016c02e80e5013606c2072c02304c609a416880650001026e17c814b0232220202ec02304c6016c04c801300ba026c07285190a12074c075814b04fa04e2075c0b5001a003c1db83b91132049c17c825281cb003400780e502a216fc09940e5802a00dc1dd81470bf200ac00085fb02960c4409c8f170dda0d941ac858505da04d40b0409b80ba09a402d803701320eec05a800d001e0edc2fd83b90bf2004c04d813904a60d941ac818112ca061c2b685df0e1a226409181250dd9026e1db8099001a17ec1dc85f900260be40a581190dda142444c821f002a2124000405d80b6026400683b70bf60ee42fc801304fa04e417c814b02321bb4284809f1131016e1d78245022603ac1d783ab00460034009805b01360934072805c80b700342fd85f50026016c37c82e08137004c075809b0132003400783b7077225e402e821f03f20a840e18519243e0bb400a87ca822703ac1d580370bea004c08982c50596026c8cb86648227004c01180eb001a017404c8059029a09cc072c3b707720b3c04d869112f1008e01b8099001a0edc1dc85f50026008c1d580eb057a0afc161805900ba026c04b814d12f216741cf83fe8047008c145803700020eec2fc813901b209f48d4802b028e0d5c08980e501dd044e01b83bb0749027e1d783bb076e17ec2fa831d04861b142cb87f8804702642fc85fb0026046417c86ed0a1200dc007814b00460e6414585f5013e1df42c8858d0225027e04c814b0516) (ReplayFast.packedGroup 6 0x30c1dd883b01fe09e40908015177903fe07f8bcd019203fc5fc807d1c2e2fa4083c83b04d2025604a8f4a81ff03240608013002a3152064c0b9196220ec15280c90c2627b470b80ff020e2f34009916f185211c404d410780463b5c13484d31e96021c22e80fc81ff032405c8cb1054a0124238916e819302e4658883b0502020c06480830daa316a07ec28104f6310a07dc0331c21000e0018110809b000c026409d8006027207bc00301fd03be0018eae81d7000c09740e780060f9a071c00304d9038600180ea81af000c06b40cd800604aa065c00306ed0306001857a8167000c48d40a3800624ea03fc003016501de001888e8027000c0094075800612fa037c003098501ae00184c480cb000c09840118006004202fc003030501564468054808b014c6d1403d876e0d9a007c01902f50036001800c8017000c43b400780ea0d42001c03d0956001c001825f1bc20784083800b01ee391a005c08300d600f427c8003000e097c6f084ab03c2041c01d8ca71ca1001e03b803d00d6002c02280070432078402f825f001e38446f18c050446349c08d813f1cb2236c7c68e5680bf002c02280070432097c0f0803d2076131c03b8e111bc6011e01d85891cb50116023804500be00e472a405f808e00f4001806f1c950116023803d0006392c03580c1000e0114023803d03c23854695825f1bce017c0358c09027e236c732811b022e399a022c0451ca9011e0058293008e01fc032803d00d6038c708404780ca011c048c02d0185011e03f803d0956011a03fc06504de00f203bc06b01c600f2037c0e300d50196035803d00ca13e425580190122000c03784431ca101be035803d01c6019600c80e1020a378a02fc2230ae100f6032801900be03ec019806b0182002c16d80770002378c03780a3007a37aa03bc0650032017c07d80e705b501960f0805f010603ec0e78da080bf078402f8e130032379202fc1e11c2607b403b806503c2002c7298d2900be01fc08b82e709d6397c0cd82d9019611bc3298255056e301a065c06b0ebe00e4603407780ca078403580c11ca6384c730801905e6379403d80cd180e397432784230c2e13c4065406580d6030400780fd021e3794032808123fa398408280ef1cb9019607e8de51a5201fc72f819b05b2007407980851192019403b8c66821f078470940fd83c20064709404782da01ac08780fd008e08d408e412580a63682091c1bb0109047e89a808480ff392402fc1ed02da384c02f81051cb9017e1c28e5303da05b4709806b018202048ed805f05b2397c34980ef1cc1017e0f6816d1c26020c042807b0f2a3afc60381f5043e002c003842b207601fc02f410380a60612070c019020a038207bc03900f60942035c053020601ac00c80f6820707848f140f781ee0612080c0830193040c108406b80d635b40018a5300de03240b680bf1ab903b600c8ab6819300640f08d5c80d701ac05c8c8a817b03b4645406b800e16c4035802d1add01ae06480bd00d503260b6800b000e04046188c33007602fc0378185020a050415288a1186e05f401283c708ee0322080c16d1aba03040078101014645148ba8ced1ae235d46bc80690ab21ef2080c0c1000e35dc6a98ced00d200ec0f8836d1af2050452987a9020104760eb8277046103a60b68d5080d711d42358f55050205d44d14009801201ac11c816c80d7047c888801518a5010e5f580391bc500260218009007600e450f806b1bc2379c5f5911109723112004c043007200cc8df806b1c26383c70a8bf701d2131c26480091c2d010e8df811d008600640ca411d823e46fc0358e0f1c2a1aec0d340c59c921aec72e4043818a010c71440c580d638748888c570eca3462035c11d023e03143aa8043133a05b40358e1100720a3c5fb8e15010a3afc28d9000823b047c08e40c5818a047e41b8036818b0edc4ce816d023e031470b411f933a05b40218e13133a05b43aa8e19010620cc6838d14823b26740b68dd08233056c50c857b1799030e05c8cb080fb048c40c81190e1e1a5c30684df039200cc14991db08ea04743cb811f01f6252c2d681250cb214ec292807d0185049608e88190d2e476c30684df0f2e047c07d81c902460a4c01986611076030e65880c31c21047608c870f0d2e476c40c860d09be0472091c81902321c3c34b860d09be476c091811d82ba3b448328edb01f60472091c1190e1e1a5c8ed88190c1a137c3cb811f01f6252c2d6812323ce0502091c12510321a5c8ed860d09be1e5c08f80fb129616b4258801902321c3c39f83b5006600040df812702be118c09141278c1a14ec29e83d90d921984168826305163bca092c8190d2e476c30684df0f2e047c07d81250cc220ec131828b0032000425884df08ea1a5c8ed80c30fbe05c408283ce824b206434b91db0c1a137c3cb811f01f6252c2d6801902321c3c39f81238cb2048c1d1874e82473c8c170411f82321c3c34b91db10320fec08e800720ed047639f86a88233046408e81190d2e137c0e48033000e25d483b811f02da127c3068283112a10dc46391170c4619840c886c2823f137c4ba80fb121a177c22b411d870605b208cc119121a386a08cc90d0046046434b91da82333b5c77880191cd227bc6f640678ab2019c6324113908619f2088cfb51851005600a8950820b))) (q (q (ReplayFast.packedGroup 6 0x3e002800f004207f4001400f803a000c00c83e3080a003c0158001054a020441d804908e219f4017845d032500be00e8035077a0064102916f0cb6380c2198255044e2a1a015c04901521014001800f005e00ac1e185810912088c75087771d360fac0558041007e207c10584f10a5616a409e811505620bb4019816500e6036a019c01d162a03ac5a5402f880a02d400e800f0006006400082a503260074001801900020204152800f080a01a422e83c1011a1ff423888470cfa45bc33f86e51c05003e20280af000601ec001840500a6003c2658035005e000c00c8001008a33a2017c0030032000415284f904b2013a010c033008e2064001802f007a013403d8020809b02e466040479cae00f401780031a4e1334023403d82b2000a019c01d1ca6391c0418033055e248c63d40338066004c0018e47009a00ec01e80031c8e0014026c019055e3422019ce47005e254c632402f803a394a014c01d0042301c72980130182319c72480c5013611c4152916e804300a40108019005e00cc02180c102e63782021c01917d600ec607403389ee156425a8141105e0cac02a402f8052301406082ee805300840148013006600bc01ecc170d622f42019c01300322fac01d840d055e2f4a014c021003200a40298185106e103400a8c6e805300a4017c0190076010a014c0671cb5008660680c10042393c01482af1a9100a63588d2e8043006401d8dea803f0054636401d8066007405c802f198e1a5c03e8065077632fc01084d5198900261528009005100760178033003a01941dd801f1aea01f434b84d51ada00846b9401f80060064029818502820cdc15288a7107609a4032802f077607040778fbb202a11f404482c7147204e401e8999013a007c3248e64805f000c00c805f005e019400e8085009a33b404a837301e609a420f8d72809b019401780830f8e02a443a8033009a015c04d845d021228b41f2805d0802134c69786d11a55015e032802f000a015c2698bcf001a30aa02bc04d00ca00bc00286a100660074001803b012e02d4043804b080211642ff862d0d0e3b642b7832501be40ac03a404d80ca00bc0028033003a1a6c026807f03ba012a017c0570d360194019801d000600ec042800501c23afc017805b0166018c5e2405780ca000c019801d00ae021475f805b016600145e781070076021475f8083104202a47508bcf15aa303c56c8c0d178a445407c84b70eb2027c11285a30aa613d4247906e80b733b488a8225044635cc5eb8603002e030405e405780ca00be3508003007634940918095044a09a472588a1005d00ce00e800300ca00cc02b8d6f1caa089469381231cae01f434b806a80af007403280331ade1fb434b806f1c8e016c63280571a4d01be001803b0106096c36a8c6480d7391c03f8c6500b7003402d401d80de000c00c80851d7e01ac00e8065006601e40f982251caa227c0bb4079800601bc032826903de44ac050406f8006021475f806b003a019401981f5044a077472a406b803a1a6c03280e100de01e403f81dd00d501e6037801d0d36038404180650776001403c91db0daa039a03cc3bb197e1b54065406f8006008c546806480d701941dd800501cd0076032801d00da01a4045869700de01e4001806b1a5d022e037800300320074034806d00ca0eec0828079000a022c85b91db09aa023c21e894319a1023e63680131819022e06b8ce080f313fc00182f301c901be00e806900da019400180330776396466082f3014a0332035ce6b18da3324091801304463032032c0830006006400082a50daa43d4622405f81aa0612014c2a5047e00a416a811280b70014602405788ba01a407980f71cad00860108002809731a46b9800d1811008654680e2803f000c00c80ef005201940a5801e8013031c212400580f6000e0b78057024a012c001806900da32c400980c118aa040441b8141054a316c19880248007012c09280050006015c004847108e632c40108837054a386c7dd80d10ab20cbc8a283f512f500260928005074e002470d404b818604940028057009620dc0a08e1b065615646ae84f900b1012e092804583820a9487a84248007000c002c0051c25000e02280030096014c6c7404b84f620ec0614045802a314c70b8045099a000c0258279228e162470d404b800203f441d40458006385c0228d171852054c681404581fa451c4988e1a800707b408180091c2e07b402b8e1b0ab2016c022804b00e203e40298cb1030a017c05b8ceb0052000c68b405f88e2212c675404b899206f2022c05b1c36385c02b804b0ab2024c41d82690ce2011408c8e0e808b01140608bf680b7042c02bc0911c2100f630983b103ba04b2002c0fb000a0324707400581fe00d406180050d3a00f4037806b00ae11f4242894680af1a74037875502820eec3a2871f092e004404783d700f226da01ec7290281001603e8e171c36008c76b808300b6207407f80c310760504195800523b600f407a84f100d6153404c403d84d234747a5827b1bb1001670d883b02820d6415285f30d3600f4238837b05220cbc19f80d100be033c002808b08fd00f62f9880f07120fa41f68401007a153425d910b00ad00f6278869b0be620ec134807d1c2e01d436a803d01d213fc70c40e981da33ac7a580e8807b028c01e8c3881ff) (ReplayFast.packedGroup 4 0x6c00f4027803a000c06080191bd600ec73783b707c6076403085271aed005e00880b91991002606080a30011005600e8e610023007400783b7000600546da802b198600bc00b80f1002235c401380ad004100be00e8003003200a46f2402b803a000c00c8de5018200a60028c06802b00a400a8039005a000c03d802e802b00a4010801509ee000c01d84b70886332a00ac003002a00a600180190002364441b802d028237b4010832b0ab213dc02c400f801e00740068e48801f00340018019001e3784016801580f600a2007c00f000600dc00680b08027000c01b800d197e0ff4728400f800600dc006800f0042037466883fd1d0d003e00e800f01020f8c0018019000200341778d25197e088c06c811b006235b2007c00d1c9d001e05f80231dae020c419879505b2025488a8071099a341c82982210a9e029c08684f30de63c04003400d801e000c00c800d00022fac009802a801b0074006883b02820d6415280030076008c5468015180e009472e4015800600cc010800d00462a3400a810b055e012c5e78003107605041ac82a500760092006c01d00660084001803b001a00d605c8cc2801b000c00a8035007a308c085800d191500f600a83fd092631bc0068d78806b010c1fe8bc4806700b401c802f81722f12015c0151889)) (q (ReplayFast.packedGroup 3 0x2c0078cf71b7a04140038db71f1a36e2007c00f0006002401080010076002c40c810b19da35e46ba8105000d003e00180090042000401d800b01e220640118005151a2f3c60780071815002600e8001001200e40144009801200b40058001035600e405c80030fbe1a9408f4009805a000c0058621000200ec30181b9140615640018039017601b463c8cc7099e2f12000c00b00060064000800f001200460168020801300740018019000203043aa80091032379400180191bda000c00c800102820cac2ac8d0517d6354c6f484cd02ae014438b400f800600640068de08017003c00880151b76005c01380210016) (q (ReplayFast.packedGroup 2 0x340028001017232fa000c011001a0014000810b1ad90006002800d1b62001c0048003000200ec0e0807702820a9401280448013000c0008005001a09fa003c0050006000401d800d1ca215640058cbf002601b401086210062034a002c01d0002001c0028c07018200d2003c0090042000c1db80010076) (ReplayFast.packedGroup 0 0xa60074002800d1c92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30403 : (runProg 6 (evenMask 217) (s30403,get4 s30403 0) p30403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h69 h74 h85 h89 h101 h117 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s30403 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z933 u81 81),Z5105,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z6817,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z7538,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u2 2),Z3860,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5353,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2021,(R Z7050 u74 74),Z2021,Z2021⟩,⟨(R (R Z2864 u54 54) u55 55),Z7757,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨(R Z1407 u89 89),(R Z6102 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2217,(R Z7201 u74 74),Z2217,Z2217⟩,Z3092⟩,⟨⟨(R Z665 u69 69),Z4912,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6495 u25 25) u89 89),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2359 48),Z7363,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5146,Z991,Z991⟩,⟨Z1853,Z6888,Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z7591,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3894,Z300,Z300⟩,⟨(R u85 Z1188 85),Z5635,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2070 112),Z7081,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2946⟩,⟨⟨Z542,Z4742,Z542,Z542⟩,⟨(R u96 Z1452 96),(R Z6178 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,(R Z7225 u74 74),Z2238,Z2238⟩,Z3137⟩,⟨⟨Z706,Z4935,Z706,Z706⟩,⟨(R u96 Z1643 96),Z6573,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,(R (R Z7412 u25 25) u89 89),Z2399,Z2399⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3761,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1024,Z5213,Z1024,Z1024⟩,⟨(R u37 Z1879 37),Z6945,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2673,Z7630,Z2673,Z2673⟩⟩,⟨⟨Z335,Z4104,Z335,Z335⟩,⟨(R u96 Z1235 96),(R Z5887 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2133,(R (R Z7119 u25 25) u89 89),Z2133,Z2133⟩,Z2992⟩,⟨⟨Z573,Z4772,Z573,Z573⟩,⟨Z1519,Z6238,Z1519,Z1519⟩,⟨(R u112 Z2279 112),(R Z7280 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3207 u128 128)⟩,⟨⟨Z761,Z5002,Z761,Z761⟩,⟨(R (R Z1734 u2 2) u33 33),Z6734,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2456 48),Z7446,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3489⟩⟩,⟨⟨⟨Z192,Z3828,Z192,Z192⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5260,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1950 u54 54),Z6970,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2780 118),(R (R Z7716 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z379,Z4232,Z379,Z379⟩,⟨(R (R Z1354 u74 74) u89 89),Z6006,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2176,Z7161,Z2176,Z2176⟩,(R u127 Z3031 127)⟩,⟨⟨Z622,Z4843,Z622,Z622⟩,⟨(R u96 Z1557 96),Z6350,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z7323,Z2327,Z2327⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5064,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1763,(R (R Z6782 u25 25) u89 89),Z1763,Z1763⟩,⟨(R u112 Z2478 112),(R (R Z7512 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z5124,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1826,(R (R Z6833 u25 25) u89 89),Z1826,Z1826⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7551,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u118 Z1141 118),Z5375,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2032 48),Z7055,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7780,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4656,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1411,Z6114,Z1411,Z1411⟩,⟨Z2225,(R Z7206 u74 74),Z2225,Z2225⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4918,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1627 32),(R (R Z6510 u25 25) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),Z7381,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,Z5167,Z1001,Z1001⟩,⟨Z1858,(R Z6904 u74 74),Z1858,Z1858⟩,⟨Z2645,Z7598,Z2645,Z2645⟩⟩,⟨⟨Z309,Z3984,Z309,Z309⟩,⟨(R u119 Z1192 119),Z5693,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2076 112),Z7088,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2965⟩,⟨⟨Z550,Z4746,Z550,Z550⟩,⟨Z1463,(R Z6194 u74 74),Z1463,Z1463⟩,⟨Z2242,(R (R (R Z7241 u25 25) u74 74) u89 89),Z2242,Z2242⟩,(R u127 Z3147 127)⟩,⟨⟨Z721,Z4946,Z721,Z721⟩,⟨(R u96 Z1648 96),Z6589,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7417,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3445⟩⟩,⟨⟨⟨Z176,Z3765,Z176,Z176⟩,⟨Z1030,Z5230,Z1030,Z1030⟩,⟨(R u37 Z1886 37),Z6950,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2677,(R (R Z7690 u25 25) u89 89),Z2677,Z2677⟩⟩,⟨⟨(R Z347 u69 69),Z4148,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1244 96),Z5958,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,(R (R Z7126 u25 25) u89 89),Z2144,Z2144⟩,Z2996⟩,⟨⟨Z591,Z4776,Z591,Z591⟩,⟨(R u32 Z1523 32),Z6257,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R Z7292 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨Z767,Z5015,Z767,Z767⟩,⟨Z1749,Z6742,Z1749,Z1749⟩,⟨(R u48 Z2462 48),Z7460,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3832,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,Z5265,Z1095,Z1095⟩,⟨Z1968,(R (R Z6986 u25 25) u89 89),Z1968,Z1968⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7722 u25 25) u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z386,Z4344,Z386,Z386⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6034 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),(R Z7174 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u127 Z3044 127)⟩,⟨⟨Z638,Z4861,Z638,Z638⟩,⟨(R u32 Z1573 32),Z6374,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z7330,Z2334,Z2334⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6793,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R (R Z7519 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3651,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z971,Z5133,Z971,Z971⟩,⟨Z1844,Z6841,Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R (R Z7579 u25 25) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3871,Z290,Z290⟩,⟨(R (R Z1172 u21 21) u55 55),Z5524,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2045 48),Z7068,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2879 118),Z7820,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z518,Z4688,Z518,Z518⟩,⟨(R u32 Z1430 32),Z6134,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R Z7213 u74 74),Z2230,Z2230⟩,Z3113⟩,⟨⟨Z678,Z4924,Z678,Z678⟩,⟨(R u32 Z1633 32),Z6533,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2377 112),(R (R Z7400 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1015,Z5183,Z1015,Z1015⟩,⟨Z1866,Z6918,Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),Z7604,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z316,Z4049,Z316,Z316⟩,⟨(R u32 Z1209 32),Z5726,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7096 u25 25) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2973⟩,⟨⟨Z559,Z4751,Z559,Z559⟩,⟨(R u85 Z1500 85),(R Z6206 u74 74),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2253 48),(R (R (R Z7247 u25 25) u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3181⟩,⟨⟨Z736,Z4979,Z736,Z736⟩,⟨(R u96 Z1653 96),Z6643,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7434 u25 25) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3451⟩⟩,⟨⟨⟨Z184,Z3773,Z184,Z184⟩,⟨Z1036,Z5240,Z1036,Z1036⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6958,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z7696 u25 25) u89 89),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨(R Z352 u69 69),Z4164,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨Z2155,Z7135,Z2155,Z2155⟩,(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,⟨⟨(R Z612 u74 74),Z4781,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1533 32),Z6294,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2302,Z7307,Z2302,Z2302⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z773,Z5042,Z773,Z773⟩,⟨Z1753,(R Z6755 u74 74),Z1753,Z1753⟩,⟨(R u48 Z2467 48),(R (R Z7490 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3505⟩⟩,⟨⟨⟨Z247,Z3849,Z247,Z247⟩,⟨(R u85 Z1122 85),Z5286,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1977,Z7006,Z1977,Z1977⟩,⟨(R u127 (R u119 Z2821 119) 127),Z7734,(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z403,Z4444,Z403,Z403⟩,⟨Z1378,Z6050,Z1378,Z1378⟩,⟨Z2189,(R Z7186 u74 74),Z2189,Z2189⟩,Z3054⟩,⟨⟨(R Z644 u9 9),Z4866,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),Z6394,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,(R (R Z7346 u25 25) u89 89),Z2344,Z2344⟩,Z3337⟩,⟨⟨(R Z905 u50 50),Z5075,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1797,Z6799,Z1797,Z1797⟩,⟨(R u113 Z2506 113),Z7524,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z985 u81 81),Z5141,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1848,Z6863,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R Z7586 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3877,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 Z1181 119),Z5592,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2058 112),Z7075,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4735,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z6158,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,(R Z7218 u74 74),Z2234,Z2234⟩,(R (R Z3131 u57 57) u63 63)⟩,⟨⟨Z693,Z4931,Z693,Z693⟩,⟨(R u32 Z1638 32),Z6546,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),Z7405,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3424⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨Z1019,Z5198,Z1019,Z1019⟩,⟨Z1870,Z6933,Z1870,Z1870⟩,⟨Z2668,Z7617,Z2668,Z2668⟩⟩,⟨⟨(R Z323 u3 3),Z4065,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1218 32),Z5744,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,Z7104,Z2113,Z2113⟩,Z2985⟩,⟨⟨Z563,Z4763,Z563,Z563⟩,⟨(R u85 Z1507 85),(R Z6222 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2269 112),(R Z7262 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3190⟩,⟨⟨Z740,Z4992,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R (R Z7441 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩⟩,⟨⟨⟨Z188,Z3799,Z188,Z188⟩,⟨Z1040,Z5250,Z1040,Z1040⟩,⟨Z1924,Z6964,Z1924,Z1924⟩,⟨(R u118 Z2775 118),(R (R Z7703 u25 25) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z365,Z4204,Z365,Z365⟩,⟨Z1327,(R (R Z5987 u25 25) u89 89),Z1327,Z1327⟩,⟨Z2165,Z7143,Z2165,Z2165⟩,(R u127 Z3026 127)⟩,⟨⟨(R Z617 u74 74),Z4816,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z6310,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2312 37),Z7313,(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3318⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5060,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1759,Z6772,Z1759,Z1759⟩,⟨(R u112 Z2473 112),Z7495,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩⟩,⟨⟨⟨Z261,Z3855,Z261,Z261⟩,⟨(R u85 Z1127 85),Z5304,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2009 119),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7748,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6074,Z1396,Z1396⟩,⟨Z2204,(R Z7193 u74 74),Z2204,Z2204⟩,Z3081⟩,⟨⟨Z650,Z4906,Z650,Z650⟩,⟨(R u96 Z1601 96),Z6437,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R (R Z7352 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3359⟩,⟨⟨Z920,Z5091,Z920,Z920⟩,⟨Z1813,Z6808,Z1813,Z1813⟩,⟨(R u113 Z2513 113),Z7530,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3639,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z934 u81 81),Z5110,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1821,(R (R Z6829 u25 25) u89 89),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u2 2),Z3861,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u118 Z1137 118),Z5357,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u119 Z2022 119),(R Z7051 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2865 u55 55),Z7758,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z475,Z4628,Z475,Z475⟩,⟨(R Z1408 u89 89),Z6106,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2219,(R Z7202 u74 74),Z2219,Z2219⟩,Z3093⟩,⟨⟨(R Z666 u69 69),Z4913,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),(R (R Z6498 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z7368,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5152,Z992,Z992⟩,⟨Z1854,(R (R Z6890 u25 25) u89 89),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7594,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z3973,Z302,Z302⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5638,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2071 112),Z7082,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2958⟩,⟨⟨Z544,Z4743,Z544,Z544⟩,⟨(R u96 Z1456 96),(R Z6182 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2239,(R Z7226 u74 74),Z2239,Z2239⟩,Z3138⟩,⟨⟨(R Z718 u74 74),Z4939,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1644 96),Z6574,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z7413,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨Z1025,Z5217,Z1025,Z1025⟩,⟨(R u37 Z1880 37),Z6946,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2674,Z7631,Z2674,Z2674⟩⟩,⟨⟨Z336,Z4116,Z336,Z336⟩,⟨(R u96 Z1236 96),Z5943,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2134,(R (R Z7121 u25 25) u89 89),Z2134,Z2134⟩,Z2993⟩,⟨⟨Z586,Z4773,Z586,Z586⟩,⟨(R u32 Z1520 32),Z6242,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R Z7281 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u127 (R u119 Z3248 119) 127)⟩,⟨⟨Z763,Z5007,Z763,Z763⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6735,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z7451,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩⟩,⟨⟨⟨Z193,Z3829,Z193,Z193⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5262,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1962 118),(R (R Z6982 u25 25) u89 89),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7717 u25 25) u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z380,Z4236,Z380,Z380⟩,⟨(R Z1355 u89 89),Z6018,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2179,Z7162,Z2179,Z2179⟩,(R u127 Z3032 127)⟩,⟨⟨Z628,Z4844,Z628,Z628⟩,⟨(R u96 Z1558 96),(R (R Z6358 u25 25) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z7325,Z2328,Z2328⟩,Z3323⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5065,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z6784,Z1765,Z1765⟩,⟨(R u112 Z2480 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z5127,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1828,(R (R Z6836 u25 25) u89 89),Z1828,Z1828⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7555,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1148,Z5379,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R Z7057 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7781,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4660,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1412 u89 89),Z6118,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2226,(R Z7208 u74 74),Z2226,Z2226⟩,(R Z3103 u128 128)⟩,⟨⟨Z671,Z4921,Z671,Z671⟩,⟨(R u32 Z1628 32),(R (R Z6522 u25 25) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),Z7386,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5169,Z1005,Z1005⟩,⟨Z1860,(R (R (R Z6906 u25 25) u74 74) u89 89),Z1860,Z1860⟩,⟨Z2646,Z7599,Z2646,Z2646⟩⟩,⟨⟨Z310,Z4021,Z310,Z310⟩,⟨(R u119 Z1193 119),Z5695,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2083,Z7089,Z2083,Z2083⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z551,Z4747,Z551,Z551⟩,⟨Z1466,(R Z6197 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R (R Z7242 u25 25) u74 74) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3156 u117 117)⟩,⟨⟨(R Z723 u74 74),Z4956,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z6594,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z7420,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3446⟩⟩,⟨⟨⟨Z178,Z3767,Z178,Z178⟩,⟨Z1031,Z5235,Z1031,Z1031⟩,⟨(R u37 Z1887 37),Z6952,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2678,(R (R Z7691 u25 25) u89 89),Z2678,Z2678⟩⟩,⟨⟨(R Z348 u69 69),Z4152,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1245 96),(R Z5962 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,(R (R Z7127 u25 25) u89 89),Z2145,Z2145⟩,Z2997⟩,⟨⟨Z599,Z4777,Z599,Z599⟩,⟨(R u32 Z1530 32),Z6267,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z7294,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨Z768,Z5019,Z768,Z768⟩,⟨Z1750,(R Z6749 u74 74),Z1750,Z1750⟩,⟨(R u48 Z2464 48),Z7473,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3842,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5266,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u118 Z1969 118),(R (R Z6989 u25 25) u89 89),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7730 u25 25) u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z391,Z4352,Z391,Z391⟩,⟨(R Z1359 u74 74),Z6038,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2186 u74 74),(R Z7175 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3045⟩,⟨⟨(R Z639 u9 9),Z4862,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1574 32),Z6378,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,Z7331,Z2340,Z2340⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5069,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6795 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7520 u25 25) u89 89),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,Z5138,Z982,Z982⟩,⟨Z1845,Z6850,Z1845,Z1845⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7581 u25 25) u89 89),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R u85 Z1175 85),Z5537,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2047 48),Z7069,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z7821,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4704,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6142,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R Z7214 u74 74),Z2231,Z2231⟩,Z3115⟩,⟨⟨Z679,Z4926,Z679,Z679⟩,⟨(R u32 Z1634 32),Z6541,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2378 112),Z7401,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z5184,Z1016,Z1016⟩,⟨Z1867,Z6919,Z1867,Z1867⟩,⟨(R (R Z2652 u50 50) u51 51),Z7612,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z4052,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5727,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7098,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2976⟩,⟨⟨Z560,Z4757,Z560,Z560⟩,⟨(R u85 Z1501 85),(R Z6209 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2255 48),(R Z7248 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3182 u54 54)⟩,⟨⟨Z737,Z4981,Z737,Z737⟩,⟨(R u96 Z1655 96),Z6646,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),(R (R Z7435 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩⟩,⟨⟨⟨Z185,Z3774,Z185,Z185⟩,⟨Z1037,Z5241,Z1037,Z1037⟩,⟨(R u37 (R Z1894 u33 33) 37),(R (R Z6960 u25 25) u89 89),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R u118 Z2771 118),(R (R Z7698 u25 25) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z353,Z4168,Z353,Z353⟩,⟨Z1322,Z5978,Z1322,Z1322⟩,⟨Z2156,Z7138,Z2156,Z2156⟩,(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,⟨⟨(R Z613 u74 74),Z4787,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1534 32),(R (R Z6305 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u37 Z2303 37),(R (R Z7309 u25 25) u89 89),(R u37 Z2303 37),(R u37 Z2303 37)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z774,Z5057,Z774,Z774⟩,⟨Z1754,(R Z6763 u74 74),Z1754,Z1754⟩,⟨(R u48 Z2469 48),Z7491,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3506⟩⟩,⟨⟨⟨Z251,Z3850,Z251,Z251⟩,⟨(R u85 Z1124 85),Z5287,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1990 37),Z7025,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7735,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z404,Z4448,Z404,Z404⟩,⟨Z1380,(R (R Z6058 u25 25) u89 89),Z1380,Z1380⟩,⟨Z2191,(R Z7188 u74 74),Z2191,Z2191⟩,Z3077⟩,⟨⟨Z645,Z4878,Z645,Z645⟩,⟨(R u32 Z1580 32),(R (R Z6406 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2345 u101 101),(R (R Z7347 u25 25) u89 89),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3339⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5077,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1798,Z6800,Z1798,Z1798⟩,⟨(R u113 Z2508 113),Z7525,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z986 u81 81),Z5143,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,Z6867,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7587 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z296 u69 69),Z3878,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1185 85),Z5603,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2061 112),Z7076,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4736,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6162,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R Z7220 u74 74),Z2235,Z2235⟩,(R u127 Z3132 127)⟩,⟨⟨Z695,Z4932,Z695,Z695⟩,⟨(R u32 Z1639 32),Z6557,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),Z7408,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3427⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z1021,Z5202,Z1021,Z1021⟩,⟨(R u37 Z1873 37),(R (R Z6935 u25 25) u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2670,Z7620,Z2670,Z2670⟩⟩,⟨⟨(R Z326 u3 3),Z4072,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1221 32),Z5745,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,Z7105,Z2115,Z2115⟩,Z2988⟩,⟨⟨Z564,Z4768,Z564,Z564⟩,⟨Z1508,(R Z6226 u74 74),Z1508,Z1508⟩,⟨(R u112 Z2273 112),(R Z7263 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u118 Z3192 118)⟩,⟨⟨Z741,Z4996,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6710,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z7442 u25 25) u89 89),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3460⟩⟩,⟨⟨⟨Z189,Z3800,Z189,Z189⟩,⟨Z1041,Z5253,Z1041,Z1041⟩,⟨(R u37 Z1928 37),Z6965,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u118 Z2776 118),(R (R Z7704 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z374,Z4212,Z374,Z374⟩,⟨(R Z1330 u25 25),Z5990,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2167,Z7152,Z2167,Z2167⟩,Z3028⟩,⟨⟨Z618,Z4821,Z618,Z618⟩,⟨(R u96 Z1548 96),Z6314,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2313 37),Z7318,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3319⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5061,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1760,Z6777,Z1760,Z1760⟩,⟨(R u112 Z2474 112),Z7498,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3515⟩⟩,⟨⟨⟨Z262,Z3856,Z262,Z262⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5305,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2010,(R Z7044 u74 74),Z2010,Z2010⟩,⟨(R u127 (R u119 Z2833 119) 127),Z7751,(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4536,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,Z6078,Z1403,Z1403⟩,⟨Z2205,(R Z7196 u74 74),Z2205,Z2205⟩,Z3086⟩,⟨⟨Z654,Z4908,Z654,Z654⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6438,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2350 48),Z7355,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3372⟩,⟨⟨(R Z930 u81 81),Z5097,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1814,Z6811,Z1814,Z1814⟩,⟨(R u113 Z2518 113),Z7532,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5116,Z936,Z936⟩,⟨Z1822,(R (R Z6830 u25 25) u89 89),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z7549,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3862,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u118 Z1139 118),Z5368,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2023 119),(R Z7052 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2866 u54 54),Z7766,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z478,Z4644,Z478,Z478⟩,⟨(R Z1409 u89 89),Z6110,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,(R (R (R Z7204 u25 25) u74 74) u89 89),Z2223,Z2223⟩,Z3094⟩,⟨⟨(R Z668 u69 69),Z4915,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6506 u25 25) u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2361 48),Z7377,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5159,Z993,Z993⟩,⟨Z1856,Z6895,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7595,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z304,Z3977,Z304,Z304⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5658,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2073 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2959⟩,⟨⟨Z545,Z4744,Z545,Z545⟩,⟨(R u96 Z1457 96),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2240,(R (R (R Z7238 u25 25) u74 74) u89 89),Z2240,Z2240⟩,Z3141⟩,⟨⟨(R Z719 u74 74),Z4940,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1645 96),Z6577,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z7414,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩⟩,⟨⟨⟨Z174,Z3763,Z174,Z174⟩,⟨Z1027,Z5223,Z1027,Z1027⟩,⟨(R u37 Z1881 37),(R (R Z6948 u25 25) u89 89),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2675,Z7632,Z2675,Z2675⟩⟩,⟨⟨Z343,Z4121,Z343,Z343⟩,⟨(R u96 Z1238 96),Z5951,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2135,(R (R Z7122 u25 25) u89 89),Z2135,Z2135⟩,Z2994⟩,⟨⟨Z588,Z4774,Z588,Z588⟩,⟨(R u32 Z1521 32),(R (R Z6250 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R Z7282 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u127 (R u119 Z3251 119) 127)⟩,⟨⟨Z764,Z5012,Z764,Z764⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6737 u25 25) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z7452,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5263,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1966 118),(R (R Z6983 u25 25) u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7720 u25 25) u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z382,Z4288,Z382,Z382⟩,⟨(R (R Z1356 u74 74) u89 89),Z6026,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2183,Z7170,Z2183,Z2183⟩,Z3034⟩,⟨⟨Z633,Z4853,Z633,Z633⟩,⟨(R u96 Z1559 96),Z6362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,Z7326,Z2331,Z2331⟩,Z3325⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5066,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z6786,Z1770,Z1770⟩,⟨(R u112 Z2481 112),(R (R Z7515 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z5128,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1834,(R (R Z6837 u25 25) u89 89),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z7565,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3869,Z288,Z288⟩,⟨Z1154,Z5459,Z1154,Z1154⟩,⟨(R u48 Z2039 48),Z7059,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2872 119),Z7785,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4668,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),(R (R Z6126 u25 25) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z7209 u74 74),Z2228,Z2228⟩,(R Z3104 u128 128)⟩,⟨⟨Z676,Z4922,Z676,Z676⟩,⟨(R u32 Z1629 32),(R (R Z6526 u25 25) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),Z7397,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1010,Z5173,Z1010,Z1010⟩,⟨Z1864,(R Z6908 u74 74),Z1864,Z1864⟩,⟨Z2648,Z7602,Z2648,Z2648⟩⟩,⟨⟨Z314,Z4024,Z314,Z314⟩,⟨(R u119 Z1194 119),Z5712,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2084,Z7092,Z2084,Z2084⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z556,Z4748,Z556,Z556⟩,⟨Z1476,(R Z6198 u74 74),Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R (R (R Z7245 u25 25) u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3158⟩,⟨⟨Z724,Z4969,Z724,Z724⟩,⟨(R u96 Z1650 96),Z6629,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z7421,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3447⟩⟩,⟨⟨⟨Z180,Z3769,Z180,Z180⟩,⟨Z1034,Z5236,Z1034,Z1034⟩,⟨(R u37 Z1891 37),Z6953,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2679,(R (R Z7694 u25 25) u89 89),Z2679,Z2679⟩⟩,⟨⟨(R Z349 u69 69),Z4156,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1247 96),Z5966,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,Z7130,Z2146,Z2146⟩,Z2998⟩,⟨⟨Z600,Z4778,Z600,Z600⟩,⟨(R u32 Z1531 32),Z6269,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R (R Z7296 u25 25) u89 89),Z2295,Z2295⟩,(R u127 Z3256 127)⟩,⟨⟨Z771,Z5030,Z771,Z771⟩,⟨Z1751,(R Z6751 u74 74),Z1751,Z1751⟩,⟨(R u48 Z2465 48),Z7478,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3847,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5272,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1970 118),(R (R Z6990 u25 25) u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 (R u119 Z2818 119) 127),(R (R Z7731 u25 25) u89 89),(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨Z392,Z4397,Z392,Z392⟩,⟨Z1360,Z6042,Z1360,Z1360⟩,⟨(R Z2187 u74 74),(R (R (R Z7177 u25 25) u74 74) u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3049⟩,⟨⟨(R Z640 u9 9),Z4863,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1575 32),Z6389,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u101 101),(R (R Z7343 u25 25) u89 89),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3333⟩,⟨⟨Z883,Z5070,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6796,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2501 49),(R (R Z7521 u25 25) u89 89),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z983 u81 81),Z5139,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1846,Z6854,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z7582 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R u85 Z1177 85),Z5561,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2048 48),(R (R Z7071 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7822,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z522,Z4733,Z522,Z522⟩,⟨(R u96 Z1440 96),Z6143,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R (R Z7216 u25 25) u74 74) u89 89),Z2232,Z2232⟩,(R (R Z3127 u57 57) u63 63)⟩,⟨⟨Z680,Z4927,Z680,Z680⟩,⟨(R u32 Z1636 32),Z6542,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),Z7402,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3418⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨Z1017,Z5185,Z1017,Z1017⟩,⟨Z1868,(R (R Z6921 u25 25) u89 89),Z1868,Z1868⟩,⟨Z2659,Z7615,Z2659,Z2659⟩⟩,⟨⟨(R Z321 u3 3),Z4053,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1212 32),Z5733,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7100,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2978⟩,⟨⟨Z561,Z4758,Z561,Z561⟩,⟨Z1502,(R Z6210 u74 74),Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R Z7250 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3184 u54 54)⟩,⟨⟨Z738,Z4984,Z738,Z738⟩,⟨(R (R u96 Z1658 96) u128 128),Z6661,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2432 112),(R (R Z7437 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩⟩,⟨⟨⟨Z186,Z3793,Z186,Z186⟩,⟨Z1038,Z5242,Z1038,Z1038⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6961,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u118 Z2773 118),(R (R Z7699 u25 25) u89 89),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z354,Z4172,Z354,Z354⟩,⟨Z1324,(R (R Z5985 u25 25) u89 89),Z1324,Z1324⟩,⟨Z2159,Z7139,Z2159,Z2159⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z614 u74 74),Z4789,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1535 32),(R (R Z6306 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2304 37),Z7310,(R u37 Z2304 37),(R u37 Z2304 37)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z775,Z5058,Z775,Z775⟩,⟨Z1756,Z6764,Z1756,Z1756⟩,⟨(R u48 Z2471 48),Z7492,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3509⟩⟩,⟨⟨⟨Z255,Z3852,Z255,Z255⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5298,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1992 37),(R Z7039 u74 74),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u119 Z2823 119),Z7738,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z405,Z4452,Z405,Z405⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨Z2197,(R Z7189 u74 74),Z2197,Z2197⟩,Z3078⟩,⟨⟨Z647,Z4904,Z647,Z647⟩,⟨(R u96 Z1599 96),Z6410,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u101 101),(R (R Z7350 u25 25) u89 89),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3351⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5078,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1800,Z6805,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z7528,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),Z5144,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1851,Z6872,Z1851,Z1851⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7588,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z297 u69 69),Z3879,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1186 85),Z5625,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2065 112),Z7079,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2936 113)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4738,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),(R Z6170 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z7221 u74 74),Z2236,Z2236⟩,(R u127 Z3134 127)⟩,⟨⟨Z697,Z4933,Z697,Z697⟩,⟨(R u32 Z1640 32),Z6558,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),Z7409,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3759,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1022,Z5203,Z1022,Z1022⟩,⟨(R u37 Z1874 37),Z6939,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2671,Z7621,Z2671,Z2671⟩⟩,⟨⟨Z332,Z4096,Z332,Z332⟩,⟨(R u96 Z1229 96),Z5875,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2130,Z7106,Z2130,Z2130⟩,Z2989⟩,⟨⟨Z565,Z4769,Z565,Z565⟩,⟨(R u85 Z1512 85),(R Z6230 u74 74),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2274 112),(R Z7272 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u118 Z3201 118)⟩,⟨⟨Z748,Z4997,Z748,Z748⟩,⟨Z1712,Z6718,Z1712,Z1712⟩,⟨(R u112 Z2436 112),(R (R Z7443 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩⟩,⟨⟨⟨Z190,Z3823,Z190,Z190⟩,⟨(R u85 Z1070 85),Z5255,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1931 37),Z6968,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 Z2777 118),(R (R Z7712 u25 25) u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z377,Z4228,Z377,Z377⟩,⟨Z1348,Z5994,Z1348,Z1348⟩,⟨Z2168,Z7156,Z2168,Z2168⟩,Z3029⟩,⟨⟨Z620,Z4828,Z620,Z620⟩,⟨(R u96 Z1549 96),Z6338,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R (R Z7321 u25 25) u89 89),Z2314,Z2314⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5062,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1761,Z6779,Z1761,Z1761⟩,⟨(R u112 Z2476 112),Z7499,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3527⟩⟩,⟨⟨⟨Z263,Z3857,Z263,Z263⟩,⟨(R u85 Z1129 85),Z5342,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 Z2013 119),(R Z7046 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7752,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4572,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1404,Z6090,Z1404,Z1404⟩,⟨Z2206,(R Z7199 u74 74),Z2206,Z2206⟩,Z3087⟩,⟨⟨Z656,Z4910,Z656,Z656⟩,⟨(R u96 Z1603 96),(R (R Z6493 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z7359,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3375⟩,⟨⟨(R Z931 u81 81),Z5100,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1815,Z6815,Z1815,Z1815⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7536,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5122,Z941,Z941⟩,⟨Z1824,(R (R Z6832 u25 25) u89 89),Z1824,Z1824⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7550,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z272 u2 2),Z3863,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u118 Z1140 118),Z5373,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2025 u101 101),Z7053,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7768,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4652,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1410 u89 89),Z6113,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2224,(R Z7205 u74 74),Z2224,Z2224⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4916,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6509 u25 25) u89 89),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2362 48),Z7380,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z5160,Z999,Z999⟩,⟨Z1857,Z6899,Z1857,Z1857⟩,⟨Z2628,Z7596,Z2628,Z2628⟩⟩,⟨⟨Z308,Z3981,Z308,Z308⟩,⟨Z1191,Z5667,Z1191,Z1191⟩,⟨(R u112 Z2074 112),Z7086,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2962⟩,⟨⟨Z548,Z4745,Z548,Z548⟩,⟨(R u96 Z1458 96),(R Z6193 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2241,(R (R (R Z7239 u25 25) u74 74) u89 89),Z2241,Z2241⟩,(R u127 Z3144 127)⟩,⟨⟨(R Z720 u74 74),Z4942,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1646 96),Z6578,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z7416,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3439⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨Z1029,Z5224,Z1029,Z1029⟩,⟨(R u37 Z1885 37),Z6949,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R (R Z7688 u25 25) u89 89),Z2676,Z2676⟩⟩,⟨⟨Z346,Z4124,Z346,Z346⟩,⟨(R u96 Z1241 96),Z5954,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R (R Z7125 u25 25) u89 89),Z2136,Z2136⟩,Z2995⟩,⟨⟨Z590,Z4775,Z590,Z590⟩,⟨(R u32 Z1522 32),Z6254,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),(R Z7290 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u127 (R u119 Z3252 119) 127)⟩,⟨⟨Z765,Z5014,Z765,Z765⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6739,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z7454,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3831,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5264,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 Z1967 118),(R (R Z6985 u25 25) u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7721 u25 25) u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z385,Z4296,Z385,Z385⟩,⟨(R (R Z1357 u74 74) u89 89),Z6030,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),Z7172,(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u127 Z3038 127)⟩,⟨⟨Z634,Z4854,Z634,Z634⟩,⟨(R u96 Z1560 96),Z6365,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z7329,Z2333,Z2333⟩,Z3326⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5067,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6787,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2483 112),(R (R Z7516 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z5129,Z967,Z967⟩,⟨Z1843,(R (R Z6838 u25 25) u89 89),Z1843,Z1843⟩,⟨(R u113 Z2557 113),(R (R Z7578 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3870,Z289,Z289⟩,⟨Z1165,Z5511,Z1165,Z1165⟩,⟨(R u48 Z2041 48),Z7066,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2873 119),Z7796,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R u32 Z1425 32),Z6130,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,(R Z7212 u74 74),Z2229,Z2229⟩,Z3105⟩,⟨⟨Z677,Z4923,Z677,Z677⟩,⟨(R u32 Z1632 32),(R (R Z6530 u25 25) u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2376 112),Z7398,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1014,Z5178,Z1014,Z1014⟩,⟨Z1865,(R Z6914 u74 74),Z1865,Z1865⟩,⟨(R (R Z2650 u50 50) u51 51),Z7603,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z315,Z4025,Z315,Z315⟩,⟨(R u32 Z1203 32),Z5720,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7094,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z557,Z4749,Z557,Z557⟩,⟨Z1482,(R Z6205 u74 74),Z1482,Z1482⟩,⟨(R u48 Z2249 48),(R (R (R Z7246 u25 25) u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3179 u54 54)⟩,⟨⟨Z735,Z4974,Z735,Z735⟩,⟨(R u96 Z1652 96),Z6641,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z7422,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3449⟩⟩,⟨⟨⟨Z182,Z3771,Z182,Z182⟩,⟨Z1035,Z5237,Z1035,Z1035⟩,⟨(R u37 (R Z1892 u33 33) 37),Z6957,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2680,(R (R Z7695 u25 25) u89 89),Z2680,Z2680⟩⟩,⟨⟨(R Z350 u69 69),Z4160,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1250,Z5970,Z1250,Z1250⟩,⟨Z2154,Z7131,Z2154,Z2154⟩,Z3009⟩,⟨⟨Z611,Z4779,Z611,Z611⟩,⟨(R u32 Z1532 32),Z6270,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2301,Z7297,Z2301,Z2301⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z772,Z5031,Z772,Z772⟩,⟨Z1752,(R (R (R Z6753 u25 25) u74 74) u89 89),Z1752,Z1752⟩,⟨(R u48 Z2466 48),Z7488,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3503⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3848,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1121 u54 54),Z5280,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1972 u101 101),(R (R Z6991 u25 25) u89 89),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u119 Z2820 119),(R (R Z7732 u25 25) u89 89),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z401,Z4424,Z401,Z401⟩,⟨Z1369,Z6046,Z1369,Z1369⟩,⟨(R Z2188 u74 74),(R Z7185 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3052⟩,⟨⟨(R Z643 u9 9),Z4865,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1577 32),Z6390,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2343 u101 101),(R (R Z7344 u25 25) u89 89),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3335⟩,⟨⟨Z894,Z5071,Z894,Z894⟩,⟨Z1796,Z6797,Z1796,Z1796⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7522,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z984 u81 81),Z5140,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,Z6855,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z7585 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3876,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5591,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2050 48),Z7072,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z7831,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4734,Z531,Z531⟩,⟨(R u96 Z1444 96),Z6146,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R Z7217 u74 74),Z2233,Z2233⟩,(R Z3130 u57 57)⟩,⟨⟨Z692,Z4929,Z692,Z692⟩,⟨(R u32 Z1637 32),Z6545,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2386 112),Z7404,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3420⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨Z1018,Z5196,Z1018,Z1018⟩,⟨Z1869,Z6926,Z1869,Z1869⟩,⟨Z2664,Z7616,Z2664,Z2664⟩⟩,⟨⟨(R Z322 u3 3),Z4056,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1215 32),Z5743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z7101,Z2110,Z2110⟩,Z2979⟩,⟨⟨Z562,Z4760,Z562,Z562⟩,⟨(R u85 Z1506 85),(R Z6221 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2261 48),(R Z7255 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u118 Z3189 118)⟩,⟨⟨Z739,Z4985,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7438 u25 25) u89 89),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3455⟩⟩,⟨⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z1039,Z5247,Z1039,Z1039⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6962,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u118 Z2774 118),(R (R Z7702 u25 25) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z359,Z4184,Z359,Z359⟩,⟨Z1325,(R (R Z5986 u25 25) u89 89),Z1325,Z1325⟩,⟨Z2164,Z7142,Z2164,Z2164⟩,(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,⟨⟨Z616,Z4814,Z616,Z616⟩,⟨(R u96 Z1546 96),(R (R Z6307 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2310 37),Z7311,(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3317⟩,⟨⟨Z777,Z5059,Z777,Z777⟩,⟨Z1758,(R (R Z6768 u25 25) u89 89),Z1758,Z1758⟩,⟨(R u112 Z2472 112),Z7494,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩⟩,⟨⟨⟨Z257,Z3854,Z257,Z257⟩,⟨(R u85 Z1126 85),Z5303,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2002 u55 55),(R Z7040 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u127 (R u119 Z2830 119) 127),Z7739,(R u127 (R u119 Z2830 119) 127),(R u127 (R u119 Z2830 119) 127)⟩⟩,⟨⟨(R u65 Z443 65),Z4488,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1395,Z6066,Z1395,Z1395⟩,⟨Z2203,(R (R (R Z7191 u25 25) u74 74) u89 89),Z2203,Z2203⟩,Z3080⟩,⟨⟨Z648,Z4905,Z648,Z648⟩,⟨(R u96 Z1600 96),Z6426,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u101 101),(R (R Z7351 u25 25) u89 89),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3352⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5083,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1812,(R (R Z6807 u25 25) u89 89),Z1812,Z1812⟩,⟨(R u113 Z2512 113),Z7529,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3666,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z989,Z5145,Z989,Z989⟩,⟨Z1852,Z6886,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7590,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5632,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2067 112),Z7080,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2942 u89 89)⟩,⟨⟨Z541,Z4741,Z541,Z541⟩,⟨(R u96 Z1451 96),(R Z6174 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R Z7224 u74 74),Z2237,Z2237⟩,(R u127 Z3135 127)⟩,⟨⟨Z705,Z4934,Z705,Z705⟩,⟨(R u32 Z1642 32),Z6562,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z7410,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3760,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨(R u37 Z1875 37),Z6940,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2672,Z7622,Z2672,Z2672⟩⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,⟨(R u96 Z1232 96),Z5879,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2131,(R (R Z7118 u25 25) u89 89),Z2131,Z2131⟩,Z2991⟩,⟨⟨Z567,Z4771,Z567,Z567⟩,⟨(R Z1515 u89 89),Z6234,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R Z7275 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u118 Z3202 118)⟩,⟨⟨Z749,Z4999,Z749,Z749⟩,⟨Z1723,(R (R Z6720 u25 25) u89 89),Z1723,Z1723⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7444,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3488⟩⟩,⟨⟨⟨Z191,Z3827,Z191,Z191⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5258,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1933 37),Z6969,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨(R u118 Z2778 118),(R (R Z7715 u25 25) u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z378,Z4229,Z378,Z378⟩,⟨Z1351,Z6002,Z1351,Z1351⟩,⟨Z2170,Z7160,Z2170,Z2170⟩,(R u127 Z3030 127)⟩,⟨⟨Z621,Z4839,Z621,Z621⟩,⟨(R u96 Z1556 96),Z6342,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2315 37),Z7322,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3321⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5063,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1762,Z6780,Z1762,Z1762⟩,⟨(R u112 Z2477 112),Z7500,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3528⟩⟩,⟨⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5345,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u119 Z2020 119),(R Z7047 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,Z7756,Z2840,Z2840⟩⟩,⟨⟨Z471,Z4584,Z471,Z471⟩,⟨Z1406,Z6094,Z1406,Z1406⟩,⟨Z2209,(R Z7200 u74 74),Z2209,Z2209⟩,Z3088⟩,⟨⟨Z663,Z4911,Z663,Z663⟩,⟨(R u96 Z1604 96),(R (R Z6494 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z7360,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3380⟩,⟨⟨(R Z932 u81 81),Z5104,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1817,Z6816,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7537,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30403 ok30403)
