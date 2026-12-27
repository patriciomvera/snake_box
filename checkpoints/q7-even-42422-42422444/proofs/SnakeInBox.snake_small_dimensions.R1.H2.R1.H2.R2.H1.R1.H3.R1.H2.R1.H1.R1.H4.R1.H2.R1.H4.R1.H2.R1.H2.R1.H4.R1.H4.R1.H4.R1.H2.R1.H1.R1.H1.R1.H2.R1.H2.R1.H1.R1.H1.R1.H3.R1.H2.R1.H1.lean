import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37252 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490073) (lf 909818393321062408) (lf 90117)) (node (lf 11879686313) (lf 1144021519950659638) (lf 9002902928456405270596) (lf 11879686313)) (node (lf 61028197523471) (lf 7379535384781250838556) (lf 61028197523471) (lf 61028197523471)) (node (lf 1126030764565946570) (lf 9372026969911710318676) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 783713206245908618) (lf 3391821) (lf 945853783786012684) (lf 783713206245908618)) (node (lf 135802505322647) (lf 6198808649475800924176) (lf 1108016363773804654) (lf 135802505322647)) (node (lf 102762974726248130400632900) (lf 9371783751342576058408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 134151224066060) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698143883) (lf 3252619) (lf 9002812826777043746830) (lf 14698143883)) (node (lf 8523341883) (lf 6346391613663047041048) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 8855364992568851546158) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 1157540564095877158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10920724719606218145800) (lf 954870333587488792) (lf 8781695096670051434518) (lf 10920724719606218145800)) (node (lf 12027664488512367419458) (lf 7600896311467144855576) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967070935) (lf 8043681238323460374586) (lf 14967070935) (lf 14967070935)) (node (lf 140204578889951) (lf 141303217733742) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 9224254817156718952456) (lf 40133852274697)) (node (lf 102266796671155) (lf 1144024269602144328) (lf 8781695121958818873412) (lf 102266796671155)) (node (lf 131406606491847) (lf 9150341752166807830558) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104396091565) (lf 9372063014101892137072) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 936836693155233928) (lf 3359063) (lf 1044943972181000204) (lf 936836693155233928)) (node (lf 12416639157) (lf 7526983229984559317008) (lf 9076897093423981297774) (lf 12416639157)) (node (lf 14832804037) (lf 9372062974519473537064) (lf 14832804037) (lf 14832804037)) (node (lf 1675407239156768820) (lf 111060204134414) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14832607389) (lf 3391869) (lf 9002902898769591320590) (lf 14832607389)) (node (lf 17114325151) (lf 6641584554839210524696) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 9298276001523035996206) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243499579) (lf 945853789087875122) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3959808045) (lf 1135014318951071772) (lf 909835987520634918) (lf 3959808045)) (node (lf 114912455614661) (lf 7822347312344609701912) (lf 114912455614661) (lf 114912455614661)) (node (lf 729169) (lf 7600977402648716738632) (lf 729169) (lf 729169)) (node (lf 1056881) (lf 1108000967859552338) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1006739467) (lf 3195187) (lf 9076897037348888281096) (lf 1006739467)) (node (lf 1482931) (lf 1080980466318344259) (lf 8781596043866528170054) (lf 1482931)) (node (lf 5436448785) (lf 8043681222930297585694) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740299874350) (lf 1157533965012746248) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47832447000599) (lf 3162467) (lf 1071984262045827084) (lf 47832447000599)) (node (lf 138001394393267) (lf 8855220860888101011472) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748167) (lf 9298239971626505338924) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513849524) (lf 1125988427059118094) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 122608365592727) (lf 756683906732064784) (lf 8707908115977032499214) (lf 122608365592727)) (node (lf 1548465) (lf 7600833261072361553944) (lf 1548465) (lf 1548465)) (node (lf 1810525) (lf 9371900851529957670964) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501134010) (lf 141300801765444) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1433647) (lf 918826688061136936) (lf 909834888814297138) (lf 1433647)) (node (lf 8560226109437932765320) (lf 9371927857734559154200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2105553) (lf 9298239987019668127816) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 1157562559160598638) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017453136196747268) (lf 3547567) (lf 801723200399654924) (lf 81000834017453136196747268)) (node (lf 65425170161687) (lf 1144046255204073539) (lf 9076897071433748742214) (lf 65425170161687)) (node (lf 50033618231379) (lf 9371729708147047514152) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 91270269943820) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 3211631) (lf 8781325797102559870990) (lf 1253401)) (node (lf 8389107757) (lf 9298239956233342550032) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 7600896323561772761134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 1157560354231730198) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1474728) (lf 1135014318145765392) (lf 8707745990788493377558) (lf 1474728)) (node (lf 1663171) (lf 7527082313574408159256) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 9371846809433940754486) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527069) (lf 945864784204152902) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1071961176731410598) (lf 900827139535339566) (lf 945866984368259122) (lf 1071961176731410598)) (node (lf 12249124504285802504260) (lf 7379454319987958022172) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1621361843598065704) (lf 9298276018015710412876) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162383) (lf 6567680476157833232392) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 7748434226463977652232) (lf 1597579)) (node (lf 16174686377) (lf 1135009369000796218) (lf 1044946177378549828) (lf 16174686377)) (node (lf 114912858300615) (lf 7600977378459460927516) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 9298140915524447191126) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837191354310794) (lf 3359055) (lf 1098976173398310924) (lf 927837191354310794)) (node (lf 9076653869361651925142) (lf 7600761199080276983824) (lf 1126035160329830518) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 8855337967672552390696) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 137449758998540) (lf 16577880275) (lf 16577880275))) (node (node (lf 119857371906186) (lf 3375481) (lf 7748515294555805351950) (lf 119857371906186)) (node (lf 4228243487) (lf 6862900447727854010392) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 9150539919346505515054) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554745) (lf 1071947981584711718) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416524455) (lf 711654507528044572) (lf 7231925408891845099558) (lf 12416524455)) (node (lf 118211393167559) (lf 7822320290746845429784) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 9371864826031473524794) (lf 14967038159) (lf 14967038159)) (node (lf 140204578693311) (lf 135253487263862) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 9740205152083120300036) (lf 3522857) (lf 945866981549686792) (lf 9740205152083120300036)) (node (lf 133053390700723) (lf 1080976068271767619) (lf 9224434994127162933316) (lf 133053390700723)) (node (lf 8781650092566125297862) (lf 7379481342685233922078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399415980) (lf 141303082745889) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 12147990681) (lf 3440987) (lf 1126008766681628684) (lf 12147990681)) (node (lf 12416622761) (lf 7379454313390888255504) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9297942734051098345516) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 945833992576573454) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960966121102950414) (lf 3539325) (lf 1044946173754671118) (lf 10551960966121102950414)) (node (lf 499769) (lf 7527028270378879615000) (lf 499769) (lf 499769)) (node (lf 14832853195) (lf 7527091336166825705524) (lf 14832853195) (lf 14832853195)) (node (lf 1702429936633724986) (lf 1157554858552557618) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 163830319906826) (lf 783713201077731358) (lf 8781541983078813581350) (lf 163830319906826)) (node (lf 128107132035271) (lf 9150512885654113337368) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827037) (lf 7822347338732888768584) (lf 1827037) (lf 1827037)) (node (lf 2105585) (lf 1157554862176436328) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13624270987) (lf 3326259) (lf 801718802353078284) (lf 13624270987)) (node (lf 16443187381) (lf 1144030866671910996) (lf 8707908146763358076998) (lf 16443187381)) (node (lf 14027448525) (lf 9371873817837565493278) (lf 14027448525) (lf 14027448525)) (node (lf 132507191861423) (lf 1157540562082611208) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047979033067543) (lf 3309923) (lf 1108015258624950284) (lf 1252047979033067543)) (node (lf 16845889723) (lf 7896044212248988041232) (lf 16845889723) (lf 16845889723)) (node (lf 119311441649815) (lf 7822230230848925761582) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827109511223) (lf 1157522970835828758) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 900799095143686160) (lf 9076861011850404134926) (lf 270367)) (node (lf 1515681) (lf 7379481339386699038744) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 9372026952319524274228) (lf 6241869853) (lf 6241869853)) (node (lf 9372076526007534436538) (lf 1157540566109143108) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 4228243471) (lf 1116985074618228776) (lf 8781532982476628590642) (lf 4228243471)) (node (lf 120410416455883) (lf 9372080980121890029592) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 9372081006510169096264) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 639585914816921608) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43433863553039) (lf 3260741) (lf 801731996492808204) (lf 43433863553039)) (node (lf 101717107957911) (lf 1144050657881211000) (lf 1062964974337228882) (lf 101717107957911)) (node (lf 1522266157846519874) (lf 7896017203845363302440) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192107217) (lf 107762944606220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028833030774792) (lf 3375473) (lf 7231871352502177021966) (lf 10330573028833030774792)) (node (lf 12685107357) (lf 9372080975723843518480) (lf 12685107357) (lf 12685107357)) (node (lf 1777753) (lf 7527172397661583638574) (lf 1777753) (lf 1777753)) (node (lf 1144050661371822294) (lf 801732003941990438) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1324087980348211239) (lf 711652308504789016) (lf 7748524306153106620438) (lf 1324087980348211239)) (node (lf 46734143692805) (lf 9371756720948718764056) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980353181) (lf 8855392018564662329398) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 1157554859894734918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1071961176664227982) (lf 1080959575597277230) (lf 1098989371699134514) (lf 1071961176664227982)) (node (lf 121509793849541) (lf 7600833263271384809500) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 9298140911126400680014) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326223) (lf 7748272096877392019464) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 4630618117) (lf 3359007) (lf 9002812823478508863496) (lf 4630618117)) (node (lf 1378133375436881971) (lf 954873077803057219) (lf 1107996572161851460) (lf 1378133375436881971)) (node (lf 114912858267791) (lf 9372062967922403770396) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639371844329504812) (lf 9372081014206750490710) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 26939175854089) (lf 3227987) (lf 945863679390810124) (lf 26939175854089)) (node (lf 1515577) (lf 8855139796094808195088) (lf 9076843034835289964626) (lf 1515577)) (node (lf 14832804051) (lf 9371864816135868874792) (lf 14832804051) (lf 14832804051)) (node (lf 16309182643) (lf 747686058359308302) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 3473785) (lf 9002893891570336563214) (lf 1286173)) (node (lf 12819325103) (lf 7822131139562495524888) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 9298122879135705120814) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812229816) (lf 1107976778603741222) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104984289447) (lf 878304192388087836) (lf 8707664934791293583398) (lf 128104984289447)) (node (lf 117661570228418) (lf 9150485864056349065240) (lf 117661570228418) (lf 117661570228418)) (node (lf 14966972575) (lf 9371873833230728282170) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099734106302) (lf 141304023040122) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261177481) (lf 3260715) (lf 1098989368880562184) (lf 110512261177481)) (node (lf 1387141674337476658) (lf 1144026463994478659) (lf 1044946177512767558) (lf 1387141674337476658)) (node (lf 8781650092566125265038) (lf 7379508364282998194206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1157503178686709768) (lf 1957999) (lf 1957999))) (node (node (lf 12080873624) (lf 3318163) (lf 130855440597004) (lf 12080873624)) (node (lf 16711622825) (lf 7600833256674315042832) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 7822320301741961707564) (lf 52232641470487) (lf 52232641470487)) (node (lf 134706483601589) (lf 1157552657113350158) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546511) (lf 3441023) (lf 1107996568537972750) (lf 10671546511)) (node (lf 401441) (lf 8043537104443686584344) (lf 401441) (lf 401441)) (node (lf 138003676356811) (lf 8043681235024925491252) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067229403) (lf 1107983375673507890) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 3288702989) (lf 954870333990141982) (lf 1062960573874798630) (lf 3288702989)) (node (lf 128106595147913) (lf 8043735262827291246616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1826977) (lf 9150539933640156676168) (lf 1826977) (lf 1826977)) (node (lf 3219847) (lf 1108013062487457896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42332338626565) (lf 3359035) (lf 945833992576417804) (lf 42332338626565)) (node (lf 1499191) (lf 1144031966183538774) (lf 9224416980828165046342) (lf 1499191)) (node (lf 14027432137) (lf 9372062969021915398174) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374734) (lf 1157555955245629448) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 118208171548823) (lf 3228009) (lf 1126035154961088524) (lf 118208171548823)) (node (lf 4094124085) (lf 7600959357463881646096) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 7379517380278345973806) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923153974) (lf 945844442500841494) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319071) (lf 927820693310562320) (lf 909818394260586518) (lf 1319071)) (node (lf 2105505) (lf 7895990173451506008088) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 8043618185729653817398) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419772) (lf 1157555959272161348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318524477583) (lf 1080958476085649452) (lf 909835988325941298) (lf 97318524477583)) (node (lf 8634058124478226456770) (lf 6715326497336932417564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 9371900864724097204300) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 891787497707765768) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9961593097067841052682) (lf 3227975) (lf 1044926379994693644) (lf 9961593097067841052682)) (node (lf 135802102669463) (lf 5829855753602429288464) (lf 1126015369120530514) (lf 135802102669463)) (node (lf 133605361377491) (lf 7896026211044618059816) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 13557309452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 9002758783581515202574) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 6420169582758764707864) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 8043681231726390607918) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 1157532867514368038) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100617059377319) (lf 878296495538143256) (lf 945866982489210902) (lf 100617059377319)) (node (lf 11953868503918561476612) (lf 7600878297068635340824) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8523604059) (lf 9298140897932261146678) (lf 8523604059) (lf 8523604059)) (node (lf 69827243729007) (lf 115462277578785) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7583703085) (lf 1080962874132160564) (lf 8707908135768241799218) (lf 7583703085)) (node (lf 130306960629957) (lf 7379481341585722294300) (lf 130306960629957) (lf 130306960629957)) (node (lf 136355079848104) (lf 9298276019115222040654) (lf 136355079848104) (lf 136355079848104)) (node (lf 3227927) (lf 9224011622776840503304) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 40133315338245) (lf 3211559) (lf 8560172030501967134728) (lf 40133315338245)) (node (lf 102816619602099) (lf 1117002666804314179) (lf 8781596042767016542276) (lf 102816619602099)) (node (lf 113813078204559) (lf 6715371534432717832222) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 9298276025712291807322) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849055752) (lf 3375445) (lf 1107993268392067084) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 6420178585559972954128) (lf 9076861049233799479378) (lf 3825639449)) (node (lf 134704738771141) (lf 9298140890235679752232) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 882794047180668942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958028) (lf 3244411) (lf 7748524301755060109326) (lf 10478164998020239958028)) (node (lf 12819292319) (lf 9150296712871999160344) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154291458130) (lf 9298140893534214635566) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 2056315) (lf 1157532868319674418) (lf 2056315) (lf 2056315))) (node (node (lf 12416524425) (lf 963877533110681628) (lf 909834888008990758) (lf 12416524425)) (node (lf 57729259986953) (lf 7896125281440327368728) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 9372026955618059157562) (lf 778321) (lf 778321)) (node (lf 2105473) (lf 1157554860700041298) (lf 2105473) (lf 2105473)))) (node (node (node (lf 109962438246537) (lf 3440941) (lf 8781596009781667708936) (lf 109962438246537)) (node (lf 134702591025331) (lf 1135020364117164099) (lf 1107996572296069190) (lf 134702591025331)) (node (lf 7583965263) (lf 7527172388865490616350) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 801729253485199368) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313417880) (lf 3473761) (lf 1044950569250865164) (lf 116560313417880)) (node (lf 67624193450035) (lf 7379481334988652527632) (lf 67624193450035) (lf 67624193450035)) (node (lf 65427317907479) (lf 9150503889449974857772) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664330421) (lf 1157559254183215118) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14966579343) (lf 684626312694005776) (lf 8781596013080202592270) (lf 14966579343)) (node (lf 1564849) (lf 9371702677753190219800) (lf 1564849) (lf 1564849)) (node (lf 14698569931) (lf 7896125296833490157620) (lf 14698569931) (lf 14698569931)) (node (lf 140204578791611) (lf 1157533969039278148) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 11068532865974057410572) (lf 1144001175226966046) (lf 1126010968658100262) (lf 11068532865974057410572)) (node (lf 119310502109321) (lf 9150548914451132366872) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810593) (lf 9371909869724328706120) (lf 1810593) (lf 1810593)) (node (lf 3285391) (lf 1157560360003092588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143932933) (lf 3408193) (lf 1098956382188716044) (lf 42333143932933)) (node (lf 34638307680279) (lf 1144034160575987779) (lf 9224434995226674561094) (lf 34638307680279)) (node (lf 14027399313) (lf 7379481348182792060968) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696787118) (lf 1157560353292206088) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117658348617879) (lf 3178861) (lf 909809597630562318) (lf 117658348617879)) (node (lf 4094074925) (lf 9371864802941729341456) (lf 4094074925) (lf 4094074925)) (node (lf 122609976533143) (lf 8855256906177794457646) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538359) (lf 1071945232067444758) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12148121769) (lf 981863889644314640) (lf 7305793441184017317910) (lf 12148121769)) (node (lf 581699) (lf 9297942723055982067736) (lf 581699) (lf 581699)) (node (lf 14832853197) (lf 7822320307239519846454) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245805) (lf 1157562556342026308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 131404458746023) (lf 1144008871808360492) (lf 8781541989675883348018) (lf 131404458746023)) (node (lf 8634058124478159274122) (lf 7895918118056491204636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 9298140910026889052236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195149) (lf 1098953083653816328) (lf 3195149) (lf 3195149)))) (node (node (node (lf 113809185431691) (lf 3408201) (lf 1125991174495322124) (lf 113809185431691)) (node (lf 135801968418983) (lf 6862873421732043227152) (lf 1126027463748436072) (lf 135801968418983)) (node (lf 1089990970819895490) (lf 7822257249148155150376) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9445818464107209818288) (lf 127554154201100) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550643851) (lf 3277173) (lf 7748434229762512535566) (lf 12550643851)) (node (lf 9298010295745849426076) (lf 7526974227183351070744) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973286937) (lf 9371846805035894243374) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295513) (lf 111061815795750) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12215238823) (lf 878304192119652376) (lf 1107996569074843670) (lf 12215238823)) (node (lf 116561655931074) (lf 9150404799263056248856) (lf 116561655931074) (lf 116561655931074)) (node (lf 6376054815) (lf 9372062982216054931510) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 127556906131560) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879702701) (lf 1080963973643788342) (lf 7748524331441874059332) (lf 11879702701)) (node (lf 1062970472298815690) (lf 8855220867485170778140) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 9298122900026426048596) (lf 15906726091) (lf 15906726091)) (node (lf 3375385) (lf 8559964864919107715080) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548869) (lf 3522841) (lf 7231925392399170682888) (lf 548869)) (node (lf 11879686289) (lf 918841538850160698) (lf 9076689904751377694788) (lf 11879686289)) (node (lf 12322920488879407095878) (lf 7600896313666168111132) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1941613) (lf 9298276022413756923988) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764490) (lf 3440973) (lf 1044932977064558604) (lf 927828394321764490)) (node (lf 135801968320663) (lf 6420169578360718196752) (lf 1126030762283319406) (lf 135801968320663)) (node (lf 12544200349672429731908) (lf 7600959370658021179432) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16443662547) (lf 141303619682316) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698373279) (lf 3277175) (lf 9076599803072016171022) (lf 14698373279)) (node (lf 4228309039) (lf 6420178589958019465240) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 9150512897748741242926) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 1044926383820439590) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 89464347826477860678582280) (lf 1116976278525206552) (lf 9076843001849941131286) (lf 89464347826477860678582280)) (node (lf 1468216364308684866) (lf 7896044216647034552344) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070927) (lf 9150485882748046737466) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889919) (lf 141303620386932) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40134926016521) (lf 3424553) (lf 909835985507368968) (lf 40134926016521)) (node (lf 1089973376620331187) (lf 927853678659469379) (lf 9076843027138708570180) (lf 1089973376620331187)) (node (lf 122609439662223) (lf 7379472335485979164702) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057627309) (lf 9372081028500401651824) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 936845490254913678) (lf 3424599) (lf 1062958370958917644) (lf 936845490254913678)) (node (lf 12416639145) (lf 7822131135164449013776) (lf 12416639145) (lf 12416639145)) (node (lf 16443482325) (lf 9372080988917983051816) (lf 16443482325) (lf 16443482325)) (node (lf 1675405039931916340) (lf 111061480095758) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1302559) (lf 3416479) (lf 9076689875064563744782) (lf 1302559)) (node (lf 9371806279240076607646) (lf 6715371531134182948888) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003542139091) (lf 9372062977818008420398) (lf 138003542139091) (lf 138003542139091)) (node (lf 1702429936701104218) (lf 1157540564901183538) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 3959808011) (lf 1144000075715338268) (lf 7748524314949199642662) (lf 3959808011)) (node (lf 119310502125765) (lf 7896134288639582126104) (lf 119310502125765) (lf 119310502125765)) (node (lf 729121) (lf 8855355999663247949896) (lf 729121) (lf 729121)) (node (lf 2105599) (lf 1157560358258262098) (lf 2105599) (lf 2105599)))) (node (node (node (lf 106507) (lf 3227955) (lf 9224479997138087886856) (lf 106507)) (node (lf 16443154611) (lf 1117009263874179139) (lf 9002956972751445442630) (lf 16443154611)) (node (lf 7583965257) (lf 9150485867354883948574) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735787) (lf 111061480046600) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 3195235) (lf 1099005860212703244) (lf 47832447049751)) (node (lf 16845873339) (lf 9371729694952907980816) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415315) (lf 9372026947921477763116) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982617780) (lf 747686058896179222) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 122608365592719) (lf 810727102260609040) (lf 8781695092272004923406) (lf 122608365592719)) (node (lf 1548449) (lf 6641611576436974796824) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 8043744285419708792884) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501002938) (lf 945863679390810145) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3288719399) (lf 927833887450095656) (lf 7748515314347014651954) (lf 3288719399)) (node (lf 8560262138234951729288) (lf 9298239960631389061144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1712289) (lf 9372026963314640552008) (lf 1712289) (lf 1712289)) (node (lf 3416479) (lf 1157560360539963508) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171471) (lf 3178821) (lf 111060740915212) (lf 1171471)) (node (lf 65424633159703) (lf 1144046259834699888) (lf 9224471024023693590598) (lf 65424633159703)) (node (lf 12470404365078758056002) (lf 7379508369780556333096) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279995991730552880) (lf 141298384551948) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 48929945346057) (lf 3244399) (lf 9002686725987477143566) (lf 48929945346057)) (node (lf 8389107741) (lf 9372026932528314974224) (lf 8389107741) (lf 8389107741)) (node (lf 9076770979996205891734) (lf 7896044228741662457902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421687) (lf 1125982378402258966) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1474732) (lf 1143993478645571600) (lf 8781532967083465801750) (lf 1474732)) (node (lf 1728707) (lf 7600869289869380583448) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 9298077847537477845046) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527037) (lf 1044943972181000225) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1071953480082833550) (lf 918841538044854318) (lf 1044946176170590258) (lf 1071953480082833550)) (node (lf 100344827939109294114897932) (lf 7600815248872875294748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 9372062994310682837068) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211535) (lf 7231763262812585050120) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1589386) (lf 3473693) (lf 8560090965708674318344) (lf 1589386)) (node (lf 16174686353) (lf 1144016568389754938) (lf 1062960575888064580) (lf 16174686353)) (node (lf 131405666967755) (lf 9371864809538799108124) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792233005) (lf 9298239994716249522262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 3408207) (lf 1107983372787269644) (lf 1187857)) (node (lf 9076626847213796245654) (lf 7822122127965194256400) (lf 8707908153360427843666) (lf 9076626847213796245654)) (node (lf 14564368595) (lf 9150485872852442087464) (lf 14564368595) (lf 14564368595)) (node (lf 16577880243) (lf 675618011645919246) (lf 16577880243) (lf 16577880243))) (node (node (lf 119859250970780) (lf 3408249) (lf 8560172033800502018062) (lf 119859250970780)) (node (lf 8523341871) (lf 7379409281792660979736) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 9298113871936450363438) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 1157555957258895398) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11342766217) (lf 878288799225069596) (lf 7305712385186817523750) (lf 11342766217)) (node (lf 963883583378350274) (lf 7896107267041817853976) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587351) (lf 8043708259921224646714) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 141303754604662) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 9740205152083657170948) (lf 3162411) (lf 1044946173352017928) (lf 9740205152083657170948)) (node (lf 1482805) (lf 1117004865827602499) (lf 9076870048736472842308) (lf 1482805)) (node (lf 8191291231262545068174) (lf 7600842271570151194654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218401956012) (lf 88519812939784) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14295474329) (lf 3473755) (lf 115462277578764) (lf 14295474329)) (node (lf 12416622745) (lf 7895963147455695224848) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 9371765739143089799212) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320629) (lf 945844441963970574) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613844549654) (lf 3359103) (lf 1062960572264185870) (lf 10551960982613844549654)) (node (lf 499745) (lf 7600815246673852039192) (lf 499745) (lf 499745)) (node (lf 122610245066955) (lf 9371765743541136310324) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140467) (lf 1071954578654478386) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 163831125213194) (lf 819741998096760862) (lf 9224263840848648126502) (lf 163831125213194)) (node (lf 114912455614601) (lf 9298086838244058185752) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827033) (lf 8855365006862502707272) (lf 1827033) (lf 1827033)) (node (lf 3162371) (lf 1071984262045827105) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1663115) (lf 3391797) (lf 882783596853706764) (lf 1663115)) (node (lf 1548469) (lf 1117010363385823299) (lf 8781695123058330501190) (lf 1548469)) (node (lf 14027448521) (lf 9298239963929923944478) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485263) (lf 1044923633363648520) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256777044239291973655) (lf 3342691) (lf 1108016358136594444) (lf 10256777044239291973655)) (node (lf 16845856947) (lf 9297996761853464100880) (lf 16845856947) (lf 16845856947)) (node (lf 122609976631495) (lf 9150395804158429397038) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 882787998994300950) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 900827137522073616) (lf 9003083042754686468110) (lf 270365)) (node (lf 2105529) (lf 7527055291976643887128) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 9372062981116543303732) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 1044942876494856260) (lf 2072701) (lf 2072701))) (node (node (lf 7449600047) (lf 1134999473396146216) (lf 9002893911361545863218) (lf 7449600047)) (node (lf 113813212455051) (lf 6198817663272125448220) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 9371873843126332932172) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 675614712372756488) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43432789794827) (lf 3293509) (lf 882796790993436684) (lf 43432789794827)) (node (lf 135802102669491) (lf 1144052852273938499) (lf 1071972173591986258) (lf 135802102669491)) (node (lf 120410953392339) (lf 8043591156435308150824) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107185) (lf 141300398063628) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893321) (lf 3408241) (lf 7305658328797149446158) (lf 10268893321)) (node (lf 16980091067) (lf 5829873772398985314328) (lf 16980091067) (lf 16980091067)) (node (lf 5973401685) (lf 7600959373956556062766) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371822262) (lf 1157522971909570598) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 161631296618535) (lf 878288798956634136) (lf 8560181045397803286550) (lf 161631296618535)) (node (lf 11953868503918762827842) (lf 6863008534118911098904) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1826911) (lf 9150539923744552026166) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 1071965570347876385) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1450033) (lf 1116988373153112110) (lf 1107996570953891890) (lf 1450033)) (node (lf 130305886871749) (lf 7895981168451274506268) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355549880520) (lf 9371927887421373104206) (lf 136355549880520) (lf 136355549880520)) (node (lf 3440913) (lf 8559928836122088685576) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1122313) (lf 3408159) (lf 9076599799773481287688) (lf 1122313)) (node (lf 168228903354419) (lf 963880284506996808) (lf 1126010970671366212) (lf 168228903354419)) (node (lf 131405666967695) (lf 9372080982320913285148) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639378441399271468) (lf 9150666044325327929434) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 44531361898505) (lf 3277139) (lf 1044942872669356044) (lf 44531361898505)) (node (lf 3825655861) (lf 9150287701274697891856) (lf 9224416987425234813010) (lf 3825655861)) (node (lf 134704470319301) (lf 7896134297435675148328) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 1157516373229092878) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1279055281669775372) (lf 3506553) (lf 9076680867865308987406) (lf 1279055281669775372)) (node (lf 12819325087) (lf 7895918115857467949080) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 9371909855430677545006) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 1157560355305472038) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128104447402121) (lf 900827138327379996) (lf 8781451911086266007590) (lf 128104447402121)) (node (lf 1646665) (lf 9298059816646293913624) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 8855419042361449857082) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 1044950573076250706) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 1107996568135319560) (lf 110512261243017)) (node (lf 11363716799950966136882) (lf 1144026468625399884) (lf 1062960576022282310) (lf 11363716799950966136882)) (node (lf 8781650092016033906830) (lf 7896026205547059920926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 725162012505718792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14228357272) (lf 3375457) (lf 134153975529484) (lf 14228357272)) (node (lf 16711622809) (lf 7895981161854204739600) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 7896107278036934131756) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 1062938032275816462) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12819095703) (lf 3473791) (lf 1126010967047487502) (lf 12819095703)) (node (lf 96718788214909369626001440) (lf 8855193843688383250456) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070923) (lf 9298059832039456702516) (lf 14967070923) (lf 14967070923)) (node (lf 139105067229371) (lf 1157560356110778418) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 4094009357) (lf 963877533244899358) (lf 1071967773129556006) (lf 4094009357)) (node (lf 128107132035269) (lf 9298113859841822457880) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 8043744296414825070664) (lf 1810649) (lf 1810649)) (node (lf 3227907) (lf 1157560359734657128) (lf 3227907) (lf 3227907)))) (node (node (node (lf 24740957921293) (lf 3506491) (lf 1044913185854963724) (lf 24740957921293)) (node (lf 31339772796967) (lf 1080983764853276739) (lf 8781713137456840015942) (lf 31339772796967)) (node (lf 16174948557) (lf 9372080983420424912926) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374702) (lf 1098966828892192776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782161559) (lf 3260777) (lf 6567716508253387145230) (lf 118209782161559)) (node (lf 4094124077) (lf 7822320286348798918672) (lf 4094124077) (lf 4094124077)) (node (lf 118211661586583) (lf 7600878309163263246382) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684412239320891446) (lf 1157540563022135318) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319069) (lf 954842291477438480) (lf 7231925400095752077334) (lf 1319069)) (node (lf 9445588753034933305504) (lf 8043564126041450856472) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 9150422830154240180278) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658288700) (lf 1157559257807093828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 131403519221927) (lf 1116987273641484332) (lf 7748524321546269409330) (lf 131403519221927)) (node (lf 8043708269824413548682) (lf 7379409283991684235292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 8855401037858544992332) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227913) (lf 111059801309192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9961593105863934074890) (lf 3260743) (lf 1062940778772611084) (lf 9961593105863934074890)) (node (lf 105015642841255) (lf 6346364587667236257808) (lf 1062977068965134440) (lf 105015642841255)) (node (lf 8929206034056162730178) (lf 8043600163634562908200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507057856689) (lf 17248632844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671595659) (lf 3506545) (lf 7231925395697705566222) (lf 10671595659)) (node (lf 12684992669) (lf 6715317487938654404632) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 8855337970971087274030) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 891803990382395425) (lf 2039929) (lf 2039929))) (node (node (lf 100067236446375) (lf 783709902542848024) (lf 1044946174291542038) (lf 100067236446375)) (node (lf 117111747322053) (lf 7822239225953552613400) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 9371927874227233570870) (lf 6376087583) (lf 6376087583)) (node (lf 69827243728991) (lf 115462278226002) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3288670225) (lf 1135006070465912884) (lf 8781713126461723738162) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 7527055294175667142684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621220008) (lf 9372062995410194464846) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3277079) (lf 6567716504954852261896) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 22541666164741) (lf 3227943) (lf 8781532959386884407304) (lf 22541666164741)) (node (lf 133602945179827) (lf 1135017065582231619) (lf 9002956971651933814852) (lf 133602945179827)) (node (lf 131406606491851) (lf 6862945487022662680606) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127639757) (lf 9372063002007264231514) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 3391829) (lf 1126007667169984524) (lf 97316511015049)) (node (lf 8120639541) (lf 6641539514444890226704) (lf 9003083080138081812562) (lf 8120639541)) (node (lf 14564368581) (lf 9371927866530652176424) (lf 14564368581) (lf 14564368581)) (node (lf 66528305913909) (lf 1157532865903755278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958028) (lf 3277179) (lf 8560181040999756775438) (lf 10478164998020239958028)) (node (lf 17114325175) (lf 9297870665461944008728) (lf 17114325175) (lf 17114325175)) (node (lf 12765696389844770185298) (lf 9371927869829187059758) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69827377979483) (lf 1157533967831318578) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15637881001) (lf 981891931620196380) (lf 7748515307749944885286) (lf 15637881001)) (node (lf 57729259970569) (lf 8043699234030272217112) (lf 57729259970569) (lf 57729259970569)) (node (lf 778273) (lf 9298276008120105762874) (lf 778273) (lf 778273)) (node (lf 1056895) (lf 1071972170840522834) (lf 1056895) (lf 1056895)))) (node (node (node (lf 109962438312073) (lf 3457325) (lf 9076743914961557405704) (lf 109962438312073)) (node (lf 12685058227) (lf 1135020368882270286) (lf 1126010970805583942) (lf 12685058227)) (node (lf 5436465169) (lf 7600959365160463040542) (lf 5436465169) (lf 5436465169)) (node (lf 1648386740367253582) (lf 882794046778015752) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1237015) (lf 3490145) (lf 1071972167417741324) (lf 1237015)) (node (lf 8254873651) (lf 7527055287578597376016) (lf 8254873651) (lf 8254873651)) (node (lf 65426780905495) (lf 9371864818334892130348) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863572) (lf 1107974028549603342) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14966841503) (lf 878287698908119056) (lf 9002956941965119864846) (lf 14966841503)) (node (lf 1564833) (lf 6420241640352802766872) (lf 1564833) (lf 1564833)) (node (lf 16846119123) (lf 8043699249423435006004) (lf 16846119123) (lf 16846119123)) (node (lf 140204578660539) (lf 111063828299809) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 15906250925) (lf 1144021518340046878) (lf 8781596026274342125606) (lf 15906250925)) (node (lf 128106595131529) (lf 9298122867041077215256) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777873) (lf 9150566955237920948296) (lf 1777873) (lf 1777873)) (node (lf 3293443) (lf 1157559260625666158) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42334217805837) (lf 3440961) (lf 1107963581577674764) (lf 42334217805837)) (node (lf 30239992635415) (lf 1117024657037197379) (lf 9003083073541012045894) (lf 30239992635415)) (node (lf 16174948497) (lf 7600842277067709333544) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 1157562552315494408) (lf 1974385) (lf 1974385))) (node (node (lf 117659959230615) (lf 3244397) (lf 7748308128972945932302) (lf 117659959230615)) (node (lf 4094074909) (lf 7896134284241535614992) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 9150404811357684154414) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672215) (lf 1157555956185153558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12081004712) (lf 1080943082922860560) (lf 909834886935248918) (lf 12081004712)) (node (lf 680003) (lf 9371729699350954491928) (lf 680003) (lf 680003)) (node (lf 16980353243) (lf 7896107283534492270646) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 111063962533921) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 131403384938639) (lf 819750794189783086) (lf 9002902918560800620594) (lf 131403384938639)) (node (lf 1679437) (lf 8855148809891132719132) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098120) (lf 9150666036628746534988) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3244301) (lf 1107960283042775048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 96217938927759) (lf 3424585) (lf 882803388063301644) (lf 96217938927759)) (node (lf 135801968418967) (lf 7526956208386795044880) (lf 1108015264262176876) (lf 135801968418967)) (node (lf 1089990970954113218) (lf 7896044225443127574568) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445818464106941382832) (lf 141302814277644) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698127499) (lf 3162487) (lf 8560090969007209201678) (lf 14698127499)) (node (lf 1564735) (lf 7600761203478323494936) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 9298077843139431333934) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 111061815533606) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1384489) (lf 900827138058944536) (lf 1126010967584358422) (lf 1384489)) (node (lf 116561924366530) (lf 9297978751853001097240) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523604047) (lf 9372080996614564446262) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186097745982) (lf 141302815080552) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11879702697) (lf 1116992771199623222) (lf 8560181070686570725444) (lf 11879702697)) (node (lf 1062970472097464516) (lf 9371729701549977747484) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846282987) (lf 9371909876321398472788) (lf 16846282987) (lf 16846282987)) (node (lf 3408153) (lf 9076473698983914684424) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548875) (lf 3375389) (lf 7305712368694143107080) (lf 548875)) (node (lf 16174686381) (lf 1080966172667043898) (lf 9224263857341322543172) (lf 16174686381)) (node (lf 12322848423588720590862) (lf 7896044218846057807900) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930637) (lf 9372081013107238862932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837190414786698) (lf 3457357) (lf 1062947375842476044) (lf 927837190414786698)) (node (lf 7010591510958326464662) (lf 6862891436130552741904) (lf 1108019662308687988) (lf 7010591510958326464662)) (node (lf 12544308438262711230546) (lf 7822320299542938452008) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443662515) (lf 135250735710220) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698373259) (lf 3309943) (lf 7305793436785970806798) (lf 14698373259)) (node (lf 4228309023) (lf 6641539518842936737816) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 9298086850338686091310) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 1157552658723962918) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10920940896786848227336) (lf 1143997876692082712) (lf 8781713111068560949270) (lf 10920940896786848227336)) (node (lf 1468220762355195970) (lf 7527172385566955733016) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587355) (lf 9298059835337991585850) (lf 17114587355) (lf 17114587355)) (node (lf 140204578824415) (lf 135253487173665) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740061028098951421956) (lf 3457321) (lf 7748524298456525225992) (lf 9740061028098951421956)) (node (lf 133053122248883) (lf 963882483530252364) (lf 9224416979728653418564) (lf 133053122248883)) (node (lf 131405532684431) (lf 7527046288075924013086) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 9372081032898448162936) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850312) (lf 3359067) (lf 1071965570347876364) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 7895918111459421437968) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 7527055302971760164908) (lf 16443416773) (lf 16443416773)) (node (lf 1675407238955171892) (lf 111060204920846) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 34636696838159) (lf 3441021) (lf 9224263827654508593166) (lf 34636696838159)) (node (lf 516153) (lf 6862945483724127797272) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 9372080992216517935150) (lf 14832853203) (lf 14832853203)) (node (lf 1702429936701104186) (lf 1044932980890206258) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1342104577880981514) (lf 1144021518205829148) (lf 8560181054193896308774) (lf 1342104577880981514)) (node (lf 128106595147973) (lf 8043708241229526974488) (lf 128106595147973) (lf 128106595147973)) (node (lf 663585) (lf 9298077857433082495048) (lf 663585) (lf 663585)) (node (lf 2105597) (lf 1126015366369067090) (lf 2105597) (lf 2105597)))) (node (node (node (lf 122891) (lf 3277107) (lf 675618010907656204) (lf 122891)) (node (lf 16443154611) (lf 1135023662652096579) (lf 9076743949046417866822) (lf 16443154611)) (node (lf 5436416017) (lf 7600977379558972555294) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735759) (lf 141300801273864) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252030385236410391) (lf 3228003) (lf 1108013059601661964) (lf 1252030385236410391)) (node (lf 12819325107) (lf 7896026197850478526480) (lf 12819325107) (lf 12819325107)) (node (lf 119311441748119) (lf 9372080991117006307372) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1157516373765963798) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 819734301515366416) (lf 9076842997451894620174) (lf 8191210140627843072142)) (node (lf 2105533) (lf 6715398552731947221016) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 9371909858729212428340) (lf 6241869901) (lf 6241869901)) (node (lf 9372081034554964132026) (lf 945863684692525124) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3154436111) (lf 981877083783847976) (lf 8560172053591711318066) (lf 3154436111)) (node (lf 8560262142083443769480) (lf 9372026936926361485336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9445732885817342951584) (lf 9298276015816687157320) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3449251) (lf 1157562559563251828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 25840603766799) (lf 3195205) (lf 1071939182068416524) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 1135043453861691459) (lf 9224480031222948347974) (lf 93696104730989123407757334)) (node (lf 1522263958689046594) (lf 7600869298665473605672) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 111225898279994892218925104) (lf 97867339808780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330573028833030774806) (lf 3285391) (lf 9076473702282449567758) (lf 10330573028833030774806)) (node (lf 12685107381) (lf 9298275985030361579536) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061472918) (lf 8855274920576303972398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 1125988427595989014) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 1144021517400522768) (lf 9076680872263355498518) (lf 1368103)) (node (lf 1613893) (lf 7896017195049270280216) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9371864823832450269238) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 1044943976006484038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1071961176731410574) (lf 927848737299611694) (lf 1062960574680105010) (lf 1071961176731410574)) (node (lf 114912724082885) (lf 7895963154052764991516) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 9372081008709192351820) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244303) (lf 7305550239107557474312) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 872488965) (lf 3490077) (lf 8707664918298619166728) (lf 872488965)) (node (lf 1466419) (lf 918844288233209928) (lf 1071967775142821956) (lf 1466419)) (node (lf 114912858300559) (lf 9298239962830412316700) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868428) (lf 9372026971011221946454) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 9346855575561) (lf 3457359) (lf 891820483057057804) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 7895909104260166680592) (lf 8781695129655400267858) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 9298059825442386935848) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 725162012908371982) (lf 16846315731) (lf 16846315731))) (node (node (lf 119859250954378) (lf 3424633) (lf 8707745986390446866446) (lf 119859250954378)) (node (lf 8523341855) (lf 7526983234382605828120) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 9371900848231422787630) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 1098969579348983846) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15637749927) (lf 878296495806578716) (lf 909824992404193318) (lf 15637749927)) (node (lf 113263121064130) (lf 8043681219631762702360) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038111) (lf 8855364999165921312826) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388927) (lf 137452510461985) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 92919001391241) (lf 3195179) (lf 1062960571861532680) (lf 92919001391241)) (node (lf 64325255864371) (lf 1135019264605519939) (lf 9224444001326417690692) (lf 64325255864371)) (node (lf 8781587041621250719886) (lf 8855220868584682405918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135037413930401964) (lf 141296371073032) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14295670937) (lf 3490139) (lf 127556905664524) (lf 14295670937)) (node (lf 16711622837) (lf 6420241635954756255760) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 7379535393577343860780) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576213) (lf 1157540562485264398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613844549646) (lf 3383707) (lf 1071967771518943246) (lf 10551960982613844549646)) (node (lf 466993) (lf 7822176175558769311768) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 7822320306140008218676) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140459) (lf 1157555958064201778) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 163831125229578) (lf 900827138461597726) (lf 945866983562952742) (lf 163831125229578)) (node (lf 128107668906183) (lf 9371873814539030609944) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 9150512912042392404040) (lf 1827025) (lf 1827025)) (node (lf 3187075) (lf 1157555961688080488) (lf 3187075) (lf 3187075)))) (node (node (node (lf 15944059559941) (lf 3424565) (lf 891790796242665484) (lf 15944059559941)) (node (lf 16443220149) (lf 1135024766928781398) (lf 9003056051943247773766) (lf 16443220149)) (node (lf 16174948559) (lf 9372026940224896368670) (lf 16174948559) (lf 16174948559)) (node (lf 131407411798191) (lf 1157552656710696968) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1252047979033116695) (lf 3178857) (lf 1126030756914511884) (lf 1252047979033116695)) (node (lf 1126004373065261234) (lf 9371783738148436525072) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068499) (lf 9297969756748374245422) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 111061480161302) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270361) (lf 918813493921603600) (lf 9076870019049658892302) (lf 270361)) (node (lf 1450145) (lf 7600842268271616311320) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 9372080995515052818484) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 1157552660737228868) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7449468943) (lf 1135014319756378152) (lf 9076680887656518287410) (lf 7449468943)) (node (lf 120410282221707) (lf 6346391615862070296604) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990851) (lf 8043735291414593568844) (lf 1990851) (lf 1990851)) (node (lf 3383707) (lf 801715503818178568) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43433863667727) (lf 3342661) (lf 891803990382395404) (lf 43433863667727)) (node (lf 101717107859607) (lf 1144052856904466556) (lf 1098993771356258386) (lf 101717107859607)) (node (lf 133605092925651) (lf 7379517376979811090472) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074449) (lf 108862456250380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 3441009) (lf 909818393723715598) (lf 12416393367)) (node (lf 12685058221) (lf 6198808653873847435288) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 7822320302841473335342) (lf 5973401673) (lf 5973401673)) (node (lf 1117028513516011702) (lf 882796790993436705) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 161631833489447) (lf 878294296514854936) (lf 9002902903167637831702) (lf 161631833489447)) (node (lf 11953832472922519257092) (lf 7379517368183718068248) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6376087639) (lf 9371900852629469298742) (lf 6376087639) (lf 6376087639)) (node (lf 9445872510601273245884) (lf 1157555959406379078) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7583703087) (lf 1135002771931029550) (lf 1126010969463406642) (lf 7583703087)) (node (lf 130306960629963) (lf 8855211860285916020764) (lf 130306960629963) (lf 130306960629963)) (node (lf 136355549880488) (lf 9150666037728258162766) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457297) (lf 8781289765007005958152) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13745036271621) (lf 3522847) (lf 909834885995724808) (lf 13745036271621)) (node (lf 168229171789875) (lf 1080973869248479299) (lf 8560235113882099269700) (lf 168229171789875)) (node (lf 122609439695047) (lf 6420223629252828135454) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104396091627) (lf 9298239996915272777818) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361882121) (lf 3293523) (lf 1071964470836232204) (lf 44531361882121)) (node (lf 8120639543) (lf 9371648630159615164432) (lf 8781713144053909782610) (lf 8120639543)) (node (lf 14295916741) (lf 8855364989270316662824) (lf 14295916741) (lf 14295916741)) (node (lf 2007157) (lf 801729253887852558) (lf 2007157) (lf 2007157))) (node (node (lf 1279072873855819788) (lf 3187075) (lf 9224254820455253835790) (lf 1279072873855819788)) (node (lf 17114325179) (lf 8043492068447412797464) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195859) (lf 8855419035764380090414) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302006923448) (lf 1125991174495322145) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11879653513) (lf 927848736091652124) (lf 9076599816266155704358) (lf 11879653513)) (node (lf 57729259987013) (lf 9371846792941266337816) (lf 57729259987013) (lf 57729259987013)) (node (lf 778333) (lf 9150566947541339553850) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 1157552661676752978) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92369178460297) (lf 3326251) (lf 1126010966644834312) (lf 92369178460297)) (node (lf 1387172460931514421) (lf 1080977167783411779) (lf 1071967775277039686) (lf 1387172460931514421)) (node (lf 1712209) (lf 7379535385880762466334) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 747686057956655112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14228553880) (lf 3408225) (lf 135253487173644) (lf 14228553880)) (node (lf 1531963) (lf 9371720687753653223440) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 9150485875051465343020) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 1071945231530573838) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966579351) (lf 3506559) (lf 8560235084195285319694) (lf 14966579351)) (node (lf 1564861) (lf 9150341748868272947224) (lf 1564861) (lf 1564861)) (node (lf 16846151899) (lf 9371846808334429126708) (lf 16846151899) (lf 16846151899)) (node (lf 140204578857179) (lf 1157562555134066738) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 7315365933) (lf 1080950779504255006) (lf 1098989370893828134) (lf 7315365933)) (node (lf 114912455598217) (lf 9371900836136794882072) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810641) (lf 9150548940839411433544) (lf 1810641) (lf 1810641)) (node (lf 3252619) (lf 1157562558757945448) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143965709) (lf 3350935) (lf 1062927584632881164) (lf 42333143965709)) (node (lf 31339772796951) (lf 1117012562409111619) (lf 9003074066341757288518) (lf 31339772796951)) (node (lf 14027432081) (lf 6641611585233067819048) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913600174) (lf 1157559253780561928) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118209782210711) (lf 3309929) (lf 7231799294908138962958) (lf 118209782210711)) (node (lf 4094124061) (lf 7600977371862391160848) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164759) (lf 7822239238048180518958) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537855774774) (lf 1044923634303172630) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1319065) (lf 963849490866397200) (lf 909824991330451478) (lf 1319065)) (node (lf 1597507) (lf 8855220865286147522584) (lf 1597507) (lf 1597507)) (node (lf 8389369885) (lf 9297996782744185028662) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 1157560357318737988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 131403519221903) (lf 1135001672419401772) (lf 8560181060790966075442) (lf 131403519221903)) (node (lf 8634004080183119200394) (lf 7526983236581629083676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642281) (lf 9298122895628379537484) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 1044909887320064008) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9961593105864873598986) (lf 3293511) (lf 1071947978161569804) (lf 9961593105864873598986)) (node (lf 105015642841239) (lf 6420151563962208682000) (lf 1071984268219891816) (lf 105015642841239)) (node (lf 981902380739748034) (lf 9371765736944066543656) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445818464107210014928) (lf 115459526115340) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550660253) (lf 3539313) (lf 7305712371992677990414) (lf 12550660253)) (node (lf 16980091053) (lf 6862891440528599253016) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 9150485876150976970798) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 1157533967026012198) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11678318759) (lf 878297595049787416) (lf 1071967772055814166) (lf 11678318759)) (node (lf 954875284611965122) (lf 7896026202248525037592) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054863) (lf 9298239977124063477814) (lf 6376054863) (lf 6376054863)) (node (lf 69827243728959) (lf 115462277963858) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 7583703081) (lf 927841584031490102) (lf 9076870038840868192306) (lf 7583703081)) (node (lf 990906280989769924) (lf 7600842270470639566876) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040960235) (lf 9372081009808703979598) (lf 16040960235) (lf 16040960235)) (node (lf 3293463) (lf 7305586267904576503816) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 40133852209157) (lf 3260711) (lf 9002893888271801679880) (lf 40133852209157)) (node (lf 133603213615283) (lf 1135017070347386952) (lf 9076743947946906239044) (lf 133603213615283)) (node (lf 122609439694991) (lf 7379454321087469649950) (lf 122609439694991) (lf 122609439694991)) (node (lf 130307900154029) (lf 9372081016405773746266) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059465) (lf 3424597) (lf 111063962533900) (lf 114908697059465)) (node (lf 8120639529) (lf 6862900443329807499280) (lf 9076870056433054236754) (lf 8120639529)) (node (lf 16443449557) (lf 9298239969427482083368) (lf 16443449557) (lf 16443449557)) (node (lf 68727329169461) (lf 891790796242821134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1548445) (lf 3309947) (lf 8707754993589701623822) (lf 1548445)) (node (lf 12819226783) (lf 9371657641756916432920) (lf 12819226783) (lf 12819226783)) (node (lf 1558312547588472923) (lf 9150666020136072118318) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 69827377979451) (lf 111062621102130) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15637749897) (lf 1080949679992627228) (lf 8781532975879558823974) (lf 15637749897)) (node (lf 99135754527527676485877828) (lf 9298077831044803428376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 761945) (lf 9372062984415078187066) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 1157555960211685458) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900812294652559497) (lf 3506477) (lf 9076861008551869251592) (lf 900812294652559497)) (node (lf 12685058227) (lf 1144027563506122819) (lf 8560235114981610897478) (lf 12685058227)) (node (lf 5436448841) (lf 7822320294045380313118) (lf 5436448841) (lf 5436448841)) (node (lf 1648386740367253550) (lf 1157532865501102088) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 30238650343447) (lf 3514795) (lf 1108000964973576204) (lf 30238650343447)) (node (lf 11585104751533025091634) (lf 7600842263873569800208) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103367511432038939215151126) (lf 8855364991469339918380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982863540) (lf 1157560353694859278) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 105014031999119) (lf 711647910458277904) (lf 9076743918260092289038) (lf 105014031999119)) (node (lf 2105535) (lf 7379472332187444281368) (lf 2105535) (lf 2105535)) (node (lf 16846119115) (lf 9298077846437966217268) (lf 16846119115) (lf 16846119115)) (node (lf 138005018534075) (lf 111063829061700) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 15906349229) (lf 774711499381112872) (lf 8781713119864653971494) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 9371909843336049639448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105561) (lf 9298140907827865796680) (lf 2105561) (lf 2105561)) (node (lf 3318163) (lf 1108016361022341230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000833945388945089052676) (lf 3506497) (lf 1125977980355592204) (lf 81000833945388945089052676)) (node (lf 65424633258023) (lf 1135039055815114819) (lf 9076870049835984470086) (lf 65424633258023)) (node (lf 8855378520966094717072) (lf 8855220874082240544808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 78067540279308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419859607) (lf 3309933) (lf 8559964868217642598414) (lf 963870386419859607)) (node (lf 8389107765) (lf 9371873810140984098832) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 9297978763947629002798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 1157559254720086038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12081004712) (lf 1116971880478695440) (lf 7748515298953851863062) (lf 12081004712)) (node (lf 1614019) (lf 6715425574329711493144) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 8043681236124437119030) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245757) (lf 111063963279430) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 131404458745999) (lf 837765192699297838) (lf 9076689894855773044786) (lf 131404458745999)) (node (lf 59928551661581) (lf 9371657643955939688476) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361844068098088) (lf 9298239989218691383372) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293453) (lf 1125974681820692488) (lf 3293453) (lf 3293453)))) (node (node (node (lf 113811198713999) (lf 3490121) (lf 891810587452260364) (lf 113811198713999)) (node (lf 105015642742935) (lf 7895891089861657165840) (lf 1126029662771691628) (lf 105015642742935)) (node (lf 1744981) (lf 8043618178033072422952) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 141303082745868) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698373277) (lf 3211639) (lf 8707664921597154050062) (lf 14698373277)) (node (lf 4228341815) (lf 7895909108658213191704) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 9371864819434403758126) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 141300801519654) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727649128487) (lf 918841536568459288) (lf 8781596017478249103382) (lf 57727649128487)) (node (lf 1630279) (lf 9371765728147973521432) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 7822320309438543102010) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711701987074490430) (lf 141303083516012) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879702673) (lf 1135007169977540662) (lf 8707755023276515573828) (lf 11879702673)) (node (lf 1062970472298815684) (lf 7896026204447548293148) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943819) (lf 9298140914424935563348) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 6567788562548890320904) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 141841429250052) (lf 3391773) (lf 909824990390927368) (lf 141841429250052)) (node (lf 11879653521) (lf 1116994970222878778) (lf 945866985576218692) (lf 11879653521)) (node (lf 12322920488879407095822) (lf 8855274910680699322396) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727060930605) (lf 8855419057754612645974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354318991) (lf 3490125) (lf 1071954575231434764) (lf 927837191354318991)) (node (lf 9076653869361651925158) (lf 7379400270195359711248) (lf 1126034060818202740) (lf 9076653869361651925158)) (node (lf 12544308438262711230532) (lf 7896107275837910876200) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846348531) (lf 141303753916428) (lf 16846348531) (lf 16846348531))) (node (node (lf 102265185861770) (lf 3342711) (lf 909834886398377998) (lf 102265185861770)) (node (lf 8523341879) (lf 6715326495137909162008) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 9371873826633658515502) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554777) (lf 1157554857747251238) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11879653543) (lf 1144021517937393688) (lf 9076870023447705403414) (lf 11879653543)) (node (lf 1468220762757849154) (lf 7600959361861928157208) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070879) (lf 9371846811632964010042) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824383) (lf 135253487526006) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205143287027277828) (lf 3506473) (lf 9224263824355973709832) (lf 9740205143287027277828)) (node (lf 133053390684339) (lf 981896882039767116) (lf 9076861041537218084932) (lf 133053390684339)) (node (lf 131406606491791) (lf 6715398556030482104350) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135039063399416012) (lf 141302814277665) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 936845490254913672) (lf 3391835) (lf 1107994367903711244) (lf 936845490254913672)) (node (lf 16711622839) (lf 9297870661063897497616) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 8855220876281263800364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 141300801323022) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52228882882575) (lf 3506557) (lf 945866981952339982) (lf 52228882882575)) (node (lf 516129) (lf 7379454317788934766616) (lf 516129) (lf 516129)) (node (lf 138003542139083) (lf 7379517383576880857140) (lf 138003542139083) (lf 138003542139083)) (node (lf 1702428837122097210) (lf 1157552659529269298) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 163831125229612) (lf 774706001822973982) (lf 8707755006783841157158) (lf 163831125229612)) (node (lf 110514274869385) (lf 8855364980474223640600) (lf 110514274869385) (lf 110514274869385)) (node (lf 106390194915959185433296928) (lf 9371864833728054919240) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105593) (lf 1157562557281550418) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1171595) (lf 3309875) (lf 747675606019325964) (lf 1171595)) (node (lf 1515701) (lf 1144030862041055299) (lf 9224317901636362715206) (lf 1515701)) (node (lf 7583965201) (lf 7896125284738862252062) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735727) (lf 945844441561317384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252047977422454807) (lf 3260771) (lf 1126027458379579404) (lf 1252047977422454807)) (node (lf 138001528610995) (lf 9371765723749927010320) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415303) (lf 7379508373079091216430) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511255) (lf 801729254424723478) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 878304191582781456) (lf 9224416950041839468558) (lf 1318945)) (node (lf 1515697) (lf 6862972505321892069400) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 9371927873127721943092) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 945863682545041476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7449468967) (lf 1080956277062393896) (lf 8707746006181656166450) (lf 7449468967)) (node (lf 8560262142083443753096) (lf 9372062965723380514840) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2900034) (lf 9372062992111659581512) (lf 2900034) (lf 2900034)) (node (lf 3482023) (lf 1157562559697469558) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43432789811215) (lf 3227973) (lf 1107967979624251404) (lf 43432789811215)) (node (lf 101717107957927) (lf 1144050653250650179) (lf 1044950575827714130) (lf 101717107957927)) (node (lf 1522266157712302146) (lf 7822230227550390878248) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192107241) (lf 141299189956620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210760) (lf 3342703) (lf 9224047654872394416142) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 9372062961325334003728) (lf 12685107373) (lf 12685107373)) (node (lf 9076798001593970114710) (lf 9371783754641110941742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1157562553255018518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 878287699444989976) (lf 909835986446893078) (lf 30239724216359)) (node (lf 46734412161093) (lf 8043591147639215128600) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 7896134305132256542774) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 1157552660871446598) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8781505959783715618958) (lf 981880382318731310) (lf 1071967773934862386) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 7379472334386467536924) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789159081) (lf 8855419053356566134862) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293455) (lf 909805199181332488) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 8781451894593591590920) (lf 4630585349)) (node (lf 32439284441139) (lf 927851487487967304) (lf 1098989372907094084) (lf 32439284441139)) (node (lf 131405666967751) (lf 9372026939125384740892) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441600868396) (lf 9372062999808240975958) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 44531361898509) (lf 3195219) (lf 111063828299788) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 8043483056850111528976) (lf 9003056058540317540434) (lf 9076653868811560468630)) (node (lf 134705007206611) (lf 9371846801737359360040) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 1157507577135939598) (lf 16846315699) (lf 16846315699))) (node (node (lf 119859250970762) (lf 3449251) (lf 8781532962685419290638) (lf 119859250970762)) (node (lf 12819325111) (lf 7600770210677578252312) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 9150548926545760272430) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360888) (lf 1157559255793827878) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 97318121824393) (lf 878300893853155356) (lf 8560090982201348735014) (lf 97318121824393)) (node (lf 117661167575234) (lf 8855337958876459368472) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587343) (lf 9298086856935755857978) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099734106334) (lf 137452510781562) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187435657) (lf 3244331) (lf 1071967771116290056) (lf 110511187435657)) (node (lf 64325524299827) (lf 1135019269370642508) (lf 945866985710436422) (lf 64325524299827)) (node (lf 8781650092566125297806) (lf 9371729702649489375262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399170220) (lf 725157614459142152) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670941) (lf 3539291) (lf 129755928952844) (lf 14295670941)) (node (lf 12416524441) (lf 7379472327789397770256) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 7527172396562072010796) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664576181) (lf 1044923633766301710) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572614550765582) (lf 3408255) (lf 1098989369283215374) (lf 86441664369572614550765582)) (node (lf 466977) (lf 7895963151853741735960) (lf 466977) (lf 466977)) (node (lf 14967070931) (lf 7896107282434980642868) (lf 14967070931) (lf 14967070931)) (node (lf 140204713140411) (lf 1157559256599134258) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1417261) (lf 918841536971112478) (lf 1044946175365283878) (lf 1417261)) (node (lf 119310502125705) (lf 7896161310237346398232) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105567) (lf 9371873840927309676616) (lf 2105567) (lf 2105567)) (node (lf 3195139) (lf 1157559260223012968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 24740152582149) (lf 3359031) (lf 111060203978764) (lf 24740152582149)) (node (lf 2007221) (lf 1144031961552699459) (lf 9076843028238220197958) (lf 2007221)) (node (lf 14027448465) (lf 9298275992726942973982) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 1157554855733985288) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 100615985504407) (lf 3211625) (lf 1108019656671526924) (lf 100615985504407)) (node (lf 1548349) (lf 7527172381168909221904) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 9371756733043346669614) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684415537923154006) (lf 141300801388566) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 270353) (lf 918841536031588368) (lf 9224480000436622770190) (lf 270353)) (node (lf 2105521) (lf 7822203197156533583896) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 7379535399074901999670) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084797) (lf 1157554859760517188) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 61026049777679) (lf 963877534184423468) (lf 9224254840246463135794) (lf 61026049777679)) (node (lf 129207314800843) (lf 6420178592157042720796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16242262210) (lf 9298113888429124780108) (lf 16242262210) (lf 16242262210)) (node (lf 3178761) (lf 882780298318807048) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9961448981879765196810) (lf 3211591) (lf 111061814788108) (lf 9961448981879765196810)) (node (lf 135802102669479) (lf 5756068777307456864272) (lf 1108000970611015762) (lf 135802102669479)) (node (lf 133605361361107) (lf 7822239234749645635624) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074417) (lf 141300532297740) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877015) (lf 3457393) (lf 7748380186566983991310) (lf 14563877015)) (node (lf 12685058205) (lf 6346382606463792283672) (lf 12685058205) (lf 12685058205)) (node (lf 8120901719) (lf 7896107279136445759534) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371592886) (lf 882796797234806822) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 161631833538599) (lf 774702703288090648) (lf 9076689879462610255894) (lf 161631833538599)) (node (lf 11953868501719538221060) (lf 7527091320773662916632) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376087631) (lf 9371909859828724056118) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 1157559257941311558) (lf 2089087) (lf 2089087))) (node (node (lf 3288702993) (lf 1144009971319988270) (lf 8781596032871411892274) (lf 3288702993)) (node (lf 130306155323589) (lf 9371720694350722990108) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033337000) (lf 9298239990318203011150) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211543) (lf 9076437670186895654920) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 22541129293829) (lf 3162407) (lf 7748515291257270468616) (lf 22541129293829)) (node (lf 168229171806259) (lf 1080973874818842696) (lf 8707809066472044118084) (lf 168229171806259)) (node (lf 131405532717255) (lf 6641584558137745408030) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873101) (lf 9372026973210245202010) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82209907429036952849072136) (lf 3342675) (lf 1098986069003108364) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 6346391609265000529936) (lf 9003074072938827055186) (lf 3825639465)) (node (lf 16443416787) (lf 9150512894450206359592) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867093) (lf 882783596853862414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279072875734892573) (lf 3219847) (lf 909835985910022158) (lf 1279072875734892573)) (node (lf 12819292335) (lf 8855148807692109463576) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844770185298) (lf 9150566940944269787182) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445854496202495295672) (lf 1157562554328760358) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15637815465) (lf 954870333855924252) (lf 7305793449980110340134) (lf 15637815465)) (node (lf 40136939708425) (lf 7600977376260437671960) (lf 40136939708425) (lf 40136939708425)) (node (lf 778329) (lf 9298239979323086733370) (lf 778329) (lf 778329)) (node (lf 9445881518900173848766) (lf 1062964971585765458) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 109961364504713) (lf 3391789) (lf 8560235080896750436360) (lf 109961364504713)) (node (lf 12416622771) (lf 1117005965339246659) (lf 1098989373041311814) (lf 12416622771)) (node (lf 5436465229) (lf 7896044219945569435678) (lf 5436465229) (lf 5436465229)) (node (lf 62129856700463) (lf 1157516372826439688) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14228553884) (lf 3440993) (lf 137452510461964) (lf 14228553884)) (node (lf 4094124083) (lf 6715398548333900709904) (lf 4094124083) (lf 4094124083)) (node (lf 65426781003799) (lf 7600977387255553949740) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 1157555955648282638) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12819095695) (lf 3539327) (lf 8707809036785230168078) (lf 12819095695)) (node (lf 1564857) (lf 9297915701458217795608) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 7822338320538517733428) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578857147) (lf 891820489163980868) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7315234829) (lf 1116979577060089886) (lf 1107996570148585510) (lf 7315234829)) (node (lf 128107668906181) (lf 8043744270026546003992) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 9298122893429356281928) (lf 2105565) (lf 2105565)) (node (lf 3260675) (lf 1157559260491448428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217707533) (lf 3375425) (lf 1071934784021839884) (lf 42334217707533)) (node (lf 65424767508503) (lf 1135026961187029059) (lf 9076861042636729712710) (lf 65424767508503)) (node (lf 16174948553) (lf 6715398561528040243240) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 1107974028146950152) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 100066162573463) (lf 3342697) (lf 7305586271203111387150) (lf 100066162573463)) (node (lf 8389107771) (lf 7896125277042280857616) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068487) (lf 7896026214343152943150) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672243) (lf 1157552657650221078) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1319057) (lf 963877532305375248) (lf 8781451902290172985366) (lf 1319057)) (node (lf 565315) (lf 9150368770466037219352) (lf 565315) (lf 565315)) (node (lf 14832853205) (lf 9371783759039157452854) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792886373586534460) (lf 1126007669787672644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105015105872015) (lf 1135014320024813612) (lf 8707755013380910923826) (lf 105015105872015)) (node (lf 8634058123378647646346) (lf 7600770212876601507868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129453998121) (lf 8855419052257054507084) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326217) (lf 1071931485486940168) (lf 3326217) (lf 3326217)))) (node (node (node (lf 87420906365067) (lf 3342663) (lf 1107976775717404684) (lf 87420906365067)) (node (lf 100617327796375) (lf 6715299469142098378768) (lf 1108013065238921320) (lf 100617327796375)) (node (lf 1089988771796639938) (lf 7379535391378320605224) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445818464107210014896) (lf 141301337702412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698143901) (lf 3178869) (lf 909824990793580558) (lf 14698143901)) (node (lf 16980091037) (lf 7379400274593406222360) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 9298059828740921819182) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 111061814788129) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12215189671) (lf 878300893584719896) (lf 1098989369820086294) (lf 12215189671)) (node (lf 112163609419970) (lf 8043600154838469885976) (lf 112163609419970) (lf 112163609419970)) (node (lf 8523604055) (lf 9372026953419035902006) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634747966) (lf 141301338685522) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7583703057) (lf 954863182198366262) (lf 909835989533900868) (lf 7583703057)) (node (lf 1062963875027697860) (lf 7895990175650529263644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846266603) (lf 8043744303011894837332) (lf 16846266603) (lf 16846266603)) (node (lf 3326231) (lf 909809597227909128) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 22541666230281) (lf 3309863) (lf 9076680864566774104072) (lf 22541666230281)) (node (lf 133603213631667) (lf 1144024264971190339) (lf 9224317900536851087428) (lf 133603213631667)) (node (lf 131405532717199) (lf 7895963155152276619294) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 9298276037806919712880) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 792721505079378056) (lf 3539285) (lf 945864778902454284) (lf 792721505079378056)) (node (lf 8120639513) (lf 7379409277394614468624) (lf 9076897090125446414440) (lf 8120639513)) (node (lf 134705007206597) (lf 9372026945722454507560) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407239156768852) (lf 891801246435426318) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1810589) (lf 3375485) (lf 8781541969884674048014) (lf 1810589)) (node (lf 17114325167) (lf 6420223625954293252120) (lf 17114325167) (lf 17114325167)) (node (lf 1558312547588464722) (lf 9298239972726016966702) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 68727731871803) (lf 141300801617970) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8560118009301034123400) (lf 1080971123422527516) (lf 9224254833649393369126) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 9371864807339775852568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761889) (lf 9372080998813587701818) (lf 761889) (lf 761889)) (node (lf 1056889) (lf 1098993768604794962) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1138699) (lf 3162419) (lf 9224443968341068857352) (lf 1138699)) (node (lf 134702859460787) (lf 963886881576763476) (lf 8707809067571555745862) (lf 134702859460787)) (node (lf 7583965261) (lf 7896107270340352737310) (lf 7583965261) (lf 7583965261)) (node (lf 1648379043718479918) (lf 891801246032773128) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47830836387863) (lf 3539297) (lf 1062977062656868364) (lf 47830836387863)) (node (lf 12685107379) (lf 7895990169053459496976) (lf 12685107379) (lf 12685107379)) (node (lf 103367511432038939215052822) (lf 9371873825534146887724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1117027414004367540) (lf 1125977980355747854) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 122606218043535) (lf 878288798419763216) (lf 9224317870850037137422) (lf 122606218043535)) (node (lf 1548473) (lf 7527046284777389129752) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 9371864822732938641460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134042) (lf 111063828799556) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 129754989985965) (lf 900812289283219496) (lf 7305793456577180106802) (lf 129754989985965)) (node (lf 7969930299079227113608) (lf 9298140881439586730008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777825) (lf 9371927884122838220872) (lf 1777825) (lf 1777825)) (node (lf 3326211) (lf 1157560360137310318) (lf 3326211) (lf 3326211)))) (node (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 747680004065902604) (lf 81000834017446539126980612)) (node (lf 65424633258007) (lf 1135039060579942512) (lf 9224444002425929318470) (lf 65424633258007)) (node (lf 1728595) (lf 9150368779262130241576) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 88520215609356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117659959279767) (lf 3342701) (lf 8707538820807587446798) (lf 117659959279767)) (node (lf 4094009373) (lf 9298113855443775946768) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 9371765740242601426990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 1107974029086474262) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1409192) (lf 1134986279256612880) (lf 8560172038198548529174) (lf 1409192)) (node (lf 1630403) (lf 7379508360984463310872) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 9150485880549023481910) (lf 14832804045) (lf 14832804045)) (node (lf 139105067180221) (lf 141300801781830) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 855780697969049742) (lf 900815587818102830) (lf 9224263847445717893170) (lf 855780697969049742)) (node (lf 59929625468941) (lf 6420223628153316507676) (lf 59929625468941) (lf 59929625468941)) (node (lf 1621357445551554600) (lf 9372026965513663807564) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326221) (lf 5534662808028219293704) (lf 3326221) (lf 3326221)))) (node (node (node (lf 113810124955787) (lf 3375437) (lf 111062620192780) (lf 113810124955787)) (node (lf 135802505322663) (lf 5829873768000938803216) (lf 1099009164519047278) (lf 135802505322663)) (node (lf 64327135158341) (lf 9297996775047603634216) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 141303216979980) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550660235) (lf 3228023) (lf 8781451897892126474254) (lf 12550660235)) (node (lf 4228341791) (lf 6198817661073102192664) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 8043708253324154880046) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 945847192018108454) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727112241161) (lf 927825091357073432) (lf 9076743922658138800150) (lf 57727112241161)) (node (lf 47834058006599) (lf 7379535382582227583000) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 7896107285733515526202) (lf 8523603999) (lf 8523603999)) (node (lf 140204578889967) (lf 130855441014894) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 16174686383) (lf 1144014369366499382) (lf 8781541999571487998020) (lf 16174686383)) (node (lf 1695823) (lf 9371765730346996776988) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 9371927890719907987540) (lf 16846250187) (lf 16846250187)) (node (lf 3473689) (lf 7231871349203642138632) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p37252 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2416686870dd13286183937f26620ccc0e6829516ad2d0659d8069168131a62f483c506be31a263dc79b0f3e2f1a63cc231016131ce0ef818d18cd31c6359876898df1e6c41d4c6b82e20a12634c5e918cf0e441e2483b96da2d7c9ce8b7e8463054405d8019002e0244049814f00c6003c006801310760a4419b834705560abc15282b3028a161c2c685910b26328411880f50156319c634939d18e631c463b8c6e98d331ec63e8c7718f1319e6358c6718ee31a2118c01719420244031800d046232ce0bb81de99431e6c3cf8ca08fdf4ba43f74cad8f8a2432632c11518af169c4038923116908c60a78c65195a0b6c089880710121f0c3e28859109a0ccc118825918ea0c2c62b4cad97c601a45ef4c6598aa01a4632483b82a202ec99f84e90b5616cc2de85090a1a143c281814505f60c4c18c831d064220ec07b80a9195a32c4659879b0f3e371a659ccb30a864e6c69793731ab532ce69893731ab932c66d88d2d1ab21e7c9b94cad9b061e7c6be8d7f1b0231de2a1939a90770bec41d8c77191631b45f082d50f3e0a5442ec85d022520ee05b883b17e230040ac81a117cd20ee19a8cad0226201c404880b0f861f143e388b5113a20ec0ac824f1962153c2418487274632cc0dc860303421db467a869719ed32ce65993a119694e8e6bf8d8327431e7c2564cb1996235f40d08cec995b0b5416f815919594e7e2a0855d0ac62c54588939b8ada4e6a9cec2fd26e509863cf823510961f0c42c890b0666098437f539b89d611842d38483273322d49cbc923113522ee3e488bb0b4d4e561888b0905f60c5c18f8b07163a4e4e3cd9372907b152c304883c910f16ac21548398f4a1e9c3d48b1b16322c5c2a682e10d2e13cc3038487037222744878838907b06e41f1883d117a221a9c8c2930d9a4e3e1999331271b215c9c5c92d12554e2648b87eea70f1e643d187a50f4e2c7458d8b1906164e1616e829b27071a649ba5381969201a45c3537f8d921b345dc537385a20a4c107833326e608c29becb5b00d22eb29bdcb4500d22dc29bccb4300d22d8a9bbcaf100d22bea9bac23506664dce425892310b1308e3cf848711361f0c45a890b0b4e12e437f41c9840207ec611934f05b208d442587c310b2072419953718a161c529b7c5f70c5941ce2828b0112d6093c839818d0e2e2c649b6909707860f1c84985b508961bd4253839109a242629b6c2df09420dcc58685530236202c3e3883b0372180c305876d163541ce580906b033e41e41b985e7161a2c5c304936920e50b1e16382730d1e08a29b5c5e90e2d4da62fb862aa6cf055499f85bd06a54d96487884ca6c71a1c2e75361855202c29afc2ed04020d4a9aec5f70b9d4d6e5c08069168d306e60d82af1611217640683330f9221729acc1d90f0e19629abcb37268232329aac7870ca54d4e1239351831205829a3c0b1268e02da9a7cc2926822c0a997c35d265d4d364728830a69706bc0d4534986c2002a9a3c509267d4d1612080b0a6870d74005533d8bf64cf29a0c1550a1a03c299fc15501e14cf634785cea67701d499cc81b0efb24043f244b18f3615dc3be44ad896212b42d353378efe1bc23f9c2630fe54cd62fd85ce87170d7c1c553338f3615ec3be53318f361df2997c49508f11fce06287b98fe61ee440e816c9233240448c532d8d16173a995c00907214ca649688a0911324b4444532784820882992c82b11b3245446c5323a5a206a2990c82b263f1eb446c8612a63b1eb446c860ca637093c0b15319903205aa461c8c30b8d4c5e376908a82d305a4062881d262b23943f94cfb8f521e943d18df50c6a37ba653c7a5194e33ea989c5c106a20d3c05152e38d124b8a43ac8b110e91ece3d98006906b01140e281ac8f831f0441a531190661ef600387bb8f7a1eea987c7c110414c36410838726171f0443b530386b64c0a3f1c9170fc54c2626980de8f631ec40b7530786b21ea43d385eb0bda0e4c0bd838302d621d4458881ea60b1ea43d18650a6070e1c234930190de245c44752ff90c61eb43d5c7ab000d35ae7ce835b1f761e9c3d185bd0b6e129c7a8847f08ca35ac3638d6ca5fb0d6c23f92f2a5eb1ea43d292f488cf0d6c23348c7842e231c42252fb86b61a6434b821525da119a44ac8b111294be64728892a5ef071c0d448c78f72231c1ad85c69033171c40c891711854bd61f58626a5e7119c978c8930f724b72977c35b08d2085c976c8951162211a975c1cf02dd4ba648b8840a5cf097496cc5c725b2085a971c7a70f460d2c19e86e90dd6135414247b190321ec442082168423096c9718210a5cb084c971c8410f6220640b652e184b63b8296fc25d042d4b7646385c6a5b71e9c3d284970d754b6646392d791ca211296ac363092a0dea969c5d51ef532a63668d22994f1ea43d28ca9194d4b4641692cf8f6220640b552cd84a205ba965c91510c54b263d387a309a21ba2963c5c10b5e134c1c880df085e01fe03f800a99531ea43d286090c16347a653cca90c0a329a962c7a70f4a4b0e12286bca583230c95fc91710dd4af62e392b1035920be480882ea57723142e352b98dd209ec26f52b78b96172495ac4d308f54ace2e392b1905e4abe48088c4a55b05bc955c82d2553245c40c52a786b23d7a952c1c71f59118e1ad8462a547110c0fa85d70cc5) (ReplayFast.packedGroup 6 0x2cc05d80632736002402593ab1b630d3c1a6844b0a0a02ec031824f0482061c0cb936b050a0f1c1e2885109420e245a2858f0dde36c412f93ad84c641a29d5c2e5274e4ea412093a505994ea67348e6b06a54e9e2d785b106a54e96225842f085617ec1d285cf18d21a1c14453a386e6157c1fa539b889614149c6d2e926860efa9c0c21101614df62c1844b067a0cec2ac83c90b8a10bc21583ad03b2067a9bdc7a90cf94de60348067269d4d7e2ab855906f54d6e1e4842a98df0c7c188831718dd4ac634386ea9a5b2c3c0328b4c98e3171c95881a882d3096c0b4806716e130ee32e863e84af030c5b8411383f60b7c0898805100e1f343e1892b10b2077c0f281710c62193c5b68b950f364cc412b8332968b112c9af85c490a32c1c0328b44842308c405d801900c6003c0068013267e16ac2dd85090a1a140c1088851187630a40054851895a0c44083800900960de48474211802602ec99f85030a1a14242dd85ab0462006400b8063016e21440fd84ad1852041c15a821118770d7c1b0842a842308ac007800d030e09041bc907b042241aa428d33f0a122142614c00900960e3c2154851a6ce1fce12580b6895b12b40348067185112b661d806519d509561ae8378846302ec00c8015002e0244049814f00c6003c006801302a208c412a8291066e05142b585870b1a164c25680f501e61fcc59c8b31165e2c943cd83010e42214415382a1166a2c8436382d118cf1de45a0d38d0665214659c879b165e31dc5968b23273a02bc59047f3829e0aa41518c6f001616b42d5835d06be0efa256c0bb00c6054419b81450b2616342c385a90ad60d2c19f814f26c22bb459c8b31165e1e6c2a48c77022a2cb440288070f9a1f0c45288b50b4e12b4277851b166a1c6438d8c71166d09561188015002e09543f9896d01e6002a3f9c25518ce0c8418e831906260cf417d823102a2006400a80910126053c031800f001a1fcc2c880f301ee21445ca8b7f16922db46378b8d0f361c842b8811f168217146968b910d920a543bc892b0f9a215c19982d3167934b62838501171231dc5c54b418ae21e6c2268449171e2e1431a85450ef624ac3e6887f07c6182459ec1591679214622592e9269210aa3f9cc67027600541188c67063a053c048831326b60c649bd832126fa1e6c9ce937900324e04009833904aa0cf40a8800f001a03cc07b87f309fe142c9bf86ef0a0a13fc9ad909906ba0e8c0ac8475214e2d0485e84b503422d423f9d37d26f61fcc428939b1a5a114436493769a5b34b43755377815e426463cc35d06f5214608f85c48fe717a4634425598ce0c8418e831906260cf417d823102a2006400a80170122053c00687f3164e2bb459c8b2516462c7c3cd82d500d2044c5958805100e164422587cd0f86214442c8333052a095459a82bd0a161c8438e85c51662156c59b47f398ce0c8418e831906260cf419c833505f608c40a8812300320054048814f00c6003463c93a126ee16443f9537786420c7418c8313067a0bec9bb53a195ee2e545bf8b6d0f360b540898805100e1f343e1885110b20ccc14a825517220af438c87210e3a2e345c986b50ab61da23f9c7f30a0a02ca3f9c44b002617143f993a10896012c634842b0bd20e2437747f3a742112c00a8017001e0034009804b18d210ac1d2817921321fcc83553a1821a155c0595377829e4dec9c0937d26b64ddc3cd82d50226201c3e1885906660a549cd850b049e4daa9cdcba900d22d5a637cc6f17294d7e1d1842aa5d30d7c0054d5d885610c4650c5fd0ca531a60bc819e98cf08c40a880bb0032005400b80910126053c031800f001a004c0a285ab0b5a16bc2c3858d0b22164c63380f301ea32846348b3916622cbc3cd8c77015e2cb2634c2ef06a602ec0fd938125d231a46ae821b0dd20a340c8800b264f0d7c1e252e983f64df49bd8d5926fe4c9c3778db1a116096c0c39076994332846bec96d0015356e1468cb58d16089a650cca1029e32d49c0883b1ab631aa65ac14f18d232d40fd937926b64e749bd8d5b1abb0a2469686e89ab7089c696c5cd001532d608e835298cf02ec0318151028a164c2c685870b5e16a42b58231002a005c049814f001e003463c8c6715da2ce45988b2f0f36152463b8115165a201440387cd0f86229445a85a7095a13bc28d8b350e321c8438d86b7164a2cdc172876898cf02ec0318151028a164c2c8858d0b5a16ac1188019002a004c6338ca18f3631ec6348b9498cf018c05d8151028a16bc63c85930b2216342c3856b0462006400a8091029e00340098cb518ce4e046ae8d2c98cf356c009800d0122005400c80bb046231e465a806302a205142d785930b2216342c385ad0b5615ac6508d7d002604341208009050a06446334ca1a6be053c6be81fb26fa4ddc5a0937b05be044c40288070f9a1f0c4958859194135f612583529ab7004c0068091002a006405d823118f232d40318151028a16bc2c985910b1a161c2d685ab0ad6053c6ad8c69270235760fd8c6b047a0d4a6adcd2d1ab317a49b587150d561bc2696cb8b15ee2e345ca8b7f16da1b342a483010e4204543bc938b100932d60318151028a164c2c8858d0b5e16b42d5856b029e0b941a9820103f64e049be937718d22d0416f8113100a201c3e687c312562164650937b0432)) (q (ReplayFast.packedGroup 6 0x2d0c5b88293168e31045d4879f273a2e0417483530f4a20dc5d54b47863e0c445d69393170125de05d897716c62cec5a2cb6501862d745a1c31718cd2cee22585890712137c27284310d1219342e742db83f61e9c2f4936b188230c438a867f063e0c5c37841b980ca054c05d814f00c61cdc5a1844b037213a42d585b30b7a13fc285850516a22d5c5a7879f05361a6c63b8c2316a6152c5a582d987922d141fa41b9889601944ba8127024a053c03182db16ae1e7c14d86b316a2030c42882d903721e945ac883785ba4e0a0dcc1530372171216cc55d0ac62d4c63b8b4e837313bc14d879f0b06163c5a98b5b0d8e1ed45a38c3d0402082459d8b5505b20ccc42b885910b61f343e187c5125620dc486933103721f9632e87008f6b0a6c3cf8c3e8d67112c2c48389186210ac21887a30f52328216dc44b00ca25d4093812502a6053c03187a70bd24dac6188715078e1a545a886c501861ccc4288b530dba2d6c3cd8c77169e1acc61a8b58818f004c006800f0126024400a80190462044c08a814f00c62c1416d81c103f64e546338b07018e310458c40c78226054c11880150122053c000879f05364e746218b0900ea0ba43f283530f6a1e943f88b1b018e0b7434c84ef04c1319e0fd8c5582e2077a621c29b0f3e054c9ce8b0905d20d4c3d187a50f522c7458d8b17060e1b2416e863316824cca620c1530f4e0d4c179816285b702ec0a7873705b64d3a61ac2dd0a8e1c6c60cc7790ea60c2e495892d123d0b6e16d850501690b6e0a98b05270e0b6c58c879f089625ac6188b1318320c2c9cf85c486170a6c3cf856b0b06163c58a8b1d0d8e0c2c61a8c3d161230fe168872118cd30f60a982e9061e0d4a61ac30b05361e7c100820916022c5c16c8635271d30c622581530b120e242e283bf0ac630862b3837a98332c140a9938705b62c643cf8b07273a2c2414d844b162613bc60c8b110d36308c63b85411cce2c5260ccb19160e2c4c365844b02a6158c2e2858f0dde2bb607c8303a686426216dc44b0a1617a49b583c70393129405a41158176053c99f9341015202ac27485b30b76143c281811500ca04940e481fb15da217416d830305260a6c6af485d862e05c46ad8c6a86070b6c181885d0f3e36d40618d5e95db0ba4188936690bb4dcc65882d11abe1a6c9ba43039a9e030c6bf42db9a4e030c69741c9829e12b46768cef13c2331c67a869b05361e7c6118c770a9633c467483c906f20fd208ac0bb267e140c28780ab01524d0461f8c3d1862310c34d811d05361e7c0e48c7726ce310417d80fd186a0b449ba41138462006400a80170122053c00681130522045416d8b27183a2f8415582b3024a318c6348c8a85b70a4415482af05622d7c5858af71afa2e4208ac113068e0cdc1488231002a005c048814f00c6003408a830315fe2bb4032812500ce2c7c5958c1710ba0b6c59082a11965305e225834b068e1e6c3cf87a116722cd4599864f182b178c33d43038522018c15582a505660c0c1a3833719650c0e0a7830300ca049462a8bdf18d2317a181cbcb182e308460c8c1505b61e7c181885c9afb0494634c2db0f3e2172632c06900ce2c0a08ac113055e4d82089c2310176006400a80170126053c0068013022604545938c1d17c24cfc09384e90a12143c6428c8b0a9e1e7c6324115822608c405d8015002e024c0a7800f001a004c9a08aff00ca019c58f811516551c4e188835284231a042e74115889602ec9a08aed016202cc6be804b27462ca42a9811510161f1c44283e30c06092c0af816983f206fa089c23100320054048814f00c60034108816916160194092812700ce2d245c38af70162044c19a833d063e0c4418b93a08227044c59e41698e260cf419d8211046202ec00c8015001e003400980b30a0a36c40258c690622042c2ab81690896399e2c185c482d3084405982310e26004c006800f002a006405d93811b62012c63483110216155c18b81c102b20024282833d06760ce419a80170122093c1208e6720f6129c0b4846b20d606341c883c29ccf093c0a78e670b0239e4575936d1601399e24a85570a0a02ec0a785c50a7e0ecc1d08719033e137c0b28e671cf3019c5b880c31745399e8398aea98d3141419e833b01761cdc2258c690216160c2ab85c498d30ce419e833b00c60b14187831510a231a42f385e9031a399c83d825b20d5399e22584a1074a2d1421685890ca61bbc2e48e6704be096c83b4e67a75a4c5a6d8c0b3020e0c449cd8737a6f234b2399c35d0896160c9af8b450b8a0f24282837a8e274e04108823100320054031800f001a004c05985051b6207ec399810b020e155c004804b03be07940b887370c9a160c125824f048206349d485cf092a14fc34387131cf20d4c7338e831d0e4e9473d4e799cca3a047428e79274b097c37a8b788e6f02cc05d80630e6d31ce2c085c48e6f07ec0f285570a0a092c9d493a7092a14fc2fd85cf0d0e1cd4270865108ae31ca399c1fb001a05640078003056a0b949d4835d06e6077c0f282410e660b3432685cf0d0e4e941a98e670e6e3a1a9d2c0031cca3a1439bc25f25b11cce1728241031a0b342fd85cf0e6e1ccc328862d0cfb1ea422b867c9b6302cc05d806326f234b49d5810b020e00240258db10b06155c1258241275212549d2853ea757) (q (ReplayFast.packedGroup 6 0x2bfc5938065024a049c0338b1f1656305c2258257165a06e427485ab0b6613fc2858b2f166a030c63b8b2316620a84590869b1846152c16c8b2884af112c4b6834b02a6158c28285c504c2163c2c48b3116722cbc0618b23054e0a8459a8b210d8e1ed40ad8b24823b018c08e8347066e06240ef415b81f2002a08ec2a3022a018c63288511a5a047403280c3169225d45a884ff0d65047608a8c651a5a0a8c42882b105520d2c0a78b0b160a2c643cf939d18360474588815b09fe2c4c63b80fd1629056e225896b186209845898c77162904766328d2d089625ac151885105620d2c0a985630a0a1714618858f16262c7437786cd15d9045615782ab02c1031e08982310176006400a80170122024c0a78063001e004c063815b15fe2c9c0328125024e019c58f8b2b022a04743cc87a50f4e4d5c59a80af05b62cb208ec96d023a02bc59681b909fe2cbc63b88391661045605d8b21022a1e643d287a726ae4e1459a411596422c9c225896d02a602ec08e8115165a06e427485ab09fe142c5978b35018631dc14d869b16462cc461183170a9a152c59b8b2905ee0f241a9842f0c9a074c2e7828d0d160a120dccb2d089625b413081b9166231dc5974115964e141408a411d8f3e047459a41b98896054c2c483890b8a30841df411d88961e6c3d08b391666193c0ff8c14822b2c9c22581530ac617142c48b2f01862c8c18b811d0229056e0a980bb029e4cfc9a080a9015613a42de850f0a0630746318c851916321c032869b0536030c62c8c2318da153418b8c8d05ee04561a981f902b5031e08981530462006400a80910126053c031800f001a004c08a80c712f62c2c0328125024e019c5a48b8703f606e417782cf06a6095c18f8311062e13a45ca8b7f16da030c5c584fd0a022e245c886c916de20e45c642cf8f321e943d38b93172202bc16d8b8884af0bbc0fd815306a60c4418b8b6d01862e2c2c48b7f02a602bc5c4811f0b8a11342248b8f170a2cf4169883c837307ec0a98b5f18de06e41a987990f4a1e9c5c99385172106e663781fb05d20bdc5c9879d18aa20ea063c013001a003c0498091002a00641188113022a054c05d814f00c6031c17781b9024a049c03382cf09d216f427f850b0a0a0c0c0fd825706a60c7c18883170dde0f8c2998b75177a2e0c9bf8b6f176e4df49bb4533863e0c5c3778c7b03f6030c2998b7d16f24df43639376860701940a7897516a22d5c5a7879f18ee20e45a942cf80ce049c09280bb029e018c16783030f321e943d380af0aba2cec5d48bab17420b6e27982da8e274e642d3455d96861e9c3d186ef0aba2dd45de937f1d0d15763d387a301862df45b18b7887c72dcc0618bae860707ec177815301760d4c18f8311062e0c0c63d871316762eb45c08b7117521b2414a80af174213cc5b78ba50aba16042e2845108ae2e5c5d3854b0b4e22cc45a88b70f9a1f0c3e2892b1102243499887e507c51c4e177815303f60d4c18f80bb06220c5c1818c7b04ae112c13080af0a662dd45dc8bbd17062ebc5db84f326fe2dba299c0c316e631dc5bb43038bd24dac35b8d590e2a1a5435a8b3b0d8a2eac5d68b8117421e745aa42cf824e019405d814f00c61cdc4ba86b316a202bc5a784eb059e1e643d287a716b22d5c16dc6970a9a169c9cc8486859f112c1308b5318ee1e743cf8b5916ae1ad49b541b985de054c0a780630e2607ec5a18b07037216f427f850b0a0a0d4c5898b1916220c7c3cf86cb18ee1bbc58a80fb060506e64b58b43160e14cc5878b3b162606e458c86cb05b60b3c589453396862c1c29987990f461e943d387a9163a2c6c58c8b170af60c1c14a86c90c664cc449587cd10ae0ccc17088368a672d0c58381fb05de054c1a982fb063e0c4458e8b090af614cc5ae8b190d9202bc58884f316962dbc58a855d18e52dbe3cd85430e4225de2d389770ef12d763cd85e926d61adc38a86950d6a2c443628b1b16ab0b5c38e854d183114ce177815303f60d4c18f8b1d0f360bec5a18b0716261b346ac8b190dde13bc0578b1118ee2c542ae8b4b0b8a03ec299937726860fd25a5c57b0f36114422b8b0d162e152c3198b458b4e4cc44bbd38b11651c4e4b5814f00c61cdc38984ff0a1614145898b1916221e7c63b8b15107303ec0054713889625ac3598b130e262c643cf80af162231dc58a8261107220de0ac8b008e27112c3d3936b0d6e098435a8b11162a2c6c3ce8c7685b71e8c3778e86859f2c643cf844b04c22c5463b80af162109860a98b548373112c0a987a70bd24dac6ac86b7078e163c1bd85670b89031e009800d001e024c0488015003208c40898115029e018c0638125024e019c0dc82db09d216f427f850b0a0a2d1412b8b4303f6054c41b8b7517722ebc149879f0d364e741308b83059e1c4a41bc1fb02a6030c5bc8b730f3e0a6c5a5869b18ee0d4c6118b770a964df45b7425797462d0c12b42db83f602ec4bb883708960b6c59d8b4316b92cee2c4838916760d8c26f4b5d82a62d745ba8bb90f3e4e745c182e906220d4c3d186ef177a2dae3648e8696bb030c5bc8b4b16ba1e8c5be86ef16c71b1c7434b5d82a60d4c18f831116fa2dac36387b516ee2d562ae8e6696970a6c3cf82cf05ee0ccc5bd88590d322d1e3e1884b04690b6e22585e9264e0b6a41bc1fb02a6) (ReplayFast.packedGroup 6 0x35940ac83731a561b0c34c8e548b3b1e8c3d48d770f4e35e421f85d518ea00c4563859d1aca212e3d187a91aee1e946bd860501fa0d3c1a28e7d00ae06fc655459d8f4603f450085c10b6e0fe4257c04b001510fe07e87a30f5235dc3d28d7b0b8216dc21f86051aca212c2ce84af07f9212e3d187a91aee1e946bd860719561e9c6bc829d053631d40ac8d2a8b3b1e8c3d38d791ada1e946bd86970f5235dc21f8607195616747268e550d861c060ac85ec8b3b1e8c3d38d791ada13cc3d28d7b0d2e1e6438189110f8e20943d48d77087e18146b28607195603f42e085b710960ff41dd8faf030a1b0c0ac8c74887f03f43d187a71af21ea46bb87a51af61e647278fa90776212c21f88ed0f8a2434380859d1ada1a5c27987028b3b1e8c3d38d7901fa393c3808fa907761ea46bb884b087e23b43e288230b3a13ec5be8033030a31d2380c29d053e31d40198b7c8b3b03f47278fa907761e8c3d48d77109610fc47687c5121a1ff471487a71af21e946bd87990e061c0434c859d1a56039c582443f81fa1e8c3d48d770f3217042db8665087e21461fe8d64909707d40fb8c7500622b1a2cec0bb0d8a03f43d185bd0b5e3ea41d88f6909ca12ec6b744af81fa1e8c3d48d770f4a35ec1b98d650c0a393c1dd8fa8865b03a443587fa81fb03f442886030f461e9c6bc87a91aee1e946bd87990b7a16dc2d78627095e0cb42ce85a109de13cc27b84fb1ade35b46b08b7d06e6129c34a80ab015a2ffc35e82e30cfe1d5c270892101d61f0c57f88eb158e07dc332432d895e1ea43d288510c4e03f43d187a71af235ec2de85b7065a1a5434b86991ada34ac25380ad015e0d941b98b7d17fe35840a6855505c6212c435c7c3100e045a425c7a30f5235dc22187a71af20a7c0a687990b7a16bc3fd8879121603941ce8701017612ec36284e11add0cb607e86030f461e9c6bc87a91aee1e946bd87990b820d441a7886b17fe1554171884b0eae0cb414e829f124231d45be87c311d6199422184471ac22b1c01980a690d71ea407e86030f461e9c6bc8d770f3221ac381890b121a244c3e187c50f922484476880115da2df40a680e900262bfc56381f7088e1992576c7a50f4635ec3cc80ab015235b4695854d12db0b743ab486b853e0a6c5be80a91a55212e17185550e061d5c485883d92462482257c7a30f4e35e42578c75053a117c3d280fd1af61e6441e8d6d109621ac38186991a5625b45768aff158e007c582c0ad16f92bfe2e08351069e029a576c7a90f4e17b4726496d8f461ea46bb81f50f4e35e414e80fd0c061e640098185104620943e287c711da1ffc33285a50886111c0748d61158e00bc5be486b8f321e943d18d7b0f4e35e407e845f095e31d414e883d1ada214450084ef1ade11b42e7484b8f461ea46bb81f50f4e35e414e80fd0c061e642e08351069e243448887c50f8e23b44128665030a111c00980a7158d20f634b84f30a9a1c0c2429397121520ee3d387a90bd9200e34192da8fcb22c443544af8f521e9442886290f461e9c6bc8d7b14020d1419e87510b9e1a4434681591a561a6441d883c81fb21443d18a0101fa12bc3a8c6830b9d12be07e87a30f5235dc3d38d790baa31d442887a51af62804257862902b234ac34c85cf0fca1a3441d8d56895f03f43d187a91aee1e9c6bc85d518ea214434882250f521e940ac862885731f2c40140fd81fa1e8c3d48d770f4e35e42e98d610baa31d442886030f4a35ec3cc86290c4e0564695869905ba0ae41b283731ada13cc2a68757124a1f1444e848685731e8c3d38d790f5235dc2e98d610baa31d42e885c10b7a16dc25383c7046700cc05a40fd8f461ea4428860314021e9431383db12da173c3d187a71af21ea46bb85d31ac2175463a85c10ba216f41e3803316fa13ec14f8031158e07dc0a780130d2a1e946bd8799095e1ac469582dd01d21fec3fe87c30f8a212c490885b04661d5c3a883330aaa151c15c8bff1ae603f46ab44af8f461e9c6bc84fb053e1ea46bb844703ee053c34a85d30f4a35ec4ff87991ada153407487fb0ffa20043e187c50f92226c3f588b71226121c24280990b4e1bfc008836d095e1b54431891511f525b63d487a510a2189c31487a31aee1e9c6bc85d31ac2175463a892b86e6224e0ac86c2912317e43d487a70f4a17042f685eb02b24e8c31748518c061e8c3d38d790f4a35ec3cc88511a56058c34c82dd0536187411a8d65109a15443e289250ead214642885f70bf21e8c3d38d790f5235dc3d28d7b0b820d1419e8241059a355c41d86971ada22449d1862f02b231d42f685d5110122463d1833d068a0b346ab87a71af21ea46bb8d610bd6174c440cf2705763ed2428c5c90f4e1e9412786bc907b0b346ab483b9f8a0aec797483786da20862e38863122a23023f2c345067a1f3e34682cc8f6b1a3c16582288e6f1a1496246b3808e043a2aec7a90f4a17d4313454988d214ce003889311ca1eda1f1c2cb020d0c0e417889085b700a440b82d9922a1f3a169c81902dd0b3e410930b07090a4612d87b084c3134c08e4257808e002a118c7a30b1e17120dcc5e50e2d04962a4856d022504761af83908227315c08d40c78b5e1e8c6ae409188964e3200bc019002a005c0488093029e018c007800d002608c40898153018e0a441a58115023a)))) (q (q (ReplayFast.packedGroup 6 0x1ea43d18b1b1b852b9e28a88b294d3169c3fe890f116d204623e80b28fdb1e9c3d18a6900fe1f3438047c78f8e1fb2402c757124e1f2440681168f9b17042db85a18016165e02583f480ff11f43d387a30b820d441a7835d06f22d1c03f814d029e2f1c573802f014d01fe3d387a3168e0d7423e83790e020fac2a685c10b7a16bc1a5807f0b2e168427584f51c1e2f1c5a484e509be4cfc344802f08f2002c5738b4f01f604140238c511822367421582ff05c6045c6f9880500ce1f34408812c96931e8c3d387a91c421e642e085bd06a20d3c05d80eb01a6034405383c501fa314457385d1060a07dc332812b11d21456496881080ff1e9c3d18b470f52388438083eb06ca0d742a687990b8216bc5a4851500fe2d2c2d3407f8e020d741f58b470f4e1e8c2e085af00fe386c5a78c510afa37cc5a8c25708552d3e080800a80ff1e9c3d185c10b5e15bc2b98df318a201fc2154b4b8872111c6f98ae7085210ac03e889b8bea194a28ac54d0f4e1e8c3cc85bd0b6e16bc45988b5116e1f343e187c51022201c44d89210ffa121c24187550d3a117c38c8d4b0a7e386c38f84610a2a367408b8e0f182203d426f80a918a202ec5e3812b064a03925a4c7a70f460b8c16b8c1102b636725a3c47d0e020fac3d387a50d2e218c7c1470188fa31e443c87a50f5218bc0e587a70f46189c2fc8f830d2e1a746a58701168e3d02380c7a90f4e1c025a3c7a70f4617042de836506ce0ef46e34b3d908223f648b88fc967703cc06b4b398f4a1e9c4314b3781e6036259ac7a70f4a173435d4b3383160582598c7a70f4a1e8c33f86e90dd61af4254825104561194597d2ed04252cb6410836e964f1e9c3d18b268f6f1edc0034b2b8f4e1e8c3754b298f4e1e8c1a5833d050a0a1c33f8b2789b61ba2576c0eb01b5244e1ae891295b310fc1cd8ad88c171ea43d287a30c162bb47114b218b921aea460cf291f720d2c19e88c090f321e45904b25849e0582591c5d9193d2c861a78345049e2c7e0df816290f3093c43c4b1b8baa323a588c7a70f4a02ac05486c2960f1e943d187a71c4a1ea471185c10b7a0f1c6e485d300423932582c6cb1c192bfe3d387a50f4638943658e1095db1824662460b8f521e8c3054ad9872e3d9a563cf3325c23c4a305c6050c16330a500c7a90f4e17042de83bf0bd5244e252837a92230a0c377486b87760dda381d2c10b8d072e0e5834f068a06fc381485b89f603a2381c7030f461ea46ef81cb0f4a379465d860726363eda381c7a30f4e378c3d48ddf10b6174c6d385d51922220456c81cb0f4a379434c86971a7e37440ac8cbb0e0621aa440c5c106a20d3c01880a690b7072c3d387a31bc61e946f287a91bbe216c69f8911122605644408cbb1816181c7db80af0d2e3742489c1cb069e0d140df815e92231e8c42d824f1a7d22063d1885b1a7e22040e587a51bca1ea46ef85c106a20d3c0ac819d1976029c3818ad891d71ea43d3818d0bd9216e44081cb0f4e1e8c6f187a51bca1ea41a5833d04561a6442d8fb70e6e1af4794867f0bda3ee40c688c191823c1a42dc7a30f4a37940e587a91bbe0d3c1a2885a91830a1c448c25d01f922061a281cb069e1e8c3d48ddf0f4a37947d4885b8c0e06fc65d474f90420dc22aec8c10b8d072e3d387a31bc61ea46ef87a5068a0cf431788eb0396189c2fb81590bda1cdc64882cd0baa22046c441cb92221e8c3d38de30f4a379434b8dd111d61ea431786031bbe1e641a7833d02b23244313855d053a07d42ea85f71122389c7d68fb50e9e244c009818510461f1442d88ed066619940e58439088e33f46e58ad900fa0792489c8eb0f521e94317862711221e9c3d18de31bbe056464885d50b820d441a780a71c9a2b6400f80ad173d244647587a50f5218bc3d187a71bc6377c0ac8c910baa17b47d748eb8f4a1e8c51987a71bc637942e08351069e34fc43c86991d0615740b088eb0316029c72a8ad9121b023412b8eb891d73eec3d1834f067a078478781c719f921e63d487a70f4a1af42e4862690d702bc6054119829615541718757124e1f24406811890a31f1c47747038c0e014c73e443f9c8238f41ca8e4c81fb1ea43d387a50f461e646bd8d771af210fc6b0844309ee174c07e8b7d029a0a7c4358cab03e2181c33288ed0f8a1ff438180e88f5b1f2c41447038f4603f45be843f1ac2004c0108aff158d03f607e87a30f5235dc3d38d79087e35842e984f70f4a35ec3cc87ad015a34ac16e829b0e062d1c48547ad81fa1e8c3d38d790f4a35ec34c80ad1a5503f63d1843f14020de43d18d6d0b6e170407e87a30f4a35ec3d48d77087e35843d6885090971ea43d385ea8f5b18141b38f4e887f1e8c3d68d65087e004c2e08351069e029c4258ac68f5b10fc00980fd0f4e1e942e085bd10f224347db87ad0ba20f1c1b98863849e1b0a3d6c87901fa24347db83db0b8216dc7d488eb087e0e4c07e87a313fe1e9c3d285bd0b5e1b0c35d822b0cfe1a0c3428fb91f323ca4109883f0f5a218c4888f4f074a3da426e84b31add2446007836c921b03f43d187a71af21e946bd85c10b6e1a5c6b688eb86e60ff243cc7a50f4635ec3d48d770c0e32ac435c0fd0b3b0d3c1a281be887f03f43d187a71af21ea46bb87a51af617042de843f0ba2175463a859d1c9e0f1c30386051956) (ReplayFast.packedGroup 6 0xa7c0a68a6d0f3203a440088bd11e6198414ac295001520363d287a30f4e3894486880d121a242c3d187a526262ba40a78013104e22f440087a71c4a2ad4651803310b62f2255ac17b1075209e3d187a526262ba4486890b14c6248400987a71c4a01fc3cc882711e6198c318887902ca064c651829d0305298e3d287a300fe0d442e0834f088e028c574492180fe1e943d181f503ee328c0188ae890f317042d7834f067a21e2486c7a90f4e242c0ce85f292171e943d18a6d0016012c7bd48798862079c426485983ce3492426c7a50f4637d403f8d250c6e1e943d18df50f52349432b80691d6d20563d387a30dd1204e33f86e8901b0a7414f8ca300662f222d0c8790f4a1e8c53685c10b6e2ce425285a090131e943d18a6d0015201e26980d8864b1ea43d28325039520161af83a706ed023e04792e88aab155417188048ff70d5c41b47cd8cfe173a3e5c3a700751f261af868325690cb63d287a306591f16494812d0f871f2c40a41178f521e940e5862f0c16045a2cbc3a70071121603f87a70f4636742ea8c80811f012c04741178f460d3c1a28e7d037e045c54a805b1569045e02a805717dd03ee7828fb304ba3c9a047c7a70f4a17042db887907ea1294431407f8f521e8c2e08351069e298c0478c0f022e03ec588887900fe002c0238597014607ce1d3803680ff16dc3d187a901f621e43d28e2314c6170400582950096165c1fc84a500fe380207dc7a30f52023c60781f30f4a388c531800b02b60a5407d8d991f6e385c38f8fc5065b17dc3a2411783e6045c1968e82822f045c3d187a90f4a298c3d3824f0f9a1b0a196c7a30f5217041a78351014e2b8c0f98e55011a3ae43d187a9008e2d6208bc7a30f5217041a78351014e2b8c0f98a6310f2045a0f9c7a30f52023c60787a51c461e9c71086970d322d5208bce55121a3a0a047c7a50f461ea471187a71c4217041a8834f06960d1419e808f0176045c053936715c62f140f981cb00aa38b400f8c9f10f23a0c34c8d4902b20c96317860b1cf907ce3d187a70f5238841a7833d068a0d2c04780bb022e4d9c5e2829f09f617041a880a715c60c943d28e2305c6155419686971c024e8c6e1802103e50cb619685c1064a1e8c3d4834f067a0d141a5808f0176045c9b38bc506a2029c57181111caa3a0c010801f00a6370c64f8cc32746056405c432d8b820c942db83f507f2180c3d187a70f5238841a7833d068a0d2c04780bb022e4d9c5e2829f09f60d440538ae30f4a388c171855502961e642de85af0d2a2db43ab89210f8622d448586ff0d8a138470684b7097239dc72480950b4d045e3d287a30f52388c17185550f4e388400987c91c02045c5e284fb090907ce0a5832c822f1e943d187a91c460b8c2aa814b0f4e38840568d49022e20243e2884d03e50a6e49287c505351f263d187a70f52388427987a51c461a5c19282e30aaa052c3cc85c10b6e045c404880d0f8a1f2444e8927090e1d5c1b283f5039621e41ee8e82890b052c14f832c864b1e8c3d4804b16b10c162de85af071a137a14dc89d09090a5630185c10b6e0d3c1a2804b037e0fe430581ca83e71a6414d8234811f023c3e188070f461ea43d28e2305c61554049c14b022d023e3d187a902961e9c71087fb011e2f1427d829f01c9023e3d187a916e6352448587a71c421e941a5833d011e2d4c0568edd1c0209142798093052a03f4144867f0d75024e1a58b531dba0cf43d187a70f5238843cc86ff0d8a0a2407e88031609023e3d187a90b820d441a7808f15c603ac053408f8f461e9c3d48e2103e6383427788b510261e94711855502961e641828325052a03f406780eb189a15e42d3812f0126023c716430592161e8c3d487a71c4207cc70684ef116a204c3d28e230aaa052c3cc8b5301d61bfc36580fd019e31342bc85a716ee04a40498e2c83e71e8c3d48b731a9221643d28e2305c6052c3d38e210f3217041a8834f01a2034c62680fd052a0c1419980eb014e2b8c0f981ef193e05646614b77916a204c3d287a30f52388c2aa814b0f4e38843cc85c106a20d3c36580fd019e31342bc85a70252018c04780a315c51f3625287cc96e71e8c3d387a91c420a6c3d28e230d320b8c2aa814b046a21343e28809022d2dc63d387a304f22dbe34586ea904b1ffc4788824960b1e8c3d387a91c4216f42d78ee109c22c125b6c7a70f4a124c5b1c6830d752d7648787fc96b3298c0054b57884a195a063c7a90f461704063865696ab38040578d4896a71e943d187a91c461e9c71086970d3238040568d48909f24b44274b4b966a2d1c1ca8b49a54a3c125a3cef5038e3db259acf51038e3bc258dc04900152b663d487a50b8216dc0ac83f50c5d28062fa865092db034c99f47ed8d323e0a380c69912d910fe56c843f1e720e647a6407f8f4e1e943d185c10b7a16bc23e870100fe1fb434b8b35077e2d1c36186bb14022c8c33f868302b2137458d8f671e9a39347d98f95072e12cc6dc4b478b7a17041df8e551ea63dbc1cb87a316912cd63f6869700fe1c0423e87a30b8216f45a383bd166a3ebc7a98f6f072a2d2651087cc8b2f17042db8596966b1e9c3d286c3166a2c8c0ac85c10b6e00e4989800b00920fd25a3c7a90f4e06742f64b238f521e9c3d286bb0b9218a258dc7a90f462c6c2e98b229637)) (q (ReplayFast.packedGroup 6 0x1c6c6db4b7f9202238a5aac7a90f4e2d525becf0b1e5a096c76d4b7b82de1eee00387bb103d2de679a825b1dcd2dde38e87b096e7171c00387bb11912c1e6f98d030c6a37b2563cb071d8a2b1c12f8eea921b1ea43d387a512192c4638d8b1096b317542eb8cf496ab347462e85d919e52d4e09880de967721343d487a31b1a18d46c84b3984a24b6259bc359070e21be003886f122e1eba588d2f108d12c1e563825d04c63b22582cce50e3a347a57fcc95192e174c6414ae7838e3c5a571c7710c812b4625d825f1acd198e3d387a30cc52b063d487a71a0634042e98cea8cc7198c56086c90d8e335a560c7a30f4e198c07e86cb1a252aee0988088956b4c440d64a63835e18a2470c91711c103ee1a5833d050e03ec07e4921a61a05ba488cfc31f462db47aa490d9c3e32742ec8dc092171e9407e8d510e363552477c7210e3e0082465c8a11bd61c746f448c1905a06a2450c7a50f46362c6c8871b1b1d216e3d180211a361c7c67348598c662b040338c2c909b18e431b807e90532aec56a806d15412036785818b1ca120262e392c1070520066758daf0c6a36aa3fecda5195e181c6d147f9895a2b423f5c20301451f162c287968d73162c26e466399b632a468743c3a556069a1e0c3c10b760f0a330c2f70ed5182e224935a8b4311442ac85c4897f1e84331444788b2028a1bdc1ed0cc10d4635c85610ed10bfe10181be85af151c3ce857302920b5c38f82ff0f8a1d52192c5a90b5a0fe2167c4ff0b12112c2e2429f8bea1962097c5a715ce04ba14ec62506f5046e0a582df00a6046a14ac79d0a9a1a743ab41258d060d8c24b8478822f1a1c3a040f1838e3e02010c021008e202204bc2cf02d900863d287a30f4e389403f83510b820d3c04b80a515d20a740108dc91096174c092402180420384078829d101a16843d287a30f4e389453587a90726045c14a83a50bda05ec14f8eb91d36003c01587d710aa21b41b6836f07b61a6c23f8d4d1d5a09040ac84d30ffe182c31788c0853f1ea414a87a7101a17b41d28393004203843d287a3053a17041a78351012e0294574808d02f616843d287a30f4e38945358e6b1d06003c01587d710aa21b41b6836f07b61a6c19281591a990a5608b87a50f460a742e0834f06a2025c0528ae90f4e389403f834b033e328c2ea812592163ac208bc0210f4a1e8c53680f100160a7403f85c1069e0d4404b80a515d2111c0a7880d0b421e9c712879911d6045c1c48e1109de0a5407980ff019e04046098d9f0dde387416a80e5011a049214ac8eb0f4a1e8c078829d0b820d3c1a88097014a2ba42d087a71c4a01fc62980df0506039404680651a4a05c465185d51cf5045e475880d004203c43d187a50b820d3c1a88097014a2ba42d087a71c4a29b46fa839101a2136c629806701cb3ae475886f51d7900863d287a314da03c4005829d0b820d3c1a88097014a2ba44068bc90042007c6e48ca301ca06345838295071221340b88b3b022d0a562e0834f06a2029459b8117816602c41b98159022d03963d187a50b820d3c1a88097014a2ba40a780f101761e9c71284fb053e039440088bd11e60a7400f8ca300fe111c0fb87990696067c2e882950cc903c614e87a30f4a17041a78351012e0294574814f101a0df42de85af06960cf407881451792314c010801f1b92328c25f83891bea21340338e8f017a31546bd44bf8f4a1e8c3d38e2509f60a7c2d0834b067a384405f85791dba03943fc892d114212fc36286f515fe3b5c6bd88eb05190a7604b880d0f4a1e8c1a885bd06961fac078829d17911fae3f588eb0ffa209e1d2884a8ffb1fac3fe84d30ffa1ea43d385ed02f638dc3d287a314d61ffc72c8aff104b20640b648159196171a3ffc68910291ff671e85a11caa1e943d185bd0b6e3924253847f1c091fae2d08e550f4a1e8c3d38e2500fe0d3c1a58e4d0baa1bd46518e59033e136c488429d80fe1e8c3d285c1069e0d4404b80a515d207dc19e80e1104e18c40f28e310f461e9441440978f4a1e8c3d38e2500fe004c55a8921012e00c40178ca31792175414e8ae3029a13ec41280e8812f2ad45318921002616843d287a30f4e389403f8799069e0cf4574814f0ffe1754651803303162f2404b8f0f053e13ec0748eb910020a5445e88f3121a198204bc7a30f4a2ad43d38e2500fe1ffc2ea8ca300662f240c58ae9029e298c49080130f320d3c19e86fd0df603a440087fd117a243c47987eb012e0a54330863103ce20a60e68d24852b1e943d18a6d05291ffe3d187a515d2053c55a8a631242004c3d38e2500fe1e6442c86310cc623bc47a88f110c21ffc4148ae3194600cc5e4829f10b52b8e14e818490b3203455a83b1069e0cf442c818b03ca05d242ccfad1d621e943d1834f067a21647824ab5802620341be87a50f461e9c712807f0f320d3c19e8dc90886174c27b839f10fa22f4479884b1d624c4c574803903ee062c3318f05121b18c442cc1cf10b121e634492c8901b1e8c3d285c1069e0d4440680a515d216f419e890d078a23ac43c81df018d24363d187a50b820d3c1a8880d014a2ba43d38e2500fe37242e9884b1d623934485c08d1cf520363d187a500fe1e9c712880d0ba637242ea8ca300622ba401989210026062c43c8631104f01fc22387a50f461e9c7128bc909f6) (q (ReplayFast.packedGroup 6 0x368e34684789b3f14ec346932e9b33115c28283bc8a5b148c29685c49b270e941bb4d918e8e1db419a87969b1f23642ae4d8d8d1a11ea088c257085d018603081ab02220ad40854d8ba5fe0db26c4c5fb042135fe43a83869afb08ac1094d7b889a19e26bcc17b1acd35de19c834703a606446b9c28902e535c643a83849adf17ec6244d678cba177a6b2c7e71065358638885ec9abf11f42334d5d874e09526acc3a10719355e1d2838c8e8b1d2c3b787438e8a17243a14d55839a06a26a8c44906ed353e1ae82569a9b098c0b74303860606a26a5c3ff0865352648a89049a5b07140b74d25a55a06a2689c88d116d343e1d2838e9a1b230c2e392bf112a11943de836907093406381838499fb17bc2f582b119f714043884cf5856a041a678c35d0b9d33be0bf931899db0e4c23e825499d71a3c674c5fb11f1339e36985d902d9339615a8cd784a208a2663c1c5035133161ca838499870e641c24cbb88fa31e2659c24f166532ae0d78cab196305ec0af4caf84a205ec0bb4cab87b618241bb8ca98726177a651c18b02b91a8e37a86a2994324542e34c9f88fa32761c28c9ba602119264bc00f0f7932563de8847042532461608226991b0a8c1444c838586320a645c6810bf61d243a387870eba0d4a643c24926a132160d7931a99070b241a94c818a1e02d263dc24b02c531d63c2865098e7074c0c3817498df084c3518c6d917e20fa635c849042531a62508c7898cf023402f4c6584560852631c47d04561afa62fc39707093176226820926f5316e128817898b3076c0ba4b2f965e119262bc1c1035131560e0817898a70e4c1ff838c98a31a043ad874690af070442b4c4d811a00343d987db00bd31261ae821098871bd4620c8c311fa1b4a61fc5fb06be084261ac2e7037d30ce23f8464985303ac0594ba7842a2e3e0d58b31845624b60d781629247090448bc68f0596089a48ac89508c9243e1c983db06ed240634e82148fdf084c3f780c891f30d7c2e748f7860e4e42478c363258d216631c885891cb0d6c598485d8546217246dc631171d15560a58554917b011c61448b180962e9a1bdc7a106f50a761ae829c8e031e7c38041b98f4e06e2456c2a318d521863d3936a86d70d5c1b5437186ae0dc23bcc79b0ef11dee3cd877a8eef1e6c3bb436f86ae0dba1b6c35706d91bfe3cf86fe87030d641c0438586b20e1204cc14f013119963d0866481d3053407440e7829a039a3a9c79d0ea51d5e3ce87568eab1e743aa480f90c2203a43ec8bd1159215645e887c800f2154003484990aa21223fbc8550fed1f7e42a87de8faf21543eb47f591621fd23eec8b10fb91f5645887d4911b23c4446488591e22212451c90f11452276487889c90f7243c43d48a79246229a452c92d1149233e47288f8919b240446d47db92021f6a464c917119d1f4648b87d0917f245447b48b9922a23322e3c8c90b8d169e45f85a6916f22e42d348b5916e169a459c8b50b4d1efe45985a6800f1efc00347af8f5e001a232c35b08c911a61ad846882530524094412b829204aa096c14902590e1e1ac83868c17160c30547c58f461f121a8c7a506a130c63d393708cc31e9433047eb82ae1faa223c157088d30b61738168852b0b7414a4c2386ba4d7a610c451274530764268cfa814f055c05340a182ae028204fc157013d02960ab80a486ef0d741bb40a382ae028a1eac36107a905160a881448cf71ea433d46798f5219e233bc7a90ced19d63d4867488ef0d8c23b447586c611d2239c36308e5306e3d092a286eb0d741ba438f86be0e3a1c6c35f071911e61b1847888f70d8c23d43d186c20f421ecc36107b10f4e1b083d287af0d841eb4c198bf24bd23b6c7a50ed91c5e3d387168f2f1e8c3cb47158f4e1c52388c7a70e211c3e3d3870e8e1b1e9c38647958f461e523c9c7a30f251e463d187908f1f1e8c3c7476b8f4a1daa3b4c7a50ed11d9e3d287668ecb1e943b2486b86ba21aa411c90f1045305e10b88450355215e32d86548667215c199485f8666218442f4c15842e06b4422d34d10892aee098808287230d7c1c848e382621aca1c8c425072110ce0238aba885b171c95788e283d310cc2d6842c83c7078c19c81e8812f0d6404b4c1384a2085a608cf8b09663dda5dcc7a70f4616f42d78bb8971f2e3c7534c0f86b21c0a465c0d70dca036208bc7a50f46045a450c8a111de232a605c07f0f521e9460548cb8f4a1e8c4654c0b9b1a1c746f74bff9e5a09747df4befa67605ba5e3c7a70f461bac3748bc584a212a449047e990aa1fa23f3c8b10fcd2ee634592b90dd52de65bc8f16975b30cc0338ac495bb31240328adc97571e9c3d28dc50e3636ea5d4c6f50da52bfe3d48aff175217642ea8daa97531ea43d38ded0bae36b25d3c53907b12e865d08cd2974b1a5c6864ba18f4e1e8c68386c91a052e5e369887312072394481491b91ca246a5c8c7a90f4e316c68185d51a012b0e5618067185d2d563d38b5495ff1ea43d38afe971f2e2c7c04b8da56620d25aacb5516b2317c2e98c58971710047af438386b20e0a5c4c35906ae3ce25c3c7a70f4601fc70d85d51935242e48588ef0f4a03f4485871d1ae12e163d487a500fe385438e8d9290e32dfc43848c58e9a171c3938919118924861ac892097071ea43d1880097031e943d18db91b66) (ReplayFast.packedGroup 6 0x3e8c3b88fa69cff39ec73f4f0ba5d210fa73fc3650f521e942e488db91b6189a73dcbff087d35ae02583d890cb0d7c4324bff86be12ba449c2bb10d3010c60b480d913610fc3d287a90b92189c3148f8118323d4473f801117fe39ec40681651e5a0d5c1ed834b067a224c7df828710d23e743468fc105764b9a434cf510f4e1e94434847d08fe218c7dd486988be3d441b88f6d10d23f0497c86811ad5203679683db1e1605e40ba880d1f7e224e43c86870cfe3e747e08fbb08fe3db2406cf2d06960cf4362828907b61e9c3d2880d1f761a043418fc11f3a3db423e88929edb0dc4436886910924be410b88ef08cd20361ed835f101a3e7413088658796002a406c17b1e1611fc1b88865119223ac4068fad07363baa73dc89b1f0230647a886851f761e943d485c90c4e39fc00883db0d223e7423f8e6f86e21f94731c3570b8d2ffe44d87a50f5217243138f811cfe30647a8801106ae0f6c21f825102f22df434286911f763e7423f874e96fb3c2c12887a70f462ffc5be84db0ddd379e97684669a331e9c3d287a31a36345c68c8cff8e3a4bea679c5bd0b5e0d2c19e82890d221382638c6f5118623242f048db8b8216dc1fa443f887e236c5a44c138f7605b25c1c1cd038e3a4a59dc6971f89236e46d843f16752d2e96b8c1296771e9c3d485ed02f64a9c475819d1dfa39140e3816b103e39cc0218aff801a1ef2499c1af26e639ca46dc43f254e170444d85af08521ea43d28f811ce6010c46d8629035e24cc7b48efd1583071c63849339ebe3dec2e085bd1c8a0f141cc8b8291b710fc44d8f810b8216bc2148345067a17dc499861d11b6071c57f8efd03422cec0bc82cd0432058a46dc43f0bee3e44739804311363e047bd92a70b8216bc21487a90f4a236c5c18ac1197e174c03f8cf31a3d236e21f85c1113616bc2148b4b1f0224cc30e815f0bee0d742de83c50062236c5c8c047010924ce21f8b4b0b9239cc021889b1f023dec7af92a70b8216bc21487a90f4e1e943d185bd0c5e06bc1bb8393078a24cc0ba8efd038e2e440d48cbf105a4afc954838502de12a436586e91f1524ce0bd818b20ee3bf246dcf911d4e236c0e68ce090a321444994c1d983a1ea431a871b181638b46f34ce18f4a34143d18d070e3a1c6c6708cff1c5b04140054cf38e3a4af265fc84d0f521e9c3d18d1d0c66348a5a5c5c1113616bc21f84290b7a0ef45a58b55170532f62fb821096ab3dec7af83951e812d2e21f8b4991363e025a3c34f06960d1419e8e7b1cde0e549d44aff909a1ea43d18cbd0c6a32fa21fd37126c216f42e08c19077a17e444d87a90f4a18a431381af07b610fc5a38b8315fe05d45a5935f1cf52bfe5aa884d15fd2d1e5c49366887f06bc2de85c1077a2e245a3843f16922e0c9a88f5097071ea43d18b83109a33cc3198cf896930d3c1a58345067a38b49d4800f106d2d1e0bd8b8903162d1c73f90771cc52d1e009817b0f4e1e8c5a38f511eda3eb4406839500220db443292bf255223241c2816d0bc212a412886cb0dde3efa5a3c18b02f62d1c7828b4926ad2d1e0c5817b168e21349afcb8926bd4dce02181a8a6e330643d487a70b8216f42f585ed26db06741df536b80924d229b3cf511eda3eb473f839526a14d861b085af0b82226c58d8430a6b70aec60b4b4797124d6c7378b4726bf010c638535b971220245a583951cd63bc49abc04326454d56008836ca6a3004441b489b8f521e8c44d534f8bf20f529a6c2a70e294cee0fe80a2a6671a3c7cc532f85e606fa993c499262f0e8c12a530d8cba363c3084e9b9d323a6c2e2530b90de0e0a97ac6f50bb94b861c985eea5b7022404192c983fa029a963c35f04ad4b160e08c5aa583062c0b952b9862e0a2295aceb102c14ace0af8161035e08ac42252af87260e3a952c13703ae0222951c6811c6141de0e39318a0e709446be4fc3831a05da7dcc5e90d7d3ede12e816c9f53098c0b648538952146e23e8476857b0af428d887d10a53e6612082269edf06bc6584f69831605d27b3c25f042d3d3e1b182569e7317ec6e54f2985da07e41a94f078e921d042ad8dc29cef39dc73a83529deb17ec0ec93549dd71bd42f04ee788fe1a92770c25d04253b6e37a86a09d9306a40d7815f02f605aa762ce2704120ddc75cc45326f53ade1d3819e9d630bb40b44ead89ba0362743c1550b72054c2df84a701653246347823b19213a0e10286789cfb08ac0b04e7984ba05b4733c17b1ca93966481881c9cab35f40b04e51a1e60e5c7f04e4f835e057a726c0eb006d392625983849c8311341c64e3d831a05d25a0cb410ef538de154819e9c63090c1124e2989520472713c67d041208140af4e25848e0582711c24902c138860ce886b077600e40af8e1788aa1faa707c19d076217ba706c4651c030e4c254838e9beb12a41c34df38f82239a6f7c49508ed37b61dd82549bd7134c130838f08960e3c6c683ad0a5937a696b87b69bc71a3423c8477098214b26efc40f1ab11f163a3874106361f126e5c68d0b9d0bae3a4873f05d61db26e1c2f10ed9370615387109b771a341b193349b7305d42f38654908b06ac4228214851f0e9c1c7428b851e0cdc1454db7895236ba6dac74b0d3d36ce0e084329b6312a41c24daf8a7636326d6c17f02d936ae24884789b4f125412a4da58a76))))) (q (q (q (ReplayFast.packedGroup 6 0x17042de85b70b5e05d40c583c7071a0e3c21780d509a614fc35948f1887e1c641a2833d059a1b143b8889b0b6e16bc0bc80fd158e23c4463c53f16f2216a448c0fb087e0d7c1a2833d0b9e17dc57382cd118e2e94448825116922454588890b1e5d2c46047843e92171dc43d182bb14164b62448cba5118e2c4421f835f01f6173c2fb8345067a2b9c166889b0f4e16dc2d7817911222df4796890b057614fc6a98b6d0dea3eea448c8c7174a2c4421f877116f222425d2c43f06be03ec2e785f71f21245646386c51229231e21f835f01f6173c2fb8f911f162b9c07d843f1656094443c8f1f1eee0aec4634b11887e209c7bd4ae7887e209c7bd8b110f4e1e8c07d86eb1f162d2421f8b1102f20d7c07d85cf0bee2b9c5d288910ee21cdc7e24ba596222d240bc8b79838e3bf2573c7a70f4603ec375843f02f20d7c2e785f70dea245477e8b79118627ac5738a6696f332fc0bc88e116f22b8c7c84b7991fa232457381670d9e2dde70085e095cf1dc45734b07997e1ea43d387a3160d2cee65f87a70b8216bc2178b831a052c4621f889b162221e413c82511f023ddc77e835b166b071c1694b29838e05ba588c89b1f0203ec12889150f4e1e949618f82922b10fc1af80fb0b9e17dc41387a70f463dec7c58f910dea1dc4533891493db0e4c1bb492b8c66347a48ac6f50ee22036368869992064b7207dc80d01f61e943d485c90c4e1a641f58f0b039a011c75346998f521e942e486270b8216dc1fa843f0d3205d407d8e7f101a17042de85b70b5e3db40e68e9a8d3303ec73f889b166a1e943d485c90c4e0fac77e880d038e03ee3d487a50b9218a421f87a70f4603ec0ba89150042348c047869913d9245648a87a50f5217243138b11087e03ec0ba880d0c5206bc3d389ed189219fc4958b6d1ea20d7c1c78255095211f4005803f06070c0c23249ed8f4a1ea42e4862716220fac7c14915962210fc07d817502f21ea43d285c90c52189c3d389150dca05641c7837313da3484666869b1a1527b65948b3a922b1a543d287a90b92189c58883eb087e03ec0bc889b0b7a16bc1a5891513da1a4410d827709c20e3c1d38373267e02d259dccc91a1127b61af85c10b5e0d2c19e82890d26044413049158f4a1ea42e48627162210fc1f580fb02f209440ba86290d1a05647c588270f4e1e9459d8d2113da333436386f50d36171c48a8f949677209c59d86f51ef52cee3d38b2913d634241b992dd071e240c25486d296531a5c5bc4b11887e03ec0bc81751cfe20343d487a50b9218a431387a70b7a16dc5888b291ea62ddc7aa877116763d64690868d094e05646848b798d3a332a5bbcf530f4a16f42db88790d0e1a2c3728f49094e3d6478c811d1e820f2468c871b1a2211846854b3b96523d4c37a88eb1e992ca6340867f1eb21dc47aa4b11887e03ec0ba8e7f0f521e942e486290f4e1e8c0108d230d32023c7a946998d32056466740fb9cfe1e943d485c90c4e10fc3d387a30b7a16dc58880211a4603ec43c867f167610fc1f588271ef6224641387a70f46348c03f834f06962de207dc7a70f462c44691807f1cfe10fc1a7834b01f63d544138b791f6503ee59487a70f462c44691807f1cfe1e943d485c90c4e10fc1a7834b11220fac4138b7701f62de62ea85d318c23adc67c4b778b6e16bc34286910a7e3e0c3d387a31a46008434c86f5199e3ed410e885a91231e9c3d18d23004216f42db88910d0a1a4459dcf53094e2e92448cef106960cf414388911e312ca65888e7f06960cf4343868f16520a1c7788f1911223d52588ce7f101a1ea43d387a50b7a16dc1a5833d16221a0434686870d1e0a1c5948ef11e323d542538f5304ba335466d869719b92ca63d287a90b92189c21f882707d61a3c34386811f060d2c19e82871dfa1e9c78f8f8b1ef6097437a8cda962339fc3d287a90b92189c5888f5907d63e42588c80d16221a2c73f87a50f5217245bc8626962339fc3d287a90b92189c21f834b067a2c441288b2919e60a1c43c811d071e2cec5bb8ef11e323d247a98f410792346447787b096ef1e943d485c90c4e10fc1af889b0b8216bc67b4b3b9eb23c5c7d38827074e0d6c7da8cef1cb52c4673f880d087e1ea43d387a5167633fc25484db09a62ddc66d8cd919ba18cc5888cd31eb20e244138d6919a133fe21f8e7f0f4a1ea42e4862706be226c3d387a30b8216bc08e86630dde3d5467bc3eb02212dde73f880d0f4a1ea42e48627087e136c5bb8b798ee23d541f58f8a96ef3c5c7e3825d1e692c464068f5106b62c4259dce7f101a1e943d485c90c4e10fc3d387a30b6e16bc59d88790cfe1bbc5bb8edd16f233dc68f8d1d0e3633fc68a8f1907d614fa67bcb7909521ea43d387a50c66345c6908d05071217ac67b85d31e0a3b5c12d8f269a2f18cc3d385b70b5e1c6c7698d171a060f2429f4edd9e5e3b7412d8f0e9da71c6c34b8cff1e460d6c978846299ff1c6c67f8ed304b63c025bbc7a90f4e1e9466d8cd919ba18cc66983890bd633442e98fb51f2a3ebc793871b19fd2cee3d487a70f4a16f42d78ac719b633745bb87710cc63d64270846d16da2cec66a4b77958e3f1c7998b771e2535a62e98fb499ab35a431a8cd498cf01046334cf38dca33cc26986929edb012420c808511020e32626c0411899332634c8cc89ea3) (ReplayFast.packedGroup 6 0x3d0443c8ac31f16173c53387710bea3e02047d2bb105e023c3d487a5069e0cf444d890b15ce0ad431485c90bea08a40f0817102bd242e3808f1f05762b9a44dc701011e070495d882f1265216e38c8701065a3dec3d38345067a0d6c1ab92a71eee3d0443c869115863c7c16682bb140d212e0c5815e865b0cb41c9884a865b023c1a7889b065a209c19e88eb03c2216c1ff870103823bf49838f5e865b0cb4485489b865a226c485c7011ef5226e3d487a70b8216f42f685eb11364db2472c36d259620aa44dc8eb12150cb619687010b6e16bc4728b1b11362c8c08b8f911f062ce4595848496730834380808f0f4e1e8c59c8f770d124b8c0b886ea9673045c3808f910576023c0e087a90f4e1e943d18b390dde12a431481af034e20cc418889525ae119410a869d0d36366a59cc35b16712cae29f83630d12173a591c20d0e021e9c3d287a3068a0cf415a82cd0d0e1cfc37486eb0a2614ec254825125de3dda44dc32d0e02023c1a7833d11362c8c0f0489b865a1c0444d890b16472dc478f489b90b60ffc1968b1b0e024a9c44d835d0b9e1a2c4048f1a96370cb4380808f0f4e1e8c2db85af069e0d1419e85c90bea17dc37581e503c205c45b882cd163612147a7853e96371c047c84b118b6e16bc235853e91cb1e9c3d2867f0d7611f4380880316222c6c4728f1e96371c047bb4b1196e2242c5dc4b079bce0852582c16b15bb4c3c46b485b8f521e8c500432d8e020cb442d88f19f2217dc44d432d8e02216c7c887a50bee1ea43148e73035e023c0e0804303521e9442d87011f2217dc3d18f8b06ba08447c186f511e21d043478f1f0d1a3ddc1968513105a20cc41888c9112a4b5c2f0846902f622440b0890b20e605da478c70106ba17dc3d487a50c5239cc0d7808f03820ad402185cf034a1a3c41688311e3e232496b85e1042a236e0bd8e7c90b71c041a2833d0e32216c47888db056a0b347c5835d0e022b9c41792bb15862b72573c701011e07040d680431ce52b7638087a70f460d6c5338f770ee21a447c089158bea173a46dc701011e07043d487a70f4a24547c586f511b61dc47c085f50c5206bc7399373105e4aec503871d14c92456380891515b30d6c7bb8ac796da3e0a48ac701011e070440a87c11f0624cc48a4ac386b63ddc7c58b6d14c71bd47c149158f521e9431783731645236e48a85b70e021c642d788db0a7e1e9c3d18d9d0576299c46188fd1e3e1b443488cd6922b1c047c548f1922a216a242c8f1090924562de85c10ba20ef4047835f069e0cf4005889b0bea011c0f2490b811e1ea43d1834f067a07840ef85f5084a1942242c48511de2e1a478c7a90f4e1e9447888ef0e36365c6cd85d518fd23c63d28b8511e2175464c871d18f923c63d387a51c321c746ca48db8f4e1e8c70d88ef1b39226e38087a90f4a236a42dc85b11360d7c38087a70f4a1e8c7c586f51b8a371c38e8bab1c5a360a44dc7011f06200c38c87010b6e16bc1a2833d0a7e226c46388a091371c641a2833d1136231e39b82cc913723bc3d287a3113522863d287a31b0236fc38e8dbc9137361c38d8d8490b7216c44d8701254e023c0e087a90f4e1e943d188151f161f0437a8dc51b8e1dc438e8f81034e17d4531489b8e021c642de85b70b5e3e0c5b6853f09ba2e04448cc111ebd216e42d8701254e1c0404781c10aba205496587c11e823e0c49987a90f4a18bc59183db08fa0daa42dc7011f161c04953808f03821ea43d387a50f461bd46e28dc70e3a157440a92cb0f82069c0d681af000218bc7a083db06d91c0642d8c190e024dc42fc808f03821ea43d286270c520f6c0d78b890aba20549af92cb0f822d1c0d4800106d9216e60c87010bf2023c0e087a90f4a18a40d7935f1cd5213637a86ce8e03023c2fc884d06c20d3c19e8700909b1ea43d184170ca120ee1ca8808906f21d41c147ed872a20da380cb1b03c9023e73d808e89f7073c0b5443f894e02e2047c08f174903ee0e3816a811f2d24047843f06be226c2e085af09f610bc07d884d183903ee21f808f0b82226c2d784fb085e03ec98987710e321ea43d285b70e0218cc68f871b1a2a14fc081887910b23af2380c43f0b82226c2d784fb085e0d7c67040fb8ee21c642db85af01f61c0431988a11f1621e429f47018f521e9458240fb909a18d4605408f90b610fc44d80fb11e2023c7a78879067a17042d7842f04c205143f6821902f203f498987011d263af41318e8e8fdb16bc19e81450b820d3c1a58225051a05d41c68ea70e0200c405247018f461c045618d068e031e8c4268adc811f1c6442d88f1107608642db85af0a7e10fc1af8257011d13ee963843e811f008421f889b0c061e8c2e085bd0b5e10bc583811d09f6138413c8b83199e023c3f644fb960e008403f87a30f3209dc06980d517062d6c6178d1b199e341c0a684fb0afa151c3808439107a22ca41dc8f100fe224407d843f06be226c3d18179044a095c5c18b3b15b220ec9698c6090b723c407d822911e2216c07d822711222b640ba485b918e1c6421f889b0b8216dc2d7834b067a0a3477e81c710b614fc1308f4f085d231e4788719087e16dc2d7887904f2231a478c89101f623c47c58b2b04a23c7c7a082bb06ae4b62478c6c5112210fc44d834b067a23c4143828911d61c641a2833d059a)) (q (ReplayFast.packedGroup 6 0x1fc7c087a90f4e17042d78429018e3dec2f6882702f63d041ab9318818f0ffc0478f7d0f52197461d89e9085901fe0108efd0f521e8c32b842507fe3d7c0e593071ef5008677e834f068a0cf475381df038a03f47c88021059a3c7c15d89dd1719008607e8f911dfa3a9c0e2834f067a077c0478f7d0f521e8c2e085af00fe194c7c0842f00421d34095407f81fa3a9c0228efd038a023c7be834f067a077c3d487a30c02031c32b807f1eee044c0b7881b105e23ba089c8791f160944131866309a63b3a03fcf910f521e9c2db85af06b6117c29f807f05a609440898f8b0cc60e242f58f7b16b24c6203fc7a90f4a01fc68f871b1a2903f67538efd0f4a1e8c07e82cb0d1e1ed43a1874104a214ec2fd8f771f020d6c36640fd822e3c7c77e8ea7038a0d3c19e81df0b8216bc1a585c90bf63e0421780fd050e0a145938f5f17162f1a08bcf1f1d4e011477e81c5069e0cf40ef87a90f4617042d7834b0ca63e0421780fd04a20a1c60a82b5022d03f63d387a301fa4ac47c540fd8f5209745d080fd0c663362478c4db050d23be0d481b71ce5231e13b8ece9177011495e48a189a611ea448c7e300e5204e2168ae2900711fc1b746998d32226a3ccd2dd25ae084a3bac04500e5008601087a90f4a24ac6824737919a1842366c81925d51b1e025853907ad181e6b280748b7b012c9a445a7815a036228ac3ff1011072e07292a7011e3df47af851507fe169c7c588c325ba4afc46488cf0eea3e0498285fb1f22072c7c1874d0dea1a8446d85e087e705ec0b041cb81ca3d7c2d38f8b011e3df495388c3257e4aa4464851507fe16f43ba8f810f521e8c32b8737260a17ec7c881c10b8e1f9495d882f0f4e1e942db85af0d7611f41f980210c0a181c1b581cb034e3d041b982b511de2db429f88a087e707047c58f5f0d8e0fcc75381db1dfa05bc366838487e7023c7be8f5f0f4e1e942e085b7008a0e140d681a911221c743048b6d07e637823bac08f1efa039432e873780fe176c363c6c7070916f60478f7d0f521e8c2e4865111863e04464865d0bb601fc37a87711f061a047c845a78a2a0ffc7af808f1efa4a9c07287a90f4616dc2d78345067a169c2de85c90d0e1a2c344865111863e44166853f1f0223246bc84848b7b1e9c3d18db10dd1169e95387028b3b200c7c1451581ca3d7c9538808865b3c7c182c2bb25b1044e3d387a316dd044612f8c4081cb044c18280e507263e441af85c10b5e0e34196811089ef0d6c1ab8f771e8221e4561432d8f521e8c1a7833d084a17ec0ef865282270e4c089808f0b8216dc722839b065a3d0203ec07d2675044e0478112865b0fe41bb43058ba20c141c9837716a90c1604785c10b6e0fe2096c18b0075044e2ce884a81cb0e4c04787a90f4e1e942e085b70b5e1c64196807f118e039438d874d022604b418283f31bae14fc27b8b631f0513de3d485c10b6e023c1f985af1bae14fc03f87a70f4611bc58886e91ba61b1c7c5430584aa0c147c18ad925ba4be423e836516da13dc25484631eed13de03f87a90f4e1e8c70386c71026119c48843058e3216dc2d78ac70a7d04b604787a90f4e17042db85af1c26376c29f8da707e504ae39b8f8282270e4c1ed83771e82231c1ee8e7281cb231c196807f0e320e4c3d487a70f4a1e8c3cc85b70b5e0d1419e8a5d1c3e297c27b80e50a7e385447785710aba365c46c860d0c1e10f42a285a70d8a044c60680f5189604ac374868b0599044e0a582df00b6044a095c7990b8216bc0a4830d11761efc49a8515266204b4095863100c602ec21783048b4f1ea43d285b70e3216bc29f8e150a8a01fc2b887a71c3e1e642de8f8b0eea1b243638d751c16138405d80d301aa2f0c625814d02561f0c2d340e58f4a1e9c3d4832d1c3e297c2e888f101ca173c3418a631f1503962e487a50f520cb452f85cf0ba20e4c48688f10e32023c2e085b7069e0d1419e86011266365c16680e5037e0fe4660890b1bb903963d287a70f52387c1c985af067a1cdc1c7838d09a610943268145262603945708d1e9267023c3d287a9065a297c2e787190c02174446388f114ba157446c860d0c1e281c4994ae1989601945704a07835e0f6c1c9838d0c9a0684653493387262434485cf4f0f4a1e9c3d48e1f00fe17041a7833d018e028c0ef8ae102e2015c5b58d7491e31e943d4871907261e9c3d188790d121ba44788d9711de3854588825516a923c63d387a30d121bac047834f068a0cf41668219163d231e0478f7c91371dc4367485b9b1e184a380c8bf0ab90cb62e987190726174404787a70f4a17042db8345067a0cb45aa8f4107e60d5c1c787011bc20d9c7018b111c3223bc96e8d9b119e1a7c4638f828e03023c7be87a70c0e18142ce8cb8865b023c7be83930b8216dc3808605065a0fe40e54701811e3df42e9871907261e9c3d285b70b5e299440a92dd0aba212446788d904aa11f434f8f8316da14fc70c88ef06ee0f6c30981af02c61cdc11582151e3d0cb60478f7d0e361d3456c8f8316da3ddc96e92f91abe0952047c7010f521e943d1808f1f2217dc19687410d1a18a47bb835b11350cb615a8701011e3e4442d868d065a3dda42dc701011e3e442fb8cf10e02023c478432d86b64aec4178ae6811f023c380832d1ef61e9c3d1835b06aa0d5c953885b1eee) (q (ReplayFast.packedGroup 6 0xaa4150817685db172417682f10c5933fe120816099f30d4c15f828899ef0ec41c64cf3806a00ec22c87ea99e32a9405e8a7c99df3be41318ecc99d30a840b044e786be0d84322844d0851138e27385ab09c533862dd84dc99bb13fc26e4cd98b26051266bc35723ed335628284fd071d334637886eb098e1c5a667c5a90b6a10ba666c1bd03760d4a1a8c2f106a11ab61af83eb0bf20ddc63c85cf0c4e18ac1d183a10ac21ab40de859d0ed2105439883d09997012420c83d486f30d7c1c48bb906ee157c1bc4cc9823a195432b85fb125533065c28e410cf519f633e8e4126f532fe1c6811d09fe0f1a65cc1ff15ba2e141c6429d853a1b0a657c5fd083e0f52653c5010e19326616c8028992709f40bc4c8b896a1192641c18b10963da4639816103b231740104c7f889a19d263ec18b1c7a05844258c6182ee0c5c150802098bb312c627c2a502ed312e01a8447025931061e3838e987b43dc8f3840123a130be23e80b4983f156c3b54c1d831a0a9c0bb4c19872a0db2609c50b0a0e0de2608c8a50a3130362c78c0b86361e4a5e8c6510cb22f1e0ff937a978716042ce84ff09fa0de25dcc2cf0b120de427e859c975731e41eb83770a0a160c2ab844b0b392e961c6811d16ab16045aa4ba388aa029a5d0c65d0c212e360b182a902bd2e2e1238b89833205825c3c08d00512e1622b867a9707062c5b84b8183b605e25bed1d5072e47125bcc55f0b392dc60af8b6f85da05825b6c4db01b50fee224842e87ef0fec2da83f696d71bac37885010e2d2d8e2c787948fc300a416c87e095b32b642f04b5b872a0dba5acc2f506a52d5e29b8d8c96ab13fc2d04b49a69a1b642e74b478ab20fd259dc3e90746167259cc2a31645035618c80d50b1a0512595c3190b2207a42178145089603541c74b278b22164c32c4b2384020b9c1a94b1f831a17c258dc18d02bd2c461c4842a95b7055c0aa818b00692afe0a981552689031e022800680d70b34083401b82ae2b6c0a88aa500da2afc58880bd175a01ac05d835b0692054c19d8155051a05c4063801b0f6e4be440884649627054c0aa80b29623055c0a88155174629f40338b1295cf055c0aa803495cb1a4423b4ae18c5218ac17885650ed12b76226864903fe19ea56cc87511a92b1e229867a9587115c33a4abb89fa2abe2c4859c95571dfc37447d98ca6196462e817480bf017c01487d10fb1298e29b83d694bf096c6094a07809217fc1eb49dd8dbe37024bbc5010e2924d627e846b09c124ce26a868908ed218615888609257162c18d86e70f2524461f5934e921b0bd4312876a9217242c02a805b155d242e5f38057150d23be10580a691d705fc2f08add02d9231e27f850d01b5220626d811c90f3143c38b48278d5e0bc42e785fb0ed5202e29b8da28fff199c3e3831f0ca11f1e33386548f5315642af84788f4f12443d2c0b701660aac99f47a38cce18aa010c0211e511cce0108dea8cc7008464545c58042378a296c0210a5917060108c828b4300842d042cf80420b3a2dbc0210e6516be0108c3c8b3b00842e2435380420d4a2bfc53d07b114561ed83ff07a913de02087bc890b17f42e741a79ede069a010c5bd004110b64248214869f10641ec434b836e4dca1a2c57f061a25da19ec8c31192359a196cbd9017a2bf2169cbd1017e2bca0e5d38b0ef504ae29d8108822f1f1c405411382f6178207ec8c911fa178465786d281cb05fc0b540c7983e324c0338aaa811f1f040d540218042023c0e58112811f0b4c07e8f81018e3dec072808f1efa008408b8f1f25ba157496b88b91ace05ec0bb82511ca9045e095811705a703f47c0808f1efa031c7bd865d0f521e9c27b8a5a822f03f47c0808f1efa031c7bd865d01ca008496e855d25ae22e46b385db02f61bd40bb8f8b04a22dc40b08d7d1e3d03f601080fd022723ac7bd40fd8f521e8c07e86530bf63e4419e80e50b9200840bc825102ea05ec2ae88b90bc2044c08b8f8b16e20cb208bcf7725ba4b5c12880210f4e1e9437a8f830d761af423e822b1942084c25b88c71e3d044e43c8f8b0dea167207ec02106be07040ed8ea7008a031c7bd81130b9e33a43268f91023a03f47c581171eee0cf440a87c1035a0aec1698f1e867b023c7be87a70f4a0d5c27b8a651e821d3456c42d38b5e0cf413081451f223a9c0638f7b0042023c7be87a70f4a0ad411481712626121458886bb1f061bd43a68ae51be2019c62741179f22070401085b70b5e0d6c22f88150a7e1f040d682b50576121478f81710451044e01081db1d4e011406381c1011e3df407e8f8b022e1a340898f76822f3dec0478f7d0f4e1e941a2833d1f22045c7bb86830d223e0c78f82cd0dea1d3415d8d9a822f023c7be811386b620543e088ee81fb00840ed8ea7008a070443c8b7101e23ddc78f8f9106b60aec95e40f18d0e33a2063c8eb004101fe37a865d14b50086063807f0382008477e87a90f4e3d7c0e58f7b0bda17ac983817b07260ffc0b5881f10ea0e1407e8ecf1102011c55d407f9dfa1ea43d387a300fe03c49538f5f03963dec0e385eb1f020e4c28a865681e3008403f8efd01e21ea43d18b5680ff3bf401087a90f4e01fc0638f5f03963dec2f685eb02f60e4c0b5881f10ea0e1407e84331d9d03f625484b509763ddc3ff8f8a818f4b1c010407f9dfa) (ReplayFast.packedGroup 6 0x11fc79753a1856a085a992c25b1929344612d8d10913f4c94308480f901e227a208c42308221672797c3571e5d4e7e40c8d2ca73b135c210811ca73714f41eb5399808641fa97dc81f02d91cde02287bd25f50dc639b83709e530bd43a048e78fd2239a2f9c5f31e514e5615d8216972310940ed8c59172200c41c64d49896e097c6a48ba8a72722544825391862e077a9c6c6f5096e044278dc22b0f3134866908f1aa70f225c4368e0d9c1a0dba9c2c4b71941100e68984028f63071c3d852f186ae4bc29c1c25f15954e06263838e9e37332c20c838d1e3604729bfc2a70e2d221644288b6a6fb21ec4415379857606b29bbc3951f8d21be1ac886f1f8d1fb61ac87eca6eb06dc0d54b97972e3a6a9b8c04316e537d61ff8df4a6db0e4c01d53678efe1d229b0c1c106954d7e23f8c8aa6af004402192fea6033f1c9808c8a8e9f0f743a74c9b896a11fc64d8fc6924f00d4223803a90fb21f44935351840a4dea494c2b912514d3e1ac85c698330f7460c4b5b88fe2d6a9a2c7e300e14cde4238214a62721d43f283830a2a3062148c1c505214c1e32e8b0582fe2c142ef53059172178297fc35916e54bee4198cc6a5e7070474952f1808a2dca977c40106b207346c152ed82f20a8c0ba52e38f261f62969c18b18b14b0e2598d009a1b000425a83591a194ac628992eea54f0e5c404c3591011219e14181768e6f1cdc433507783fa0d4a839c2790dd9405e97f8ed69f8f12d41c24fc58b5216cc26f4fc186a64e9c2df84de8be733dc0c9817502ee27742f94fbf89a60e3a410c35710412cb61ab8b2c9f770ab438b482190423b5a7a8c3951ea13ed60e981729f6709e40b94faf8e9a1c9a7d6d2ed08c93e9e1ab8b729f4709fc7cec1d902f13e5612887989f230c3c1a94c8d82f232340ba4f8b875600da7c1c30f1ef93e0637a8110955f0f646e38aae9efb0c440bc4f7b8efe1cfa7bbc31d02893db6207866919913d560aa8153016117ce1c48f550be53d7e0fe80a48be70e242f9844d0c9219e27acc1c102e53d560ff85f29ea7156c3b24f51872e3faa636cc6d0d493d3615887169e9309e41124f41838e353279ac4b319410eb61d684c9071d3cb62ab855f07ad3c9e131816d1cb22ea2245c4c5091611da20bc41707b22e941ea47d78fae235a76ec7e51e5a3c9a55dc3951db9298e29b8a6315760f62799c6f315553cbe79692ff1e4d3cb62548ca09e530ec41c74f27a55e0dba791c74d0c253c7e25a8d009e372d541ec4f19a67e4d04281838a9cab11fc6504c4b8316312a02fc00d00bd32861ad8ca09b170d5c6c548f78f3623da67cc30f19f1181e0228606904f209c6e1434582920d1262ec18b18b92f0e1ae8bc299072b6c6414bb986ba2ee259dc3a116752eae5d583d48cc71c7c33141ed83da395278bc359000d33a61518ce89b0f0fac6c34c67801a319a789c5fb26c515563ce85549cf71ad473d4e5b8562396a6eec5f91bb93c3e25282549e171a4423d4d698bf635a26cec3b71b39347e0248d1e8f8f17d43e349358b0224d23ffc5f50ffd298e2ff8a629e0b1a1c99b4aab8d0e2aaa780c6911f3122c61b188b083730ac40dc48ad862e22b235bc5070d6d34860248d2089cf163c2734dbf864236fa66cc32119b1335e1ac8cd698fb2b6c63e48618a16218243cc2b310f1304e1ae8c1293bb14044ee48ef88b623ba486c56512193bf634882289de31a4411346618ad2198276ec47f1c9212cc64d4ed7801e0e6c1b74ed3889e028a767c2f50ac21daa75ec6670bd9248620081cf12413ade0758ea781fe035a74dc4bb07093a4e14181789d1f1a2c13d82249cff1a1435f4e7b85e20ab43b485b30e2d39ce2ad87689cd707e40ef4e5b8a0e06e272ac637097d39163b6935d0ed1390626d838e94d329a407347cd8bea1f3270dc8bf0d4903f637a80fc9c3317dc33385cf1c2a1cac3134e158bea199c3294e138d12134423d4ae9883e3652566c3610bf2173a565c7710da91c7e0a881530215045e08b871f0e362b3208bcacb0e422ba204cc1170131382e0ce815e9c0f1c142f54e0391c218f26f8c1c1010122d645a88a3914612f26f5c2a1051931462ac8c509bd30afc1134de786b60d5c80b4c419bb63102663c045198d2f4e0a5814f029229fc0178bd29bc7160426f4d0186b20e546804de1839a18fa35bc2ad0d6e1c5a24fc203014d126624c849f0b3937761f583d69bb70e3c225811c9baf1fac227845b0cad374e34385f70e91181e30381ac9b8f0f5c22483d89b8b17dc34087590e8d37062ac83f88ea30d8c3a84dbf8b261e4a5e1c55904aa11445e14dbd86c222c429c8db18b9211ea6d1c5c90d760ab436042eb8bfe0baa59cc30f02c62ce40b04abb88921a343d4868d1b1a2aec23c4d9d891209526cdc4d10239365e24584c508e936562fe83d89b1f159463c4d879222160c1eb4d858aca1d926c1d2bb16fe30ea6c0c35b25e535f66ba8d149af30e942f74d7586c200fc00548f18692054419d815501ae23c406c4d698efe19426b2c15702aa00da6afc15102aa0a0c06b4d5382ae05440414d239c8e0e647c94d2182ae054468fc419010534761c980369a370114751480782a205544034d198e0a1af268bc6890de134560218e7090b71d3442d4d119bd2085a685c22b017134261cd83951c7d01f6227807c9a0b)))) (q (q (ReplayFast.packedGroup 6 0x25c611a82ff85fe002a4b5ca7514e6068453c493f90ba031418c814719d21ee242ec0c50632051c15280cf01ea02a42d7885d05e60d4c0c781f928c9217606280a906320a9406780f5194616ba3abc3610b960d74314862d0ace114c1fa45af9ab60a1217fc971034225d211ac979001503160a78149029a08d4538896b0eae2c0410180c526da2c2c12b8446818b05340a4823519d2053c53887571602080c0a382f306a60c6c58e85af161241dc58182ff12d605ec01881590316067441c8b0b162a1c8442e80c504ae0a0406c94391da6375c4bb8b17161e2c6431b85d31f55217648b86b31e2a071475f40c584a20a2c6e98f15018a3b8a3abc149029a08d44b5885d02b62c243ab946290bb06bc674814f0292053411a8a7112d6051c0ae82ef20ee2c0c0d0815b16111d5e5a188390d6508d677680a902c20cac2cf80a90292053c54d885d154e02ac551869d065e08d49b289250eae180c49f819502b64cbc54e8a9690bb02a442e803302c121760a781491dda51ac54b80ab154624fc05480eb153e09540b082010316519c0ad932f008e21743128a991d2e2a82a35c14f02923bb449f815b153b06bc0a78149015203ac54e81a1153221740ae5077862e41daa34c3671e85519e0a78149127e002a4d8c9b1001526b64d6800aa8cb517c65a817505193bb601680a902c13a5e1b38e97038a3bb2a31c1a1160551862b383f8a8bf05d4142543988b650e297dc4f725f550de3428243286d1ee6179835304021ee2a2ec201265d516e101815e8f73080c01a40c58f720312a2cc2191e165094057810b021a011c06a496d854a25b241dc35910753e461508f9099cf17d43358ae084d723f495492bf096609746738e48846f09ac11b8224a8af0764649489f913e06a2617c7d50fca00ac617836e99e703ac679473786b6003439b545584ee05da4b6c50312d9514e1d985eea8a3155c2c2859c98df096c637544fa36246641ee906ea84b1a4423c4f2d9e5a5092a26c2411d1d512e49984d504f63a3c05680dca8931a2c13c86f09bd73bf46f58ef0a88f2384571544589fe0e32a21c269046e0882168c31904510a5e1688296a8831a44112543f8d1608a2a1ec68b0d1e1e4214bc297066550ee07580d8a873082c05154379672089aa1ac68308f150ce1098841257e3a6aa18c31703fe0d4aa17c50b0e1931d62108c74a85b199ca15c62b0c4e50a617a85610ed1509e341849308ed509627e8aae9ef717ec7bd530b87324c2aa11c55709fa16042ce541da83a0952640cc810d7d508606d80d9283f0c6414343d996aa0fa416783d8a83b31e45aa8478a83709445764b7984aa0ddc27e8b78a833041c2c3810ca82f07140e691baa82b067467f5413824601d2a08c4190afd503e6e3856707f93c8e1ee8f22a81b11f465048f78aee23da294c04b0a5130660088c18a8170d643de454986b61522a04c35926150d163cd8344a7770d849dd4a638bfe298a62ec34718b92f0e5e18c7882331e7408c54078d123d220f6c43903d9361e2fc8d86a737012c9cd457f809615fa617c0e1185d501601f8b72a5cb058c972815e97234eb462c8b912807082433e54018d0217dc47c473f8eb21cfa9ffc4571d054ff60ce8160a7f7106408e4d218092348268cc67f1a3118fe31f92e0a6df1d649b753f984ba34b2989c6670bd5398e7318395262521c661d8871070521ce439887725ae39e69878e78841f12cc10752e1a57e4aa41c192e102d51cd61ec87350ca1327623f8c9ca73717fc9cd457f8bfe15fa7d6c25b11862dcc96c92a9034605ba59ec6c10d7608ac3798213167a1b4a107cfad08ca223c44b92a91092083c77053f7905e4b5c5d343f3838e069a107c22b041e0fca7d6c4b31f5a4b7a0d3c3c3045608544208843255220bc0d3816a878705840b1817b035e0f0c0b553f589fa1bb2062c149029a03129f9c5f127e3082433c53ef896611929f6c67f0e0a1aea9f5c5f90bfa19e29f4c7590c4d4f9e25b8f26a7cb1dc4391475b8eb61d0a9f1c24302c54f8610380a4a7bf162c3c745298bf214a25c8c42507222e040ed8b91071a13fc7b683c6a7a7199c2f74b898d7a2e249e952e182f64b829eec1c522714b96115817b25c94f6e19087968ec71d8c361463f8cb618fa9d8c759276237129ecc7590d814f5e20a811ca7ab097497553d38a0e1c529e0c4b708ca096c9e053d18086413a9e7c0432159325e1ab8c96a79b07340d653cb88fe4e1a294c409082a16741f6852907ad1ec612d87b09c1b11fc70647b185761ec2988c2bb008a4c429e4cae102c54f1e2c58794a78b094406e4f4191864aa47a053c391b2183a15cc2b9126d4f064478897255221240b688db1dc14efe96e890315954ef6378864b0239405e007901697072b6c5c153b98cfe4ee23e1c7c3126d4eee2ff9362a7731c1435f5323849e4c8c98d52cf82f64b3a991c161035e05ec9914ec9838e3b229c2c47f27094ede38286e8a76b0ea433c4b8397063da40c5884b02ee05840fc83171a0a0d4a630ce3d031a0584630815ea767114465f43f387e605b29d5cd050041206640c93aaa7631cfc9d7c3150f2d4eb621281db19922e029d5c25b0f32236c0b653a78d821aec9d2c2ad12ed105e2fe841696f7096c5bd4b6389b60e42327c31f0c9e2d8a9d1c3ff0c7d4c4698888349e5f) (ReplayFast.packedGroup 6 0x24ee7cf8f931f423b4479086f518dd1cf630c873d127e23cc49d49678b620d0c2dc833b059a14fc38f493f86be06bc1a1834d100e01ac0238e911d2a3a340df8e5f04b617d444985cf0d1a3b0249dd2e9008e23c47488e9510323a3239ec15702a20d3419d81e11d6a199602380808c332afc30c866500d6011c75146659a2a0d0c1a681bf157e18641af81af11e61cf402388f11d223a5474681c704b619945bd473d8b6205440a985b9021214fc39e935c80d705440a98343067604ac0354619957e16c42e1863100c610bc30c888106920d0c2dc833b050a24ec3ca82cd12ce1bc438f84d10a7d24ee30c835f0d0e24de1a1834d10b3173c2fb81be8c3316c42e1863100c610bc1af85bf126e216474186190b9e24fc4b3868d1275259e2d8815102a60d0c2dc833b059a1c7c29f84712656041a49fc5bf0b621a4449dc4e1023924de0a88155126e035a165c5b10b720b2c29f493784a207340318d1b035e06a441692a925d63be242cc33b0b6218c43cb81cd0b86018c217834d03c216fc1a4815102aa0a3442c8b4d1856341c66980bd1dbe3b0c364877104ba340c7728ec725461c4242cc34906760a340ab815110b23e1c6778cde924f036447ac46b0165064e01a8193077923ce1ad8f7291a716fc2d8815102aa0d7c1b180d701b20a0c26e485d86b23d7221fc6871ef508762df81530b720554342821d0d2210fa42ac46f016512b60ab8151095921460ac8f549047093c7aa47f98b7e054c2dc81551eaa02cc12784a68f5b342472583971ec912b625687ad157201b454f47ad82ae05443fc477b8b62055c0a885c30102020c0ed84288e7b16c40a881530b7214fc39e81068ccb000469245af893612842ce45a58d1608922d1c2b10b3f08040cf459b982621841d28fbb02c115ee3428e308a3b0e9c1d2819e8a1306240bb44bf82c2058c0c38b58890f1624270444798261c521cfc20302f20c741a94331848639fa197c19528b600f2168c69106260b4206ec50901b90c9e0b08b2302c50ba61209440857b09e410142a18e2a25dc2838476846b233c469420382ee07ec0bc41f7892e39fa0f6c68b1e9106160c681608307081c05341818cf61f349bd414b89fa15842ce40cb8af61e6c0fb8633271d03162bb871d0ef20c2c3a9409b88920fd41fb85650c5101ee2a280779166229c28e402f818a0c6403b82a5005e053c03d814b013624ec12b409b828e00b404d8b7106a5031603d802f029605244c58256805f01dc03d85a50662052c0a78149002600bc53f8bd3005a50e45e58bdb0bae03145eb8ed300fa080c5e78bcd0196208c4768c1b0cca07340db8e5c81970cc41978184818b175c0a78149029629fc2d285a306620cbc0628bdd0636032c0f68c1b179e18c40fe81e481970c6c15288f311ea21543d6839f03060dfc0b28bd901a61b9c14640c58bae05240a589890b4a168c198832f029a094431984bf11e623d442a87ad073e060c1bf92dd102a2f6498a930f01a6032c6968e8a805f01dc03d859f06620cbc19583270b36052c0a780130632033c06a814519b216b42c38591030203140178a8712762a345448a95151e00cc0058a8101fe2a1439082bd046a0ba40ff81e5272218c40b2877b03061eb449b42358b4a0cc4193859b0c6612fc428877a818b01dc0678319028a03542c8811d0b5a336403d814b029e0314016943901461fac17481fd0cae0a8411a899517ea2fa400581a101fe300a11ac37f04690a864cc8beb17ee002c0d080ff180908d60a58e9d1ed60a843198bfa818b0e4c0c08077019e0c640a280d50b22047403d814b029e2a34544837f1ec600e474e807b0296053c5a18193018a2a0a0c0c077019e0c640a280d50b22047403d814b029e0604016803312762a345448a87046a002a0c0c5d100ee033c18c81450b5603542c8811d0b0e16b466c807b0b46167c198832f06560c9c2cd814b029e004c22385af005e24ec5468a8715122a5454783bd001603fc5428721057a121c17481ff0cf64e4431881650ef624c44118180890f0d942e885d50c662a4c3bd8879125e1a542529397090e2a2a15eca85054a517ca32820d015a0af42308a8a805f00bc05187eb132607f45f3800b17e2068407f8c008b5f2a040178be0888f035403b80cf063205142c8811d0b5a01ec0a5814f088e2a045f28be301460dfc0fe8e9d05422f7a223c39300ee033c18c81450b5a01ec0a5814f0bae0ba417fd43900710ba6548899f01461fac00581fd17da03fc5fc81a1180d0a860e081c502ea3bca062c1c51de501de03d8077029605340a48aeb01aa2bf40a78a6f12ce002c0628aef04063b4c2238afb07162bdc11ac37f00963d6a062c14d029601ec4b3814915d601dc005814f14de08d422c80a303fa031211ac14d029601ec4b3814915d601dc005803b1686031657881a101fe2bd203bc14b029a01ec0a48aeb029e29bc03b8967001501ee062831900f60bbc0a382a106a608d40799077040603d442e8974846b217406282ef029a053c07a8319028e0a841a989270f7225aa03dc93f1946031418c807b046a03d409885ae846b24fc42e80c5029a08d41a082e9272203cc4b84235818a01ec49f885d063205340a380f506a603cc11a82ff03fa249e0fd803480f724fc42e80c5068e0a8c49380f5006a01ec03b8975829a)) (q (ReplayFast.packedGroup 6 0x5440aa80d701b21b7c25482511abe1ac41be801b1dfe1dec723864306ba3c4c77f815502a2036425480d704a2055c1a6833b1f36078449086651d55006e0a8815501ae036437384a904a2357c33f837d0b62170c2dc834d0ffa002402580471e26173c21585f70cf20fe400d839303ce327c63c41e786fa16fc2e183bf0c963be200dc15702aa381c01b83770036170c1a6867b0692067c19d81e7095a3a4475a8e2f1d5e20040bf8c890c66323a47ac6b106fa234e2df85b102a2055475647fd82a2054c0838109056a4ac2358c6b10ff3054c0aa80b31eaa11f4115815102aa035c06c825109522cba358c15102aa3d84358825101ad1ac61af820d02a605543fc8e8701663d5435885cf0ffa23c23fcc7f911a63e842df834902a2054c0aa8f5501b202cc11584a9094a084c7cf8711108223f45d48f93074a2c7a478c15102a60d0c19d8967059a217602581068ffb17fc7b947f9841a23c23bdc15102aa035c06c8251050612a426d8eff1ec2192e0ab8155006a00dc0bd8393012d190e7b080130b7e170c1df8f45072e025c0bd817f0be23e4a30ec3571e79069655f81a50c3a25e20d2cabf00123c4c2dc8343034a24543b585c3002e0fe42e7804702be058c01f85b102a20d3419d815512ce0b3438f864b03be1fe442e842b0ef60364321477b82a6055447a464386920cec142817b045611dc37886ed08fa190c37986b70e0a382c2f483770ef61ff44ba800d13123a447468a5f1d2926260ab81511276023441449759c6a38e47198c6f1ca524ee0ab8151127625d44c4805b152e01b4556498982ae05440a98a8300da29fa4bac15102a6015c0338055179924ee48580551275242e0ab81531562016c54447fd86920d0c1a6833b1c5639b41cb93a88ef712b43bd47f986920cec47884d1050a4ef2325c84b031a1fe4268811d08ee192c35b86e88ff30d342e1818d26f616e41fc85bf0b62055c0a9842b078a0ddc00d877b0ff2242c73847f982ae05445678c3900ce36823bdc15702a6397c759890b0ff906963458974802f069400b861d0ef6069400b87f90d1226223fcc1a5002e16c40a881530b72259c29f868b131604223bdc5b102a2054c2dc800906c614fc084461d9e260d741b187f8834b0d3419d85b10b861dec2148a8103ca069400b8adb0b7e38f40bc83c504f225d44f085cf0c3a0ddc00d84ad1d4527862e1834d0cf616fc1e2835d0036283c4f08a17095a18dc75a4a8182ae054453ac047010524de343935c8ef7005c49b84d1023a2afc4ba877a926f005c55f835f12ea24dc4b349758d121a1c4b348d382a2055426d80d88ef72afc2d885c31e9e01ac4c5842e802f069400b804725d21dea42cc047021121467518e43189a39c23d6c1cd1025005e55f80168c3312d425d8fa0803729d43d68f36802f186400b81a511a6002a00bc61925d20cec1a482890c3225e42df85b10b860d3442e842b09ca21440e081e50bf625d47ae8ecd1e3a346c0d28adb035e216472b8ebb1f4206a425a801b1066005ca05485995b6055c0a8815504be12ec568885916ea2b145d687af002a38ba465c18d02e5214619d8349051205e40d24619834a186442848238b7e170c1e28a75095a3abc6808e988c33070468d81af03520d3419d81e5034a0d240a881550c320a245a180d9095220ac45f8833112a054c0aa88231eaa02cc115847d08ca232c236898a91970d242df871106860d347d08f9f037e1a8c75e8f9290b34afc47e86d30de62b6c1c28e4307260e6458f8f7890a321440ba461990a205da0d2c1a50c323be20d2cabf034a00241a4815106860d3419d815501ae036414384d5119621644b346199d9a2afc0d2803f0c3221740ab81551e3a3d541158159006a390c992800d1ce129e637a88ea94eb1eb47a583991c7527961a48157069a05540bd819f1a3a025a4cfc0bf166d26569558d2c8c3b0d0c1a6861d037d262e004898986860d3448a81be92f301ac4b3497586c6372a0d2c1a502ae05446f881a50c323d7477c89751d9a25e441692a902de096c42a4979835e25e24bac1af02ae05440408d5303820ffc4ba882d12f335f40d4497582a2055495f92a9070e05bc25493c490ab2afc78e41a59d463be40e28d1b035e05440a9885519ea069242acea31df2071430c85b10b8610ac19d8e6b10aa0d0c1a6882d255205ac0bd8ae71c8605fc7bc87c7037d25c615a896b82a2054c083493f82a2054c084493b82a2054c5fa806517ad21562d885c30c3210a46a9834d067607842d885c308523d7477c8f7f1d4610040e789e500151cf6346935c8c332afc30c421f86be16c42dc933d122a14fc10f871e8c3318640d785b10692055c0a885c306761cf40318d1b1cd621547848f2b085e07140d4882d25524fe47de8881050a3b6412d8cd3156e019c613485586760d7c0a98343069a055449d81bf0bea173c34682cd10aa1c7a49dc35f12ce3c4c4b38c3f06761cf40318e6b06be16fc2d883430b8616e41a688f1037e138449d8e191a1e0fd249dc5b10b7e23c4270838f0ff20e4c1a688f10692055c0a9815503e614740b0822b016611f449d8ee91e223bfc7868ec31a923c0a49dc8f3127624fc7988ec71c723c947328263001a05fc97d493f835e25ac49f8e810e6e394a4b5cfb127823b5249fcf872782097437a88eb1c65) (q (ReplayFast.packedGroup 6 0xd6c0f38f6080b30fac2fc8626809b079c0344015802a01a41a48343069a0cec0f38abf009a399473b805906ee3c3c10e806904aa11f432585bf06923a1438893c1163e398202cc33b069201a40f38343069a013473b864b074a39b41c9815302aa2044059404d809a2afc03481e70c96006c2df85b1001a391c1698059074a0a1471f84df036212d4196851c85a700347238e390c96006c2df85b106920cec14484e11cae12dc12f851c80b301a41bb8abf03ce0872026c06902ae05541dd819d0079005600a897500d2192c00d85bf0b620d240ab815102a60cec0aa81e7157e016414484e100990166006828500b10136196851d017e0b4c0268a76850b05540a980b308fa02c41158abf00d2079c325801b0b620d242e1833b04a20a1456d8e471c72084c4238895191611942338e3f0952144c08e86650b7a0694217405982aa054c05880b30d6e2afc03481e706ba216402c451d82ae054c5fe804d15890cb6325815702a2054c0aa80c3065a01346784059957e01a40f3835d00360d241a1834d067616f412b88f11046016400b81e51f820ddc0af81790a3925d62de8e70902311f4980405180d20d7499685fd0349005602880148a6712ec7934015802a01a412a847d06ee192c6b28e4b03ce2afc2528e471c72394c6a48e57043b016447841b18c96006c2df85b106fa12d426f81b0802b05440aa8811002a006458540598d0e01a41ae85c30b724eec9ae83f880a301a4001864b0b7e0d240a98343069a0cec0aa821d095201445898abf03ce12947328e770e2e12dc74280b1045623c47ca882280a301a4299815702a2054c02c8a7f00a22f5202cc15702a201640268aa0843b0874034815302aa16f40598373002e1ca21f1c1e709bd0876034834902a60d0c1a6833b02aa079c73b940d016506c60ab815102a62a940268bd880d325d40a88153009626243fe83e3036201a41b0821d0b9d01a64ba80690b8616e44c5c5f907f926260c9897580d2170c2dc83f4927705ec493c1c525a2331a42ec35b16e501a6034939b10b9016e02d8a729243055c0a9815511a62bbc02b8a6e90bb217479e491d86c61cf242ec85d0022003c55f8e2b1cca192c56d8e6104b60d5c78d8f5490bb01a49cd885c91ef4b34114485d86ae34545b9472990ba1ca2469c15302aa2be40ab8155167e014c53d485d82ae05440a9885d17aa014c550485d82ae05440a9805b00ae29fa421c049195d1fe65868a7100aa2baa394c15702a2054c6128bcd00aa2a5a38fc15702a62b5465b8053181118760218ab485b7054c0aa8aef00aa2cfa0d9c043100d01a655f806883631c7c2d8815102a616e442e853e80d3192c0d888f106860cec166819305b63d5411581b300d200440068f571d3238ec15d8adb05223bba0d9c61d1cbe39a474488d305760854715884315b620bc41a8e608363064c78e41478c322cda034c0171f1e187475182bb0c961c7c6be85130b62051c2e187bd1066211c48e81ab035a4e547b382150e5206c40d981c1039a23dc03487f91f0e134421548f5a58a4e52469c2bb0c9635f464b800f1066211c68881ad272a4b1473048599e2623c20c9c15102a6012c0c981088c97006c42c8f5502a2054c3fe804b1da2041c08482b50a26192c55f8ec690b3006c76647fd82a2054c3fe48298a7219923fec5390ff9208e34386ec9023055c0a88155153e0074538480785b21eaa3ddc7bb02d519960a8815310b1006e403801702c6199438f801b02a2055406b82191e39201e332880182a2054c3fec04b02111fe60ab815119c630dc0328ac88f9f144c2a4477b951a2acc02d8ad680d3055c0a88153127620a40348ca500a62fca034c06500d23112332cabf0cc91ac64ca88348ccb006c0c98f1c8a67054c0aa846386e602ca0c9c5390a7a23c2035c53308c5006e0c9801b100e0834035804b1eb90b6e023806a8327064c00d815102a60554493419382a2054c00d810902aa08341a480d70676036426a828705b611b438f8343059a011c1b1834d032605d499a81e4832705440a9801b0212055c0aa88070cca08341a480d70676036426a8287032600dc254804b0b62170c023842b1686208c0aa81510036036410682db08da0d8c38f834306760b349ae88070cca0d2406b84d5050e064c2e185bf069a173c2fd86790bd6049438841938b7e055c2e1815503260efa332c1e700350b6e1a1833b0e3e1f3c23c41e782a6055424a80b280df0fac1bb401b8d62006c47a87f91abe3bfc743835d0cca391c12b8eab0ef6079c6be806e83cf1fe400d820d1d0e0d7435888f51abe3bfc33282571d56391c0aa815301660e4c1b981e702be005c9cd88f083cf0d241a1834d067605ec0e28e7702d6003404682da80df0d241a1835d1f3e0d641a6833b06ee079c0bd8e77011a07140b58801103e1ff43f3806e900301cc99c816a8ffb05440a983ff080201b47b98f9b02d6012c2bf83eb1b2a206c0838fa51f2e144c48c82b51f5d079e1ed815f0bde06bc0f386231f4a216c7cb477b9d56391c77f837d0b7e0d240ab85c3069a3e4c69183c5033e05fc554808d1ce919960ab815102aa035c06c803504a212a40ce89e48c97054c0aa822b10222c1a321c5490f7a144c42393a10e3d12b6408846683cf1a1c2e1834d26ba3c4c33c401b8d620df4469820d11e2) (ReplayFast.packedGroup 6 0x45e4269923894ef134426a916694e7125c6d24a71823a376c0484a6f9e1610a4a12411b84120a8c03440998236014c04c4a63841206e42f28180942f1dfc2fd8652905313fc1c48828941b05a40fc833503c9276e036806713b64cec4a249ed8b0610ba4f2c31f0f2527862468c7883670c3c0d94015802a15ea4cfc2b100d1265610485e7170926262f18c30876f0edc12a497988320f4a45ac4610ada22d24bac2b30a1e4cfa189c313028925c62af896f88a201aa4b5c455093d259e1028623127f2dbc0df47538a1e0acc388429b85361d4a490c5e910c21c5433f86c090fb151c3a9887d0a2d245e72287311ce5242e38b819f04024c6a479d41721dd23c6172831100d1234e0b1816104423df40d948cda5ae4be448d821508ce1a7439348bd999205e2308c65d1ace184446688d0897f05d40bb816102be0c5c25f48598cce280242ac9111bba04ac0374851891201aa414c44b07891c0e1ac87031c91208e22781829023112c035480189ae04723fed003072a40123fcc7cf200640141ca900a8f9f2df43dcc399073646fa3dac52f08f51dee24c82548e67103c0354729899601aa14cc4611e8e31da074c29901d11c7e2b786ad886e101a03dc56f086e01ea332c5070171192e24a851c8c8714ec3da9459122d18761b186890506135406f8b4f08f518662c1811c8b8b04746ed858300d5170e00493348b83160c2ab8489068601ac0958d508b7f04c406c4051a896135402881031e15149613088a109a60eb42c18ddb0a4a01aa2dcc04320dd16de411864f0ddd16c632e8e03118516be34482790451168634385fb26cd16761d98376876316241bb8449095900e61d880388a9313f426e436b872a0daa28ec51d08ed14b650685ce8a530b940344015802a50da28ec015283912fe00a93aa895b00545bc4499802a16ba232c015097d052e00a814a88c70054a184429802a3cb220bc015155d104600a945087c70054a1143d9802a3e421cfc01507b10c9e00a832686f300541cf4353802a1ee21a6c01518c10d2600a852886870054208433b802a298a196c015082d0b6e00a8498859f00545d242cb802a33e2142c015199909ee00a8b54846300545e1421f802a2ce210ec01506f1079e00a86ac8367005459141b1802a2ee20d2c0151675064e00a8baa804300540104157802a1cca0aac0150b89054e00a852c82a300542e04147802a168209cc015059d04ae00a85b681230054118406b802a1672034c01506a5016e1f58c7880af1064488405184f650fa026c04915d1009e0af83770c4617ba00dc0491b0d005e023813925b5005600a801b1afa012c03481e711e6001c44b815502a602cc00b837308fa192c2d885c31ee6322c2328f5d095222f41c5401b804e192c00d8971009a05440a9805102563dca028c5b9002e170c02683f9004e25e44b5893f05961a440348d7d002a0d641be835d156a24542d885c30852354c7bf81cd1d4501360a8815319ea01a400b83eb0ffa009c6be801506b21ef44198975009a009c325801b896a006a026cd7d26ea3e5a013c0270a2624fa00dcd7d002a1f3c49f40179afa00540358147002e4bfc74f4017802e013473a8e71028e39b432584b51afa00543e78800802f051c0358069003616fc2d8815702a2054c1a185c3069a005c02587fd2736200426f8513004e015c0d781bf12220ffc218805b012201446238bd900aa2a92028c64b0c3212d406080508123055c0a8815302aa1fe202dc06906ee0e4c0ab815500b6064c0488a7c8327192c30c84b5018601460288fa511263c82048c15302aa2bf402a8b9880b70d646be80150c9602fc00388770701015e0138d7d002a192c394805b00ce267c02b401780d2006c2df85b10b86005c21587290122019c1f1805b8c961ca402d80bf02ae054c3bd41479afa00540a8815306fa009c289810b056a20040a3819306b639c455a837d004e144c40080170e5200541ad8d7d0c96019402d80bf017a190c42a419380d2064c0f38e748327051c03481e70325016e0ab815511a6016c490419386fa009c289880102a2054c08582b502aa01a40ab81f3002a23cc723808d036618740e081c51dfe05d40bd89ed0051051e1be80270a262004751806b808e05440a9810900d635f43258513004e01347b984b50509015e469805705b502460a9871f1216015c02a8be880d7011c0a88153020e011c9cd893f0a26210c19d85b10f2a0d0c166864b004e011c6a983ff003616c441485bf02ae054468f84df1afa00541a6833b01020784a248146804f35f400a806b004e06c4003806b004e225c034815302aa079c2568f60804f12a4034864b02a60554048804b002e0e3c01380bf1ce2118c39440278122012c00b815702a2054c0aa802715d629c458080531ce1009e254838f07260244025815500d2055c0f980150c96030c0c989390f5e1f440138e42832716c42e1804700960474217838f002e0694738815500d2055c0f9801b0692054c2e185b90676064c579892105120fe41b98ae5043d064e0aa805500a625bc428409182aa01a40ab81f3095216fc7148091071d01ae0358abf032501ae10e801502a2054c03580471a2a04ac2a48f7280d701344798d1b02a60554059847d00d63dca169c4d11b5d0a1600a8548843b013455f896680d7005403541b180d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c998892f126220f45ae8755052a0ca469c8b611a52030407340c585e601a417d86310c0603146e68dd11b9e34dc2a385710e364cc416e830b0ea90316179806905f6004c318860305c60a4c0628437087a1fac6d4807900150a4e1498df91bee37ec5d7879d0ae205345a24293861a37fc7028bb51ada35042b6879d029a0a4c0608a68861b15dc0a19331029a0cac4978bb1176620f438d875485c715142a88dfc85af2d845af86a716d1067e0cf8f9d05090606104937b0c4619ec2fa853f1086012c1ea8add02f2067c3f58036805f10f401741438aee1852062c43d08822b4a02acb9d087a2e4a017c36707c100b609485cd005a1b04186402d9cb6128c15882090cf6058c9bd850706be0d746cc87150286396c34a812900d602c4017802d030500be31185f50c060ac41a2802f05ce0602017c20900d200bc1888180805f0bec3c5856b0d8a17342fa86310c062c9c14f85890b061bc4187827f033e00bc02a8a2f129e278c4d78a271406019416b405580aa263c4cd89a1133226944c882dd0a8a031202ac43d0aa60b8c02a8119149a29b4276861485c725844a3895712ca0b8c06243458b9a14b44c9834500aa252a0a1c2f30ac601a403580ab02861fac01b8fa3033d050e00484270286077404443459326046450e430d90f202d2159c2050c424dea0c0c009283104be3c087850e2a0d1c33d412982520584104937b0c42058a094c18105e20ab473d86b70d6a0acc43c87170b6614042858dc30c3e18840af84e90d8a1c642e6835f0b960d84104867b00d218c43bf8f0505f60c5c5678281063219640cf8887005e018c094812f14a215e44dd412f8b3216541a28577136504a6004830d0cca04bc51f89b1149204a44c046658012284c4d68a21025225ea097c54b06ba10f41b3861514a226ec4c380bf1d9604ba30ac79b16890c36512897d135e28cc094c0bf061a1f0c09444b188362f42074c4f501d10d066078e9a85ef1e6c5a042b3855a1ad438742998a1e0acc38a41818532060434382f706820d1c25887170b6618543b644b183020a643ac8f130ce90bde0c082991e2619ea0c0c2991cf6060433f887909620cfc17b86650e2d1a9e3cd8577087a2d12258c8791cf61da42b0856901710ae615c8307096106060c086a70c2b18542e746a7a6f60d043b341819cf60a64383818114c608140ae429985321c5438785b30d4e173c30a937b0cea0d042fd877885330d1c15682b126f618840ae4297887a0d9c14c41cb8f360c040e58296962b152c44247798ed21dac3538914861b0c343bc4b138d2209dc584822489bf16b42dd84de961f0fc41f7806a961b0f940354af98d024f6239fc6810bee1cfa2e0c88109b61a2449988a10b822be2585d4411613080c77e498b809614ac2d685a91162262c1e94493892650d2583c4091ab1168e127931b164a168c35f4b03872a3a6a580c6ed0dd60c549e3420385ca3e0c1018b008e03132c246806a8d471c0435141ef84822afa04cc1ef01312c06682806895fb14dc0924afb8d06192a480c5c90d7d119e2e384011afd10fe3a592f925ae17ec343877f087e1d0428982b51202119a1b7c39506de3312206c40d07a9121e1c7848707192be666a85251881155e2ab806a95ef1a443254af588fa11d2579c0eb01ad2bc69a982770482234a399c4210e652bbe14783b107192bae2af806a95d3158c2534ae78bf635a432c81ff27212b6e1208cb495af4cbc9a34ad597520334568c7f7120d2b3e3c6827f16d52b260bd84be8e5f003c008872f00963f4a562c241044e2afe10f82249573075c6494ab78a7211ea559c1d90fb22ac618d817890e3092c034484584be50ca39cc00105762112397c011001e002c1b08fd288671bd425d825f172d0b062008870857f10cc6fa8b52857b065c0af4223851a061c034421b867209cc0cf41e183c20b0418f850903a60afc03441e184460c7ca1e850903c21e549e387910b5609e48398fc327c61c5a0f0c2c1063e078411187390e5e07ec15e817704360572160c31f058250f47cc42c1863e14240e9806904760b040b88220858314240e9806904760582111c31f0a1207e40348285185a0084a1e822302e22dc20f0c2c100d20784284c2670a11221e2dd8886955f010404693450f5d2ab625480de869f01241a7423786ea0f2c1c642298d1608dc0f68279057a08a4478817895531344553c47b154b11dc551c11d1bb6160c2ab8cd500d50f6617283d89543160c224806a8f1f1e3c2c2858b08e92a7e28587108be317c49da85ec953b141c9fa4a9b866a0d040ef461387ba06dc3094a99808a4f3254bcd0f1aae2a561d283b09527335412a47c5838e4dca10dc21904361f12103c207013d2a4612e8dac951f093c98d867f121a1b02546c0f301a202ca11ac6f51db608d42f0432f871a04741d184d900d507ce157819e827f0ddc12a8449093102761b980eb03e60cbc22a80a309321364075943b006e04fc04e84989517081c0514a8985da058a543c38f2876036407783c6950b02044118088863b324c13e831d01ad00ee075803b006a11641de4a838736146a189c1090626043253fc669081e29fa540c74b0d4129fe32a89e50ca129f623e8da494f30404a1d451b84ba29e21b7c4a90a360dba28ac8750fca0e0c28a836c94f70ffc2bf4a7794ee) (ReplayFast.packedGroup 6 0x24962548b52906b20d46728d2c923f24ac606811c847b08f46f449179dfa516477846b184ba0aec358491180960cea485c48b007523c654d8168916b012c29e810e865b012c19644df871a137a451c2a911e1218602380888143115405047a38bea1e8a41ec00f25e11eee02281c50f7520360db889e90131bd440643b1871a0ec41c748078ebe18a23fecdc707ae0fb403547eb84ba2ca23e6c5ff189103ee0bf80fa8f3705dc0bc817b03821e6a3e1c41b00d500ae403802a8f730e8c9c047ad855e313a3cdcd8318a60cf23cbcac318fe0e320ffc1ff0ced1e2e62d93948ef302b4123934104a91dde9f985ea85c31d5c17090e88eaf07140e6919c8a431484035475587ba01046c5474f86be1a0448a45078d7a1b04283934c8e771bd45bb8ba88e6b162458844b185761d3425845a5844e087c2d2470b80c6276a383c55b122d032e0a780ca8dbb0d6498546d9893a320236bc35b271914a6008852880ab011402a446786b2119a111c2a304451ae60068aae8d6b0e8c54946ad8562242a354c7b90ff9005e2d680168d4f17d4a1645538bee154a34ec357202d0d461a8816285cb16b4172466b86b22bfa10dc337043519969698c82805b179401646518cfe4eda317c0451aa91856127821e80af012402b45998bf631d20d9c2a303651656212838c8b27156455045798a0a25c22b6c59327b515562fe87348aa71a049d8403188b200c49f04551902a1f046aa454b997205d21a8c15f18f20ddc1a8862f0c5a17d44ca452986ae1d3a278c4590141139e00e80c888c716242c5865888c316242c58650877b113432c42ff8efe2daa172c5bb09be0a0426e42e1838e443a156c0a901ad0a6e0e390ea8513131c03542198ade086211cc41f0afd086635685451a25054e0a98d8c81d3419482280e920bd07f618f83110e8106462c593ae8237112455080910e7d008618880208233097c59e40998b6616ec1fa4083840a19ea011caf90046056459240238eb217dc9b7862908a632f41b0835d004631441fa402381064dbc65e836302360c842c985f70eb218a427386810d76114c1af81fd06ba2be415686030d2a1c64172873b00d219cc335820904160ef49ed870700d603d42a081190046266c4cb898d1342264c23084f105c20a6a011c555143a28ec4eb89cd12c210ec01180988233273c52689570232266208dc5f70eb21a043a081030e7d020e34087590d764dbc2fb862908a632f41af836303fa2be415681910106046c3a387410b0a0c6c36e8797051219ac11c411b85ca0c3c10c84630236517a0c8c45301be036428781910a961cfa0c8c2ad06361b744c4934d0322199c3cb41fd8a0204bc39f86db0d7104be2ac858100d5020e57c86810eb21aec156936f0bee18a465e808305fe04ba041c08308a60d841ae8b468107002439f8dc509ce0b9418a8089010607f403442ff86c60d7c27185011bc61b6c39f412fa6de17dc3ac862908a61a0435d812f05fe4fb4333870b2762156403542ff8eb21a0435d8af9055a154434087590d764dbc2fb862908a632f41af835d077a0bfc2944551a6de17dc3ac862908a61a04104824d0cf601a43c3854d82a21d021dec50b077914a63ac86810d7625d465e87590eae02ca097d36f0bee1d6431484530d021aec57c82ad025e19cc29a8528825f16ac09786f10e2914a639f8dc50f1214a208cc053023104be2d5812e8a971564296c53500d5064629a82ad0b561cfc6e2831b0f0208641ec934d050e19cc0c885ee89f706dc63344ed86b210043d644b198da0852220cd71269d109e297806a84df501c13c8b08847f09fc1378068847308e411f8068868b091424b80b4865717fc29b83d08653279c4ac845526750c361f5806f0a0a31e2185c3eb1222361c14a42fb95320734a23882c85c719741c98ac3138e0cf216ec045039a4de216bc7e5112a3832160c55d0cba4c7215cc5c917a219649fe8eb11c150a6612581be852f1a2423d429598f20ddc22584988527073416041b9835e382a0d2c3a715dd067e12780b683030e64404414d8b5a17f42584143833a0eec01341298a72012c36383d30b921054204847908f60c4c27e856300d503a602284fb25563552073c0fb25561f12062c4150812126409f81a518f103061b18689122901560e68d551be630ea017c54b005d00b60b1802d041219ec9bd82b10182015427481b90f9a1c52060c2b113121f34430405584124dec016867b0252015406086a912290306360867f053202d202ac20926f6188c016867b0c62180c158812910f21c3c38b8e5b0d8a16cc2d5850106ea245434386890dae1b640c0819f002602e4179806905f6031402a85430a9a152c6ec405581ce0a4c02a80c1052a247c492938b16ba1ddc99880e90e3615dc5db40c181822d945b38b5f08c251a416b40c1829a050c2cc843d266234bc6938d311262118406088a282871e6c0a18b450ae2350a02ac297266224c45ae8055029a03a430a843d1a6501565dd8055177e2e4c230946902850a5e2b885771c110a4e1498e1d17923724708814d052d0a4e3ce829316d2351c6a28d351a56053421e80c111690a4e14a869d124a2d740748bbd17822e5423083672435039e0738d3f173e0a4c6f240e781ce34f46ea8b9d1ac60ae407440e781ce34ec5cd829381d224a414a40e78ae2)) (q (ReplayFast.packedGroup 6 0x1d8435d40958fea241436a876f06ae115c500920d15965004909403586ae016c847801300fa25c4269915b09a2484422180e1092e0d1401191c124263214449401380fa016c1ab897109a6456c268921108860e241c984a9241e004c80a8cf707564824a1786f515aa2ea451b807711f6038445c85e102f600d404a806300da4cec4f5409586ae25c47a7910680270d5c02d807d12e2134c8ad84d12422110c2548013003f0d5c907839324220ea422c9209285e1bd45d4807712ba23ec00f930480270d5c02d908f002601f44b884d322b613449088443071200bc25483c7123a0ca404a840c88870d5c4b8825104c6097c8cc8b0b2381103602d835712e201f448e8389081a023453a9106881b016c1ab921300fa25c42689211128a24ac42c834f92c61dc49064329814e060c47783471ac102561ab92132422048c6df80cd10b21fd490689051595016e03e802f06b60d6402d832907e20fbc097806b0ad6135c2c4858b0b1a26bc26590ab088649b41c683a5074e3084933942f20521bd451b8a5514ce26dc2068a43069e150c4f58517259222ac4ae888d012a019c20244439e1e0d6c03e802f06520fbc1f8806b0996016c26c917109ae0d644d783a5074e308481483c910c601f4017832907de0fc403584cb06b6016c1d2926709ae0d644d7812f0b12162c39f927109b245c41d390290792103437c8c210d2a3dd47b8856b06ae187c30d846124d61dc451e8a59148e29842a184390e261202206c35b14aa299c38d877114ca49ac30f8a0087930d6c93383930de630c49a682b102ee46b413188ea865331e4252807d06ee0e841f183a50652201402d859b093201f4301835706b60d642b584d70b1626bc26590ab2052499c93686f514aa299c51b8a2b0a8a10dc1a783e113d621fc964888912ba0234202434f86b6070414f863924d50ca62c4829485ab0d6c8559029011a449a02dc5f900b60fac58383e307a20e24037407d86ae0d6c1ac807d23f248bc0d0c04b061503de2c0858907a10356024840c80fb01f406a802f01ee26442c4898a81ef01f42fc86c681ab17e401783eb01aa14841e8858913c201aa06ac3eb0b6a31e423589b1027201ba03ec35706b247dc03e83ef18f202f61ac8357092a47da03ec07d01c20d5c1ac91f7005e12a424a8af70c96367c63c89a104aa4744341923b07e248e409c923700d6162c267916704be032403b87f50dea2414918938310b248d203ec35706b247dc017807d092a2c3c63c409387de0ed41bb407d86ae0d648fb835b095213342c085890b1626bc2679167092a0d64a1291d104be0d64a1291d106ae47dc6cf8125247602d491b822b0426210447e8acb175248d442c923080ef032456886d2805f13fc27e825509fa13a41ab835b09861304263921d240e0cb490c802f00ee14f490f93df0ee2291c4dc810301ee282c4d182d50a9e120c407809280ef00bc1ad8357098613042649207065a48642fc84c7243a140c27f85ab13620d3c1ff807706b60d5c8849207065a45740028f7701aa05e48cd82e104c62fba03bc35706b6481c02583d722120ffc002844300e224f43f18e1700fa20b44d389a903422a62017c35b06ae130c2609207065a48642fc850309fe00bc4d8834f2212110c03b894900fa07344ef4077898613041ab835b240e17e4264832d005e45741a79109009613fc28185ab1362110c194812707fe48647a18f47098e487427e850109d20d6405e87190aa6486c1e4851f00ee22a4521887b0dea0e72194c35706b6481c1eb834f221248640e6832880ef150c03b444386ae0d6c848808b011a00dc6f343c986b60d5c903834f221200142218445039a37844738072817b0d6c1ab92191e863d1c90e850309fa13a4254921f27be1dc45238a59130a150c05e85191596229447f87bf16fe110c31d402f86b60d5c26184c10992481c196921922ba3d0c7a384c7243a13f427f84e90c06131420c83c92212049c29e921f27be1dc45188a47143e10f458a802e898b5114261c35706b20d6c8fc84c3240613148ac8cd70bf213f428084ff0952369402586c70a7248145379435237e480412f89bb051624ac58f91fb0dea2ea45338a55120e1c844248f6693770d5c1ac89fb13ee1bd434b91fb13fa187c2f549b38d0624524d8c5f91ad526be93784cb247126b66658559069d26966508ced0e0520de9a78401106d2686344864a933f08942e682211d6e002a41ac7c11069266e1d38f0e933341ac7e7817f21251b8e3718c0a855702dc15580b2932f00440078fc8932711fc29449878bce500a472c15f16e2260242bc01107ba2392295c0e510ae261a290c52b0a4126461f683e700d5263e5e889e50f26195419c8eb885230aec148498d84c63ea472c86d4931301ac1fe858107a12396472834a8eab00443aa498782fe177a155c2ab1e3125be1c6811d09b225ba4c0c169037e081432a47c5838e4ab43e2497d830e062403442a793ba0a9c54f838e8f4331c47008c428f3b1e843ce879f1c3d037627e80dc8ebb1a043ae86bc92f708044cf49759f8e33b4645473982be05840d7822b0e7125c61ad920692cb1dc42d849618e963b9a4abc0eb1251253e0bd890a929730cc9c98ba8928f29c437449318f822124109822b2696328a497c03f25d124a605a80b119aa2ba201dc4c50075) (q (ReplayFast.packedGroup 6 0xbc25484c109a6132c268807d08b2007c03542119bbe01aa0fbc19114b628642eb89c8832306444df85d3138d06462ec85d51429007e2078357071a377c1d5921122b6110c00f407d8d1a10346cf80770982132c03584d109a601541ab915b06ae01549088077005e12a4221807d0756007e00f901480fb015403b802f00260e342268cfd194e01f208cc3a102320dd20a7c9d113a617544de407d86ae4824906920f242201fc905405580ee00bc00985ff065a015403e868d0996134429b82eb03223642093c79f06b60d641d384f106e6049c0fb8a4112b6294c51a89b509e6053c2a1843b00ce22dc4468404824f0d6c9479135217240dc046812683ef07dc108865d0dea4a5a108d29b0dea4a3203ec07700aa01f4583821100d616242bf421180ee01f427f84fd046e4d0a0ffc4d7051107de94c929d0cba4a420dac3a50eed01f603e857e836327ac0ff8a5a80fb0d6c0178357243601dc196801300aa1624204838900d61404263921d0eee01f2093c9530d361a5c4a18dc312bd01f61ad83572432485c63f807f2429015603b835b005e004c1ab807d0d1a1a1c3478127243a470c1ab835b212217fc4d69109065a486490b81b70c5e20b495493d5233629ec1ab835b242e06dc317882d0fc6073402a8775242a02342f98de6824f149c2da85ff07d208741e8407d8bfe0d542e7407780ee11640934077824e1a3403b802f00260d5c1ac81b105d601f20d8c53b024d04be1aa800a824f0d641ad922f0bfe0d5c8fc8355024e16a42d985b507d2149c26e8a0707a23c4c218412786b20d6c917853d06b20d6c1ab91f9245e004c03b802f05d61a1c093858919c206c2093c35906b615fc9174095876a01aa03bc58b00ee02542a48cdd06b20d6c1ab825523f102561ac891106ae01f66cf91f680f7016c246832b10220dda03bd3bb06ae0d6c1ac922f23ee12541ac835b1b4a48ba017ca73005e01f41ad835712e20d64917858b0d020d542e7872d00ee0b6c08c809480ef2c846d186db12ee0e94787402f94e60d5c1ad8359005e01dc1968d6f23f101de1ab8d6f12e100be017835906b648bc1ab87cd23f100be1ab802f00fa4c9c4b8402f80260d5c1ad802f0b5216b42c48077240e17fc4c44077805e1a5438c8077056a244c1ed87cd0b1216042b585ad00260d6c934926b00f6355c933407b800a0d6c2e8865d0cea298451a8a530c7206b444f882b036a236443e860c80ef00bc26c85890b02135c340871900260d6c1ac87490bfe49a47b88f7524d626bc8b8838d1aae0e9c5619267205219741e48a3514a6296c37c807b14520d6c8b8926b24d22a5c1c692670f2e0f241b9865d0d7e296c5308a350d9218e44fc833104924ae44f4402f805e01dc04a811900d604bc3ad41198892356204acc7905b60e841bb407786ae0d541ad8077240d00be017807d86aa01de2ff821080b70fa4586402f86b649ac01791ad056a0d6c0e381a70786090c8f0402f9f0612fc0c4897d049a0c9a009c02f00fa004c025805b0bf2012c1a483d480b717e41f683e7025e105a01ad1cf0ee24722009c05b00fa00bc301835706aa0d644b884cb09a248440098127012a483c08c9213088a01ac2a08077241200d447c891519fa48349ef86170ee228c450f8985087a0f843a9888314ce21ec37b839c80ef12a403e805b06ae25c4269915b09a248440938095241e1bd4221807682330d5c48e8970812b01f41ab805b12e2134426584d3012a1d3c01189350aa502561ab805b12e2049c03e84d12422134c8ad84a903ee0d5c02d89710d0601f4268921109a6456c25491c1012a123c3b0811883ef15ec122825100ee1bcc0fb412780b60d5c03e897109a24844269915b09520ca40938683091e1d8408c86c1048a4702093c3290a82004c02d835700fa25c426892110c060d541ac812724122474909803511f2245467e920d27be185c3b88a31143e10f427c83e126fa0e7201ac05b06ae484c907801300fa25c4268921109a6456c26586912382097c1a289dd19f60cdc158879327a600d21a2c35700b601f44b884d322b6134490886912382097c2369213002612a4989920d27be1dc49c18a67148e241c34d8c6a824f0d5c02d920f06521504009807d12e2134490884d322b600bc1ad84a90ba21bd43868a1909f2130c1a28595220e1314348846d08e247045218a5504be2b54241812718222262262c35700b6004c03e8595220e25c426892110dea286427c83290a82134c8ad8f3b1e7e180c25487a9088628ac56a843d024e22141f044c38652016c1ab897108b31a34206c5231b550ca6009805b06ae01f44b884d12422134c8ad84cb005e12a40358329241e1034904870d0dea2864222838d068611342278443220e296c4ae8ad513f6175c03289c913d6190c456444580b60d5c03e897109a2004c206920909960d142fa8a7e868b016c1ab9213241e01f44b884d1242200bc90693df0ee20d12206c67119f90d162e886f50e1a299a194c35700b625c424b835700b625c40708023068a025602d83572426470404a835700b625c4017807d099601ac268921107fe0d0c2079107241a0bee15d82fa812b01f4009838c806b48343b889fe8027016c1ab807d12e2134490884d322b6132c01784a90712110c009803506ae25c4341807701921bcc04a806b091e) (ReplayFast.packedGroup 6 0xcc60d9801316e2057c0df82050bdd0cae535863314710ca692f92530e9a496a16dc5c90c95029631980a4859f0b3c26584c100b610241c4870106e90b3e6ac84cb0982016c3808c788513071c4794249840230d2122cd5907a6081e1f18c78836716f401b40e381c606dc84640e386b20d5c90280e30c620d6c8fc868923fa05ec00281ab105a23240c6818723f619dc32e85dd140a274437981b31601038e1ab835906b647e415a82bb0b5e46fa064c40908a20e32052c63713dd01fe20c812880ab298431b8a3c806f00dc7a78054806f01540bd8357095201fc66b84c109a613448ad9211006e0384157933f0886032498a881d1f52062c8cc4037840e2a2c02a807f19ae132c260820700d60d5c268921109a6456c847801307ee441c0179213048a0e2422180a50ee6038c01b901481c715041ab8f3b1e7e0d6c0468939129a2524071843d116612449cb848312a5029603f835700aa335c268921109a6456c8479107002605ec00184a9131a1b548cc89050faa062c0c68189202a48240528977011a256c4ae85d300510916103807f06ae015466b84d12422423c883802f2426004c905824527be48349f882890ee22984046865d202a33dc904424580fe081c12284a9002600bc03f805519ae132c268835709a6456c124876f2422441c4c384430cae3ddc5a189ab0e1627d2124ccd706ae48440bd898d23320e344c38443117a27940b889fe840f01fc1ab805519ae134490884d322b6423c00983f7220e00bc909920b1e763cfc21a8249202a081c0468939129a038c1ef82890c62103c4a882ab0ee615f44b18dbf12790aae1ac840285130d5c908802f24264f7c1a7424999ae0eac122844f1f1509161c68cd680ff015424a805500fe132c26984c11aba09541d28829074201ac63c82358ace0aaa03fc24500aa05ec017801306b248e412482891bda48c415482cf246e01fc1c98033046e08d43308d0a859f1a0c28e42a986b2004c919802f24761d2c3a692370d064e9a144c24906b2427488b8013246600bc91d80552046081c046828912be1d3457d923685130154017801315f6363c3b2423786b248dc91c83bb285e08da124c49500a909164d08054846f04fc918407f86b248c491c801324660d5c8fb802f2476329c03f923683631d3409fc6f514c902e61ab897106b20d6c54b922e80ab0d6c1ab897106b248bc02a8d5706ae25c41ac835b245e2a5402ac35712e204fc252835b24ce01540098359245e02e44c3807d027e0d5c4b883a720520e841c484ff24de00bc1aa81b1065e01ac8b88461079224044138b2083630d5c4b885a918f215944c78b211b46111a03ec35b24de004c934802f00fa49c209fc35b06ae25c402a926f24ce004c934802f24e249b4653874d0dea29943b285611b1d02e61ad805524de499c1ab8971002649a40179271017249b4653807f8e9a1bd453287650ac201fa05cc3571e1e25c203ed26b27be19743b88a6080ab01541ab89711e1e0d5c4b8835b06b248bc26b802f07420b6c5478c7880ab004c017835906b648bc26b84c71e9a0154934927124da1d3493380b924d61e5c32e8a5b14ba1d943b385b505e201f44f840b980260d5c4b88ec506b20d6c917835712e2377c0ff84c71e9a004c934802f24e249b43a680b914b629942b2876714560bd430489d281730d641ad922f06ae25c46ef81ff002600bc26b84c71e9a0154934927124da1d349338f751ee21bec03e80b9071212642a08d8f06ae0d6c52e8a45147227cc32f815913aa120c3049397145a22cc167856f14ad02e61ac835b245e0d5c4b88ddf036901fe2b2837480fb0d641ad922f03fe004c934802f24e21d34115869b00fa01fc2e98a5d0ac2290203fca1b0ac2284203ec35906b648bc0ff84db09ae0d5c4b883a72682126405c8569148901561ad926924e249b43a6926706ae25c41ac922f068e0cfc154876713e6299434d8a450cfa297432e926b1bbe1262017c01f00aa004c03b807d03620d5c4b8807f1bbe00bc052d37b178e08240ba402f86ae015400f897100fe17ec03b8461027e01dc03f807d275a06c41ab8055003e25c46ef835b24ce00bc9368d69117a0e349378ca703a60e9c37a80a505aa257209fc389027d01fe00f805500ee0d5c4b8807f074235446ac407f80ee01fc26b835b00aa007c93581b124ce01f41ab8971002649a424c83b118f20e4c85583db036e2b2430841b180ee0d5c02a801f152e25c203ec055003e0d5c4b8807703620e9403e81b5843a0e320d8c35b00aa007c0da926f00ee06c42fd807d235a0d5c4b88013005e49b4933821d17a233ac2c591e1095a0e4c1d3851b205106d611b81b180fa06c403fc35700aa007c4b88077005e004c03f81b5074a33ec1a382b10cf217ba03fc35b00aa007c937926b002649a4017926d24ce329c33a807e83630d6c02a801f24d6007c1ad805506ae25c403b81b100aa007c1ad80770486135c03e91ad06ae25c400992690cba12b41c983a7160a40a2121c35b038e46b203ec01f06b6015403e91ac846f0d54789407d80ee01f426d835700aa007c4b883a11aa2137a0d8ca9724cd01f61ab8055003e25c403b8ddf00fa2a5c1ad8055003e49ac937801324d200bc9369267194e197437a81b080fb0d6c02a801f00ee0d5c4b88ddf038e49aa00fc05500ee)))) (q (q (ReplayFast.packedGroup 6 0x12a4009802f036648448ad920b242605d422181f70cae115c10b8123019a1fc49c4882f10824e548e082d11bd60ad40d581b7211d085e043820b014e33dc33e41f79b7e218209fc05d06ae0d6c09f92190a720d5c02e8359027e47fc02981f7221e01244bc41f780ba04fc1ab805306b648640e0875702ea06cc78591c903ee0aec9cd922c83ef0d5c1ad921906b247fc0ba81b31e1647241c7839302f209440bd8003042e21043e88f69203600a40469094827f014c1ab835b06b20cb42fe805f8d8e47e202ec05d00be09ec0298c7903421294029939b06b60d6409f8495248504fe24a813f08fa0d6c1ac923f23a6491c3a684b1057608ac0b084a10eca28241248162827f014c42181c106b60d6424a84a1223248fc92182ab248e1d943a681f70942126c24a85fd00a604fc1bb83b30f8636e209fc13f0d1607b47d982790d6e06cc376413f86b60d6491e9243248a1c3409f42ab86aa4cf213dc05d04f501de03b8b5684f70d64029835b25aa4902103c49906e907de0e291a283e31234290806b01ee11ea030c35b092a48ba02fc05d00be018205ec5c90ca9017e1ac835b017901760da805d06b607c4935805300bd07c602e80c502390176029880500b901f643c81f680bb07040d9817500ba06d413d805306b6081c03e838903e246b4814817f138227144e181c50a8a1c7c2b7888b114e14620f8c01300a60cb40f883d2840f01f402983a1040d09ee1ad928d065a499a0f8c049055506d624a806080fb014c1bb4071806e0e3a033c2cf18f21224246838f07424f5c035406180a631e202fc11d08420a5202ecd9300a716f41ad835900ce48bc029833100c2343a029c0610b7a0d6c0338359245e0cc414785bd06b6019c814926700c20d64917805301420b5402f817b00ba196c95780030bbe1f5c014405f8b7a0d6c033807c80bb014c050806100ce16f416a8955066206d41b9895309d60e4c4ad835b215640a493391271eea3dc41ac922f07b60d5c002800302f600a402f87d30faa07c43ed877d11aa01742f0854f05be04741ff812b00e201cc4ac85730612146445788a910be227437e8480836b019c2de835b00c20d641c7922e80c316f41ad835900ce48bc19880530366018422984551af2165c933902905aa01f6093894080cf019c198807d028e0bc20d8c38f028f0d2422883730746109c23a407d80ce0cc403e811900c30cc403083a50369019e19885bd06b2019c2499237028e004c01781b3246648ec3a681b123a21a44a1287a906e61d940da8a1b1396114c52e85d728a648c20d8c5bd06b2051c017923b002648cc0d9833100ce124c91b8e7d0e9a0f6c15d821502be20fc0d7931e828f0cc4033823480fb12541984067866201f403386891bdd01f6198827b08d60952033c5bd06b248e40338101025d019e2de83590662509c91b852f00a6182c88b81b105e2051c6ce850b0772143491880670dea01f20d8c5bd06b2459c198852f1b4e06c40a342f19b4e0cc203ec07d149501b68bc91730dea45da033c05312fe25a4033806d12720bc44b943318b7a0d5c1ad9207068a0d0c198438b9b5e484a1a2c5bd06890d0e224834907e90b8e1c791f680a73d3c02940bf8abe214203ec0bf136d014e2de835b00a60d64917835712e201f422481b5071d014e2de835b00fa0d64917842524d60d5c4b8844907b60e8c1d383a5068640a493383f10ace49a433a90ab0cba2674029817b024d014e32e839305c61844411805312b501f61ab85bd1e9e25c41ad8359245e355c1c58881073a16f41ad926706ae25c41ac922f00c2114c6ef807c873b16f47a7835b06b20474917438b8b7a0d6c1ab897106b248bc6ab838b08a2018408e438b86ae16f44b8835b06b248bc6ab838b09be01821a7cdc104690d262ac855f08e90cc62de8331068b004c1fb433186ae16f41ac811d23ed0cae31c863714c1019e4b4806712fd0bc622a8f5e85570d6c94a90bb227240e48dd81b702fe249a154c90d0ed608de1788162846b125423a41b18a1a03620a7c415071e15e423a414d94ce27ac31a8a5a82930cac52e4139835e02960d9815e80c306d413d84ff07b606cc002835b06b2000c052814900b6163409c909f1c9e053446e88df0fba1f04030414d86b20d6c009923f247a162c5d0814d248104e60a481b507d204e432585c9116105260da84ff014a0f141ad8359245e26841ac837304f60d6c917802f00260aa42498d85046d02960da837309fe35741c480a50996134c11a806a814b06d41b98d5d09fe06cc017801306b6029426b81ff00b61594814926724e249a409389cb151e1d34936412782fe12fc8d640a5836a0e2427f81b3005e004c1ad81b100b60cb42c58675024e42e4949928b25224a340db877114c228f44ec92b50149049e198801303620cb433a81b509fe016c2c6858b0ad60e241f4896f04f60dcc6ae81b3005e0d243ce83451c9e053c24f81610ef2347c0938a65136e28dc52d8a551486260c53385470c6610e427a814905550d26486815e868b0dcc590804b073d0cc60d993a502c106c60da838906e600bc009835b07f20c94933927124d249bc2b28e2700fa263c2e481b1274e329a0d8c35b164206c493641b584aa12540da825500260cc40d9834506b20d6c91e81f726a2057a1a2c1b30d6e058205ec0bd245d) (ReplayFast.packedGroup 6 0xebc2c1855680fb0d5c2de802900ca01f4908407f95ca3c2ca20841107521ada03ec0030d120d5c2de835900522aa48fb406586ae16f41ac802923ee000c0fb8443042e4702017c005006206a441892d7105a23f495483570b7a0d6401491f7000612a401781b309a2134c909921122b6110c6a69395159646648e0920d02ea05dc348826704e6074c11e806880c3001401881a91056236441680610c1e196c032807186ae16f41ac802905c5019647e92a906ae16f41ac802923ee000c01884a903661344269921122b635348cc84430da61bcc0c88b1f241101861ab85bd06b200a48fb806524261d34030838e80cb0d5c2de8359005247dc001801f071d01861ab85bd0052483c0d98b2480a71ba49bf86f0805306d4001c5bd00a60d5c1ad8359245e25c40308377074e0e840c185bd06b60d5c4b88359245e014c03e8377074e40a41c9926700c2022c01880050006057c09381af005206a441787d280c316f41ad807106b248bc032801306ae25c4030811c80cf4da41a8406580e216f41ad835712e20d64917803100a60014934807d24ce0ddc1c983a7205201948d680e5260e206c935882f072204e40d4406580a60d5c2de897100fa019c1ad8359245e12fc9d6806524d501c62de835b06ae25c41ac922f00a6449c03f8597205201c46c9926680e316f41ad812702be12fc0d78927235901962de835b06b248bc1ab89710366343c9338071072605ec018926900ca359c468811d16fe4e8a03fc5bd06b60d64917835712e206cc147902900e20e4c0bd9127023a0ffc16a803100061f843ba40718b7a0d6c1ac8071245d01f62de80b880ef17e431640679c4e0dda02ecdb10d8d015e2fe83d108161f0a02ac45700dd00c603f8030806f17e4a15403180620154029835b06b248bc01b804900ae064a01bc03106b20d6c03b803680af00c41ad8359245e0124033805d00aa015c02c923f006e18c40e080530bfe0f3c0e391a302f202242c383190f2a0cac0a48a350c0a288a033c03106b20d6c9178055006e014c0e691190092019a02bc03106b60d649178055006e014c0e691190092015c033c3d3083a0a5202bc03106b60d64917805700ce17fc60f82f5046d019e018835906b648bc02a803700a6073488c80490325015e018835b06b248bc02a8037039a4464024830a8063015401b81c106b600c40ba806700fe01f402b80d480fb01fc01881c102ea0332033c1c1006205d402a803700a60d6c96a806700fa4fec06a407d80a6015496a81c1006205d401b835b00fa0354024824480fb1054048406780a6015496a805d006235e41ad806724ce0e9c3e5899b00f902462048389040d019e02a805d006235e401b835b00ca499c8148127138d01961ad92670cba49a2018c5bd006101862118060806306cc08e803108460154030c053052900c603381c102f206cc1c7811d1bb601541d18031006e18c41ad8060806300dc3188063165600c46678091025218d44b18065137104a602e895b00ca26d2071c1cd038e43b206ac6310511019e0298055036600dc318835b01aa4fec033828881ab015402992d5019901fe0da805480c327b411a912680bb0154029837700ba015401b863100a631e403083a5158601fc24a80cd848600da03fc055006e18c4029835b00ce015c144406180a6015463c8061006e01741ac812f0092073414d4077839a446202ec1c100ba05d2030c35900c2015202ec0370c620154029899506ed015601b863103820d5c1ac805d00aa01dc06681c70092465c0ba820900fe17e49f58d7b08b6021203fc209132a014c06a867b0bca2c7a03bc05500ba00dc31881c100a60d5c03b82e10092332c20c93fb0bf20e3404281b31586082c2f185f080ef015401b8631038205d40d98995071d017e02585390d8e0f4c95b807e80ab017401b805300aa18d431c8a3500be106407185390d8e4adc094405f806e015402e81c106ae0d6c1ac91f900ee071c90291970ee2480c344817503662ada02ac05d00a60d5c1ad835900aa172402f85c900ba014c66586c701c5015601b863103820d5c02a82e1019a05d40d98aa701c700dc1ab835b039a4422066c03706ae0d640e6910480ab0174029835706b60d64024805519960f5c29c91f880ab033402e80370c6207041ab835b06b217e42ff805523f247f40e3919702ea05e40d980e306361e42071c5ff0bf200dc029832b1462298451e86090c0a0f3c4ec8a6b1d9e11ca02ac0370c6210649fd93df00a9033602e803703820d5c1ad80cd0bf217fc07193fb09a206cc0ba81c72335038e01b81c106ae0d648fe81c7232e038c0ba40cd80ba014c1ab835b06b2332c02f405d806e07041ab805d0366033202ec357006e070402e80cd82ea033202ec357006e0174066c1c7233101761ab835b240e0d648fb838f154e00dc318899506ae0d648fb81c102f24bb41ad92070d121a343419211123e483c54f814d0dea0634904403783820d5c1aa835b06b2017409f91f7240e48340669107038a46640ba8179006e094408e838f084207dc8e082171082232479c82ab0dc609ea155c35706b247dc1ad8aa7240d09ee0bd835706b6481c2e486890d06194c908920f0cb6179c97a9208842f0d5c1ad9207272a0e2a0fbc691154d03361ab835923ee0d6c90380050b2a10941c88d9b04c2)) (q (ReplayFast.packedGroup 6 0x1cd20fdc1fb114515be0078c2e85630ac4490456b866e2b3a204c0450811051e2698147071d0c06090810a854b070496b878a828f134c0a392d4850f149434484d31bb609844f6842f00fe04d498480d9054a02ac143830f02150bde08f87a682fb09740c983450816104405f822f045a0c042bb817d05ed15a625d840c8ac30b641c8455f86be24522aec251057d10961ab84248ab70d8c0054559896612d48b245579fde3c4c7f645539b3e44d22a8c5fb0d0e1dfc79485188a9f098c0024547917e0dd22a2cf132205150e86e90e50816438a2a0d2350a4a45d2295d0230a4a3fda1dec5fb0efe0ef450b45238d1a170a290c4a92875147e3828651178a1baa28cc77f0d0e17ec2d087410ab61db2198c3311555073e20081cf06110dfe1bf88028a2f008c91b450f801a1b72281cc9907211406024934289f3010c27544f7895216fa27ac04b268513ce1cb851489e300341954425903e071c21283d489d7004419544e9836e12b226fc359046e4aa441a44dd92c218a226dc47f0839135e9a88a16899b3ccc2f044c9912e21dc0fbc1f727dd131e2c582ea898b41441ee913689870e4c77544b1838e00c2256c427198d127e1ab88328927097400243cf838e0f3a248c4bb0815103e222840e88ef0aec23b448f84be054a241c47d0839052634681488903031c9e5447986ae211a23bc15308e74b141f1446d8952102a22dc0c7046d115e128834488ab0aec1f1444d83820f8a223c25f07ad1116128819282d74aa495f877f0bf605b40b5825103823c146fa8658888723241ac443da57e0d6221dc1cf006110d63538c78811f023c11b442986ae4cda213c7c1046d109615a88f68847071c1f1400380061e8220ec0030d45106600193708057000c01544178006259220ac0030f7510460018808881f000c3cd440d80063e02205c0031885102600185508583000c160440580062312201c0030d710fb60018c7087c7000c95e43e180061b321efc0030b610f5e0018c9487ab000c55a43d380064bea1e8c00309ed0f3e0018b7a8793000c9df43bb800634421dcc0031e810ed60019310875f000c42d43ab8006360a1d4c00314bd031e00180c6867b000c19e4111800604421d3c00310250e960018698873f000c986439d80061eba1c8c0030f550e2e00187b28713000c3db4375800615721b9c00325750d6e00185c686b3000c461435780061ef2003c003000d0d560018c4c868b000c96c434380064b9a198c6f30d3d0cae0018b728613238431f430586ba2452178c35d26b90b8e13084d3081e0e3c57688c7078d0536269814c85bf09ec01142d584ba06ca168c25d017d0b3e70a801f0f8d0aae2528022853b0a149e441e182f21a2c0f08cd085370e643814295849e4c6c252829c851f12cc4d242898966317a13dc47d1e6900ce1278f0f00660722122c00310b61d341ed8cbb0d49090e33f824f094a4ee42d141ef8d1607bc56d423d80063eb211bc00310290276402809d1ab9085e13180be841705fc05f420790e6083c0fbcced1c9101e612880be8073067467b8e0f007201e4a1c41d389b62db4620850f0dd902fe0018824807b4ff46f680ad033a21ac1dd8143064a02fc22a803c836b4afc66141b380062cd20c9c0030f310646648806882ab0904097415380060c120a6c683154a1f220a5c6910293134c55288a0827f063467f413980062062097d441043e3bc2094c6891551049e00194048207000c56040e5800612cc62140d589521102066c3ff0a5502e600192dc812b0ee404a40a5839a000c45d4091889a00b2045c44915d501fe269847480fb0e641cd908c80e344a493a8401246101968f58291251101862c6814a8063000c98c402f8d6245ea014c68908f210a414b401f8b1e1b8a009c003261a243c19e4005a73e000e00981af014a000c1ab80290b7a00148e0835903ee47da002c3570b7a00a41ac91f7000600c4002801f182a06b4128882d1062238496b802f233205dc0d9811d1bb60e3c1ff8061241a19043b780651a2e4842032c3570b7a00a400180650ee2456c90988c702a501861ab85bd06b200a48fb802f233200c4002801f182a09440bb81b3023a0ffc0d6883125ae000c5c0910705561a24303921102460194984915a805f00c400283570b7a00a400f8c1506b247dc001825d04b648448ad8a770116390200fc3570b7a00a400182bb2426007c6d7401386ae16f4014802f2416004c0388005006206a441892d706ae00a42de802f2416004c03e825106b247dc001806123320244908868901161bb4378915b0a16096c03f91c08123001401881a910624b5c1ab80290b7a00bc905801300fa09441ac91f70006019412e915b23824c2478581031df901861c98005006206a4416883125ae0d5c01485bd005e482c009807d04a223241ac91f7023a05dc0bc806102f6193c5c18fc3241231042f0850b0dde484436486cb149d01f61ab85bd06b200a48fb8003042e07dc8e0406180060d5439e402f800a00c40d4883112364b5c41688e106ae16f40148061005e01f48ad83570b7a00a4045921100060d648fb8ddb023a02440aa8ae508ee11d490991c10d06144c15d8faf241d02461ff83570b7a0d6401491f7000600c4282815324262b8c90684910e65022e00183570b7a0d6401491f70b8224cc4408e131bb6) (q (ReplayFast.packedGroup 6 0x444205840f10421bcc631912e800b04640368267044601940e5806d02ae00bc01c800501fa14942e0814d1f7e17241c9807f038a49ec42b90b481fb04a48bc400580ca01b407e86b122aa00141308045038a09441ff823726121fa4a0940fd844601940e5806d02ae00bc8f6917b074a14947df85c9072642dc03f80fc844701940368157005e00e4111406582aa01b40ab812900c908960fa832a80cb153c03241cb80da099c0e5815700da00bc01c81c5044a098c8aa91e70b82098431b91ea84c700bc0ab81cb044a0d34143861b22e908961a6828722f5088e8ad82270b8248420e5c155005e00e40ab806d0396088c007822523ce098c31f4225808a0a441e79282844740d41489006839705541124157805e00e41be868d02ae36ec03681cb0a8214ac8ad800f008a088c21291548447124c17141cb85a60554017806d0072088c9089033039647aa111c54f00db00bc01c834d200220f48cc402f8252088c017806d251201140e2845502aa47aa111c02f06fa088c171ca771b5d088e03682230d1a137a111cdbb00da1a34017835f26ba08dc9878d2d04a2096c8f591e723c607148f284d10de2052e3b783de805f055401740fd8eaa49f2017c06d01fa052c3628165005e0b8c8aa402f80da088c07e814b0d8a0594171802e874b1a543588638844f47043589212844b47041489212844712240a541f5801e00447e941cb801e08f20a5c15500da124c8f384b11ede102207ec54f00db01b40e580fd025207d4348814b036107d60fa812900da4a24908837d044629dc8bc838f023a0ffc5c190331882143406c8123080642d2111d1eb0176174c819872f008a0aec64b83d5108e23d20facdbb01fb01b407e8129250207d402281cd07c60ad478041f582524a2430d91ea81fb01b407e81cb825246da07ec22317061344819921124ee011453e869c80db1b1403680fd02960894348814b0d8a06c61138b0a832314240c840fd80da03f40d891af231a46e40e591b5008a0aec1b98237105e21240d58f67035e4544269838f072632c41f641cb829a123c8a841b18362072c0fa91c123c647a48aa86f500060dcc2698261071e01141ac837503822b74326882f17060e4c46492cb03521cbc2ed836d035e18241ed862b23c907d61af81f509a60e3c6ed8b83078e14142868475169e03620fad17b22e645dc15d80450899072e36281b10176174c0e581f92381072e318825f074a12a425c838f0726166c397846d008a1864063844708f23e3494388d7120e1bd439d85db0da207d40e5459b82a6484a1d2c25f0cae1cbc1d2846d8c3249e21d2c25f0c32031c943823b920e2ea207ec06d187e052407e91af231a46d48a8846d1b5d03f661f814901f907e6397845a80db05540fc806d09a6088c8d9918d0c3646e2111cb83081901b60fc822300da46cc8a891af231a46d42d291b880db1b142e9840d095208ec8ba917b00da0e92206c59b023908ee11d91e723c647a48f686f5074908ee12f86410e5e24bc195422383f21a0c0d891b322a246348dc877104be0d6405c83c9032623f448d84a904561b44379823b0d7906c636281b083f31b140a4840d03f246cc071804507c60ad499941f99922142458582c700d2088c0ba81f902bd103653980fd0cea454207ec6c50b5e174c20684a922b645cc8bb8ff7073603f41ac467594e61b148d991af051646348da825f0dea36bc0f180e3194e336a206c6c50b5e12a42e98237018e1cbc2ec9209081a483a338c72f065519862d890008cbf219408e4119828e046232bd2090816483a327c1292261190690683c9242518fe09491ea889b1134001463b82a644ca31cc32d22f60534943463787fe0e9a1f0c25d07c118d654f85ec8c3708dc3e082dc8c330aec022847884c7098c1f0447988f23d9a2f1c419216d17662f185d88b37376c2cd8c408c2f425c20690928c23424c307c00d2031183660b81af25c9181e0e282bb034d181612e85fd817e236c0c945f38e5e3ffc006906a8be3265c825800d1fc5179e809800d2115178e00780111f991766801800d20f5175e2eb902100223f722ebc00d001e426a2eac5d5203e00447ed45d5801a003c84c45d3831631747b492b902ed1746000847688db097c23645c7a1ca439c2cfc2bb068516561ab83ad903e20cc764434982c2167c0b142258d2209047808225061e0a3217ac2cb016d0b8e26982e30b2a33a4a0f42cb82c251740b1415d95c20572133c69109bd08ee3a5847b0a264f9203fc261075a134c1af86670e660d243d186a70c4e0bd4383807e832331cc0c8422784ce09cc63982cb00d208ec11344838a3a08ac24145c388fa36d2146cce905190bde0ec897c83631a0c3a88497190e06c2150c87102c506c612782a11201000e0bc817504a205ec0014119834a125496a82f7262e046439481b08b6b2b840bd865b25e916c664b835a8b5f1a3455345a584be1dc4208459b8b5610ba2a3ccf302bd148e423883305762e9a244c52325d110de36585470d4100e61af80390015078613c81e080f7122403d41f1891207c210cc4370431165e3bf8ae68b2b376c543458b8a12234a17bc5b305ed15f634585a4848700cc121456587ca31e2154c565055115ee2fc87fc8af3160430c403380662c9202ec53900b901de1f580768aef0d8c4d945738896) (ReplayFast.packedGroup 6 0x169c0b04295894a4c6c7878b251226093c14a890d056118f62f4835d2476474412b82bb0522445a036c14306ba17d448a8667053a1a4c19a878d0ed2385431481c103ba06bc32081a9106601b488b45e9833609040b1828504ea1a3a27ac4f50bd10cbe31e837718f20ecc24c40f989ea0cbc54b80f90cf6353c345469d874a43e2345c641044e1a2c18383b88d171a2c15d852305220d5c822800d1fbd1a2e1d290d28cff414c0068fea81f305941208161034a0d2415182af0162088407c92e88cf70d7433f822704ae190433d467f86ba095c12081ef02c205ec32b90e7042e453a33cc00d04c50cbe1ae8a97268602742f4851f065e19fc12b8165007e19e434546998576181c21191388d171a2c15d82910d2f0aec211912c8d170d641d292a91fc243fc07d90fa8cff0d7412b809d268600fc33d432f9bbe1ad4197467b874a3fc4278905c8cf309040b08349055e09a475394428bd30d7412b83a5225501e61d280788ae307040ee81d500d22dc40bd803080f3059430185710b7a01e22b8c0330bd207ca250c3590cf602e2183c2bb04c1070e165934680f301e41ae8257224d01e6301816506ba01e40e1868b04ae19fa0e1c1ef04821284146816080f319e4345807906ba095c05c92d706e624647508ea5225e43dc88b874d0576081c1f987250bfa08540d387270ae20c1c129822f03864e3a03cc24119fe05ec03c868f84420904162864c8d170d7412b91328cf30d7412b81650c062a5c33c91330cff43dc15d846d209d19ee97c92bf12e90a360ca824102c60b2c12481bf0162088419a80eb051919e60d284a083e74c6c59281c9040207ca250c24102c605841a48201067e06fa21dd237087648d2036d09d00da408a1f4c3e906ee31e4250809487d30fa41f280950ef519d66098716881b40bc91a840d2161197e020800d10b910ee05c843b119e05ec122c16102be08ac0d782448bd312947878b251226093c2f482a90d85195e0b18161035e24ea0f0c50903c1121e00284868a070034281464f8bee4fa2326c19b064d190602293d08a17011c9524029809600a20e4c24f0391066e0cd8e248563142c158463f8b0250ea28fc3f118d110fe340877f0e0a147c37583ff0b2d0cc605c8ca1119e10fc25483308b0b161442c463d87ca0fa41dbc499076e01aa21ac3eb0869146e1cc851a836b0d6425d81b480fb19a43248cbe80ef01f4849405980b2015403b436f90da21dc1b7463b8cd20f12246c7150eb901ee246853716ae131c03d44c9800e132231cc04b10a918de0bd8f58893f1724268448586c212120d6c49f035918d62de82268c3314341e2460d835e1022281c0410a05088e1ee8222865f1ccc19746098b7a43da111c045039a088a2e0c2b50b81140e04685028ba70fac9cd45c18bfe14f49cd804b281e0432261c17b09850eae8b1915f075645822d7c5f5060a194c00f86548b4b04c4083459f87260d022c1c47f0a5241fa28bc47d08fe145a03bc0770106016201ac03523990f460ed859f02620f4200bc583002d167e0bc8c8d06320f4602383d08b37208c0ba454f8c6a17ba2a5c4b3113515061ca8397205514ae142862a8a4b010ca0542098a960824660408b99aa022a105c25b041514562c1853e8a0b12ec9c140298a7200a21cec0410739137e34684d089a70e5426544d1801e0e5c265c359257e0e144298b2c895f0d8c25744c180224bfa0c7c0eb05063a4c433818f063a2bcc09881e489730efc3bb44ad872e20da247c39716590a5e26a8296873b003404688910739122602183568033006403944798cd60d6a236c42708d907c61f585f90d1a202c0f885ad00f50a961f592d4835b0aec0d682a5071111ce15d846d80864dd2226c04f0ee9100e32e8402888f010c278442d86ea1d349e14425893e06aa207c237057610b2206c0450cd5100e2008de0819b0e6406643df872e003c28a40cd819a0e0a1ebc43d19850f561cc883687a700341ab43d1950a05d2113c227170646341e7c35f0016011c1dcc3a521ed0e9e00881268627109c0d44227834a0c4c113835f001600fc2758047209e0e960e284ad1ede00c2113c35f0016011c18980392412423c88384e92416089c90889370c0e484a113c35f04ba089c9fc8157197a207446b8907241e4b5c733873a86272e0c17ac35f20de4664008800b008e4bc487642e3849e0bd2169c35f126d0a460e281a681e730a40798af2850f0aec0474267823e042a131c3d311b60f5a130c25b0c19088e32e880c8397093c8804157909239e20a7c13921b5053600289568293196c31e4147836e040a07ec2bb008603f2094c043216904662fc8d20822305ec1c9833c800b3d3c00240fd88e60d12064d00b1ace403203fc22b032501b600683d080bf017c1d392230756489a02fd225075648a202ec237261e1f047644005800a017c269865f00b9017e002853900be01b40a78dbc80db0014025805f0a72130426583130ace03240354065815e0b2a017c7ad267d00160aa80050c9e001487b802f028e436412f863b1b3e00be00290f7005e436403290ed0292167c8994065800a052489982bb09a60d345c1838f188202e45a588c6805f001487b825f0c7636ec002912d005e0ee4876402f800a44b434690f704be02ec88386c506be0d342e9840d26ba44a47f384a92256))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c2fe823706b204e425887e504a24c3c3e0830902f63b240b08001055a45dc1bf8e54855b011c2d2813105590b3e00d920d0d0e006c1f982b5008e0b3c09882570b4a172c1658f070152036437380d6859f04e48ad42c5924a3952084c13111c6042416480a90c99084611083610bfe4d8c0a785ff06c24d8c00d83a505720844162825d041e4b9423f81af22961f1482c42c5a29a08dc081905a85731814889429d80360a462ff853d2736012c2bf8dc7086216a41fe428b8c0a448a11ac4932405084689e82d52271081e8939131225e015c1074141846e0e940ab913080af449c23f91068037006c6cf85bd1a9e006c49183b91a9e015c0a081a50c0a0e947f781cf888e416a02bcd4f00ad05f60db873682b7097433c40578282015c0a7c237074a055c891414180364eec0a04147838e4f720a1c1b725ed050602b8d4f00360504169859c82830d7400d8f13042104d684e9235222e48cc022814682071f0498780431d91015e6a7805681ff003411e40d5808642aa02bc1650036035402b892306ba0e9487c9049008603fc025830b0afe43f41ff8359036e4afc081838721fe12cc2a240ff8036248c87b40d58d02056c0be4057839e006c0a083a50286015c32080d5026a44f412e80ff017e05ec2a3413586fa0d7410381390bfa4394005825101d604d206ac0d5040e416c2788fee80af006c0e78141074a050c29e804b0afe0ffc11a83e900ae16440a7810f056a0fca11ac0d5040e416c7f780430a1d04d657980db026a1524546414180360d7478981410c7208861d2864100ba44b20a0c35d00363c4c1be814104230e94320912b225a051c8274141a7360f940a084310afd073e0e785bd074a449c1039130839f006c710835d1e264eec0e781e3a24e19041b9835910ba20bc9548ec9065d073e1ae801b1e264eec710837d06b20d6c0e7840c82fb129401985a282b712947878b25049e3ee202bc3e90a6216ac2d685a90066106c3c2805707d60ae417540d59fd2035489e414fa29a081c89c41438aa6081c8a241418d0e16a4298878105d5035628d913a81a344d489d8ea902f9025619a824b0c99006e00d8f4f003612540028255012a4b5422880d1078a068427f823501660d7441c40d18036125496a825508a202542de816502860fe42b380b704960554108814f016603446e0810b059a0c5419282db000a0c440a08afb01aa48cc91d843b222d050e6ce819b092a095496a845102aa268457d82db06ba147c0a183b70f1e078c110813b0a5e11d426787a50516056c1914221853a0a144ca815e81ab006c24a82550b7a0e4c06a8210812b006c24a825507264b542288155134200142de82210a3e025429784750952133c1ac92bf070a0e9413a813921ad088624a8005044208466d392d508a20842110c32507f216cc2b38c2909c908461a792d48343001430c8da6829f369c1d984951bda31e46ce85bd28c21e920a1cda70766147c1db849518f20b6c002866708c208d430585848283194c32c8453085504f6967888e822f455c25a91d881f31ee49ce821081eb03b405a40798f8e163c70a4061921e0eba00dc079034201e430180f900c203d400d80ff874a353c0a7401b80360d7412b869c81eb01e430180f900c2006c2d380f502720e946a790d881ef010c83140f5874a12846a790d2803701e430180f90342006a073c4430bbd01e603c84f4810f070415f406d8b1a047200dc2950482058c0b0817b035e006c0f7806100da353c0438927226a436c89e85332275021e4938087096a44a48988f27225d021e49390d880db09046a782908037147c07b83b700da006c31c406d80c2050c0cd82950a3e021c036814101ce03d415d83f3205e111c85840f5a16e111c81a40e7a0fe111c80340a3a07e111c866406d810e066c14a851f00da459c8e8923b0f6248d2043c0f70286066c28f8241158a33fc0b1817b030606bc14282c50442094418c8317059e195c0b6881f103621d444a882f0142021c32080a325ee44e2051c97521b1021e3598515010d028684e80e7246901860508061052a147c1f5830d00de31e41a8803703762e1402a8057078a01ac2c3863e80c3028407a85a706ba095c0304093827a2bca030c64100c249c41d2829502ca43e489a82bb06e620bc34c8359035617d446481af02be0d440b18ce715c205ec71b83ef0146196c6548e4c80c3190414a835d0772081c1d29133225e413c89882bb0a460dcc19583450cd620bc34b80b90e7209447f381ab122a23340ca8aed15e6024c005804f0dc2028c07f8a8d00c2045a2d3c35d04ae16761d2911685630e9488c4275874a43d207ac0a10482058c07a824117160a1413a8269858a088207ac24102ca0d2413480ed288602c407a80d68523195c88b40f787de1672050c5e901ee18f41ae829104ae147c14a819b0282050c0b281e3014249c415d83f324d50a4628f8295033603dc2f4863d0282050c1ae82b104ae059432081e301420aec291835707e60a44197cfed001a415a050c64103d230f48f381c7075a21d41c1839306ee028455e90f720fe023480342b186ba095c89990b70cbe40d20a0c35d0bea24543338693053a0cd43ff878d0ed20ffc70a8629038207740d792e10c82230207bc19b052a17e41f5806f086a0cbc63c8351006e03dc14289950282) (ReplayFast.packedGroup 6 0x506926924913264282068c01b23f247ec900920304221b5c770834322b208ac15a813c819b03349b580cd00c600240428141028e18c4068860506ea4b2c9489299183242f2068c37525960d6495492bf034649dc41d8cc509563e147c4928508fe4bf410c836a819b0024042814706b24aa406680d102ce4fe40ca913482cf44f494c84e92179034611b835925524afc0d18135032a4312066c009010a05040a385fb0c620d649548719019a49bc9fc80d0819b0d6446492a9257e059c0d19277198a03348bc84a9226240cca0d8d2c828f051c9b5823702ae006c908414780360ae20a0c009010a0d640a0814726d60d6495492bf03be078c41d839507fe49bc12e8e9b02de06cc6d9917c83c74a4416a928c83bf0d6411b813503bd068e12e83431c923cd40b781a306d20caa0efd0ad04d642d20a3c01b028e4dac908414784ba06cc910826b2431050614e8141010b02149b5801b028e47dc91781c5a46e48cc4c9909c828f0214004814706b205ac0bd85fb11ca057c5b8841302d2135a0caca7b1075059e686823c828f4dac1678237028e42ac081926a828f04e41ba92cb046e1f041ac92a90bfa094409a82c51d9242cc856800116b504d602180111e2d0216042801b026a051c0e280450b820f8a0a3d121223a44648828993209904d6343800902ca04d42fd877f02362a6c28c82b50622077c1a3845716d504d6042813482371dfc34383bd0cb2221c215858900a503a60088488810b006c04283611e260a42042c165010a07ec15a80e902f609240b5816310823192074c16102be0a644788205142d02160748031010a2e2c0a340e9846e1f040bd815f035e17f40b3864103510216004801b06ea4b2c09c80850d0e059401880bf04a2051c0748195023601a40e3c78316d503a60b2815f0a8e06bc0e380e9230230648c24147838a078a08dc68704960d2416580b701622a74253887901d63f143764085803608dc09c87c1010a01e2050c25116d502160bd815f035e058400d8165053223c41028a1705c202142a3916321aa10041d5408582ca0b849b9899880f30d640b2803102d60b82026d261214e495c4c992448013066c026868126362c94127819d00f202842fb875900460a1435e849d094607f42f28cbd0c9e00244b5811b010902860268079164a065c127819b02a2028409ec04705961692050c19d0336070a03cc04d164a05ec98d81af049e1a040cd813d0bee1d6401182851a3211f40fe8cbd06c201e405083610c822c940bd931b035e249c9919131041e051a09ec04d0036042409e83611b122c940bd931b035e249c16884b1229904f600d804d021204f40a74109964a065c0ce824f0d02066c9dc870502121274555875d0efe01a437582810c2a378c331413d809a2c940bd931b035e081c09e85fb0d0205943bf8705087e194437581c108c6165c1de842a840f0134592819d032e05ec98d81af049e066c00d8109027b249c168913082131a049dc8705093a1d7403487830ca21bac17284b8809b006c08485fb027a075410383610092210c20f804d0b9e149c2aa866d07f9081e0848207027a07541318605247108d63029202827b04f410393bb029d04f6103922f0212066c00d8165046a01e40e08021057a1ffc18b8887061216847828513095215cc234813d27a508d6103810904c6053a108c2352209081e084825b040e4dac0ea819b06b608dc2b88875261e08449378fb702f6057c5b8832307fe0e0c1c985ef0cde06fa191c5fb1301084610881fa86131c4475e9313033a112c1df42a1874a449a12dc20726d6042410382a104b618140cd835b027217f443a82510ae20c241ff92a707060e1c1c984a9065e19bc322834502a204dc1914345833601a412593fd20650cbe2f785eb033a1d4c2df8ffa861317ec0cd801b0caa1964337878700d2092c9fe81290baa2172103c5bd0212066c0b282070cce01e40e082bd0ffe0ffc9708358857b0a1415e81de840f042400d8263074a081a150c10900360a841848239240d0c2688492072776124c90e42a185424dac18441d5833607543c3828502be058c0cb88708613006c12d86052421096e0cd877f03aa096a150c01b05424eec15c42eb8bf61e1c39582850c510a8600d82a105730e9415c42a18bf6066c3bf82630cce01e442c802107fe221c2d085130b264c0c29584a9062e3c12131c19b04b707ec0108211942e19bc0a840798cce17ec70a80790f8e1e1c21584490a5507560ea8e1483f71dfc34385fb1e0e15440b141dd8022098a010c19b062219340fd802102bd07560cd81dd03aa0a1415041098422096c084936b245d042616d936b246e395497e81390952144c084916685b7006c2de91f68213011c08485be84b7084416d825b06120bac302929c86130c2418583f3056a4dac197425b8036096c9b5920684b7006c9b5825b0c0a48aa175d36b05d50c2611b80b9027217f40ab92f9230e0944950892518650b6e10893bb05b60c22197c32f0272418a197c8e30a264bf4859430b8022010c2ca4309a776006c903801b277648349dd825b87e60ad400d830922b6096c972908f035e1f12184c01b11c604c4289908f0086040c1d688970cd611a4290901485b70b6c9358139277617f412882c5a4fe0b148ba42db85b60bae11b810321550b6e1f982b5038e)) (q (ReplayFast.packedGroup 6 0x11f43208039074a0d6411b92a90f823b24895852920ad00e600d83a5220d0026491800901a200e46ba805d23de08e401c80090d39034601c800923c1025e2ec832a8073248c01c8009012d02861139006812f0d7c12b83a50c1100e649180fb26d6002401c80dd01f604240b291d101fe025c06880a0812f478c1ca91e9193a326c25484b322aa47ac7828271012d04260ea936b01ff479c11b810320fd03ee01c800901e309d41d28237026a4122074d3d3153e3af206ec0dd00720024074936b23a247948f183752596306483f40e981ba00e49b58359257e002400d91d101d22c94084819d23d60a2480340e9a3ca160c8f440dd8072002406e83a506ea43ec87a90fd2596306482440dd8072002400d83a521ea43dc1b085ff26c6440c25987031ca24ff472a81ca81a31dfc34385f72636093c3ac81bb0d7a1d04384815080730344004803881a3006c0048923006100e600d892326d64702018c3a521e500260048031007203441af825706b603a482884932179034600d9207243a0cb490c941107c2442201cc031001208dc3e0803905a64dac07890ab24d224bc0a1926a807300c49dd82a0806300245ff8009006200e400d820d044e0344497820d044e0892068d15b2412082c80a40398b7a00e2026c0450086412a01cc01b009a4b1c01c81f500f31904195404d8072456c84780ff202900c6026800900f216f41af800b007e083411380d106be002c01f801b04ae083411381f506ae0e4440f92cb006203748948fe7152244c206ed3f9082a49dc0bf9032806307d434382d31c82074c1c9825100620db46d683dd205901e6026800906be002c01f801b0b7a423c1068227241240540bf800d082a0d5c883881f01f62a449068b632421013600d8009009a01e401c835f001600fc2de80d18b623f4a03cc35f074e002a026c04d00f203442de908e81a300e41af800b007e16f402390152422056c883407985a64eec905404d809a423c9b583a52095013601c835f001616f4023901502fa441a018d273215a1d5489440098012006c0b2804d006201e405080d123f2491491e924304ba2a0c06e902522d203ac15884f7081503460b28009009a01e4050803100360504068814f017204e496b916f22da4b7c12e8146829f04e48b540d1a3f64804901915904ba12dc068414182ca00240268079014200c40a08157029e059a0a3c2b5028d053e9b5814e82cf08340b2923724722a0c12e902312962e2c07584a92841055e927825d24624dac88d804503ba42820a0c01b0469037611e8011213d01e60188079245e4dac15840798d0e01342fb807926362c941278759037606f435e870912f61e0c2a64079806201e409c83a522ce4dac86b407981ba01340188687074a01e41b0936b122a447c185904c80f30374004804d006205041ba92cb074a006c88b851702623b5c03c90228283050491840cd968603320a0d36b074a446a06ec03105b501e603c8af30456111206ccb8b01d6058c05880b5050a158c25384fd02660362068c1570475025e3438097019a05ec140828502bd033634382fe80f3058c5c580eb050a02c405a81330502158c06e84a680630134004807901a200c411b8849074a04e41158157042a084c09a82b504a2419c156905a8063180c0b0816302f606bc4938359027202fc01884b1257e2324128825d038203340b740d18036034411b8139074a2124115801b02ae084c10a91652226094415a82ac81a305840b1817b035e249c06840a18d022c94127875900461af424e8b890d5901e602680090d0e01e40b3822b049e091c09c83a501420dd445f835911924afc36285f70c0602fc01884b102d6094412981c1028220ec1ca8d010aea17842ef84a90de613bc32d843906f61bbc47488ed0f064ca46568285097a137437f4167801205840bd8163035e249c3018359027202fc01884b1257e23240b5825103820504066c83b072a34042ba85df08720dec4748889080d01e6343804d0012006c066824f048e01e4050c17b02be0a143c180a10bf9033600d816102f601e2042c47f10410136066804d26362c94100824f0d02002404286d9037e0cfc2464085964a05ec98d81af124e12c40b380850061059e88f936b2469033602680090199025e1ca877f012e094478286eb09521bcc56c8cc4812f05b404b8817095222e426640cd964a05ec98d81af049e1a0434a80cd124e059c05f835906ea0d6c09c803109620944129825d257e232496581c102de20ec1ca8d010bc215bc25486f30d7e11f41b5819520762bb48bf419589561bfc48488890e3e36020b7d145057e460a0b3d31b035e2c940bd892702ce02fc1ac8139006212c412892bf02d607048be82bf2271059e362931b035e2c940bd8927049e1a0434a80bf06b20dd409c80310962094412992bf119205ac96581c1028220ec1ca8d010bc212ac37986ff0d7e242423e88891b021c7c1b54141a2860afc8c0408583820212066cb2502f64c6c0d7801b124e0334068c2d1222602fc1ac81390062094495f808722c90336592817b003601e605f8359027200c4258807904a24afc0b581c1057e458a042ca17077a4d42026c0cd0012021411b884901a201342de922e809b013412e849306860ad40a0814722424dac0e2414786ea22fc23f86f525fa104434f85130e89) (q (ReplayFast.packedGroup 6 0x8d60f286730bd908962de912e84433f7c7f78fe516063faa10cc4af21d9085e15a8ef11dfa08ac1288edb0e3a1042081cfe5220a208488d40559b3e2444081800500aa4414008904c80ab085c48880551342441a02ac91100aa2e0c26f8fe6842f244402a868d000a44c46cf910709a20d6c10b8fe710ea44a40c5890b072a3a6c86c421798fa192c10b8fe6842306341089128842f1344883421182f6062c19e83991fcd083e32e81b707ba00441b84055801201548788afd21d901560048695041e0154876420f841e0cac00490e90022411a107c009007e0cec876420b84e609a2103c3b107460e8425f81890a3e072c035878903b21ccc14f41fba8ae07ec0fa420183ea24540de8a8883fb515c0fa833f03f7072c5b841f598e6515c034826d03e902360e5815e804b02342b0802483eb515c4be8176820f061c0af40d782a201a413e813301ae041c054816283e346d48d79199236e2aec8d041e383b238f455940cd831203320efc399086503a60c680e883bb0cb401b41d5831633fa0c8c2c70321074e674827d0509072e4be828518f507162848285109506ce9a9828502c506ae397848081d33af460e80e8826f00fc3208c59026e2a120d3c18d02c20d7448a80271d7a30743558a9e8227044c0b041a3883a33b41f6419f8a6e1a34002847b101613f427285a9098d066e57d91b48207040c1954199800a449a0cbc32d221d05be115816e832b43ec87f839f21f905fe254813c82fb0664711416f88fa05020b6d1231e26447a0b5c5571fe1059e0cb815f040a153a0adc3eb00b231e4a14835082af1bd49314081826e02020a7c1630b6a057a0a3cc230a7d050e021909c82831d3470d837480ef01dc7e7413d870a0e1c03883951986405209cc19d127e382a098c1af011d04967a7905282073d3c32040f18456103a05fd05b26d642d203dc4291662109202ac68d03e201ec405403787d60c3421a806f18f20f1402a8036812b43e4264910280631d242b6810a802f02541ad4009802e055400485bd002e0e947a7801b220d002600480171e9e00140784009801200c400b8f4f026100c600b8009006204f400b8f4f074a005c002828a8013005c7a780bf002e04e400481030182049209ec36300160a5c26a8a78817f00c400b8f4f0a8e05ec0ce8017074a02fc128825d15da12a426a8d01228904c600b800502720e9486b400980120e942e34103827208dc1d2904502064382092c009027208dc1d287c121be411423990e68213010c847403180623d3c00b40899ea22cb202ec67703d21172018c0890036017401840298bf200a202ec01b011200241d29115057601741a1911280bb006c00b80d101120e9488880170012006c88a82bb0272435414b85130a72101488680c100b9025624f83de811316f43208095002e001404440958c82006c1d2809481a30d8c092883901a103ee12782cb01a103d612380f481b303ac140813301ad0226044832a812b17c497f409388324142044c011001e3f42010c38907160aec9fb40178b7a008400a8021263606bc004801721564784938803980860a1a00bc021164a05ec98d81af049e002401c80890126249c04a907f23c643dc02182370f8206ac15a92c7002e474478f9154812b0aec04a8227011e010c32083c3213a42b40e08f1f1076352c831409582ca0d240fa82af016a11f421280431fa62084856409380424c6c1278b2502f6022400490b723da004402183a9082a45ec8998047002e04c410f82e7059a0c445798a84811306bc004801b211e4704909809500860aec4938b8b08da21a41309107241609448ad8093050900e60108b2502f64c6c0d7824f0012006c0cd93fd012a07d406c8927007241fc80390f700864b1c8e8839710de02248aa403983ea06bc15d80fb00720a1402381370786070454240398402092409e803881f7190421240d9849e4ff400d8009263606bc04a81f50bc5025684791c12426405402182bb001a1092043c2bb017208dc96b87c1174d0086010824102c205ec0f78009010e42d410b865720c60254827408789f20084120816102f607bc00d8087243a036410b915c81b3006c04380210482002432b9109012b090412b80170b9a2afa043c01b0042090484780430cae441c0439015001a4bfc0844087803607bc908920f048205840bd8165282a0a3406c920927ce456a010c021010e0f3c8e84021810e02548f48009074a47841ad88950fca11fc64590f722aa41fc0088b5b002e00848f14087812a021c00484f9213a42dc113892f057607d41a183bb08460ed485a906321622d8c8274087812a00249ab90b70576054c303813906b6069c128904f20c621d404340958036025407d91bf044e04d6497809681f7025407d801b02134b1c8fb40ff801a407207dc641012a006c847801b01f6441c8fb83b5044e003480a40fb8036002490282270bae0caa04ac01b2382006c847801b074a441c02180fa8113005c010c131008e025401082cd0112020419c830f089e2bcc0534017802e238a07dc01b0012484c15d8307034e456c0e0835902a64afc2ae4017808e04c42d2811f0a7e1604a1d80168073056456b40098012244401c40dd802204d41b740d1892e067a01cc0391b76002201cc0090d1a0d8c9ae803880bb0d8c12b8220807300247a780091b4a) (ReplayFast.packedGroup 6 0x41402c802d00e23fb47f88fe106b602e448180791fbe14147f78689159a192c0874079812601541a680711fd602e44818ff1005a3fb430e8fef0ee21bd40b586ce80e30d3404980550d2a0164016809b00f2056c3208071026e12a41eb867f166d01c6016834d0126015434a815b00b20df403883d702d712a409bc13704fa01f209bc0df026601f203cc09300b20d34123835b10ea0e0c1ff816b00f1026e02c834d012600b404d824706b621d41c183ff026e05ae2fc88b0826f0d6c02c810f8be21904a05409b80aa1a540ad809b21b2043c0ef89a12261043e8a3823920a5026e08290f6812701641be802d00ae2e0c049834d0d2a056c320835b209e19ac7f340939706016401685f10126026c7f1904b009a11e204dc05906fa00b402b80b906b64be448187e501363fa489385f9009613ca04dd35f10060e4c7a88397163e06347ef8ff10de6219c2a58fee812744e47f6910f08fe123a02cc5bd00b22e0c03cc5f100f1022e06683fb0b1216ac620405981160162048c13b0215022e045802d069a1a540ad9129011600b41a6869502b612fc0bd83b107260fb404890f703c244c2048cb830c820d6c23b8ff107a64172045c92f065600b434a85f706be4d8c0458209170602e41b988cf105e024c0e0934b0c52058c3a5822b0d4219fc37a809081272e0c01686950bee0d7c9b1808b0cfe000c048cfef001a416a046c1890bee25f41428806811706347e18e3d054e0c5c11a405997060162044c3990bbd00b6016807da6a60a14046402d83b205d40ec833501164d4c0fd807d01122e0c2fa817b031a02440ac802d0ea203049a38225023e024c3b4865b0c4e194c32a84490c160fd418a83210796043a016c1d90bea00b45588652805b063403e809102b23e8c0458b8303b2022433482b3005a3e7410d831b053e0ffc04d8137222e17c4a048f5101cf091c7f1409b959a106c34986c3093a128c0354091831a05ec045935303f601f40448b830bea058c98d8ae1044a196c04980c1012215aa049c359257e232404992f501ce448c7a891128127446c88590dd228a3d4474d409181124c6c0b1824103b21a4c13f8178811701f40448b83052a00dc1829353097e0d340e581d902f216bc13f821b063619a4349829f092a221c1e2825480fb17d403e83b1097e377c1d181890a3e072c399806b03b2118c08e407d869a31cc19685f511f200141af8089170601f40ba817925da3db465f8421003e194c04880930132022c5a48c410dca138413b81f50d2609343b14091970632fc00281bd050a05640e982b3047e09cc04886930d8633541e38486812701f42fa808902f223e41a68b831eda32fc2108093071e1b942fa862d11f200141af820102c6138417686af0b661da2049c32d01120d345c1807d02f23db465f83930bea23e400f86530cb605d40bd80e7225101f61a68b830bea024c04d807d0c55026e19680cd0c92026a066d3b30719024e0ec9353050902261a6819100aa2e0c04490f9226a3fa40b5816d019a0e6489e8093221235bc11281df07da0dcc86d817b105e07a20b5c089065a066208dc3b1098612fa044c089040e0224a00822503220b4c1a68b83039e0d6c08d911322161b5c0fe90d482372e0c110872f1db90226066805502d605b41a68b8304a60224123825b222503362fa834d27763e8c63981b31a0a0a14034815f049a033408d408980aa05ac0b68fe304421cbc044425384a63f8c9618fea84a7091c38141cfa1e643ec7f08221104105ae0b6805717060d340c8835d126e05ac88190fb05363f820b5c05702da2e0c9a98d6f044a0d7449b834d0c621c6412981cf02d5094e129825d9fd6111c829425389660f5c36b81fb1fbd05b602b8b83069a0644318911921ea446c129835d1ade05b411286d703fa435a129d1050442040a02bcb8300ae016682684471fc9015e02b80590126094c12e8397072a3fbc63e914484bb088482d80111659096e110872f1659094e79a822188fa11fc1104093a27a024c89a839506b24afc74d90db012644d41ca837506e622e441781e902f6062c1f685df0e5e089432d87ed07b6193a0f4c15f20a206bc0e98f5926e5024e63e872f012501660f49109227a0d341558225226a1bd405c88cf224e0fac02c85c318f107a60f491130ba644c20f4c34d096607a488582df044a0f5c20583731fc60944417818b109605cc0d7804d18ad07a60f4825305560892129c4b304f631e412a83eb072644a49a786f501720d6443a890311920e0442686330bb507a689c914d03d20a3c88741e9a5860d348a140578bee4d8c9dd834d17060d74883835d078207a47a88a0f00e23f9c410847d00ae08860118224843308649a490ec8433012c87641c5849607d2082c253069a2bdc174825b0012086400a822504a209dc13c8105221643542489112820b002410c801500aa09e40028359257e0dd446c827304ee096c112869109a208840e28105228e45043a6861320a504161b18359257e1a4412d800b198a12a423d81051e01096e0048219002a08943488055000a0d8c892911b05d2094413c912306ea104420588bf0ee212a410b911f08f6245428984052239094e0048218848f0e5c1cc910a847b0ec41d184bf03120e840e5851f026609f403584d901bd08ee12f87ee8473010c010c00d0041)))) (q (q (ReplayFast.packedGroup 6 0xbc425f8187031205440bd807106ba24dc2e98d4f009a248c3408b8301b217dc63c837707262654046862701ba1cc408580ab01db0c7407140d9a0660a3c8144071869a01c45c1835d126e174c49180d901da08f481140ed81e2401c076902881e33fd47fc8ffb06ea22e408d40eda0661b5c81540d980e20bc45c186810ba640c2038c2f117061a041ae89370ba6248c06c83b1097e2a5c1c983a1132a05ec0c380a7011a0204038823d01c5039e84583ed2105038e1ba82d901ca038c85940e5801a2e1a071d0ad216a41fc83186d72155037619a831906f1020602381d7010103662e98143017713c484e409d8c5a18a42298b46812730742f640618012462a02bc009001d0146611852c807b3d3c10c40338b7a003e01e800f00c24664028803323690146030919900a24544072810280a3024c8c68061233246bc1ba88b900a2014c0c9825108fa31e41ed82370fbe0d7404e805702be06bc80082570432319c837405780c246648d7805108fa024c8c683751172014c0c98251013a03d402b80bb046e212410a82fd04aa0e4c77d8ef702f6068c2f086fd04ca213c71b81eb056e0cca04ec0f32685015e12a816104660d22029c47d04aa0e4c115869b022501460309199235e024c8c6835b112a32842548051236e352420e93ef22a208ac8d0809d02c20d24076805680a301848cc835d00a246e412b821901264634022808680a3024c8c68ca1095201848cc91af0d2a0cc434391b305e246c402891a10d6a4b1c02980e30295024e03080e723310186007809308fe46d400a8060812746bc4109001012646840a08226812746bc1ca80f1165901868d78061044e05f48d08f1f22a203ac127931b016a02c423e83531e6a03648db4061a35e4004410847d049e02d408a8348801f04dc8cc80610042003a030ca97234100f601091ac801f46b40078061231900ce01091ad006616e40f98033200241bc0068a972342132412191b6804341bc01091990022043a010cafb1e9e08646cf91b5004246348dc803d0c3646ca010caf7000a46840108691235e41bc06e9198804300840aa918c804316e401091990cc2024c0ce8b25236900866cf8020812716e43308e0b035e3d3c10c8093081246ca049cdbb007b16e48dc82bb012600848cc86610262382a010d1b90b7241bc01e80212001024e8dc85b90d2a46bc097808f06ea46c40d788b90bea03040a791b680c316e41b9882f00a246e415d8b8f081d014683785b900a213ac8cc405186b61f9c43a80b925f208dc1ae8d4f0432031c0fb91b71e2646cc0308093089a1022007c0e72332003ca0a91af00a23c7c8a8414181ce0bd209fc03f0ab5003e11b9001001e16e400341378b723e9c078c01120dd039e0738af72359039e0f791b708be039c0d2810281cf468414791ac81cb06940784051a35e01440738103002a46d404e80e5289a46da072d1a1235a03941288241133d01460288015236901468cc91af026e46b4002869100a246848db84d1072a40044a783ec826f1a548cc91af08fe090474781f11042053480040e7802a46d4348805101cd040e0819000825f04dc0b5812f233204fc0a08b2d0456003c9fe900082d704bc8cc800523420e5c1ca9001235e04fc0a0822b27f904fe0979199000a468409f839706ce40040dc83ae827f04bc8cc835b0fca180c837944f26a904de097919906b61f9400291a1235e3064837412f9b3e46e409b8015025e46d209bc137134246da09bd18d033600148d08d9f237212549a788750e9a095463c839307b60ebc0d7816304560e1421b8192825f1a44097816f0a39043e2dc800525fe4682081d06f001a16e419540f189424682073c12f090646da049c0e32365018620091b280af0a8c06d403983820c4a009c0130072015c12081ed01262e0c0c280608127004c01c805704822e0c00a84b5030a08941ad8ca11caa21d423e83850726095407340858b761c4458f40619fd244d40da913c80af075402b40598316515202bcaf100ae09cc114805880af08a402b8af100b3004c01c90db1fbe43940bb818d0536437202bc013007209e413b90db21ca12cc120827904ee0944284816108ca06342a186850a0d004e1208057097e05ec1d8839302c606bc0168015044a08a402c83ed2292004c8a6832d2261016602b8a971706097202bc163035e00b400a8225170608a402b858b04a209dc2f8805900c20214822899321bd02169c282d720b6452446e8f2280c308940169137098a0eba02cd10921aa444c25b83c9032e441a02bc923227e453c02b80150449015e5c18ff100ae04fc8a3405786b2232408d8085222900e601c8923224900e688c803900ae44141208015044a11fc0c2810280af00b400a8225223a02e4467824502f6063488d82410afa058c89181af00c20fb201cc02d223a31f40c58229002a446c891822501721d344678e7d1db500b602c8225012603c4026802d002a43d2016c09301e20134016805700724492078c05901a20892049c5bd125e024a04dd4010529024e02c8225280244cc02c8225002a11dc87b4039809a024c0d780392099024e078816280e30164112802d2802015a026c02d00b20894038837d00ae013419582950be1013601f80010c8217e442a804d1cc60d3403cc04320a501c602c8cb3044901665c1809300aa) (q (ReplayFast.packedGroup 6 0x1c07e8083203215a4068901c81072ccc1158082817f001c09b80bf027200345c1813b8baa0a948194139a1320a9485a40bf80221cbc865884b035e102405f4085810a06344d08b1b02c2069c6bb8298826f04fc97f80fd8b7a03f209ac4ff08e9021657d89a1010904ce002814281fb03f4002909c81fb13e407e413183a2075c03440fd800a03f4098891123ed02160428b1a8263367c07ec13101fa001a098c007000a2e0c2239026825f12ec11d412d825216f47fb844720c504a65c1800682372e0c3974119831a1ce40d64115869a07ec03e813d026609f455640a98c3648d202ec05d0c020d8c2e784bf030e04540b1824b12fa03fc099831d0406037c0548471021504561b1825702b209249978a0d016202dc0bc80cf08de042a02ecb8301660d8c12b80050d1a11646dd8115091601ac02e8187097d02ce002836325aa125412a8451078a06846cb88390165045626787b482270014004919680c30014030411189a2403a087c10521e504361ac92bf11621b1c29c83ff07b60e1c73784a915e90426002810521e9041e1ec821e82070d54487850281ff09b413e806881e3455480391e323d606d48e8409f8656003484e90b1209e0f5485640918b5a4dea02ec3f7013e0f0402e4085812206342a793ff010a3a0a048c091183a4ffc58f40ed987a4744803818123c5039e895912d222e08440af40e18ee21c92049d0510cd63fa2048c18901250106007804b012208640209343233d010683c804109820382048c5010122467a070cbff235503760db8408812341e4008832b06c2010404840d7866e0372009c10500250336002890a814f06749e985ef0cde04e204ed04115f6407a04ccd0109522d5c007408d85560a52045c1ff128d020e25d884504760e4c070812c8103039c84440718a064212036c347067e06fc5c6402f97060724787850d005d00e62c8806c80630ec408884be80571d340db932108e500962508ff28007000c011c34d000d000e0018007801200ca001c0030a7a15fc9cd83e7000e00c49a9807d26d6054445a8591064210c43a1861f1de9000e001931b03760234011400380062e0c01c9353005606f4018806900e2020c012850b089e0202041c6691de901c601580310bee029c040802526b23bd421586230c4214d40384025887a0092001c92301062e0c0018134807300c4046402580620094046802a804b00e40b28025005a020c09e8641006206bc04584a91b5e0dcc41780830ce215643179218811706f4041804703a604f425480df026625f40f28172804b248c01291d0805700e42fb808b1b7600aa045c08b109600e404c86710072212c0458099010602e4467832b10961754079861102c601f437a822b150203b204cc0830252035408485410e0500ae0158162812f0d6c9cc83568117248c4258165010617dc01285d9011618ac8e882091722190404b408b82ca0094041892307b6001c8ea91bf0d521fea01cc031010617dc49b868701e20d8401c4047957201f201cc1bd0ebe0b0c04e40318376041a015c68d1b4a14ec018402581ae000c04189230c6a009408c8219008a17cc195402581ae003c001c003000f0d3404182d317060334224835f001601f40258047066a026404583c703ea121a001c35f000a0b4c5c1940101064e6c005807d007e011c1a684bf005a05ec07f81af02b224a40708103004a0434003803906e620bc8188c570005001e815800524ce00ac1c580071e5e1f6c9c390c306ce319a086c005125203841a6903300724a440d5929e80730e6c0154025869a040c0868039203e009484c40398072483a086d019004a424a081c72f0baa03cc30880398072000a07fc34d26d2058c104822b03b211140bc40f381fe425a06bc033010617dc03e833506720b2401180f302c62c6c078810301ae1a346d28dbb006302bc01840d780fa0b240118b1b26a60ce419a80f10e1e058c115808310960f04087804b116a035c086813b09c602a405785110af5043e8fb9237246248e426d922e81e701f41648023010603cc08781038a76040a087c2c90bee1d1c3a4810f06421acc01641038a2614f48fb923725fa48ba079c1af00fa173412b802d021e044c29e80f30205044e164874306360c7c0bc410f835e1894310939b1dea040e204923480474d4c03e85f70d02008c3ac824f093a0d3435e87410f061c5207ac1d70a1602045c1859a81e70b242fb878726b23bd431086690e821d0c2e6853516a103c611f8177031225f4343827f038d027604e874681db0ce42fb862d0c52027456387870e85024612b82188107367c00485d3009a003a038c5f70e86189c3c28082809b01341038091009a2e0c1ae8937034e01f424d80711dea18ec1bb4091809a07f404840aba3b647741f691d4812331e41f883ef04aa01345c1835d126e069c0488189030e054405583c500a201ac2cc87850c3e1d0a055c04d012206245c18c7907de060c182835d126e174c49180ab01da076c0408c8c81db4c5c443829f03b201f2055c2eb0f0e191c646409198f2057c4b38ef500f901361a6804c811b4d4c0a8407180fa0b24048404d85e212fc0c380ab158e02341f7818902a205ec038835d126e353c02689230ba61a045c180d906fa024412a83930c3203b2048c3ef093214d40488789015e1d0c31281628157) (ReplayFast.packedGroup 6 0xdd405288bf042d010600880291e9e0424007800523ae46fc83e91d90446475201bc02900120044007800500c2044c8d291a9234e41b4107847d284a14e402b40299e9e0044014803506e620bc02a800f000a00dc4889232806f0734002834b1222427201ac011000a244491a402980220014014925f223e011423b8009235100a60088029001e00141b9861b105e4474239904c8053003c0029259224a10240db90a88023003c00880291e9e00dc34186890d1a00d40038f4f006e2e0c3468029008e4d0c01f835b08ee21d424a825500820e4c1c184012265011e0038f4f006e2e0c348800501da4d0c24a8041800a095463c8565079a04d41e2403d8b7a00aa01bc0291e9e00dc02a8db708cd00de0038f4f00520044007864b01a200dc01ac373006a24640878225221a44540139112806f1874000826f001e43cc8e392ef238900d60e6840100bd00a6014806d00522bdc01a85bd23cd00d600085bd001e0172014c01106c6002c025920c8043014c34f4011802213e4010802900021874004907080530024841826f20e1004601084f92182004401484d11faa08dc98790c5006a420c01b87eb20e100de0c5815f0c1a049201ac02109f2431400a84f90042430400883731232430c01a9083006e431c3b8874d0e461c9428982b5122d00de27c80210c86420a01ac4f90042430c860801106e6246401390c7122242b2014c6910d061a2434683732106430c86290c71232009e3a682bb01c1008600884f9072a00842e486910d061a2434683751172009c5c1872f0fda0f6c014865d0d8e42c2014c5db0d8e42d437a90b2804f0dcc417800920d241d402082dd0079008600884f90042009c0049074804f0e541498009007900860108395002213e40139087052641249b5907e804f0d9400084d30e5e062c066402189f2009c004802104de42d41ca834109a2418c02c8fd2804f13e4008936b00120e54082829320ea13440ea8fd6803b09bc578801c8023055427c800f217e004427c800f0236009c9b590ae804f003c11b80c720a90046004800f2322004404c8040803b003c00a819e8023002400791bd1e9e186c10c400f82aa000c002800f00220184004801d235500460028037001e009c8df907d00220cac013800f000a010c83e402797060d8c12b802d004e00140018037001e00042de81332566062403d85d703f602a2013c5bd001e001400182bb2475003e0078001000e009c023802c804f00dc0078007004e000430e8b83000600d40fe8028806b07342008035073a426c17d9098806b407c276902080534254223901a804f001c00bc3631706002c3978126801f00dc00480172312009c2e4800f20d200440864027802e015c00480170052465401b9189004e000c020936b20d2086400884ed09a6132c8c9918f0726029a014c009002e00a400740178092172401a801717061cbc03b810d23cd01de02486890d062e0c07483d1000a0124344835b10ea172401a8b830e5e00dc086802b26a60452024c035002e2e0c1b189150221005e5c1835b002e00d439785251f99005e01a872f095a00b404b8049002d00d6068803700ee000c05c8359120623840418fc304a2021c0c691c9239a00d436886f302ea17b40e081488107020c01b808780524702041c037238a01dc8e480030172240c8e591cf239a00d4276884d082200b425484bb04a22d4c8a94077806e000c00285f50aee03045c191cb239a400c1ba88b901d247143e781b50dea0fb48a985db02f607d432d81bd02b901b600d8032806f01b44d0800315f6020c03b834d006d01de03b802a810700dc1a680b280ef07740ad406d970600de00d82a5001d00ae002800101e1009e7fe84d100c1007604380450079006620081cd00320e0a000c20d000e03f40968005026e0074013800101f602fc3978077006e1a34036817b030e00ac11b835b01720dd43fb8875123622e404190d1218a3f6c86490cf25aa12543a681530576103c1cc808900a608b41548ba315be1c9412c822f01960e0a041c4bb04be020c2738340805704dc00e8027000e083407e800101f602fc03b868d000a04b43978037001a4b5424a83db04aa0e4c1a0809d208600ac81e406d80da057c0b08b71053205a419c8d72817f062c7b4817719d24ae203bc0fd026e0074013800101f604b4002872f0c9600de07985d5068215a430780768003001c09b8001006e3da40e0818b02ee09444988236806f268401b408588ee175a01bc137000e00dc2e885d6806f009c07e800506c624446dd835b10ea095c0bf8dae804f007409b820d000e31f40c68085163601b40b08b71053205a45928739040a059c46585d70bda1b7c6d7401d826e00040038363003a24dc5c18027134204642eb4027826e001c00e8b830e5e009c01489a12029009e09b8001003a0304014800506c6095c04f401d800e03f409b812d004e15dc6dd86650e5e00dc25d801d027a04fc6d3861681073f542b48fd8806f04dc00380270cca36ec2bb80050baa00dc85a800d2065009e09b800701fa04b40418c7d123a1cbc00e813b001a04e200ec18d02c208ac63e872f000204bc4228393003a009c08c90208107001c07e8137025a02fc25d8083027a1cbc09f8da701a2185a09fc12d0b3e03f209ec12d01fa04f42cf8da6827b04dc0068011025a))) (q (ReplayFast.packedGroup 6 0x73420084670c5e01cc03a84a9035e048c0b1884b01be08ac109845b0032030c0278fca801708dc3e08015268600fc1a680050016003414785bd002d00569a1803f26a600140bc81c1002a06a4125892c802f018c1be809f22ea4a040c7902e801b08dc3e09353009600048b890ab24d607ec0bc936124d1002e00084a10b7a42ac93584470cca40a2002cd4f1706002c13b80048017002c011809b0016008c00180250056005c00684bf030e0944010802704fe08fc17781b2804f000400192e9170600fc349855f08ee0dcc0c9882f0456058c0d7862f0145008e0068025097e05c40c382510046002c25f8189069a009c33a8025005600340c383b107420e8c01a8251047e00bc343808b00a20c02017c19304560b2c0104027805e009600584bf030e03fc13e80351706092c03e8024802f002c25f8187006a2e0c016801701fe092c012c2cb016202dc4b680cf1546042a011cc8d066a06fc03f81628043000497480350096042c2bc8146802f00b400684bf03122e0c12881930456070a006c00b097e05c40c3817b07620e4c1a68035001a00b487e90fb0cfa007c112833d07da43fc88188bd01f20a0c011812b024200ac085400d8016003425f817b07620e4c00b850320fd005e005800d0141004e805901107da404a006c4bf02f60ec41c9834d17060cb44ca81e70026003401081b7002e421a010c0712019005e0db833d2105004e25f83b1065a26540f3834d21fa43ec01890fe801b0034317882d0fa2232406480e5210a359c841400da10e040c807400b970600340098001002e002c014802121f212848694021801a009a00bd343007e0a0c006800b0052000422d8094801b002c014800d04ee0a0c00b828f0bcd00360058029000a005c012800d0942418200bc001201200348404005a6a60012005c01f005211141159343007e058c00581af002e00e42508373051e20bc317803b00fa074c01091868077087c599935303860b2c05b80b108fa033c6c08513021500e6599802d05960d6c05b889508fa4fbc7f7866b20b5005e0008163001605849a1803f035e05ec599835b012616f400080d9020642aa005cb3326a60a0c13f8016800f001c01e8b830015009e1ad80450071002e005803b03f200b2005c00b0a122e0c1208af10385004e22d801280170d34020804717061cbc005931b05c606bc23e849d008600a45968fa7072a009a021cb8325d20124620803f038212a4181400b97061cbc020834d06ea02e496592f9001600a49748e0d007e16f42d8903080170dd49658b830e5e19c401f8043004e002c5ad90b30b96398a023c041069a0d6495f804d005216f4023802726ee03da026c04d25d200fc2de835b044e1cbc16b8c9720610136592824f190e062c0e140499ed205d40bc8049030e03fc12580b500ca02c2024c0ef01a63102020c04100024dac06a8047970619c2020cb830e5e0cac0008043008a414201ec03d000d00660228019281500f62de8b83202a111c847403b81ea01f201cd40b005100de1d883a1043a16dc0bc4035897e06240c38f83020e080c193402b8072035c0a2401187620e841d180c510020042014c5bd028604a405d9022804f011403c936b279d00560ec8014804731cc11f817905ee05da010c001060a09cc0268692803f129404682e2803b353c1d883a10d6a01ac24c801b023e22043d2401b885e01ac24c811f0f4a071405b401780fa070a008c49900b631e2007cb830a122bc4002c24102c2058c9a382f3041625f2000c0090066001430e80010d12006c008800f002e12148e0400f934200161a680111b762e0c01180b300360344008802303ea2dc40bd800f0952001400e87f9088202aa00ec363001600fc042832a801f008423d8475004612fc007817101b602b40b181af03820d8c005803f0625003e2e4801118e6003c00e8091003d008e00d803c80430044639802700424b4c0758c4a8043009c0598011004e07d400d8539004611f400280210ff2176459691c080430044010817904a2009c0fa824b06c6002c01f800f01a23d4c716883905f206bc195935b0bad0086008802703ea0d8c005802103b6040406f8b4316e1009e29c801b000a000405f80f0804314e400d846b04620084015846b002207d4011c36310721fca010c01b000a062c01d80be803f004400781e325c500760088179001e172405e801f0fb1006e008869104de2c4c0d8401592fa3ed40344011804605540078011000a00542de9232802b003c0028011002a2bec00e91d92496496c000801b0c3a00d492e925f06520dd437a840f117222fc010401b803646a200ec007000a004400a8afb003a475492680010c3a0dcc9278919004e367c928401d8cba00746cf8afb000a000430e837511724d0c01f8029035e057c0b1817b04561774207815724c900a61b9882f000a0d8c317808f0576095c892401d8cba2bec00291db1b3e477c1ba874d085a22e465582c0802b00dc0148011001e00147a78109008209bc00a91fb23fa47fc90181cd082e481400e91f6802b001401b804104de00440148f4f0212003c00a90a1214a428c85381cd082e42a400e909c802b00140208011001e011c92981b707ba190c92f8015075e496a023c005006e01047a780110052042400780dd2492190c007800504de495c92c801524aa) (q (ReplayFast.packedGroup 4 0xf6c008801323e20e645c1900c80270d6c1b987dd16fe004c8418403210d004e1a584fb03820734960900e8023412487e81b703290006000904921f643fc87e833d0c6e0d2a000c43d000200a41c18385080247bc84391f30e06045c1a592f323e900360058003001e01f419c82370f82005411b87c106b621d40149343007e0d340028b8302f207040d481af001a01bc8f18c3d0302401a006c02907262e141c1806707d630f2005c00326a60d3433a800f000a2e0c0bb8179076200340bd81c107260d6c11b808100261f543e0834b01ca00b487e4003a6a600140058029268600fc0bc81c1046e1f040d481af02c6092c1bc813107620e841d18035170616f4001801b093201ac08e823104cd000e00085bd26a60d3433a800b005200140bc9343007e070411b87c1035206bc0b1824b026200341bc845507620e4c0bb817b074600d45c1800f0b52004406f85c50005004600085bd26a60d3433a800b005200140bc9343007e070411b87c1035206bc0b1824b026200341bc845507620e4c0bb817b006a2e0c00784d90b02000e08580af18f20c94016800301c640d2006cb83000a004401b88010039002e005800518aa08dc3e08015268600fc1ae81a9035e0df412b85bd005a039a005c23710921f041ad87e710ea4d0c01f80050016) (ReplayFast.packedGroup 1 0x7001200cc00f8001268600fc9a9800502f2070409882370496058c3e0934a8003109c006800b0052000c1a6800f000a0054000839306ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37252 : (runProg 6 (evenMask 217) (s37252,get4 s37252 0) p37252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s37252 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z6810 u37 37),(R u1 Z4 1)⟩,⟨(R u96 Z1238 96),Z4512,Z7738,(R u96 Z1238 96)⟩,⟨Z1996,Z5138,Z1996,Z1996⟩,⟨(R Z2731 u85 85),Z5849,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R Z347 u67 67),Z3672,(R Z6985 u70 70),(R Z347 u67 67)⟩,⟨Z1405,Z4752,(R Z7813 u37 37),Z1405⟩,⟨Z2157,Z5372,Z2157,Z2157⟩,⟨(R u113 Z2924 113),(R Z6090 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 Z659 77),Z3854,Z7125,(R u77 Z659 77)⟩,⟨(R u32 Z1576 32),Z4922,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z5562,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z6424,Z3077,Z3077⟩⟩,⟨⟨(R Z1010 u18 18),Z4096,Z7384,(R Z1010 u18 18)⟩,⟨(R Z1787 u3 3),Z5004,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2428 112),Z5712,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3249,(R Z6616 u37 37),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z6847,Z159⟩,⟨(R (R Z1301 u73 73) u81 81),Z4588,Z7755,(R (R Z1301 u73 73) u81 81)⟩,⟨Z2020,Z5205,Z2020,Z2020⟩,⟨Z2775,Z5870,Z2775,Z2775⟩⟩,⟨⟨(R Z401 u70 70),Z3716,(R Z7003 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1440 96),Z4775,Z7849,(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z5416,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6137 u37 37),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u77 Z707 77),Z3874,Z7142,(R u77 Z707 77)⟩,⟨(R u96 Z1608 96),Z4939,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,Z5584,Z2326,Z2326⟩,⟨Z3121,Z6506,Z3121,Z3121⟩⟩,⟨⟨(R u21 Z1044 21),Z4184,(R Z7597 u37 37),(R u21 Z1044 21)⟩,⟨Z1845,Z5029,Z1845,Z1845⟩,⟨(R u48 Z2465 48),Z5753,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6646,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3555,Z6881,(R u1 Z195 1)⟩,⟨(R u82 (R u74 Z1341 74) 82),Z4659,Z7778,(R u82 (R u74 Z1341 74) 82)⟩,⟨(R u48 Z2045 48),Z5272,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z5996,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z3765,(R Z7023 u70 70),Z522⟩,⟨Z1499,Z4822,Z1499,Z1499⟩,⟨Z2217,Z5504,Z2217,Z2217⟩,⟨(R Z2997 u114 114),Z6166,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z769,Z3987,Z7158,Z769⟩,⟨(R u96 Z1649 96),Z4958,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2348,Z5637,Z2348,Z2348⟩,⟨Z3153,(R Z6540 u37 37),Z3153,Z3153⟩⟩,⟨⟨Z1148,Z4279,(R Z7689 u37 37),Z1148⟩,⟨Z1867,Z5050,Z1867,Z1867⟩,⟨(R u112 Z2484 112),Z5784,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3328,Z6700,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z272,Z3620,(R Z6921 u70 70),Z272⟩,⟨Z1379,Z4719,Z7794,Z1379⟩,⟨Z2084,Z5339,Z2084,Z2084⟩,⟨Z2864,(R Z6050 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z565,Z3820,Z7064,Z565⟩,⟨(R u32 Z1534 32),Z4899,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2238,Z5534,Z2238,Z2238⟩,⟨Z3037,Z6288,Z3037,Z3037⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4044,Z7357,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),Z5671,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3201,Z6574,Z3201,Z3201⟩⟩,⟨⟨(R Z1196 u85 85),Z4384,(R Z7705 u37 37),(R Z1196 u85 85)⟩,⟨(R Z1945 u37 37),Z5078,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5814,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3382,Z6737,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,Z6832,(R u65 Z30 65)⟩,⟨(R u96 Z1245 96),Z4547,(R Z7742 u37 37),(R u96 Z1245 96)⟩,⟨Z2004,Z5157,Z2004,Z2004⟩,⟨Z2750,Z5855,Z2750,Z2750⟩⟩,⟨⟨(R Z352 u67 67),Z3680,(R Z6989 u70 70),(R Z352 u67 67)⟩,⟨Z1409,Z4760,(R Z7817 u37 37),Z1409⟩,⟨Z2164,Z5378,Z2164,Z2164⟩,⟨(R u113 Z2933 113),(R Z6098 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z3858,Z7130,(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1580 32),Z4926,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z5569,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3082,Z6434,Z3082,Z3082⟩⟩,⟨⟨(R u82 Z1017 82),Z4123,Z7578,(R u82 Z1017 82)⟩,⟨Z1796,Z5014,Z1796,Z1796⟩,⟨(R u112 Z2432 112),Z5724,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3253,(R Z6623 u37 37),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3515,(R Z6856 u37 37),(R Z164 u3 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4607,Z7762,(R (R Z1306 u73 73) u81 81)⟩,⟨Z2024,Z5225,Z2024,Z2024⟩,⟨(R Z2782 u114 114),Z5934,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u74 Z497 74),Z3737,(R Z7008 u70 70),(R u74 Z497 74)⟩,⟨(R u96 Z1450 96),Z4789,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5429,Z2189,Z2189⟩,⟨Z2975,Z6141,Z2975,Z2975⟩⟩,⟨⟨(R Z746 u13 13),Z3879,(R Z7146 u37 37),(R Z746 u13 13)⟩,⟨(R u32 Z1632 32),Z4943,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u77 Z2330 77),Z5589,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6516,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4199,Z7601,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1850,Z5033,Z1850,Z1850⟩,⟨(R u112 Z2472 112),Z5761,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6656,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3561,(R Z6890 u70 70),(R u65 Z233 65)⟩,⟨(R u82 Z1348 82),Z4672,Z7782,(R u82 Z1348 82)⟩,⟨(R u112 Z2058 112),Z5291,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2823,Z6004,Z2823,Z2823⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3773,(R Z7029 u70 70),(R (R Z536 u3 3) u9 9)⟩,⟨(R u77 Z1508 77),Z4853,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2224,Z5514,Z2224,Z2224⟩,⟨Z3006,Z6252,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4011,Z7165,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z4969,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z5649,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3157,Z6544,Z3157,Z3157⟩⟩,⟨⟨(R u21 Z1162 21),Z4303,Z7693,(R u21 Z1162 21)⟩,⟨Z1899,Z5056,Z1899,Z1899⟩,⟨(R u113 Z2515 113),Z5788,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z6713 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z310,Z3637,(R Z6960 u70 70),Z310⟩,⟨Z1389,Z4728,(R Z7798 u37 37),Z1389⟩,⟨(R (R Z2109 u9 9) u57 57),Z5346,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2869,(R Z6062 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R Z591 u10 10),Z3826,Z7097,(R Z591 u10 10)⟩,⟨(R u96 Z1548 96),Z4903,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2242,Z5542,Z2242,Z2242⟩,⟨(R Z3046 u115 115),Z6406,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4055,Z7363,(R (R Z957 u3 3) u17 17)⟩,⟨Z1727,Z4990,Z1727,Z1727⟩,⟨(R u112 Z2390 112),Z5689,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3207,Z6584,Z3207,Z3207⟩⟩,⟨⟨(R Z1200 u85 85),Z4407,(R Z7709 u37 37),(R Z1200 u85 85)⟩,⟨Z1955,Z5094,Z1955,Z1955⟩,⟨Z2674,Z5830,Z2674,Z2674⟩,⟨Z3390,Z6741,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3460,Z6836,(R u1 Z42 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4563,(R Z7746 u37 37),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2010,Z5191,Z2010,Z2010⟩,⟨(R (R Z2757 u50 50) u53 53),Z5862,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z359,Z3701,(R Z6994 u70 70),Z359⟩,⟨Z1413,Z4764,Z7821,Z1413⟩,⟨(R u74 Z2169 74),Z5389,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2939 113),Z6118,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,Z3862,Z7134,Z671⟩,⟨(R u96 Z1600 96),Z4930,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2292,Z5575,Z2292,Z2292⟩,⟨Z3101,Z6442,Z3101,Z3101⟩⟩,⟨⟨Z1022,Z4148,Z7583,Z1022⟩,⟨(R (R Z1817 u67 67) u115 115),Z5018,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z5731,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3259,(R Z6628 u37 37),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z186,Z3522,(R Z6860 u37 37),Z186⟩,⟨(R (R Z1328 u10 10) u18 18),Z4619,(R Z7770 u37 37),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2028,Z5237,Z2028,Z2028⟩,⟨Z2787,Z5960,Z2787,Z2787⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3756,(R (R Z7012 u37 37) u70 70),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),Z4805,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,Z5466,Z2202,Z2202⟩,⟨Z2982,Z6148,Z2982,Z2982⟩⟩,⟨⟨(R u77 Z761 77),Z3883,(R Z7150 u37 37),(R u77 Z761 77)⟩,⟨(R u32 Z1639 32),Z4947,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2335,Z5612,Z2335,Z2335⟩,⟨Z3137,Z6526,Z3137,Z3137⟩⟩,⟨⟨(R u21 Z1098 21),Z4228,(R Z7607 u37 37),(R u21 Z1098 21)⟩,⟨Z1854,Z5037,Z1854,Z1854⟩,⟨(R u112 Z2476 112),Z5771,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3320,Z6666,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z260,Z3589,(R Z6894 u70 70),Z260⟩,⟨Z1360,Z4692,Z7786,Z1360⟩,⟨(R u112 Z2067 112),Z5311,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2834 u115 115),Z6016,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z545,Z3795,(R Z7036 u70 70),Z545⟩,⟨(R u32 Z1520 32),Z4860,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,Z5522,Z2229,Z2229⟩,⟨(R (R Z3021 u51 51) u57 57),Z6266,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4019,(R Z7324 u37 37),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z4973,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z5658,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3180,Z6556,Z3180,Z3180⟩⟩,⟨⟨Z1180,Z4355,(R Z7697 u37 37),Z1180⟩,⟨Z1918,Z5061,Z1918,Z1918⟩,⟨Z2628,Z5801,Z2628,Z2628⟩,⟨Z3352,(R Z6722 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3645,(R Z6965 u70 70),(R Z322 u3 3)⟩,⟨Z1396,Z4734,(R Z7802 u37 37),Z1396⟩,⟨Z2121,Z5357,Z2121,Z2121⟩,⟨Z2878,(R (R Z6070 u37 37) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z616,Z3830,Z7104,Z616⟩,⟨(R u96 Z1558 96),Z4907,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z5546,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3051 u115 115),Z6412,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z967,Z4064,(R Z7370 u37 37),Z967⟩,⟨(R Z1737 u50 50),Z4994,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2404 48),Z5700,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3222,(R Z6601 u37 37),Z3222,Z3222⟩⟩,⟨⟨(R u32 Z1216 32),Z4455,Z7718,(R u32 Z1216 32)⟩,⟨Z1967,Z5105,Z1967,Z1967⟩,⟨(R (R Z2678 u114 114) u115 115),Z5835,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3425,Z6747,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3500,Z6842,Z154⟩,⟨Z1281,Z4579,Z7750,Z1281⟩,⟨Z2016,Z5196,Z2016,Z2016⟩,⟨Z2764,Z5866,Z2764,Z2764⟩⟩,⟨⟨Z379,Z3707,(R Z6999 u70 70),Z379⟩,⟨(R u32 Z1425 32),Z4770,Z7825,(R u32 Z1425 32)⟩,⟨Z2176,Z5410,Z2176,Z2176⟩,⟨Z2959,Z6130,Z2959,Z2959⟩⟩,⟨⟨(R Z695 u13 13),Z3869,Z7138,(R Z695 u13 13)⟩,⟨(R u96 Z1604 96),Z4934,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2317 u13 13) u37 37),Z5579,(R (R Z2317 u13 13) u37 37),(R (R Z2317 u13 13) u37 37)⟩,⟨Z3105,Z6496,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z1029 82),Z4168,(R Z7589 u37 37),(R u82 Z1029 82)⟩,⟨Z1828,Z5023,Z1828,Z1828⟩,⟨(R u48 Z2458 48),Z5749,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3264,Z6636,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3530,Z6865,(R (R Z190 u66 66) u67 67)⟩,⟨Z1337,Z4643,(R Z7774 u37 37),Z1337⟩,⟨(R u48 Z2038 48),Z5268,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,Z5986,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3761,(R Z7016 u70 70),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1479,Z4816,Z1479,Z1479⟩,⟨Z2208,Z5478,Z2208,Z2208⟩,⟨Z2991,Z6160,Z2991,Z2991⟩⟩,⟨⟨(R u77 Z765 77),Z3975,Z7154,(R u77 Z765 77)⟩,⟨(R u96 Z1645 96),Z4951,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u77 Z2339 77),Z5619,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3146,Z6536,Z3146,Z3146⟩⟩,⟨⟨(R Z1121 u18 18),Z4251,(R Z7611 u37 37),(R Z1121 u18 18)⟩,⟨Z1859,Z5044,Z1859,Z1859⟩,⟨(R u112 Z2480 112),Z5778,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3324,Z6684,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z265,Z3615,(R Z6898 u70 70),Z265⟩,⟨Z1372,Z4707,Z7790,Z1372⟩,⟨(R u112 Z2074 112),Z5330,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2839 u115 115),Z6024,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3810,(R Z7060 u37 37),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),Z4875,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2233,Z5528,Z2233,Z2233⟩,⟨Z3029,Z6278,Z3029,Z3029⟩⟩,⟨⟨(R u82 Z920 82),Z4031,Z7353,(R u82 Z920 82)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4977,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2376 112),Z5665,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3189,Z6568,Z3189,Z3189⟩⟩,⟨⟨Z1192,Z4367,Z7701,Z1192⟩,⟨Z1923,Z5067,Z1923,Z1923⟩,⟨Z2648,Z5809,Z2648,Z2648⟩,⟨Z3373,(R Z6728 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z330,Z3653,(R Z6970 u70 70),Z330⟩,⟨Z1401,Z4740,(R Z7807 u37 37),Z1401⟩,⟨(R Z2134 u73 73),Z5366,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2890,(R Z6078 u70 70),Z2890,Z2890⟩⟩,⟨⟨(R u77 Z652 77),Z3847,Z7121,(R u77 Z652 77)⟩,⟨Z1570,Z4912,Z1570,Z1570⟩,⟨(R u48 Z2260 48),Z5550,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3060,(R Z6418 u37 37),Z3060,Z3060⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4080,(R Z7375 u37 37),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1762 u66 66) u114 114),Z4999,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2408 48),Z5706,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3234,(R Z6606 u37 37),Z3234,Z3234⟩⟩,⟨⟨(R u96 Z1229 96),Z4499,Z7734,(R u96 Z1229 96)⟩,⟨(R Z1974 u70 70),Z5111,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2713 113),Z5841,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3432,Z6773,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3439,Z6829,(R u1 Z7 1)⟩,⟨(R u96 Z1241 96),Z4520,Z7739,(R u96 Z1241 96)⟩,⟨(R Z1998 u37 37),Z5140,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2734,Z5850,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u67 67),Z3674,(R Z6986 u70 70),(R Z348 u67 67)⟩,⟨Z1406,Z4754,(R Z7814 u37 37),Z1406⟩,⟨(R Z2158 u10 10),Z5374,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2927 113),(R Z6092 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u77 Z660 77),Z3855,Z7126,(R u77 Z660 77)⟩,⟨(R u32 Z1577 32),Z4923,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z5563,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,Z6426,Z3078,Z3078⟩⟩,⟨⟨Z1014,Z4111,Z7386,Z1014⟩,⟨(R (R Z1788 u3 3) u51 51),Z5006,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),Z5714,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3250,(R Z6620 u37 37),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z160,Z3510,(R Z6848 u37 37),Z160⟩,⟨(R Z1302 u81 81),Z4591,Z7757,(R Z1302 u81 81)⟩,⟨Z2021,Z5212,Z2021,Z2021⟩,⟨Z2776,Z5871,Z2776,Z2776⟩⟩,⟨⟨(R Z403 u70 70),Z3719,(R Z7004 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1444 96),Z4777,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2181 74),Z5417,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6138 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z724,Z3875,Z7143,Z724⟩,⟨Z1624,Z4940,Z1624,Z1624⟩,⟨Z2327,Z5585,Z2327,Z2327⟩,⟨(R (R Z3126 u53 53) u57 57),Z6508,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u21 Z1056 21),Z4187,Z7598,(R u21 Z1056 21)⟩,⟨Z1846,Z5030,Z1846,Z1846⟩,⟨(R u48 Z2467 48),Z5757,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6648,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3557,Z6883,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u82 Z1342 82),Z4663,Z7779,(R u82 Z1342 82)⟩,⟨(R u48 Z2047 48),Z5274,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2815,(R Z5998 u37 37),Z2815,Z2815⟩⟩,⟨⟨Z531,Z3767,(R Z7024 u70 70),Z531⟩,⟨(R u77 Z1502 77),Z4825,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2218,Z5505,Z2218,Z2218⟩,⟨(R Z2998 u114 114),Z6242,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z770,Z3999,Z7159,Z770⟩,⟨(R u96 Z1650 96),Z4966,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z5638,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3154,Z6541,Z3154,Z3154⟩⟩,⟨⟨(R u21 Z1149 21),Z4283,Z7690,(R u21 Z1149 21)⟩,⟨Z1868,Z5052,Z1868,Z1868⟩,⟨(R u112 Z2485 112),Z5785,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3331,Z6704,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z300,Z3632,(R (R Z6924 u37 37) u70 70),Z300⟩,⟨Z1380,Z4720,Z7795,Z1380⟩,⟨(R Z2105 u9 9),Z5342,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2865,(R Z6052 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z574,Z3821,Z7065,Z574⟩,⟨(R u32 Z1535 32),Z4900,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2239,Z5536,Z2239,Z2239⟩,⟨Z3038,Z6289,Z3038,Z3038⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4047,Z7358,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4983,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z5678,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3202,Z6577,Z3202,Z3202⟩⟩,⟨⟨(R Z1197 u85 85),Z4388,(R Z7706 u37 37),(R Z1197 u85 85)⟩,⟨Z1950,Z5080,Z1950,Z1950⟩,⟨Z2671,Z5815,Z2671,Z2671⟩,⟨Z3384,Z6738,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3455,Z6833,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1247 96),Z4551,(R Z7743 u37 37),(R u96 Z1247 96)⟩,⟨Z2006,Z5164,Z2006,Z2006⟩,⟨Z2754,Z5858,Z2754,Z2754⟩⟩,⟨⟨Z353,Z3682,(R Z6990 u70 70),Z353⟩,⟨Z1410,Z4761,Z7818,Z1410⟩,⟨(R u74 Z2166 74),Z5379,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2934 113),Z6105,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z3859,Z7131,(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1581 32),Z4927,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z5570,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3092,Z6436,Z3092,Z3092⟩⟩,⟨⟨(R u82 Z1018 82),Z4124,Z7579,(R u82 Z1018 82)⟩,⟨(R Z1812 u115 115),Z5015,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2433 112),Z5727,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3254,(R Z6624 u37 37),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3517,(R Z6857 u37 37),(R Z165 u3 3)⟩,⟨Z1307,Z4611,Z7764,Z1307⟩,⟨Z2025,Z5227,Z2025,Z2025⟩,⟨(R Z2783 u114 114),(R Z5954 u70 70),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u74 Z498 74),Z3738,(R (R Z7009 u37 37) u70 70),(R u74 Z498 74)⟩,⟨(R u96 Z1451 96),Z4793,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z5453,Z2191,Z2191⟩,⟨Z2976,Z6142,Z2976,Z2976⟩⟩,⟨⟨(R Z747 u13 13),Z3880,(R Z7147 u37 37),(R Z747 u13 13)⟩,⟨(R u32 Z1634 32),Z4944,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2332,Z5597,Z2332,Z2332⟩,⟨Z3132,Z6518,Z3132,Z3132⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4207,Z7604,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1851,Z5034,Z1851,Z1851⟩,⟨(R u112 Z2473 112),Z5764,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3317,Z6657,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3564,(R Z6891 u70 70),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4683,Z7783,(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u112 Z2061 112),Z5308,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2827,Z6006,Z2827,Z2827⟩⟩,⟨⟨(R Z537 u3 3),Z3774,(R Z7032 u70 70),(R Z537 u3 3)⟩,⟨(R u77 Z1511 77),Z4857,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2226,Z5518,Z2226,Z2226⟩,⟨Z3009,Z6255,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4012,Z7167,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z4970,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z5651,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3158,Z6546,Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1163 21),Z4307,Z7694,(R u21 Z1163 21)⟩,⟨Z1901,Z5057,Z1901,Z1901⟩,⟨(R u113 Z2516 113),Z5795,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R Z6715 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z315,Z3639,(R Z6961 u70 70),Z315⟩,⟨Z1390,Z4731,(R Z7799 u37 37),Z1390⟩,⟨Z2110,Z5347,Z2110,Z2110⟩,⟨Z2870,(R Z6064 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u74 Z593 74),Z3827,Z7098,(R u74 Z593 74)⟩,⟨(R u96 Z1549 96),Z4904,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2243 48),Z5543,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3047 u115 115),Z6408,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4056,Z7364,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1733 u50 50),Z4991,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2401,Z5690,Z2401,Z2401⟩,⟨Z3208,Z6585,Z3208,Z3208⟩⟩,⟨⟨Z1201,Z4411,(R Z7710 u37 37),Z1201⟩,⟨Z1956,Z5096,Z1956,Z1956⟩,⟨(R (R Z2675 u114 114) u115 115),Z5831,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3394,Z6742,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3462,Z6837,Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4568,(R Z7747 u37 37),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2013,Z5192,Z2013,Z2013⟩,⟨(R (R Z2759 u50 50) u53 53),Z5863,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z360,Z3703,(R Z6995 u70 70),Z360⟩,⟨(R u32 Z1414 32),Z4765,Z7822,(R u32 Z1414 32)⟩,⟨Z2170,Z5391,Z2170,Z2170⟩,⟨Z2942,Z6120,Z2942,Z2942⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z3863,Z7135,(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1601 96),Z4931,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,Z5576,Z2295,Z2295⟩,⟨Z3102,Z6444,Z3102,Z3102⟩⟩,⟨⟨Z1025,Z4152,Z7584,Z1025⟩,⟨Z1818,Z5019,Z1818,Z1818⟩,⟨(R u112 Z2437 112),Z5743,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3260,Z6630,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z187,Z3524,(R Z6861 u37 37),Z187⟩,⟨(R Z1330 u10 10),Z4620,(R Z7771 u37 37),(R Z1330 u10 10)⟩,⟨Z2029,Z5252,Z2029,Z2029⟩,⟨Z2795,Z5966,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3758,(R (R Z7013 u37 37) u70 70),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z4807,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z5467,Z2203,Z2203⟩,⟨Z2984,Z6150,Z2984,Z2984⟩⟩,⟨⟨(R u77 Z762 77),Z3884,(R Z7151 u37 37),(R u77 Z762 77)⟩,⟨(R u32 Z1642 32),Z4948,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u77 Z2336 77),Z5615,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3138,Z6528,Z3138,Z3138⟩⟩,⟨⟨(R u21 Z1103 21),Z4232,(R Z7608 u37 37),(R u21 Z1103 21)⟩,⟨Z1856,Z5040,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z5774,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3321,Z6668,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z261,Z3595,(R Z6895 u70 70),Z261⟩,⟨Z1362,Z4695,Z7787,Z1362⟩,⟨(R u112 Z2070 112),Z5312,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2835 u115 115),Z6018,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z548,Z3797,Z7057,Z548⟩,⟨(R u32 Z1521 32),Z4861,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2230,Z5524,Z2230,Z2230⟩,⟨(R (R Z3023 u51 51) u57 57),Z6268,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4023,Z7343,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z4974,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z5660,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3181,Z6560,Z3181,Z3181⟩⟩,⟨⟨Z1181,Z4359,Z7698,Z1181⟩,⟨Z1919,Z5063,Z1919,Z1919⟩,⟨Z2645,Z5803,Z2645,Z2645⟩,⟨Z3353,(R (R Z6723 u37 37) u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3647,(R Z6966 u70 70),(R Z323 u3 3)⟩,⟨Z1397,Z4736,(R Z7803 u37 37),Z1397⟩,⟨Z2130,Z5358,Z2130,Z2130⟩,⟨Z2879,(R (R Z6072 u37 37) u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u77 Z646 77),Z3831,Z7118,(R u77 Z646 77)⟩,⟨(R u96 Z1559 96),Z4909,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z5547,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z6413,Z3052,Z3052⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4067,(R Z7371 u37 37),(R (R Z984 u81 81) u115 115)⟩,⟨Z1749,Z4995,Z1749,Z1749⟩,⟨(R u48 Z2405 48),Z5701,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3223,(R Z6602 u37 37),Z3223,Z3223⟩⟩,⟨⟨(R u32 Z1218 32),Z4463,Z7723,(R u32 Z1218 32)⟩,⟨Z1971,Z5106,Z1971,Z1971⟩,⟨(R Z2679 u115 115),Z5836,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3427,Z6768,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3501,Z6844,Z155⟩,⟨Z1284,Z4583,Z7751,Z1284⟩,⟨Z2017,Z5197,Z2017,Z2017⟩,⟨Z2768,Z5867,Z2768,Z2768⟩⟩,⟨⟨Z385,Z3708,(R Z7000 u70 70),Z385⟩,⟨(R u32 Z1426 32),Z4771,Z7827,(R u32 Z1426 32)⟩,⟨(R u74 Z2177 74),Z5411,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2962,Z6132,Z2962,Z2962⟩⟩,⟨⟨(R Z697 u10 10),Z3870,Z7139,(R Z697 u10 10)⟩,⟨(R u96 Z1605 96),Z4935,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2318 u13 13),Z5580,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3108,Z6500,Z3108,Z3108⟩⟩,⟨⟨(R u82 Z1030 82),Z4172,Z7590,(R u82 Z1030 82)⟩,⟨Z1834,Z5024,Z1834,Z1834⟩,⟨(R u48 Z2460 48),Z5750,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6638,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3531,Z6867,(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 Z1338 82),Z4644,(R Z7775 u37 37),(R u82 Z1338 82)⟩,⟨(R u48 Z2039 48),Z5269,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z5990,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z512,Z3762,(R Z7018 u70 70),Z512⟩,⟨(R u21 Z1484 21),Z4817,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2209,Z5480,Z2209,Z2209⟩,⟨(R Z2993 u114 114),Z6162,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u77 Z766 77),Z3980,Z7155,(R u77 Z766 77)⟩,⟨(R u96 Z1646 96),Z4952,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u77 Z2340 77),Z5620,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3147,(R Z6537 u37 37),Z3147,Z3147⟩⟩,⟨⟨(R u82 Z1134 82),Z4252,Z7614,(R u82 Z1134 82)⟩,⟨Z1860,Z5045,Z1860,Z1860⟩,⟨(R u112 Z2481 112),Z5780,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3325,Z6692,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z267,Z3616,(R Z6899 u70 70),Z267⟩,⟨Z1374,Z4711,Z7791,Z1374⟩,⟨(R u112 Z2076 112),Z5332,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6028,Z2840,Z2840⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3813,Z7061,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z4877,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,Z5529,Z2235,Z2235⟩,⟨Z3031,Z6280,Z3031,Z3031⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4035,(R Z7354 u37 37),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4978,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2377 112),Z5666,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3190,(R Z6569 u37 37),Z3190,Z3190⟩⟩,⟨⟨Z1193,Z4375,Z7702,Z1193⟩,⟨Z1924,Z5069,Z1924,Z1924⟩,⟨(R (R Z2649 u50 50) u51 51),Z5811,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3375,(R Z6729 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z334,Z3654,(R Z6982 u70 70),Z334⟩,⟨Z1402,Z4742,(R Z7810 u37 37),Z1402⟩,⟨(R Z2135 u73 73),Z5367,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2891,(R Z6080 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u77 Z653 77),Z3850,Z7122,(R u77 Z653 77)⟩,⟨Z1572,Z4913,Z1572,Z1572⟩,⟨(R u48 Z2261 48),Z5557,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3066,(R Z6419 u37 37),Z3066,Z3066⟩⟩,⟨⟨Z989,Z4084,(R Z7376 u37 37),Z989⟩,⟨(R (R Z1763 u66 66) u114 114),Z5000,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2409 48),Z5707,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3235,(R Z6608 u37 37),Z3235,Z3235⟩⟩,⟨⟨(R u96 Z1232 96),Z4503,Z7735,(R u96 Z1232 96)⟩,⟨(R Z1975 u70 70),Z5114,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 Z2718 113),Z5842,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3433,Z6777,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3451,Z6830,(R u1 Z14 1)⟩,⟨(R u96 Z1242 96),Z4539,Z7740,(R u96 Z1242 96)⟩,⟨(R Z1999 u37 37),Z5142,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2748,Z5852,Z2748,Z2748⟩⟩,⟨⟨(R Z349 u67 67),Z3675,(R Z6987 u70 70),(R Z349 u67 67)⟩,⟨Z1407,Z4757,(R Z7815 u37 37),Z1407⟩,⟨(R Z2159 u10 10),Z5375,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2928 113),(R Z6094 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u77 Z664 77),Z3856,Z7128,(R u77 Z664 77)⟩,⟨(R u32 Z1578 32),Z4924,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z5564,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,Z6428,Z3080,Z3080⟩⟩,⟨⟨(R Z1015 u18 18),Z4119,Z7388,(R Z1015 u18 18)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5012,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2430 112),Z5715,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3251,(R Z6621 u37 37),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3512,Z6849,(R Z162 u3 3)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4600,Z7758,(R (R Z1304 u73 73) u81 81)⟩,⟨Z2022,Z5213,Z2022,Z2022⟩,⟨Z2780,Z5872,Z2780,Z2780⟩⟩,⟨⟨Z404,Z3733,(R Z7005 u70 70),Z404⟩,⟨(R u96 Z1445 96),Z4778,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),Z5422,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6139 u37 37),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z741,Z3876,Z7144,Z741⟩,⟨(R u32 Z1628 32),Z4941,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2328 77),Z5586,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6510,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4188,Z7599,(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1847,Z5031,Z1847,Z1847⟩,⟨(R u48 Z2469 48),Z5759,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6650,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3559,(R Z6885 u70 70),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1343 74),Z4667,Z7780,(R u74 Z1343 74)⟩,⟨(R u48 Z2048 48),Z5277,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2821,(R Z6000 u37 37),Z2821,Z2821⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3769,(R Z7025 u70 70),(R (R Z533 u3 3) u9 9)⟩,⟨(R u77 Z1504 77),Z4843,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2219,Z5508,Z2219,Z2219⟩,⟨Z2999,Z6244,Z2999,Z2999⟩⟩,⟨⟨Z775,Z4003,Z7161,Z775⟩,⟨(R u96 Z1651 96),Z4967,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),Z5642,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3155,Z6542,Z3155,Z3155⟩⟩,⟨⟨(R u21 Z1160 21),Z4295,Z7691,(R u21 Z1160 21)⟩,⟨Z1869,Z5053,Z1869,Z1869⟩,⟨(R u112 Z2487 112),Z5786,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3333,Z6708,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z308,Z3633,(R Z6928 u70 70),Z308⟩,⟨Z1385,Z4723,Z7796,Z1385⟩,⟨(R (R Z2107 u9 9) u57 57),Z5344,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2866,(R Z6058 u70 70),Z2866,Z2866⟩⟩,⟨⟨(R Z588 u10 10),Z3823,Z7066,(R Z588 u10 10)⟩,⟨(R u96 Z1546 96),Z4901,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2240,Z5538,Z2240,Z2240⟩,⟨Z3041,Z6290,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4048,Z7360,Z936⟩,⟨Z1712,Z4985,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z5679,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3205,Z6578,Z3205,Z3205⟩⟩,⟨⟨(R Z1198 u85 85),Z4392,(R Z7707 u37 37),(R Z1198 u85 85)⟩,⟨Z1951,Z5082,Z1951,Z1951⟩,⟨Z2672,Z5816,Z2672,Z2672⟩,⟨Z3385,Z6739,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3456,Z6834,(R u1 Z36 1)⟩,⟨Z1254,Z4556,(R Z7744 u37 37),Z1254⟩,⟨Z2007,Z5188,Z2007,Z2007⟩,⟨(R (R Z2755 u50 50) u53 53),Z5859,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3684,(R Z6992 u70 70),Z354⟩,⟨Z1411,Z4762,Z7819,Z1411⟩,⟨Z2167,Z5380,Z2167,Z2167⟩,⟨(R u113 Z2936 113),Z6106,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z3860,Z7132,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1582 32),Z4928,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),Z5571,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,Z6438,Z3099,Z3099⟩⟩,⟨⟨(R u82 Z1019 82),Z4132,(R Z7580 u37 37),(R u82 Z1019 82)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5016,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),Z5728,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3255,(R Z6625 u37 37),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z184,Z3519,(R Z6858 u37 37),Z184⟩,⟨Z1311,Z4615,Z7765,Z1311⟩,⟨Z2026,Z5231,Z2026,Z2026⟩,⟨(R Z2785 u114 114),(R Z5956 u70 70),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z3739,(R (R Z7010 u37 37) u70 70),(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z4799,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z5454,Z2193,Z2193⟩,⟨Z2978,Z6144,Z2978,Z2978⟩⟩,⟨⟨(R Z748 u13 13),Z3881,(R Z7148 u37 37),(R Z748 u13 13)⟩,⟨(R u32 Z1636 32),Z4945,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z5610,Z2333,Z2333⟩,⟨Z3133,Z6520,Z3133,Z3133⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4216,(R Z7605 u37 37),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1852,Z5035,Z1852,Z1852⟩,⟨(R u112 Z2474 112),Z5765,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z258,Z3566,(R Z6892 u70 70),Z258⟩,⟨(R u82 Z1351 82),Z4688,Z7784,(R u82 Z1351 82)⟩,⟨(R u112 Z2064 112),Z5309,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2829,Z6008,Z2829,Z2829⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3793,(R Z7033 u70 70),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z4858,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2227,Z5519,Z2227,Z2227⟩,⟨Z3018,(R Z6262 u37 37),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4015,Z7168,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z4971,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z5652,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3163,Z6548,Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1164 21),Z4308,Z7695,(R u21 Z1164 21)⟩,⟨Z1906,Z5058,Z1906,Z1906⟩,⟨(R u113 Z2518 113),Z5797,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3341,(R Z6720 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z320,Z3641,(R Z6962 u70 70),Z320⟩,⟨Z1394,Z4732,(R Z7800 u37 37),Z1394⟩,⟨Z2112,Z5353,Z2112,Z2112⟩,⟨Z2872,(R Z6066 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u74 Z594 74),Z3828,(R Z7099 u37 37),(R u74 Z594 74)⟩,⟨(R u96 Z1556 96),Z4905,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2247 48),Z5544,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3049 u115 115),Z6409,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4060,Z7367,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1735 u50 50),Z4992,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2402 48),Z5692,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3210,Z6588,Z3210,Z3210⟩⟩,⟨⟨(R u32 Z1210 32),Z4415,(R Z7711 u37 37),(R u32 Z1210 32)⟩,⟨Z1958,Z5098,Z1958,Z1958⟩,⟨(R (R Z2676 u114 114) u115 115),Z5832,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3395,Z6744,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3467,(R Z6840 u37 37),Z152⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4575,Z7748,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2014,Z5194,Z2014,Z2014⟩,⟨Z2762,Z5864,Z2762,Z2762⟩⟩,⟨⟨Z366,Z3704,(R Z6997 u70 70),Z366⟩,⟨(R u32 Z1420 32),Z4767,Z7823,(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),Z5393,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2946,Z6126,Z2946,Z2946⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z3866,Z7136,(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1602 96),Z4932,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2307,Z5577,Z2307,Z2307⟩,⟨Z3103,Z6445,Z3103,Z3103⟩⟩,⟨⟨(R u82 Z1027 82),Z4160,Z7586,(R u82 Z1027 82)⟩,⟨Z1821,Z5020,Z1821,Z1821⟩,⟨(R u48 Z2456 48),Z5744,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3261,Z6632,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3525,(R Z6862 u37 37),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1333 u10 10) u18 18),Z4635,(R Z7772 u37 37),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2030,Z5258,Z2030,Z2030⟩,⟨Z2796,Z5978,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3759,(R (R Z7014 u37 37) u70 70),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1466,Z4812,Z1466,Z1466⟩,⟨Z2204,Z5470,Z2204,Z2204⟩,⟨Z2985,Z6154,Z2985,Z2985⟩⟩,⟨⟨(R u77 Z763 77),Z3885,Z7152,(R u77 Z763 77)⟩,⟨(R u96 Z1643 96),Z4949,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u77 Z2337 77),Z5616,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3143,Z6532,Z3143,Z3143⟩⟩,⟨⟨(R u21 Z1104 21),Z4239,(R Z7609 u37 37),(R u21 Z1104 21)⟩,⟨Z1857,Z5041,Z1857,Z1857⟩,⟨(R u112 Z2478 112),Z5776,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3322,Z6672,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z262,Z3613,(R Z6896 u70 70),Z262⟩,⟨Z1363,Z4699,Z7788,Z1363⟩,⟨(R u112 Z2071 112),Z5327,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2836 u115 115),Z6020,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z557,Z3799,Z7058,Z557⟩,⟨(R u32 Z1522 32),Z4868,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2231,Z5525,Z2231,Z2231⟩,⟨(R (R Z3025 u51 51) u57 57),Z6270,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4027,(R Z7345 u37 37),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1659,Z4975,Z1659,Z1659⟩,⟨(R u48 Z2364 48),Z5661,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3182,Z6564,Z3182,Z3182⟩⟩,⟨⟨Z1184,Z4363,Z7699,Z1184⟩,⟨Z1920,Z5064,Z1920,Z1920⟩,⟨Z2646,Z5805,Z2646,Z2646⟩,⟨Z3357,(R Z6725 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3649,(R Z6967 u70 70),(R Z326 u3 3)⟩,⟨Z1398,Z4737,(R Z7804 u37 37),Z1398⟩,⟨(R Z2131 u73 73),Z5362,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2887,(R Z6074 u70 70),Z2887,Z2887⟩⟩,⟨⟨(R u77 Z647 77),Z3832,Z7119,(R u77 Z647 77)⟩,⟨(R u96 Z1560 96),Z4910,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),Z5548,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,Z6416,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4068,(R Z7373 u37 37),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u114 114),Z4996,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2406 48),Z5703,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3224,(R Z6603 u37 37),Z3224,Z3224⟩⟩,⟨⟨(R u32 Z1219 32),Z4483,Z7728,(R u32 Z1219 32)⟩,⟨(R Z1972 u70 70),Z5107,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u113 Z2708 113),Z5837,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3428,Z6770,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3503,Z6845,Z156⟩,⟨Z1287,Z4584,Z7752,Z1287⟩,⟨Z2018,Z5198,Z2018,Z2018⟩,⟨Z2770,Z5868,Z2770,Z2770⟩⟩,⟨⟨Z386,Z3710,(R (R Z7001 u37 37) u70 70),Z386⟩,⟨(R u32 Z1431 32),Z4773,Z7828,(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),Z5413,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2965,Z6133,Z2965,Z2965⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z3871,Z7140,(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1606 96),Z4936,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2319 u13 13) u37 37),Z5581,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3109,(R Z6502 u37 37),Z3109,Z3109⟩⟩,⟨⟨(R u82 Z1031 82),Z4175,Z7593,(R u82 Z1031 82)⟩,⟨Z1839,Z5027,Z1839,Z1839⟩,⟨(R u48 Z2461 48),Z5751,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6640,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3533,Z6876,(R Z192 u67 67)⟩,⟨(R u74 Z1339 74),Z4647,Z7776,(R u74 Z1339 74)⟩,⟨(R u48 Z2041 48),Z5270,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z5992,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z518,Z3763,(R Z7020 u70 70),Z518⟩,⟨(R Z1489 u13 13),Z4818,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2212,Z5484,Z2212,Z2212⟩,⟨(R Z2994 u114 114),Z6164,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z767,Z3983,Z7156,Z767⟩,⟨(R u96 Z1647 96),Z4956,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2341 77),Z5623,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3150,(R Z6538 u37 37),Z3150,Z3150⟩⟩,⟨⟨(R u82 Z1139 82),Z4255,Z7623,(R u82 Z1139 82)⟩,⟨Z1865,Z5046,Z1865,Z1865⟩,⟨(R u112 Z2482 112),Z5781,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3326,Z6694,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z269,Z3618,(R Z6900 u70 70),Z269⟩,⟨Z1375,Z4715,Z7792,Z1375⟩,⟨Z2079,Z5336,Z2079,Z2079⟩,⟨Z2841,(R Z6029 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R Z563 u67 67),Z3816,Z7062,(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),Z4882,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z5530,Z2236,Z2236⟩,⟨Z3032,Z6284,Z3032,Z3032⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4039,Z7355,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4979,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),Z5667,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3191,(R Z6570 u37 37),Z3191,Z3191⟩⟩,⟨⟨Z1194,Z4379,Z7703,Z1194⟩,⟨Z1943,Z5072,Z1943,Z1943⟩,⟨(R (R Z2650 u50 50) u51 51),Z5812,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3378,(R Z6730 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z336,Z3658,(R Z6983 u70 70),Z336⟩,⟨Z1403,Z4745,(R Z7811 u37 37),Z1403⟩,⟨Z2136,Z5368,Z2136,Z2136⟩,⟨Z2892,(R Z6084 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R u77 Z654 77),Z3852,Z7123,(R u77 Z654 77)⟩,⟨(R u32 Z1573 32),Z4915,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),Z5558,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,(R Z6420 u37 37),Z3067,Z3067⟩⟩,⟨⟨Z996,Z4088,Z7379,Z996⟩,⟨Z1765,Z5001,Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z5710,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3236,(R Z6612 u37 37),Z3236,Z3236⟩⟩,⟨⟨(R u96 Z1235 96),Z4507,Z7736,(R u96 Z1235 96)⟩,⟨(R Z1976 u70 70),Z5132,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u113 Z2719 113),Z5845,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3434,Z6807,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3452,(R Z6831 u37 37),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1244 96),Z4543,(R Z7741 u37 37),(R u96 Z1244 96)⟩,⟨(R Z2001 u37 37),Z5144,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2749,Z5853,Z2749,Z2749⟩⟩,⟨⟨(R Z351 u67 67),Z3677,(R Z6988 u70 70),(R Z351 u67 67)⟩,⟨Z1408,Z4758,(R Z7816 u37 37),Z1408⟩,⟨(R Z2162 u10 10),Z5376,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2930 113),(R Z6096 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z3857,(R Z7129 u37 37),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1579 32),Z4925,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z5565,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3081,Z6432,Z3081,Z3081⟩⟩,⟨⟨(R u82 Z1016 82),Z4120,Z7393,(R u82 Z1016 82)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5013,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),Z5716,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3252,(R Z6622 u37 37),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3514,Z6855,(R Z163 u3 3)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4604,Z7761,(R (R Z1305 u73 73) u81 81)⟩,⟨Z2023,Z5223,Z2023,Z2023⟩,⟨(R Z2781 u114 114),Z5930,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z405 u70 70),Z3735,(R Z7007 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1446 96),Z4782,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,Z5427,Z2183,Z2183⟩,⟨Z2973,(R Z6140 u37 37),Z2973,Z2973⟩⟩,⟨⟨Z742,Z3878,(R Z7145 u37 37),Z742⟩,⟨(R u32 Z1630 32),Z4942,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2329,Z5588,Z2329,Z2329⟩,⟨(R (R Z3130 u53 53) u57 57),Z6512,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4195,Z7600,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1848,Z5032,Z1848,Z1848⟩,⟨(R u48 Z2471 48),Z5760,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6652,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3560,(R Z6888 u70 70),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4671,Z7781,(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u48 Z2050 48),Z5279,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2822,Z6002,Z2822,Z2822⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3771,(R Z7026 u70 70),(R (R Z534 u3 3) u9 9)⟩,⟨Z1505,Z4848,Z1505,Z1505⟩,⟨Z2223,Z5511,Z2223,Z2223⟩,⟨Z3005,Z6250,Z3005,Z3005⟩⟩,⟨⟨Z777,Z4008,Z7162,Z777⟩,⟨(R u96 Z1652 96),Z4968,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z5646,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3156,Z6543,Z3156,Z3156⟩⟩,⟨⟨(R u21 Z1161 21),Z4299,Z7692,(R u21 Z1161 21)⟩,⟨Z1870,Z5055,Z1870,Z1870⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5787,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3335,Z6712,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z309,Z3635,(R Z6930 u70 70),Z309⟩,⟨Z1388,Z4727,(R Z7797 u37 37),Z1388⟩,⟨(R (R Z2108 u9 9) u57 57),Z5345,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2867,(R Z6060 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z590,Z3825,Z7067,Z590⟩,⟨(R u96 Z1547 96),Z4902,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2241,Z5541,Z2241,Z2241⟩,⟨Z3044,Z6292,Z3044,Z3044⟩⟩,⟨⟨Z941,Z4052,(R Z7362 u37 37),Z941⟩,⟨Z1723,Z4986,Z1723,Z1723⟩,⟨(R u112 Z2389 112),Z5681,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3206,Z6580,Z3206,Z3206⟩⟩,⟨⟨Z1199,Z4403,(R Z7708 u37 37),Z1199⟩,⟨Z1953,Z5092,Z1953,Z1953⟩,⟨Z2673,Z5828,Z2673,Z2673⟩,⟨Z3388,(R Z6740 u37 37),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,Z6835,(R u1 Z39 1)⟩,⟨Z1255,Z4560,(R Z7745 u37 37),Z1255⟩,⟨Z2009,Z5189,Z2009,Z2009⟩,⟨(R (R Z2756 u50 50) u53 53),Z5861,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z357,Z3699,(R (R Z6993 u37 37) u70 70),Z357⟩,⟨Z1412,Z4763,Z7820,Z1412⟩,⟨Z2168,Z5381,Z2168,Z2168⟩,⟨(R u113 Z2937 113),Z6108,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z3861,Z7133,(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1599 96),Z4929,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),Z5574,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3100,Z6440,Z3100,Z3100⟩⟩,⟨⟨Z1021,Z4140,Z7582,Z1021⟩,⟨(R (R Z1815 u67 67) u115 115),Z5017,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),Z5730,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3258,(R Z6626 u37 37),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z185,Z3521,(R Z6859 u37 37),Z185⟩,⟨Z1314,Z4616,(R Z7769 u37 37),Z1314⟩,⟨Z2027,Z5234,Z2027,Z2027⟩,⟨(R Z2786 u114 114),Z5958,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 Z504 74),Z3741,(R (R Z7011 u37 37) u70 70),(R u74 Z504 74)⟩,⟨(R u96 Z1456 96),Z4803,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,Z5464,Z2201,Z2201⟩,⟨Z2979,Z6146,Z2979,Z2979⟩⟩,⟨⟨Z749,Z3882,(R Z7149 u37 37),Z749⟩,⟨(R u32 Z1637 32),Z4946,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u77 Z2334 77),Z5611,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3135,Z6524,Z3135,Z3135⟩⟩,⟨⟨Z1095,Z4220,(R Z7606 u37 37),Z1095⟩,⟨Z1853,Z5036,Z1853,Z1853⟩,⟨(R u112 Z2475 112),Z5767,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z259,Z3572,(R (R Z6893 u37 37) u70 70),Z259⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4691,Z7785,(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u112 Z2065 112),Z5310,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,Z6012,Z2833,Z2833⟩⟩,⟨⟨Z544,Z3794,(R Z7034 u70 70),Z544⟩,⟨Z1519,Z4859,Z1519,Z1519⟩,⟨Z2228,Z5520,Z2228,Z2228⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6264 u37 37),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4016,Z7172,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z4972,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z5653,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3165,Z6552,Z3165,Z3165⟩⟩,⟨⟨Z1167,Z4348,Z7696,Z1167⟩,⟨Z1911,Z5059,Z1911,Z1911⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z5800,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3351,(R Z6721 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3644,(R (R Z6963 u37 37) u70 70),(R Z321 u3 3)⟩,⟨Z1395,Z4733,(R Z7801 u37 37),Z1395⟩,⟨Z2115,Z5356,Z2115,Z2115⟩,⟨Z2873,(R Z6068 u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u74 Z595 74),Z3829,Z7100,(R u74 Z595 74)⟩,⟨(R u96 Z1557 96),Z4906,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2248 48),Z5545,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3050 u115 115),Z6410,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4063,Z7368,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1736 u50 50),Z4993,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2403 48),Z5697,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3211,Z6592,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z1215 32),Z4419,Z7714,(R u32 Z1215 32)⟩,⟨Z1962,Z5101,Z1962,Z1962⟩,⟨(R (R Z2677 u114 114) u115 115),Z5833,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3424,Z6746,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3498,Z6841,Z153⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4576,Z7749,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2015,Z5195,Z2015,Z2015⟩,⟨Z2763,Z5865,Z2763,Z2763⟩⟩,⟨⟨Z378,Z3706,(R Z6998 u70 70),Z378⟩,⟨(R u32 Z1424 32),Z4769,Z7824,(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z5394,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2958,Z6129,Z2958,Z2958⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3868,(R Z7137 u37 37),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1603 96),Z4933,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2316 u37 37),Z5578,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3104,Z6448,Z3104,Z3104⟩⟩,⟨⟨(R u82 Z1028 82),Z4164,Z7588,(R u82 Z1028 82)⟩,⟨Z1822,Z5021,Z1822,Z1822⟩,⟨(R u48 Z2457 48),Z5748,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3262,Z6634,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3528,Z6863,(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1336 74),Z4639,(R Z7773 u37 37),(R u74 Z1336 74)⟩,⟨(R u48 Z2032 48),Z5262,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2797,Z5980,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3760,(R (R Z7015 u37 37) u70 70),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1471 21),Z4814,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2205,Z5473,Z2205,Z2205⟩,⟨Z2988,Z6156,Z2988,Z2988⟩⟩,⟨⟨(R u77 Z764 77),Z3886,Z7153,(R u77 Z764 77)⟩,⟨(R u96 Z1644 96),Z4950,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,Z5618,Z2338,Z2338⟩,⟨Z3144,Z6534,Z3144,Z3144⟩⟩,⟨⟨(R u21 Z1105 21),Z4243,(R Z7610 u37 37),(R u21 Z1105 21)⟩,⟨Z1858,Z5042,Z1858,Z1858⟩,⟨(R u112 Z2479 112),Z5777,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3323,Z6680,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z263,Z3614,(R Z6897 u70 70),Z263⟩,⟨Z1370,Z4703,Z7789,Z1370⟩,⟨(R u112 Z2073 112),Z5328,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2838 u115 115),Z6022,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3800,Z7059,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z4870,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2232,Z5526,Z2232,Z2232⟩,⟨Z3026,Z6272,Z3026,Z3026⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4028,Z7349,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4976,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2375 112),Z5662,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3184,Z6566,Z3184,Z3184⟩⟩,⟨⟨Z1191,Z4364,Z7700,Z1191⟩,⟨Z1922,Z5065,Z1922,Z1922⟩,⟨Z2647,Z5807,Z2647,Z2647⟩,⟨Z3359,(R Z6727 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z328,Z3651,(R Z6969 u70 70),Z328⟩,⟨Z1400,Z4739,(R Z7806 u37 37),Z1400⟩,⟨(R Z2133 u73 73),Z5363,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2888,(R Z6076 u70 70),Z2888,Z2888⟩⟩,⟨⟨(R u77 Z648 77),Z3842,(R Z7120 u37 37),(R u77 Z648 77)⟩,⟨(R u96 Z1561 96),Z4911,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),Z5549,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,(R Z6417 u37 37),Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4072,(R Z7374 u37 37),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1761 u66 66) u114 114),Z4997,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2407 48),Z5704,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3233,(R Z6604 u37 37),Z3233,Z3233⟩⟩,⟨⟨(R u32 Z1221 32),Z4487,(R Z7733 u37 37),(R u32 Z1221 32)⟩,⟨(R Z1973 u70 70),Z5109,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u113 Z2712 113),Z5838,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3430,(R Z6771 u37 37),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3505,Z6846,Z158⟩,⟨Z1293,Z4587,Z7753,Z1293⟩,⟨Z2019,Z5202,Z2019,Z2019⟩,⟨Z2774,Z5869,Z2774,Z2774⟩⟩,⟨⟨(R Z400 u70 70),Z3715,(R Z7002 u70 70),(R Z400 u70 70)⟩,⟨(R u32 Z1432 32),Z4774,Z7840,(R u32 Z1432 32)⟩,⟨Z2179,Z5414,Z2179,Z2179⟩,⟨(R (R Z2967 u50 50) u57 57),Z6134,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z3873,Z7141,(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1607 96),Z4938,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2321 u13 13) u37 37),Z5582,(R (R Z2321 u13 13) u37 37),(R (R Z2321 u13 13) u37 37)⟩,⟨Z3115,(R Z6504 u37 37),Z3115,Z3115⟩⟩,⟨⟨Z1040,Z4176,Z7596,Z1040⟩,⟨Z1843,Z5028,Z1843,Z1843⟩,⟨(R u48 Z2464 48),Z5752,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6642,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z194,Z3553,Z6880,Z194⟩,⟨Z1340,Z4652,Z7777,Z1340⟩,⟨(R u48 Z2044 48),Z5271,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z5994,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z3764,(R Z7022 u70 70),Z519⟩,⟨(R u77 Z1498 77),Z4820,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2214,Z5487,Z2214,Z2214⟩,⟨(R Z2996 u114 114),Z6165,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z768,Z3984,Z7157,Z768⟩,⟨(R u96 Z1648 96),Z4957,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,Z5624,Z2342,Z2342⟩,⟨Z3152,(R Z6539 u37 37),Z3152,Z3152⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4275,Z7688,(R (R Z1145 u70 70) u85 85)⟩,⟨Z1866,Z5049,Z1866,Z1866⟩,⟨(R u112 Z2483 112),Z5782,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3327,Z6696,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z270,Z3619,(R Z6919 u70 70),Z270⟩,⟨Z1376,Z4716,Z7793,Z1376⟩,⟨Z2083,Z5337,Z2083,Z2083⟩,⟨Z2852,(R Z6030 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3817,Z7063,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z4887,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2237,Z5531,Z2237,Z2237⟩,⟨Z3035,Z6286,Z3035,Z3035⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4043,Z7356,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4981,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),Z5669,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3193,(R Z6572 u37 37),Z3193,Z3193⟩⟩,⟨⟨(R Z1195 u85 85),Z4383,Z7704,(R Z1195 u85 85)⟩,⟨Z1944,Z5074,Z1944,Z1944⟩,⟨(R (R Z2651 u50 50) u51 51),Z5813,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3380,Z6732,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z341,Z3671,(R (R Z6984 u37 37) u70 70),Z341⟩,⟨Z1404,Z4751,(R Z7812 u37 37),Z1404⟩,⟨Z2144,Z5371,Z2144,Z2144⟩,⟨(R u113 Z2921 113),(R Z6088 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u77 Z658 77),Z3853,Z7124,(R u77 Z658 77)⟩,⟨(R u32 Z1575 32),Z4921,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z5561,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z6422,Z3075,Z3075⟩⟩,⟨⟨Z999,Z4091,Z7381,Z999⟩,⟨Z1770,Z5002,Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z5711,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3248,(R Z6614 u37 37),Z3248,Z3248⟩⟩,⟨⟨(R u96 Z1236 96),Z4511,Z7737,(R u96 Z1236 96)⟩,⟨Z1977,Z5137,Z1977,Z1977⟩,⟨(R u113 Z2724 113),Z5846,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3436,Z6808,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37252 ok37252)
