import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s13154 : Store4 := (node (node (node (node (node (lf 17314365450) (lf 14027432077) (lf 3457325) (lf 9529622542)) (node (lf 122056529404046) (lf 67626072629275) (lf 954873077803057187) (lf 213012)) (node (lf 1071961176731410598) (lf 7449960523) (lf 9298122900026426048596) (lf 1107996566926999574)) (node (lf 17114325175) (lf 68727732002907) (lf 141300800831562) (lf 134155988795496))) (node (node (lf 24740957888523) (lf 131405532684431) (lf 3293515) (lf 1044913185855062030)) (node (lf 125355869667493) (lf 16980353181) (lf 8043699236229295472668) (lf 16778215444)) (node (lf 1532085) (lf 1957999) (lf 10805673996) (lf 13556596762)) (node (lf 2105529) (lf 9445881521099733975230) (lf 74768535699464) (lf 1071984262045827154))) (node (node (lf 82209907429036952849072140) (lf 5704933397) (lf 3260771) (lf 9530130446)) (node (lf 97318121824421) (lf 1810649) (lf 9371900844932887904296) (lf 1126034055449444372)) (node (lf 65424633159703) (lf 13577380161132323012656) (lf 141300532297750) (lf 8781397866791225835556)) (node (lf 14362984647) (lf 3260675) (lf 891787498513547272) (lf 14362984647))) (node (node (lf 13745439023113) (lf 1108007568621101254) (lf 3219847) (lf 1071934784022396942)) (node (lf 11068316686594672459788) (lf 16443547813) (lf 9372026953419035902006) (lf 91264968343574)) (node (lf 8389107741) (lf 66528440148023) (lf 1157552658723962918) (lf 13288226886)) (node (lf 50032947060747) (lf 3277077) (lf 76971317084172) (lf 50032947060747)))) (node (node (node (lf 92369178460297) (lf 44535523139655) (lf 3408193) (lf 1098956382188765198)) (node (lf 270353) (lf 1126021967399051466) (lf 981901273039798307) (lf 134148203429908)) (node (lf 3288719405) (lf 1925323) (lf 9372062998708729348180) (lf 1099005860212703254)) (node (lf 9371806279240076607646) (lf 140204578660539) (lf 141303619682386) (lf 909835981883523142))) (node (node (lf 112160656195725) (lf 7583965261) (lf 3162451) (lf 7305649321597894688782)) (node (lf 1324083581899038754) (lf 14967070879) (lf 7822230222052832739358) (lf 1071965570347876372)) (node (lf 64325255864341) (lf 62129856700463) (lf 9530515470) (lf 16375513114)) (node (lf 9445588753034933305504) (lf 1056893) (lf 1098953083653898248) (lf 9445588753034933305504))) (node (node (lf 46732801155093) (lf 134155184308437) (lf 3211625) (lf 135249460641806)) (node (lf 97318121824393) (lf 1777873) (lf 9371846805035894243374) (lf 108856348983318)) (node (lf 135802505322663) (lf 2007157) (lf 90168610816026) (lf 127554355527716)) (node (lf 57729259986953) (lf 3326211) (lf 1044909887320637448) (lf 57729259986953))) (node (node (lf 50029859676187) (lf 135254830145734) (lf 3506557) (lf 9076842997451894620174)) (node (lf 11611185293) (lf 62129453998121) (lf 8043744288718243676218) (lf 671766)) (node (lf 12685058221) (lf 139654621749462) (lf 1318994) (lf 135253218738246)) (node (lf 12175328513094859710474) (lf 3277079) (lf 91268860657676) (lf 12175328513094859710474)))) (node (node (node (lf 900812294652559497) (lf 61028197556239) (lf 3293509) (lf 9529638926)) (node (lf 1319057) (lf 8389369933) (lf 1144050653250650147) (lf 1098968476816801812)) (node (lf 11879702701) (lf 15772262573) (lf 9372063002007264231514) (lf 1071946878649925658)) (node (lf 1564849) (lf 2072701) (lf 1157559260625666158) (lf 9003056051943247773766))) (node (node (lf 9961593097067841052682) (lf 16174948553) (lf 3293523) (lf 8781388847497343172622)) (node (lf 12215189671) (lf 14966972575) (lf 7822203205952626606120) (lf 1044946171204288532)) (node (lf 12416622757) (lf 13503584176538449985582) (lf 2105364) (lf 1098987168514752538)) (node (lf 21743960140) (lf 2105593) (lf 1098953083653931016) (lf 21743960140))) (node (node (lf 30238650343447) (lf 134155184308437) (lf 3408241) (lf 8560181040999756775438)) (node (lf 101716168319113) (lf 23757406242) (lf 9298276001523035996206) (lf 134148203429910)) (node (lf 12416622761) (lf 68727329169461) (lf 17247649818) (lf 9002902910864219226148)) (node (lf 1044953874766045382) (lf 3514795) (lf 639588118403596300) (lf 1044953874766045382))) (node (node (lf 1286173) (lf 14564384921) (lf 810731499300347928) (lf 90162369576980)) (node (lf 61026184060967) (lf 1621361843598065704) (lf 7896134315027861192776) (lf 16778215446)) (node (lf 16980091037) (lf 66528440393833) (lf 17248977012) (lf 130855440597066)) (node (lf 128656686547147) (lf 3195173) (lf 891789697536802828) (lf 128656686547147)))) (node (node (node (lf 1812062219) (lf 113813078204559) (lf 3260743) (lf 738668406630465550)) (node (lf 1315075283132653602) (lf 16980353243) (lf 9371927857734559154200) (lf 671764)) (node (lf 11879686313) (lf 1135039063198040236) (lf 1157516372826439688) (lf 91264968343578)) (node (lf 1548465) (lf 69827243729007) (lf 74768535683080) (lf 9224480031222948347974))) (node (node (lf 113260302041231) (lf 185823505580115) (lf 3514795) (lf 9002758783581515202574)) (node (lf 57727112241189) (lf 1827033) (lf 9150485872852442087464) (lf 137447141425172)) (node (lf 16443154597) (lf 1144046262788374702) (lf 134151224066068) (lf 130849266352154)) (node (lf 179226167279687) (lf 3195139) (lf 9127477256) (lf 179226167279687))) (node (node (lf 1252047977422454807) (lf 65426781003799) (lf 3309941) (lf 8560199055398266290190)) (node (lf 8560118009301034123428) (lf 16443580645) (lf 9372026952319524274228) (lf 1044925280483049494)) (node (lf 16711622809) (lf 1135043461982748852) (lf 1157533966891794468) (lf 130853024677926)) (node (lf 1663051) (lf 3211535) (lf 76971317035020) (lf 1663051))) (node (node (lf 1302559) (lf 1794139) (lf 1116978477548199964) (lf 127550328324116)) (node (lf 105015105872015) (lf 1080992018976014504) (lf 9150539933640156676168) (lf 1126008766681628694)) (node (lf 12819325087) (lf 2056315) (lf 141300532396102) (lf 15972810834)) (node (lf 6241755211) (lf 3211559) (lf 1098955282677645324) (lf 6241755211))))) (node (node (node (node (lf 1188972293469110281) (lf 14832738445) (lf 3359023) (lf 891790796242714638)) (node (lf 122058542678175) (lf 138003542139083) (lf 1117002666804314147) (lf 108856348983316)) (node (lf 1071953480082833550) (lf 8255266891) (lf 9371909876321398472788) (lf 127550328815638)) (node (lf 12819226783) (lf 68727732002875) (lf 1157555959674814538) (lf 134156391448686))) (node (node (lf 42333143932939) (lf 8781650092566125297862) (lf 3342667) (lf 1098956382188814350)) (node (lf 125356406538405) (lf 14967070935) (lf 7896161312436369653788) (lf 909835981346619412)) (node (lf 12483739828) (lf 62129856929871) (lf 17248124940) (lf 671770)) (node (lf 1450145) (lf 9445881521099197104318) (lf 909801896485765128) (lf 1099005860212703314))) (node (node (lf 79724190736521) (lf 64327135158293) (lf 3309923) (lf 127552879132686)) (node (lf 101716168335525) (lf 1810641) (lf 9371765739143089799212) (lf 90162369609750)) (node (lf 12416639143) (lf 13577380161131920359472) (lf 17247649814) (lf 108862657576996)) (node (lf 1646665) (lf 3285391) (lf 9002902895471056437256) (lf 1646665))) (node (node (lf 101165808427144) (lf 122060287959238) (lf 3391869) (lf 1098956382189273102)) (node (lf 11879686309) (lf 1908841) (lf 9372062982216054931510) (lf 1098969576328445974)) (node (lf 12685107381) (lf 69826975031351) (lf 17248600134) (lf 127556637229126)) (node (lf 58829040082955) (lf 3293461) (lf 1098955282677186572) (lf 58829040082955)))) (node (node (node (lf 109961364504713) (lf 52232104534087) (lf 3178821) (lf 1107963581577723918)) (node (lf 1319071) (lf 137453719216330) (lf 1117009263874179107) (lf 11006148628)) (node (lf 7583703085) (lf 16846282987) (lf 9372081013107238862932) (lf 747687700647411738)) (node (lf 96718788214909369626001440) (lf 1144052860663447770) (lf 141303753916498) (lf 8560199086184591867974))) (node (node (lf 112161729937549) (lf 7583965201) (lf 3195219) (lf 7453223274187839537166)) (node (lf 1324087979945549858) (lf 17114587351) (lf 7822239229252087496734) (lf 1098987168514752532)) (node (lf 64325524299813) (lf 69826438324303) (lf 17248141326) (lf 16778215450)) (node (lf 178126521466952) (lf 1056881) (lf 9127018504) (lf 178126521466952))) (node (node (lf 46732801187861) (lf 14765719765) (lf 3342697) (lf 137448483930126)) (node (lf 101716168335497) (lf 2105561) (lf 9150512897748741242926) (lf 5503139862)) (node (lf 12416639157) (lf 68727597867093) (lf 1318938) (lf 130852890460196)) (node (lf 7047028745) (lf 3350935) (lf 1125974681821265928) (lf 7047028745))) (node (node (lf 10404224882845128286218) (lf 14564384981) (lf 3383707) (lf 9224416950041839468558)) (node (lf 12684992653) (lf 66527500509225) (lf 9298122885732774887482) (lf 15570108438)) (node (lf 12685058205) (lf 139654621749430) (lf 2105426) (lf 137452242026566)) (node (lf 12175328519692063694858) (lf 3244315) (lf 108861046964236) (lf 12175328519692063694858)))) (node (node (node (lf 1006739467) (lf 61028197523471) (lf 3342661) (lf 909805195020648462)) (node (lf 303139) (lf 8389369885) (lf 7379454313390888255504) (lf 11140382740)) (node (lf 11879702697) (lf 15369609389) (lf 9372063014101892137072) (lf 1098968476816801818)) (node (lf 1564833) (lf 14020102025499227422780) (lf 1157560360137310318) (lf 9003083073541012045894))) (node (node (lf 9961593105864873598986) (lf 14027399313) (lf 3342675) (lf 91268994875406)) (node (lf 12215238823) (lf 17114587295) (lf 7379508369780556333096) (lf 1098989367538040852)) (node (lf 16443187381) (lf 132507191861423) (lf 5503197204) (lf 111056177938458)) (node (lf 1630279) (lf 2105585) (lf 90169080578056) (lf 1630279))) (node (node (lf 47830836387863) (lf 1761367) (lf 3506545) (lf 8781541969884674048014)) (node (lf 128104447385737) (lf 1925349) (lf 9372062977818008420398) (lf 135247849275414)) (node (lf 16711622837) (lf 1675405039931916340) (lf 1157516374705487908) (lf 108862791794726)) (node (lf 972891882211819656) (lf 3178761) (lf 9076437672385918910476) (lf 972891882211819656))) (node (node (lf 15944730714125) (lf 14564368585) (lf 954846689523687448) (lf 180244)) (node (lf 61026049777679) (lf 136904835899561) (lf 8855365006862502707272) (lf 909835981346619414)) (node (lf 4228309039) (lf 136905775554793) (lf 17248993398) (lf 134153975529546)) (node (lf 128657491853515) (lf 3260709) (lf 909804096046317580) (lf 128657491853515)))) (node (node (node (lf 5033287691) (lf 122609439694991) (lf 3293511) (lf 747675606019424270)) (node (lf 1315079681179164706) (lf 14832853149) (lf 9372026936926361485336) (lf 15570108436)) (node (lf 11879653521) (lf 1080992568731861164) (lf 10805641224) (lf 1071947978161569818)) (node (lf 1548449) (lf 140204578889967) (lf 9126969352) (lf 1044946171204354122))) (node (node (lf 113261375783055) (lf 185823505596499) (lf 3162467) (lf 9076545759876487626766)) (node (lf 26940786663433) (lf 1827025) (lf 9298059825442386935848) (lf 1099005860212703252)) (node (lf 1098981675520925860) (lf 1080995317913600174) (lf 141303619682324) (lf 134148203888666)) (node (lf 179226167328839) (lf 3219847) (lf 130851011411976) (lf 179226167328839))) (node (node (lf 1252047979033067543) (lf 65426780905495) (lf 3252619) (lf 8781559984283183562766)) (node (lf 8560118009301034107016) (lf 15638241445) (lf 9371864823832450269238) (lf 1098968476816801814)) (node (lf 1531963) (lf 1117027413064843444) (lf 1157552658589745188) (lf 134151559610406)) (node (lf 50033081294923) (lf 3244303) (lf 1044912086343401484) (lf 50033081294923))) (node (node (lf 17044242358287) (lf 67626072694859) (lf 954849988058570782) (lf 134148203397140)) (node (lf 131403384938639) (lf 1117020815994978472) (lf 9150666037728258162766) (lf 111056177938454)) (node (lf 17114325179) (lf 69827377979499) (lf 1157552660871446598) (lf 16375513170)) (node (lf 5167996941) (lf 3309863) (lf 78066802130958) (lf 5167996941))))) (node (node (node (node (lf 1188989886728962057) (lf 990906280989769868) (lf 3350935) (lf 909805195020632078)) (node (lf 999903581619609742) (lf 122060556427466) (lf 981896874993221667) (lf 111055640674324)) (node (lf 1071961176731410574) (lf 1958123) (lf 9371927890719907987540) (lf 134148203888662)) (node (lf 17114325167) (lf 68727731871803) (lf 141302814277714) (lf 137454926381166))) (node (node (lf 42334217805837) (lf 8781650092566125265038) (lf 3391821) (lf 6125057700878335901710)) (node (lf 125356406571173) (lf 14967070927) (lf 9372026939125384740892) (lf 108857154650132)) (node (lf 1482805) (lf 69826572574799) (lf 9529729038) (lf 15570108442)) (node (lf 2105521) (lf 9445881518900173848766) (lf 74772293795848) (lf 1099009158747635794))) (node (node (lf 29139004497941) (lf 7852466261) (lf 3342691) (lf 130851414065166)) (node (lf 92919941079177) (lf 2105565) (lf 7600959373956556062766) (lf 91262015455254)) (node (lf 12819292327) (lf 16175194345) (lf 141303753916438) (lf 111061680865316)) (node (lf 7047028807) (lf 3293443) (lf 909801897023062024) (lf 7047028807))) (node (node (lf 118757994471560) (lf 135254830153943) (lf 3416479) (lf 1107963581578231822)) (node (lf 11879686285) (lf 66528037642313) (lf 9372080996614564446262) (lf 13288128534)) (node (lf 12685107373) (lf 1684415537923153974) (lf 13557309514) (lf 130855172161606)) (node (lf 58829174300683) (lf 3326229) (lf 90169349013516) (lf 58829174300683)))) (node (node (node (lf 109962438246537) (lf 61028197556295) (lf 3195205) (lf 78067070582798)) (node (lf 1319069) (lf 137453853434058) (lf 981902372551442467) (lf 891802890870751252)) (node (lf 7583703081) (lf 16040943819) (lf 9298140915524447191126) (lf 11006148634)) (node (lf 1564861) (lf 1135045110511911098) (lf 1157559260223012968) (lf 9224281872839343685702))) (node (node (lf 112161730035853) (lf 16174948559) (lf 3227987) (lf 738668409717555214)) (node (lf 100617059377319) (lf 14967038111) (lf 9372026940224896368670) (lf 1126008766681628692)) (node (lf 64325524299797) (lf 69826438324271) (lf 1157536164438687758) (lf 108857154650138)) (node (lf 21743894600) (lf 2105599) (lf 891787497707880456) (lf 21743894600))) (node (node (lf 1243039680132481045) (lf 16376332501) (lf 3244399) (lf 7453376396575170412558)) (node (lf 128104447402121) (lf 2105553) (lf 9150539919346505515054) (lf 127550328356886)) (node (lf 12416639145) (lf 68727597867061) (lf 2105370) (lf 134151425392676)) (node (lf 119310502125705) (lf 3416479) (lf 639588114645499916) (lf 119310502125705))) (node (node (lf 10404368998033204142090) (lf 14564384969) (lf 702645107102547992) (lf 9076897040647423164430)) (node (lf 846773498580074636) (lf 1621361844068098088) (lf 9371909862027747311674) (lf 15972810774)) (node (lf 16980091061) (lf 136356019486902) (lf 17248878696) (lf 13556662346)) (node (lf 120410416455883) (lf 3359007) (lf 111060070252556) (lf 120410416455883)))) (node (node (node (lf 1812045835) (lf 114912858267791) (lf 3162439) (lf 1044913185855029262)) (node (lf 319523) (lf 14832853205) (lf 7822230218754297856024) (lf 13288128532)) (node (lf 11879702673) (lf 16980222125) (lf 9372081028500401651824) (lf 11140382746)) (node (lf 2105535) (lf 14020102025498824769596) (lf 630578720125583368) (lf 9076870049835984470086))) (node (node (lf 113811198713999) (lf 1522266157846528083) (lf 3318163) (lf 747675608972312590)) (node (lf 1384489) (lf 106390194915959185433296928) (lf 9371765736944066543656) (lf 127550328815636)) (node (lf 12685058213) (lf 140203773255855) (lf 8657715220) (lf 1044946171204288538)) (node (lf 1468220762757857351) (lf 3162371) (lf 108860778528776) (lf 1468220762757857351))) (node (node (lf 47832447000599) (lf 65426781003847) (lf 3178869) (lf 9002902898769591320590)) (node (lf 128105521160329) (lf 1917156) (lf 9371765743541136310324) (lf 11006148630)) (node (lf 12416524441) (lf 1675407238955171892) (lf 11007172644) (lf 111061815083046)) (node (lf 1044949476249747592) (lf 3211529) (lf 76967290503180) (lf 1044949476249747592))) (node (node (lf 120958896832669) (lf 14564270233) (lf 981868287690563608) (lf 111055640641556)) (node (lf 11142328850567662002190) (lf 1117024664621449416) (lf 9371873840927309676616) (lf 108857154650134)) (node (lf 4228309023) (lf 9445854497302812360888) (lf 17249026170) (lf 137452510462026)) (node (lf 128657491869899) (lf 3309861) (lf 8560199054298754662412) (lf 128657491869899)))) (node (node (node (lf 5033385995) (lf 131405532717199) (lf 3342663) (lf 9529671694)) (node (lf 1315079681447600162) (lf 14832804045) (lf 9372080980121890029592) (lf 15972810772)) (node (lf 16174686377) (lf 1135039063197843628) (lf 1157533965012746248) (lf 1098969576328445978)) (node (lf 2105533) (lf 140204578889919) (lf 891787497707831304) (lf 1098989367538106442))) (node (node (lf 113261375897743) (lf 1744981) (lf 3195235) (lf 108861181181966)) (node (lf 57727112241161) (lf 2105567) (lf 9371846801737359360040) (lf 1099009158747635732)) (node (lf 1499191) (lf 1144046262788145326) (lf 1318934) (lf 1099005860212703258)) (node (lf 13826064583) (lf 3227907) (lf 137448081276936) (lf 13826064583))) (node (node (lf 1252047979033116695) (lf 135804250415303) (lf 3277175) (lf 9076707889463073259534)) (node (lf 1417261) (lf 2007269) (lf 9150539923744552026166) (lf 11140382742)) (node (lf 137451705696443) (lf 1135041811574325428) (lf 11141390374) (lf 137450094542886)) (node (lf 58829174317131) (lf 3408145) (lf 9395453964) (lf 58829174317131))) (node (node (lf 86441664369572614550798350) (lf 50033349713947) (lf 954855485616750627) (lf 90162369609748)) (node (lf 131404458745999) (lf 1925227) (lf 9372062995410194464846) (lf 1044946171204288534)) (node (lf 12819292335) (lf 69827377979483) (lf 1157555959406379078) (lf 16509747282)) (node (lf 12249052440094493458444) (lf 3375405) (lf 78067070566414) (lf 12249052440094493458444))))) (node (node (node (node (lf 110512261177481) (lf 1695823) (lf 3375425) (lf 78070828662798)) (node (lf 270367) (lf 137453853442267) (lf 963886874261880867) (lf 5503139860)) (node (lf 1071961176664227982) (lf 2056427) (lf 9150666041026793046100) (lf 135247849734166)) (node (lf 17114325151) (lf 69827243499579) (lf 141303216980050) (lf 137455329034356))) (node (node (lf 94568470151309) (lf 5436448841) (lf 3490125) (lf 90169483231246)) (node (lf 1368103) (lf 17114587355) (lf 9372080982320913285148) (lf 1044943972181000212)) (node (lf 64325255864357) (lf 69826572574767) (lf 10805690382) (lf 15972810778)) (node (lf 2105505) (lf 2105473) (lf 1044909887320145928) (lf 1126034055449444434))) (node (node (lf 46731190542357) (lf 7852433429) (lf 3178857) (lf 134149948997646)) (node (lf 128104447402149) (lf 1810593) (lf 8855337970971087274030) (lf 213014)) (node (lf 16577388711) (lf 9445818464106941382832) (lf 90162369667098) (lf 11006525476)) (node (lf 4899528713) (lf 3318163) (lf 8560199052099731406856) (lf 4899528713))) (node (node (lf 118759605141657) (lf 135254427492550) (lf 3473789) (lf 9003056021156922195982)) (node (lf 12684992677) (lf 66528037642281) (lf 7896161328929044070458) (lf 13556596758)) (node (lf 12685107357) (lf 140204310192311) (lf 17248632906) (lf 134153707094086)) (node (lf 58829979607051) (lf 3211543) (lf 7305649320498383061004) (lf 58829979607051)))) (node (node (node (lf 109962438312073) (lf 43435743043599) (lf 3260741) (lf 738668406630432782)) (node (lf 1319065) (lf 1810525) (lf 1144031961552699427) (lf 1044925280483049492)) (node (lf 7583703057) (lf 16846250187) (lf 9371927891819419615318) (lf 891802890870751258)) (node (lf 1564857) (lf 1144052309766652090) (lf 1157560359734657128) (lf 1098987168514850886))) (node (node (lf 1171471) (lf 14027432137) (lf 3277139) (lf 8560027918612425900046)) (node (lf 11678318759) (lf 17114587343) (lf 7379481348182792060968) (lf 111056177938452)) (node (lf 64324987297813) (lf 69826438094895) (lf 1318932) (lf 1044943972181000218)) (node (lf 21743960136) (lf 2105597) (lf 1044909887320178696) (lf 21743960136))) (node (node (lf 1243039680132513813) (lf 16376365269) (lf 3285391) (lf 891790797048430606)) (node (lf 97318121808009) (lf 9445732885817342951584) (lf 9150666020136072118318) (lf 130849265893398)) (node (lf 12416639129) (lf 66528305913909) (lf 141300800765978) (lf 891802891676336164)) (node (lf 128106595147913) (lf 3482023) (lf 6124958620587021942796) (lf 128106595147913))) (node (node (lf 10404369013426501148682) (lf 16711885015) (lf 711652306357305368) (lf 1745010708)) (node (lf 1433647) (lf 1621357445551554600) (lf 9372062984415078187066) (lf 16375513110)) (node (lf 12684992669) (lf 139654554370230) (lf 17248927854) (lf 127556905664586)) (node (lf 119860593524939) (lf 3178789) (lf 9395912716) (lf 119860593524939)))) (node (node (node (lf 5033271307) (lf 131405532717255) (lf 3211591) (lf 1071934784021905422)) (node (lf 1351717) (lf 14832853197) (lf 7822320290746845429784) (lf 13556596756)) (node (lf 16174686383) (lf 1135039063198040268) (lf 1157515273314795528) (lf 891803990382395418)) (node (lf 1548473) (lf 16980549821) (lf 74768267247624) (lf 9224471024023693590598))) (node (node (lf 95668115996815) (lf 185823237144659) (lf 3490145) (lf 8560036925811680657422)) (node (lf 22542605918217) (lf 1827037) (lf 8855337967672552390696) (lf 134148203888660)) (node (lf 16443220149) (lf 1144046262788374734) (lf 17247649812) (lf 127550328815642)) (node (lf 179225630408775) (lf 3187075) (lf 111059801817096) (lf 179225630408775))) (node (node (lf 1252030385236410391) (lf 47834326425623) (lf 3277173) (lf 909805195557945358)) (node (lf 6789194545579406164104) (lf 1908965) (lf 8855392017465150701620) (lf 909817289648668694)) (node (lf 16711622825) (lf 1135043461982748884) (lf 17248321572) (lf 11140743206)) (node (lf 1044953874296258696) (lf 3326217) (lf 9395404812) (lf 1044953874296258696))) (node (node (lf 990895282853224588) (lf 16711884953) (lf 1116976278524944408) (lf 5503107092)) (node (lf 97318524477583) (lf 1117024664621449384) (lf 7896161336625625464904) (lf 1098987168514752534)) (node (lf 12819325103) (lf 9445854496202495295672) (lf 1157536168196784198) (lf 15570108498)) (node (lf 1679437) (lf 3326245) (lf 1044912086343893004) (lf 1679437)))) (node (node (node (lf 1155085) (lf 122609439662223) (lf 3244363) (lf 78070828711950)) (node (lf 99517413531813) (lf 14832738461) (lf 9371765730346996776988) (lf 16375513108)) (node (lf 1499317) (lf 1135039062795190444) (lf 1157552656710696968) (lf 13288128538)) (node (lf 1515681) (lf 9445881521099734106334) (lf 909801896485748744) (lf 9003056054142271029322))) (node (node (lf 1187857) (lf 7852433491) (lf 3228003) (lf 111060204470286)) (node (lf 57727112224777) (lf 1826977) (lf 9150539916047970631720) (lf 1108019656671526932)) (node (lf 65425170161703) (lf 1144045712696787118) (lf 2105366) (lf 7305658340891777351716)) (node (lf 14362935495) (lf 3252619) (lf 7453376393276635529224) (lf 14362935495))) (node (node (lf 1253401) (lf 135804653068487) (lf 3187075) (lf 1044913185855520782)) (node (lf 1351112876781576204) (lf 1876133) (lf 9371900852629469298742) (lf 909818389160312854)) (node (lf 8389107757) (lf 2023543) (lf 17248337958) (lf 111063962566726)) (node (lf 58829979623499) (lf 3178773) (lf 891789696731136012) (lf 58829979623499))) (node (node (lf 104464343359630) (lf 67626072694811) (lf 1144006672784883747) (lf 91262015455252)) (node (lf 855780697969049742) (lf 8255299691) (lf 9150548947436481200212) (lf 1098989367538040854)) (node (lf 12819292319) (lf 69827377979451) (lf 1157560357452955718) (lf 16778215506)) (node (lf 13758980237) (lf 3391789) (lf 747675606019375118) (lf 13758980237))))))
set_option maxRecDepth 524288 in
private def p13154 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9042024443847e08da0f4c20703d110d62188236880b08dc1d5c7d703610ea613e823a84270c8410941618752058204cc0930131026e049809a86830eac1a04001880a00021f2c40507c90f5e20283d687c710d41f1442588ca109221dc44f08ad0f8622783e087ab118422443c988c20f52168c45f08a9069e22f8446810f110c16840018792000203ec08700f902ae04a80aa815302540544089811e069a020c089008110de0498436810b022c04240838116020a1a3c3b3068d0196047806480cf023c033437787620dda1d2c3ad07490dd61d883748103022c04043a3875a0e8a1d0c3ad07410e7e1d6839e8457023c1154407853610221c3c2d1070e10ea0c5c4070315118e11081c0820f010c015410382060644083440388c6127a197c2ff065d0fc6235840286571edc1f8432386560c8c02244a787620eb416582bd0f69129600c83c08427084c106852c88cf0bfc181858287df024c1f7445d889e117204ec0930139116e22d8592889b15ec2c782550b09084e109844d0af905060a0853e84270844109857688b715f412a8586889b083c2c143ef813a0b443e283ee86fb024c233420586fa08142a8437d84fe09ec2a74289858a0af414441d787660eb40eb4329875e0eb4194804709da0df4275444588b611321c3c45f07de02621c2c3f908190ca61d783ad065213a21bfc37f070e15fa1bfc38506fd0e4e27e84cb064e13ea1c3c57904b215021c2c25504b6150a1bfc58b04ae1512198c7d304750cbe1cc8330865314341bf850e859311141684047870e0e140234297865e0ca4022425185a21ee40db41d7898a13d419384f283ab075416481d6845f08bc14b82ce80ef023403b416182c20e4a115c14f034f09c40334047875e0eb402884a7094a0ebc1d682cb058a0944285822b008e069a115c3af075a129416582c50a760944285823f0a6d043e16682cb03a10106087822b008112961d782cb05ba0ec4162824b06ad127616582cd03a5069e0d382cb0342019c24e449b860e03821cac3b3075e0b7418c431f85960af4132807587620eb43d64051858a069c0ce8074808b0eb41d98395093614fc1d785150762144c16281a7033a014426c834d063e14ec022807509490c7e1ca853f075a0ecc24d831f00a30ecc1d682bd034e065408f809f0106014425643d187a2062a26ac563038a15b21f6c46b07d912d606284c2879b0f340e584b489870b8405144b5838e15ea24fc3b307620b3416581d305e9119e0d8815f0135118e1d983b1019a0bda228c7b905a1104616d83b30762031c17b435988760b4218fc3b1075e0b741ac431d863e0b4c18e44018342067409d43cf87620eb41b543cd8a3a071428f43a785ae0bd21cac2cb034e0684033434b835e0d0e3e18414840b0a042c0415f87ea043621a8410813f027c1d683b109c60ebc27282cb058a092426f834b0b12090429d409f813e038616e82d4813f027c16983b1075e0c1c3f3835705960b14125409f875a0ec427183af09ca027c1a4834b0f9e137a04fc09f09aa025c1d683b309c20ebc27283a7058a007c07484c30216057c0708401079e119c1ca82930812127a04fc4d506120b4c1d683b109c60ecc27083af09ca0e9c16682c5034e067403b849f052605841ca8463079a11442b88357040a0c7c26d809f045212d408682e70685135616983ad0762138c1d784e509aa0d641a6857085cb0bd4172856c8fcf06840ce81950276057409147e5835a102e168840b0f8b117c21d443985c21f12217c3b3075e0c1418b43c1800210bc22783c0876b000400283b507a7117c1e94437825e0272204c16b07ff023403a4205853a08121e8c40908ca0ffa15ac3d1086e0ad2213c439084d1f8e0f6828487cf11841f343eb88b60faa3f0c2d705a9018e04780628abf0c1c16a45318aba157c0d4452f8a5e14c40d4407f811605e403f47df883e10b21edc45b07b51f761cd836e8fb70c2c16a443d887a0b421f4c44f07d103ce079852a89f30b1415e828681b3029c1d983af075a0b1415e81a5032a0364185838b066e0ce407f821d0509106e21a841a882f0ec416582c50692094412384f887770eec20b81ba87b311841ec47d9812a0ecc1d882f505ee070c05a81b70152106c21a83fa8f630f04000454d87660eb419b44c1837612c611d8441882e1184215441f88b6107a06cc3af075a153406c838a87ef06c41dbc40b076e0f2e1da800081b31f6406c856e87870f2c1fb40d98ad60b1416582dd04920b7c0538195034a040413c83ad03420b5c06c85710f6208fc1e184c1065a12c21e1c09505a211041e1842f047208fc2b847d98a9a0b523ebc7c308511efe00087bf01390f7e22f83de886310d421847d38fa60b423eac2d104721f4e22087d1889e10ba3e7c2cb058a09423e6c073009d1f2e22082d08f93117c1f747c7808600ea3e2c3b1075e04e41ac43bf877e07aa210c43508410ef61de8000877f0efc20f47c388be102a2a6c30f0ace1f0c2a643c785a2110c1e2c3c7078a00023e1c01d05fa02541688443078e0f1404a80008f8300043dfc3ef08be0ed23dec1bb0f77105c1dd83b9877200023dcc43d0f6f118420b43bf877e10fe21f82d08f6b098c1b443f988c20fe23d9c0950abd1ec62b680b90aad1ebe12982348f5b051c1b547ab834a06843d4c0ad01b1) (ReplayFast.packedGroup 6 0xeb40d28195020203fc1828221066d011606c837905c6014402080ef075a06940ca85670ae60c0c0768571028204042b78251008a043c144815d033a0ca40e08207065e111402382e706c210fc04f80ad08fd011e1d883ad0a22011c277419d85960af4132415d833a06540ae414185ba041618282d481db01442b3830300820ecc1d680ed073215bc1828337040e041407d852b003605040498492828301442b38303087e107c0f5827b0ad5041610381a5032a03fc3d98221010e05042b140ed86e201041d983b1075a06940ca84910f96021c21e845d08360f541b282f1027a02d40768305066e081c05880ff044206dc2b140ed834a0654058810081b3014406c85670ae20c0c16e83b1075e10e41ab8557047a024c10240d98ae60dc40d281a1033a065420b852e80a3014414b810505960b3419c81d101b20d2416282bd04920984076837f09ed03b620080d880a30a5c0208309020a069c19c80d906920ecc1d883ad05960b1415e83cd04920984028857b0af215fc11f83710a0e142427f82e906c612fc26e80c50f55014618480d9020a0ce414b805101da0d2410381c5089a161424e8461037503b616582cd03a213542a6834905960b1415e824904c20b942c3845b01d90b9615e82cb04c20c8c1bf84f0852f01041848075034f0ecc1d681a5032a040407f821d066d03b611f84f680a3036416582cd020a0ce40e8830907660ec41d7805105be0c5c0fb84d50ada0d343d9848300ea0dc42b94051820a0ce41d983af00a20c740fb855709aa03ca028c105067206940ce80ed07ba081c2b184d500a1041606c80410612069c0d28195020a08640de81c103e207d40e1825303ee09e40d6840f0fa20b942b542298612075a0d3c3b3075a085c19b4141883606da079c0930fc903662b88309075e0ecc16e831703fe0e540d2819d03ae03b2020c46700820b742b84041845215bc02081a5034206740ca80f305fe15cc2ba80d900ea14c2079c041095e024c1d883ad010e10c42b983690ad6094c2214041845215bc1a4846705ae0ec41d682cb058a01042b68371049215ac11f8509065a1332020c4af0126050402083590f96069c22e835106be0dc414b821901e602cc057813d016a0d9419382ec86bf119c16b856c86a3119c16b856d06be0ec41d68371052e134c12883af07621344257834902820c241d983ad05960b141c581ed04920c7426680dd06a20fba257c1410612124e0eb855688cf05041e7c30905a90e4e00c83c4866313ac0d742e5847e08d2102c40b035d05061d683af02820c1c1c582c5057a0a120a0c1410ae9075e16f82d4828308a42b7822908ce0de41d883ad028212bc1e7414183ae08a423383b1075a159c0a083cf06d2051c2b582530f660cc20a0c1a5034206740ca8573040a02cc04f81410a6108162b980450452119c1d983b1075e04f4102857105ba0d5c21c823d0aae024c3e5808708ba04341b281af03860b92102c34906f20eb416582c509f2092410284930a090a5e14b83b307620eb41c944af86d2051c12985670aea1ecc3e587d10ad609ec11d433184f60cc224ec585047e1632249c571080308fc2b540f3834a06840ce819501e614c2128c57503af0e642b94041845201042b740d787f213f2020c1d705ae0ecc1d882f50386124c02084110ac6083418080518aae024c128404183ae0b5c1d983b105ea010424981c30f6610042b181b70a46107400b800080830ec41d981d705ae0bdc17a8041059a08a415e8223093a034c3e3805101e6035c2b1405180a2075c16b8402892701042b34425836e084e1eb841c81af0ec41d982f7034a068405387d901ae1f1c1094401841a158a192c0c5015d0a5e14b83b307620eb4267832509a5075e20082cb059a074411482bd0082088c0eb4401845215ba1eec30903fe07c2020c33900820b2c16681d1045215bc0ebc4d507660eb40eb8297098e0c94264434d810e043426a81ac86730c241d983b1075e0b3416581a5033a0b5c17a8319062e0bdc0e981ff01a603b2148c343036d0106020820709aa158c112c1b709be1052028c1a5034206740ca853080830af41668229044a0c241d983af059606940ce81f7063a0c5c16f80ed03a201040288339015e155c00682908673010c05782910a2e154c05e855a85230a4428f80b90a310a4605b80bf0ac108a61d983ad060a0ce2020c2cb059a07441d983af03ee0c741d883ad034a06740ec821d06120c5c16f82dd01da01440208043079a100425784bd097212ec25b84b3064e0d342c84041803e0b2c16681d1005e010400683cc80a306940d080db00860144014404187660ebc25b84bb092608a4148804103fa10941ee43a5860a0cda19ac33507490bb61b882ec8a1f05a408881a88a1b0dc4178450b824a028a27ec13d015513ee11681bc89eb031c05744f384f208e2276c23709d7070c12981be89d31f0404c44e5835a138e0af809889c307140d641e9838607a226fc7c30359136e1db81ac89b307ac3ef82388997090c11b44c5840e01e401e445188a206e2256c2790475127e0e481b888d702d4058446586e20d4a21ac435010d1186220823680ef0a840b8807683d307a40de445f84821a4222bc0bf0131115612982070381113e13e81bd037e081c12981eb0fbe0ea2224c43107e9111e07d80ae880b)) (q (ReplayFast.packedGroup 6 0x181a07fc295053a07ca028c3bf00a1035e16684330751014606b8627042e014407f863c859b007400040ff859a192407f864704a60b5c0df81c3035e10341ea864301721432190c27d065d03fe1298639037e070c0d7840f087603fc23282d70c6d0b3616683210c8e0d9416b865f0172181c0978045075a11921b2c093086a0b5c11b842905a20f0432c8605025e0cd2190c6390c6a08dc21482d105ae18dc07f8334859b1974332826181260f0421a421780a20e1a0d5c21703ea0b340f840518c4e035c1df8050827f09e426040f5840e12b40fa405186ca0b5c1d283cd00a2199c05c81c5035e10341ea826080a30b5c31f83210c8602e40e283a7070a01440d5812b027e03d21d2c2d707ba081c1d2829087b30f0432c43cd8cda19a41e683a687af0714148c291035d0f0604983c1046d0f36097860a86cb18ec31c82d70c6e07140d7840f0876119407fc12f0bfd035e1b286270c820ccc16b86330c7e0f3432180b9012603b418181e30c9606c43ee80d7081903b604980ed01fe1f521e6c09304a608dc21487c30362078c21a43c188521f0c0f181b0877f180412386468777073c0df424f8362078411c424d849e0b041264385838a011c1c281ae87670eb41aa43b1825e18021d7c3030c95078e0ef81e306810eb621d83f2874f02e40e2810e874b071432143a184f204341cdc28503e50e560e380b7021d0e2611f810984ae04221b2c3650c81066e0cd81f486ff181c123866286cb0dfc1b243878c7a085c1ee437f86660de608482570c210d8e169836282130b4c084436586660d9431e436985720a1a1b3c1f103ea07dc13c828886cb085c0c743638faa03b41b0c27906bf07dc0f94351848e04bc3e582c901da0f841e181f7067b013c21b807101ba00b2199c23f04821822084c237085610a43db87c3036206540dd40f5821203d2108c30104210bc600e844e85cb024c1e2429385c20cca0e9c30503a507ae00e81ea811b0b6c046416185260582167c2df06a10ace0bf833c830f0b7c1594085830e0212102c29705c905660ac8204845f0564117417b82f60b3a130c1c504c20bc21abc1cb035d06ae04a81c501560fec1fc841b021a10f40db81dd03550a360aa806685170a3415b828a8333096c0dc4165832e06643d440f581ea059406f435181d202821a6c7cd06970f7c1e54347840e0efa185c30903fe07ca179c14706160e6c1b580b105aa055c16e814707360dac3ee826f06ee0c2c17982d484ab09542654323809606c20cec1ab081a103c3db87d1036e067411c418f837a07040e182530645063611f845e82f30ac4041818d031e05fc0bc813b02450d061e08238867f0714228433d855a020a19dc01900010ce61a581b4842308441df43378fa20cba19ac23f08c90cce09c835c865f090411c432d87c20fca194c3bb085502460dd84410469022e048808b043200e2193c7c30f9206bc024809a82a3103c0d7414b82a2052a159c0e9014909b613f823a84d3073c0de4233801e002413682330349099e13482b904cd0216159808484e709fc11c425d84e609ac0df40e786de0dac12e837681c7039c07181a0864708dc18fc7d7035d0c6607c803702fe02ca18bc21903e106060e0833b067a0c2c0c04231846213ec1a34117822e08b411881bc861f0c3c16a42fb861a08740f842f784ae08da17ac247035e0bb602682e987ca104a0a5c14b01610b9606282db09ea028c03a8041816205f40a5804085c7053c05842cf854e0e241d042bd830a0af2166c1bd0382066e151819a81a30344051423184620d1a0b4c0c502d10b2e07d80b282d302840b480a2858b0f5c20942bf838e06b215ec2af0669069e0308004834707140d7419f819a02ba0cdc26d034d064e15882b3067d05961f883fc823304640b281a0811f091c0d7408d818e0bea034c0950aba0afc0cf8091011602340cd82c70346064c04780930a5e15542a5853d052e146c030846d08de01cc03d80690a42149c23a80290fc600e214bc091011e0314004428984ee06c2142c1f7036109de3eb823884cb095c260422d845a0ccc08b834683d70c0c14081ea84c30fe43db81b906c202aa128c043020e00a40b783fe8217042c1a04181855606041b383a0849304dc091422f84ee019a102c27706ed074e1a281d3030a0cda0e9c345067500ce1ec83e70066115402e41a9860e1f82020c0410a1d069e020822e834b010416741a1808206a20cec279040e07d20cac1f702bb081c0f8410f835e057c04d4101818a02c2076c0ed0361002e021800a81ff07841e340f381260f1a076c0930815036613e8238815300740f5405189c606ba023c0b9015101060288041038606fc028831f008d01d606280a080a3014426a804080a301040e183b307620e9a022c12f01350106022856d008203bc1d983b1075e0b3416581a5032a0b5c17b82f5016a014420181d30202034c18280ed085e0c6410381f701ba13942a987d90ab1014602881f7008e104416b83b307620bdc05a83af01b20bf418c80dd00e9036602881f7008e1044079855680eb13942ab405187620ecc16b82f7008e104405a83af063a0c5c06e82fd0aae024c1c34045808a01d402384a6808b01441d783ad058a0af4022830701b10116022857481db0ecc1d683a481b30a141c5409f816a142a023c0410766) (q (ReplayFast.packedGroup 6 0xd4202cc6e700b2167c3598079838e016e11f821680b316dc028c1c70482085a001c5b30e8a1b5412b80030cfa09f411d84290f860634028400384ae01840b5820b041a074438985490a8e1c441218237085610a41e483e707be016402d804d00f205d409e8129025a00e403e82cb007e0fb438580030176062a0e8c06104ae09340c6809908e6121c138806482d705ac10d871281fb0cc415d82b901fa0b5c0e840fd808603f20b2c2dd02ca081c0f680ab0e8e024c2dc828d032e1c143658677003a0f141fa8045017e0b5c38141978126065c34382cd083a071c0db4197832e0184160c2d70f46059e0978166851b1e7435782238df604bc0308166832f072421281a682cf071c17a40ab82f202aa0b2c20703da059404982dd05ae05e40558167032e088c14682bf8cf619bc15bc23f04ed0a36128828d0d99094613e801d066e1ec2111c2510ce9059e11185a70b2e168c0b385a08447088c12b82b702d616bc12081c506710ade2e3828d838a06d213bc27d003a0d02128c6fd0dfe02fc0e4832b0089088e2cc859f02d7095c0b5421b84860ca20ddc27d003a090c1a041b584820a420cbc09304ae071c19c81b5047e090420e86b3059a1a220b5c27d0981059e12081c504fa09da0b2c20703da1b543868257037610643e883a90e8903f6005828d001902ae16b81ed008600dc07e8313040602ac013819702d6059c0918165043503f6021810704a20b0416182c70446074407e800b001a05540724223856e0b0c1114283825e091c026823585d206c20f6c28303da1d8210dc067001107b6141823505a607b40fa81f103ee0aa410d82d90d321ba43bb85b909c20b140d3421b85a607d415481f103ee1a643bd86e90b72091c097806105da0afa0f6c23505060b7410382d7061607b41bb86990ef6091c1c38291038e17220f6c30b05ae087410d820703da010c1d68699075e0bfc3bd809306a10ebe3d083870f490eb63d386b90b96091c0e3829083db07b4143829b00510aa60218331055200e21d2c11503410e8613f82ff0fa90e6e1208391817e0d5603081cb06ae0b14002428385ba0a0a0d3c1c9017e069a0ddc2570375024612b8090850708d41aa82d705050d8e12181f304f208e421483df0f920cf2141c3dd043a024c1c681ff061609e411c842907be1f243e1836307220cf43c8879306ae0bfc2e182830f2d0e4635386a906ae0bfc2ce82830d590cf6097833c871b08fc12086aa86ab0d5411a413f84ae04fa1aac2d7061609e40ff82d3071a0e4411f86bb06aa19ea1c8c10904ee071433c438d861609e40ff8241065e10a43e487c3035e071c0e281090e12169c21b80dd020d0ca612b832905ed0e2e11f82410d3d02460dd8091082a09e43e1839a846b08d43a34387848e07141ee8379840e0a4211ac2dd04690dde0f68283850609421b6c3b706ad0d0e04383a10fa90cc602187c70072060e0c18082853f09041354235846a1d0a135c2d306cd08d60c681090da9026613e82cd086608d200fc01f05ba0262131c241045b071410bc1af068606e612b81b882db085c331406780c6019c13a800c82c709ac125413b856e0b0413140ab804e00ac14f83fe808f08b404c80ab008d03ae10181a481570efc07586270296049409d816d02c6190404982d3066210a411c835904f20e34055433185ae1f0c198864681d70c2c0ff80ea86c3043421881e589da06ba0a9c27d06d9026604c822c8257054c1bb40ab875e18fa04cc3bf0c7a0b5c1b080ab012604ac33186070cbe0e1c32b81c5013207940ee84da815718b4055860e86db0db411c4361861609e41ee820705ae04941b086290caa193c32883790c050d861b0838787ae197a075c407029600b4075813a870b0bdc0e3831e86570cac0db436182120d82116c3bf04590d560e2825703e607c413c8207047611040da42e7819a02c20b3c16707fd0af61548080829f053c0334261892a014c25440e581d603940d0422d808e098432086470c4e093404982d305ae0ec41988413081e04341e187d10876021c04d823704720d541a980b504a609e41c88381015e02c40e0822d028e135c15e82e7071619aa198c1b1035e07dc0e181bf037a094c1988429046d0cc63e482d1013602741aa80b501ba0e44057822d06390986130864084ef09dc0d742618c4e098431e82d7025704ac309836104fa1832095c09304ae0bdc095833107b10de6197836d88520d963e487c305a2026c0d782eb06a50d862fd8615065e0cc60e2831e84c30de431e41e186c208e2093c127036105ce1b6836b04e20aac1314127881e1f4417b40ab84ae08dc21587b7015606e2023c3bf008d03c600e83c68157071416b862e80a3071c0d7404780a218cc04a804701e2049c33086630cae0c040554127824e19140b98095010e10d40868330824f049c0b980ed0c7d049e30b8095024e04ac0b9c3010c7d04ae076843504ae1932093c65b0ca6095c13040f1812a18c4316862b0602037e04382c9021a1f540d881e10001026609787cb010e0b2421d810d07860d4c0d780990089011e3198627008e1902055c7cb010e0b2421d810d078606bc10b83530136026617582d70cbd011e32380510c8a0b5c1858279047210ac21483f90f92190c29485250172011c04d80ab013203c40b9812702560f4406f4217825e) (ReplayFast.packedGroup 6 0x24c345408f844203ec22380ef011e00ea077c22101f6111c01d8007800e06f2019c0ef0065056600187668117022c011413f8866104c0f2410f84820d82085c10d086202ee0f081b0810b118c07d82cb04420acc01e405b85a603fc12e824a80470c5c10c81bd03360702001c2df00061d1c02d8003004619c436b86c305ba0b5c36d815d010a04fa02dc0030e8e000c02d82410371016e16e82d7031a08b434740038006016c33982dd05ae1c14381812f048e07141d381af021e1b8420780b5016210ec0a3810a80b7000c02d809304820b7416b815902e602140d781c5017505ce12086cd0da2071409f812f081e0e9c08787d10d8a02d412a80b1028e1b4a0acc003041102ee0dd81f8810b103c3e8832080b7008c33a866f05ba0b5c33d81d10cf1000e02d8003012606cc04280bb038a0b740ac801d059a136c20e841303f606dc0d7820f048e007c2fc4159838a1cec123812f05220e9c087820f041a1c6405a861f088e1ce205dc0930212091c16b8737003a03d43d883cb07ee02ec2fb408580b6000c04981b30d0e0b3416b841d08261ad427081c503f606dc04285d881770f843e4818a80b7016c00180930345016e00180930176069a001c093004606cc02d873302b21abc16e879d038a091c0d780f50826000c2f941598046075202dc02302b2098c02d817482b3008c0ca817306920b5c0ac419580461a1413181948437090c11c41598126008c0d9879f0d62090c0ac80f50866000c2fa420b817213a2001c33b0005082601186e6810b083c001407f857a01fc042838e83f30b7416b870883730bdc21587b703f207140dc41f985ae0b7c3a441ed85be0b743a641d585ae1e6a0e8c13f0fae03620dac2dd0ee5068e0e28257025206640f3833e833b0b7437f41998f7606e20cac2d70e6905d616e86b282e70b5c16e879e81b308fc06c4167846a1f32048c23f048e1a62011c2df004602443a341278e8e0b843bd406f8562020a011c12700de024c04882d300460fd40b9816707ca000400a8687048e0662011c09307c604341e280150d0e04bc011417385ae1cdc35a824701e9008e123804f004606c2093c09301220b4c037812702ce000400a8722824f0244084c2dd05ae1e8a037c09100de17ba048c2d7012103d600a8093025e0d32048c09101ea042412081270dd504261698679038a042417081750cf5042608480930ce104263378167002a000207ac0f50211053616e868882130b740a68108812301bc04885d50482176c093c1c502e50246169819d048202440ca8126833b01bc2eb4199825e10dc010804e80b7071402d414d848205320bac0d7047e0de20b9c379053d05ae0fb843309e607ca0aec2df0db1056612182f6827f08fc0d1410b88ca1c1a037c13f05b605ac126815d021606cc16987770ef6190434c81c5048e1ba40d7840d05221edc1e48207033201bc3be81d50b7201840028497017a018c0ac8757028605ca09fc13f02bb05d416d810b02d61dec126802f05a61ddc34c81c5048e1ba4391815d052201ec103847b057a07d20bac10b02d61dec3a386990126091c391819d003205d2037c2a903e901ae169806f00d609e41af8322834f0b5c392419d87261c8a0cbc2d70eed062e0fb833c82eb0fdc3d883f503ee0f8419e416b821606cc17082d900061d1c0498777038a1c8c0aec2d300320cec26d841d03ee05740db4167838a107420981b7032a138209fc1b3003d04b60a3846b0089023e08d808e8217042c120829f040e0f5c096813f05b61baa0b2c1470201042e1698165040e042c09f82e105b619e433d81c5047e0b4c0db8419033a1f440f0416583e207dc0b281c5027e059c11f819c82cf0b8434f4165827e0b6c34d410b82ca03d60e281b908321f4412b82d301ea0b4c0948279021607ca0b2c13f05c20b6c1c486ba829b08fc35d413f827e04b436a413f829a07fc09f82dd05a60d8c377414d85a607fc0f8813f0482081c048413f85ba024c16981ff03e609e40d9801f025a19ec337823f00320d02096c2d303fe07c4103813f03e504a612b84b10371042e0fb822481fb02d400440d7847e09aa047c0af0166053406d407d825e090c047401f803e000c16e807980f207b403e40ab88920112047c04d065a011203ec08f0e86024c03e80ab01ae1aac15b868281af035c364839b05ae1cba06bc09301ae06ec37b40d7812606ec1cd82d70f2102ae2e1859d0b5a090413e832f08520f7c3e487c3050a0cf2047c74f0f121a9437a872d0b821e3c0498061003a04bc123834b009901f635185bf0de60e6c16b878a80f303f416e80aa8007007c0f6816501fa000c16e8747012601e403e87050d9619dc2d2801d07961f0c02c407d8e8e01e42dc819704160834104809300fa1adc29985350d0e007416681c705ca136c209844b035e0fd40fc8245056a0b5c22986b5017e115c08582ee80fb018403e81670e7501f60308093003a0f2c1e981a7058101e63ce86af0446171202cc1c7011d000e00f81ed02ca03f416e80030126016403c82bf00b201f404980d70da204bc12181c7072a043c0da86c5016a083422386ce81af00741e587c3038e09040d7407d812616a40dd85a080f3024c03e80d7017601e434440d784ae024c06b859880fb014403e40bb84ae035a03ec2570126090404c85b10782)))) (q (q (ReplayFast.packedGroup 6 0x19ca00fc02d0046024c0068025003e07e4123815d032d0096006801d003200ac0b98610803f00941208031004a0904011800d007e00cc16e801f04fa0cbc21481d50ddd007e011800d033a04bc00f810f016a11640588335028e1c0201fc0250046024c00680b9003e09440ce403384821b7c16e86e3025e054a00fc023008a0f0c00f40318046024c16980010345008e0068022805b0034363402b801a1b9a012c00d0dd1008e16981d70da90086120818f040e014a00fc241027d004e04a83f6801b003400982df0e8d00360068021002600ac00f801d0e45007e04983c507960fd41ef8699025e091c0128437008a1f341fb804f05ae037405c81f700e200b42fb400d8042004c01580bf001a011c34c400d80261d5c009800d0bdd003e10080ea801b008c01580bf003a0084009800f003e15a434c82d70eee02742dc8043001a0c6401880b103ee032c0728106804702fc01083490026003c015809702da181c1bf803f0065007e04b8003003e1cb435285f10046011e0978247007d00ce02385d08057004c036800f015a1db2007c093002602fc19d801900f6104c1e283bd07960fd41ed83eb07be00cc02a8021025e091c07a8437008a0fdc0d7804d01ba02d40e1805f00c200ac007402180260082015c1f7003200aa019c093017e00641e583df078a0fd419d8413002600cc02a812f048e03d402283f7035e013405a81f70386017c030833d001f003c2ca403380260154019876d00ae02e4040403380aa004c3b68093017e00641dc807b00da004c02b80b500661d5a02bc093017e00641dc83e7077a0fac1e283f507960cec209807b00da026c092806b02b6048c09e805700ba13ac19340bf80261c8a036c00300261d8201fc1fb02cd00c6123812f05060df402f80fc805700ac016803f00e200c40ed806c804b091c0978093078a0f2c3df83f707ea0f7c0fb804f067a00942f040ad82e61902054c061009900360218319015202b40068009039a053a054c0430f8e00dc10f8082813b024c0e58061017e0ed2019c0b1015e04f401940818026042203cc21f042a069202dc25f043e070202ac0130d3100be086842103d206b2011c2dd0f1d008616e877a8027004c16f82dd004200bc02a8081047e008c00e80d908521f0c03c809d012a016a04ec625035e063c0e1822105e20c043a04023800619f4385870f0c32043c04a818f004608843884085855a00e2040c2dd05be1d3402ac02f0042004c0498055047e020400e809d07ea02140d380b9008a1a02042c0030cfe186c38b810f031e008c110871a8103015411f809300b6004a02ac2dd0026042c049802f00420b5c16e801300aa056413b405581261cf438e86230d12082c120839101ba0fdc2d881f703f6041c2f1402f80aa08fc01780130036008416e82df0006016c04a8195031e0934040870a80b7016c1fb405583da00be009801b01260004219802f047e08e41fb81df01d900be009801b0126000416e838b000604fc096402180aa0b7416f8013004200bc11f870d01b210b4214841f0f86021403cc0030c5201e42f381fb0361021613e818f0362081c0fd80a90602179402380850e9500be02a81ec8043015416e8021005e08fc126814d01ae004a0a6c2df0e1900be010805505ba0b7c0098713005e093406bc2770102063a017c2dd05be01540c64021805e015416e82df0026000c387875104fa01ec11f868d049a00840dd405585ba0b7c00980030126035c00e801b002e06dc38f808500a9035e0a680d702a2004a02ac68100aa1c9a0a8c093000600041e287b107ee09dc09f83f507c207dc0fd85df067a1a0a0a6c2dd0026042c0a680d7012605720a6c0d70126004c001812d84ee074206bc2dd002608fc06b810b803a1ca206bc1e5048208fc04982dd0026053406b8333010a1af4172802281af09f419d82110866108c35e83a904a609640e086bf040e0bcc0f586c0813b0434218824e80b700040f182c880ab043c011405384fa02a43ef832e80470c04043402189120af423d401385be035c00980210e8a035c009802105ba0b5c1268151031e04fc0bc83e5036a1dbc34b812f06ca0134214805f046e098402a8053023e12aa010c1730c4e05cc1698023021604fc1fa845907ca0b7416b80210c8e016c300812f008a11943e680b90259016e0b986428043024c31185fd0c4206dc097809d06ca013c01083ca8047090416e80228027035c0098745012605440c587208027035c009817502d609ac02d80810e1905ae0ba816b0e1905d611f81ec8027035c0ac809305a6042c09f816b07ea0f94000801305ba1ca434085dd03fe0cf20acc2dd0715054611f824102e9035e06b80030ebe000c0f2801f02b20b5c3a182d302160fd422c80030e3e1d8c34a85eb025e01143e6835305d60f840a8415980060b743b340d780061d7c00181e105ba056406b81b302d61c7a0f2c00303c30b741c641d5825e0d920e8c2dd0e6106f604a819a8373024c0cd41b7808e17320d9c09300061d0c38f82e1049a02020d1c43308260fdc0d781f7038607cc0df82790f5d04b61a480470bca174c09685ce8337043c0434081805e01ec040847a832b0254049873e83170cec09f417385a6022a011c2d3047e0efc29c802281030ac4040416b80320b4c19d816b07ed0576000813e81df) (q (ReplayFast.packedGroup 6 0x20a04cc117015d00160e480bd000a127a02cc133026e021a01dc05902be011201cc039030600ea04bc0970b75015602a8464812700343ed405385fe014a046c17701190016109800480ab0b4402a4091803a00542f64029820e05bc014407981220e2c3bd400380060b52024c0c90196021a003c0790126001c01c400f8092003a03cc04900f1007e024801e812b01240714093809208ca046c0490231021e02481a080e30c243f0406f85be0c3a036c30901c1014612d805080d70c140eb402d805a037a034c02d01e1019e016819880cb00b41b6405d805a078a02bc02d0f610156016835880a700b40434001805a0002028c02d0f79012e01683f6809300842b4403382aa0222016c021012602543ab8747005a04c409a8033018a01240808069028a06840338115015d01260628135026201a4004810100a602ba019c0930e8e00b434c8135027204c404a875700d216e4374806300c200cc06080c7034201540a28049030a02ca024c36b00a209bc09540338b72024c3a3802d0d321ba4030813100c604e404a87570092051c02a82db0065012604a80b10ead00b60498747012a1d5c02480c3018a1ba434c802d0b72018c03084708093024c3a3800d014500b602480930e8e02543ab8699005a03142dc804b0dd101563bb877b0efa0dd41b88476805b00b4024824d08fa0154016877b0092024c3a380950eae08140b287770efa0dc4058848b02860dd202ac6e90d32024c3a380950eae16e40308473045e01942458275011a120417587768097024c3a380950eae02d4063804a805b024c3a380950eae049425a85b90dd21a640348049098600b405a804b86aa1dda024c6990092012c11e80930e8e0154123877b05260a840b883fe80ab08f4049812508da08bc23c834f024e0d6c3bd405382fa0e92028c14706dd00de01b806f0075006600c8632805b0b6c016404d8866104c05d40218042011e183803f801a0b52015c14901f202ca010c02b0d0200ac0238021007e1a5c350827d060604a407881c5038e0254077869b009a166a01fc02b0d0200fc023825700561a8413f826d0252099421987d1086207140e382070d36166c02880870f620cec17e80150c0207d415485d680a30254077804d840a1a4a023c02b0ce500fe015802180421a52015c047007e00ac12080210d8e095c194840505161c84395827b03ba01b43ea4047807e0904010804704ae0bdc19484050fa2081c0fb809d03de0bf402680530f95011e01586c6807f00ac010871e805700ac01f805105160904010804704ae01b413f827d0ee90146120800d00aa095c131805105ee0ca410b8405086a02643b785b70866081c0e181f705fa01d42b28001002a0d140e985ed05f20c6c06a80e480ab1b9c05680f0807f00ac1208021007e011c12b8329080a081c0fb81ef009a014e24382a302760a1a026c29500a5011e0498241001a02fc378827308521f0c0d781c500d500fe120803f008e095c1948435040e0bf404e404784821bc41d086ec807f0904186809d040e087419486f1007e1842015c241004200ac145805d065e10a43e181b1008e1f54120809309121d0c3af824d03f604e40c385ea808f1dac181875e80570904010800d0056011c04a809300d21d0c372875302ca00b42da804d0ec5011e0108055008e09043ea827f0ed5011e3b582ff0ec900ae02a802104ce00ac3b586e50ed21d9413f82590732123424782a7073d00ae120802100560bf43ea843504fe1be412c879880570084133805503b2090404e805700561b9412c8405046e07dc21487d103e61f0c1528287035e0a3c07f82990536089c023406d8912123409d816280bb09fc13e878c80a70da41254047890e140425187cb00e607f4213846902c20dec1c1850302f6139a015c79505fe1e62011c0170bb90086029800d0042011c1208023012a024c1e7800d0eaa1d14018802b0b6e01343b74023808e0034011819a808f008400683cf0d2d0086006804700ba008c010405d80ba011c34e830100e209f40ec800d01de01b434f81390abe0b54052818705160c442eb81fb090901760068104808f014c00686810a960904023805d0e4e0c0406b8725037a1c5401681b90e19035e120800d0336025404987150e1a00c402685aa80bb00343ed82210e561874181801b00b9027e155839e80a7003402983cf0dcd014e04f8052817f025436e4053817e014c33940bf86021bb205cc139030d027e00680410dce00343ed8673015a014e04f8052815b0c0c378409f840e011a029c0530d8d023e1808778804b023c1a28024813b09040f881f503ee09e41d5832e80e3021c21883a904fa0074038406b8a7a01aa04dc75d05fe1d6204bc2ff0b7902063bf82ff0ef101ee3b683030efd01d63ba82ff0ee1017602e818e80e3094c1a381c080db01b40e182f080db08fc18f80d880d71bac01686d480bf0bfc378405d84f6081c26c405784820d0a02ac00d0081013e1f4805c809b01341748356809b00340264031852e00c2026c06106aa027c02640478482063a020c30d05a900fe25282728057031c01540338eae15a4016403182d20c9406280750162028c088817d02960682016c4f5018e028c02080a08057028c08f80b0804b088407d81810595008e17e82d4803f0c340d5400d80060034372801f001a) (ReplayFast.packedGroup 5 0x1dfc040869905fe0304009874700da1dec03c812f074e065c082400985fa038400440238d3a0bfc350401d825e02a402283810765003e00e8007003a008c0078031012d003e16f8041001d008e16f830f001f007401180270602003c04985ba8047008c00e40278062001a011c007006216da00ec0210ead005e11f849b0eb5004e00b849b002e01bc00b80a7003a01e40098187059e0494069806b004e008401a4013804601e401080130bde07ec3b6402785be00cc0c3813500560c1c1ce8027020601fc017401d8042005c03c876d0352007201ac76d0efa1dec3bb808f00a900763bb87230b72007403240178452005a017c121023e062200bc01700421db200bc021005e02e434c802f0bde07ec00b823d052601dc3bf813905c20294391828b062a01cc14084a0805f00bc03c802c805f01ec017403382620342017c0690e4500ae16f8087012a022a006c00d009100a635083030d2d008e04880230e41001e003801b816a008400d8640804b00943b6401b80520084012801b00f603ca014c093004a00843b6808f017d0096184803e802302b4373400f805216da006c1410ee5002e02f86ec80131e1c17f8782800f011c010800d004a02d401b877f0d321c8c37480350eda0a0400e800900b600ac0a383a301620dac1b78157000e1dec0738085002216e2004c0350eda0a2c3bc877f0102027c3be839900a6014401785ef006e010c18c80390012087c00781cd037e0224005400d8042003407d82cb007a04f43b0876d028e1c8c374877d003a013a006c021001a02d4040872301e600741e7876c800f00ac0a380b102ae021c13780330166016c0418025001a0dcc02c8249072e015c06d808d063a0d7414e8006807b03ec165821d061a00f40c9809c8093017403a400980920022028c6e90b72018c0308498809f096c02884c5009d002600480ab010d015e04c811d046100a618185bc804f010c0748187020e009c1018408801f003c01440118776073c134801105cd013e0278056806f03dc01b80ae802303340cf822b0021027e04f80bd0381022e06780a0810b091c04240358612022a008c03500210226055808880630b7c018405d86020c0c3c24037822600da011c01d0045005e00b805c8037006c3b640c386ce071c1bc40c18ec2007c3bc4085825e021205fc01b01e501760fd801280970904016402f83f6005c017402d805a017402581e70511001612b8061000902f6157839e8053010c0144037832200da05dc1ff05f502d6010874680c702ac0314037823600da055c15505c502a6055821a810b015c1f080a88073070404280388147126c03c409d82fe))) (q (ReplayFast.packedGroup 3 0x6006800700061d5c00187150022003c002800305fa005c1c2804d06ce1d4c00082190031004600186dc800b0014003800d85fa075a005c0030ea50026001809b0e2a000c00a8019017617a2002c755000700140238029000a002434a82fd000500260238005003e008a002c013016a0014023800b001e02dc37486f1002205043774005801a003c05b8047000a020400f81410ec200ec3bd4005801e018405b807d008e00240078061016e01f4006801f02821d9c00280710f010046121801c801b011c03d800d00961dd2006c04700f6003c05b83030022018403e800c804f003c17e80c2801f011c007802100f6) (q (ReplayFast.packedGroup 2 0x28c01640038002024c0474001801600140068001000e000c004800f002e009a007c00d000a000400380030ead0026002800d0002001c001800b00121d5a005c005001a0004003801f00150026008800f001a001400080070012071c0334011800a00340008011000f00f400d4001801a000c00080070135) (ReplayFast.packedGroup 0 0x84012872300d20014000830300061dfa002c001060600b412086a10002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13154 : (runProg 5 (evenMask 217) (s13154,get4 s13154 0) p13154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h73 h74 h85 h89 h98 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s13154 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R u118 Z1966 118),Z3531,(R (R (R Z7041 u21 21) u74 74) u85 85)⟩,⟨(R (R Z772 u75 75) u77 77),Z2315,Z4561,(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85)⟩,⟨(R Z1196 u85 85),(R u49 Z2693 49),Z5841,(R Z7375 u75 75)⟩,⟨(R u96 Z1605 96),Z3113,(R Z6604 u105 105),(R (R Z7675 u21 21) u85 85)⟩⟩,⟨⟨Z255,Z2022,Z3668,(R Z7076 u77 77)⟩,⟨(R (R Z932 u66 66) u81 81),(R u112 Z2390 112),Z5160,(R (R (R Z7237 u21 21) u74 74) u85 85)⟩,⟨(R u89 (R u73 Z1286 73) 89),Z2787,(R (R Z6054 u21 21) u85 85),(R (R (R Z7426 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1654 96),Z3260,(R (R Z6764 u75 75) u77 77),(R Z7819 u105 105)⟩⟩,⟨⟨Z377,(R u34 Z2145 34),Z3771,(R (R (R Z7111 u21 21) u85 85) u105 105)⟩,⟨Z1016,(R u112 Z2477 112),Z5402,(R Z7291 u74 74)⟩,⟨Z1380,(R Z2864 u54 54),(R Z6260 u75 75),Z7497⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3323,(R Z6849 u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z567,(R Z2236 u105 105),Z3868,(R Z7154 u105 105)⟩,⟨(R Z1121 u54 54),(R u113 Z2557 113),Z5704,(R (R Z7325 u75 75) u105 105)⟩,⟨(R u32 Z1535 32),Z3009,Z6428,(R (R (R Z7653 u21 21) u85 85) u105 105)⟩,⟨Z1880,Z3417,(R (R Z6939 u77 77) u105 105),Z1880⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1978,Z3615,(R Z7050 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z2345 u77 77),Z4653,(R (R Z7199 u74 74) u77 77)⟩,⟨(R u32 Z1203 32),(R u118 (R u113 Z2713 113) 118),Z5851,(R Z7385 u75 75)⟩,⟨Z1624,Z3147,(R Z6644 u105 105),(R Z7769 u105 105)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u48 Z2044 48),Z3697,Z7086⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2431 112),Z5240,(R Z7261 u74 74)⟩,⟨Z1323,Z2797,(R (R Z6123 u21 21) u85 85),(R (R (R Z7431 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1658 96),(R u48 (R u32 Z3280 32) 48),(R Z6776 u75 75),(R u96 Z1658 96)⟩⟩,⟨⟨Z475,(R (R Z2183 u98 98) u105 105),Z3794,(R (R Z7116 u21 21) u85 85)⟩,⟨Z1021,(R u112 Z2481 112),Z5550,(R (R Z7298 u75 75) u77 77)⟩,⟨Z1404,Z2946,(R Z6295 u77 77),(R (R Z7506 u21 21) u85 85)⟩,⟨Z1828,Z3327,(R Z6863 u105 105),Z1828⟩⟩,⟨⟨Z622,(R (R Z2241 u75 75) u105 105),Z3878,Z7161⟩,⟨(R u118 Z1140 118),Z2647,Z5738,(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105)⟩,⟨(R u96 Z1556 96),(R (R Z3046 u115 115) u121 121),(R (R (R Z6466 u21 21) u85 85) u105 105),(R (R Z7658 u21 21) u85 85)⟩,⟨(R Z1894 u33 33),Z3427,(R (R Z6959 u21 21) u85 85),(R Z1894 u33 33)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z1993,Z3639,(R (R (R Z7056 u21 21) u75 75) u85 85)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2362 48),Z4725,(R Z7212 u74 74)⟩,⟨(R u96 Z1229 96),(R u118 Z2770 118),Z5867,(R Z7407 u77 77)⟩,⟨(R u96 Z1645 96),Z3158,Z6692,Z7784⟩⟩,⟨⟨(R Z322 u3 3),(R u112 Z2073 112),Z3704,Z7091⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2436 112),Z5333,(R Z7266 u74 74)⟩,⟨(R u89 Z1335 89),(R Z2813 u51 51),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z7458 u77 77)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R u112 (R u96 Z3309 96) 112),(R Z6790 u77 77),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z518,(R (R Z2188 u74 74) u98 98),Z3827,Z7139⟩,⟨Z1029,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z5584,(R (R Z7304 u75 75) u77 77)⟩,⟨(R u96 Z1450 96),Z2965,(R (R Z6324 u77 77) u105 105),Z7536⟩,⟨(R Z1865 u98 98),Z3337,(R Z6894 u105 105),(R Z1865 u98 98)⟩⟩,⟨⟨Z671,(R u112 Z2275 112),Z4069,(R (R Z7174 u74 74) u75 75)⟩,⟨Z1155,(R (R Z2652 u50 50) u51 51),Z5762,(R (R (R Z7342 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1561 96),Z3054,(R (R Z6484 u21 21) u85 85),(R (R Z7663 u21 21) u85 85)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3489,(R Z7002 u105 105),(R (R Z1920 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2016,Z3647,(R Z7068 u77 77)⟩,⟨(R (R Z906 u2 2) u50 50),(R u112 Z2377 112),Z5050,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105)⟩,⟨(R u96 Z1238 96),(R u118 Z2782 118),Z5980,(R (R Z7416 u77 77) u105 105)⟩,⟨(R u96 Z1649 96),Z3222,(R (R Z6749 u74 74) u77 77),Z7796⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3763,Z7104⟩,⟨Z993,(R u112 Z2473 112),Z5379,(R (R Z7277 u74 74) u105 105)⟩,⟨(R u89 Z1342 89),(R Z2835 u115 115),(R Z6222 u74 74),(R (R Z7470 u77 77) u105 105)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3319,(R (R (R Z6822 u21 21) u85 85) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z2205,Z3848,Z7146⟩,⟨Z1037,(R u113 Z2550 113),Z5649,(R Z7314 u75 75)⟩,⟨(R u96 Z1458 96),(R Z2994 u121 121),Z6368,(R (R Z7574 u21 21) u85 85)⟩,⟨Z1871,Z3384,(R (R Z6910 u74 74) u105 105),Z1871⟩⟩,⟨⟨Z724,Z2295,Z4177,(R (R Z7182 u74 74) u75 75)⟩,⟨Z1191,(R Z2677 u115 115),Z5771,(R Z7369 u75 75)⟩,⟨(R u96 Z1601 96),Z3105,(R Z6576 u105 105),(R (R (R Z7669 u21 21) u85 85) u105 105)⟩,⟨(R u34 Z1929 34),Z3500,(R Z7019 u105 105),(R u34 Z1929 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u118 Z1970 118),Z3536,(R Z7044 u74 74)⟩,⟨(R (R Z773 u75 75) u77 77),Z2329,Z4577,(R (R Z7193 u74 74) u77 77)⟩,⟨(R Z1197 u85 85),(R u49 Z2698 49),Z5842,(R (R Z7377 u75 75) u105 105)⟩,⟨(R u96 Z1606 96),Z3114,Z6616,(R (R Z7682 u21 21) u85 85)⟩⟩,⟨⟨Z256,Z2024,Z3670,(R Z7079 u77 77)⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2428 112),Z5172,(R Z7257 u74 74)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z2790,(R (R Z6056 u21 21) u85 85),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105)⟩,⟨(R u96 Z1655 96),Z3261,(R Z6771 u75 75),(R Z7820 u105 105)⟩⟩,⟨⟨Z380,Z2146,Z3773,(R (R Z7112 u21 21) u85 85)⟩,⟨Z1017,(R u112 Z2478 112),Z5453,(R (R Z7293 u75 75) u77 77)⟩,⟨(R u89 Z1388 89),(R Z2866 u54 54),(R (R Z6268 u75 75) u105 105),(R (R Z7503 u21 21) u85 85)⟩,⟨Z1818,Z3324,Z6853,Z1818⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R (R Z2237 u75 75) u105 105),Z3874,(R Z7155 u105 105)⟩,⟨(R u118 Z1134 118),Z2628,Z5706,(R Z7329 u75 75)⟩,⟨(R u96 Z1546 96),Z3018,(R (R Z6460 u21 21) u85 85),(R (R Z7654 u21 21) u85 85)⟩,⟨Z1881,Z3418,(R Z6943 u77 77),Z1881⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1988,Z3632,(R Z7051 u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2346 u77 77) u105 105),Z4661,(R (R (R Z7203 u21 21) u74 74) u85 85)⟩,⟨(R u32 Z1216 32),(R u113 Z2718 113),Z5852,(R Z7398 u77 77)⟩,⟨(R u32 Z1642 32),(R Z3152 u121 121),(R Z6648 u105 105),Z7770⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u48 Z2050 48),Z3699,Z7087⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2433 112),Z5251,(R Z7262 u74 74)⟩,⟨Z1325,Z2801,(R (R Z6124 u21 21) u85 85),(R (R (R Z7433 u21 21) u77 77) u85 85)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u48 (R u32 Z3284 32) 48),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩⟩,⟨⟨Z478,(R (R (R Z2184 u74 74) u98 98) u105 105),Z3800,(R (R Z7117 u21 21) u85 85)⟩,⟨Z1023,(R u112 Z2482 112),Z5563,(R (R (R Z7300 u75 75) u77 77) u105 105)⟩,⟨(R u96 Z1440 96),Z2958,(R (R (R Z6302 u21 21) u77 77) u85 85),(R (R Z7508 u21 21) u85 85)⟩,⟨(R u34 Z1834 34),Z3328,(R Z6868 u105 105),(R u34 Z1834 34)⟩⟩,⟨⟨(R Z639 u9 9),(R u112 Z2269 112),Z3881,Z7162⟩,⟨(R u118 Z1141 118),Z2648,Z5741,(R (R (R Z7337 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1557 96),(R (R Z3047 u115 115) u121 121),(R (R (R Z6468 u21 21) u85 85) u105 105),(R (R Z7659 u21 21) u85 85)⟩,⟨(R Z1897 u33 33),Z3445,(R (R Z6973 u21 21) u85 85),(R Z1897 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1996,Z3641,(R Z7060 u75 75)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u48 Z2364 48),Z4789,(R (R (R Z7215 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1232 96),(R u118 Z2779 118),Z5870,(R Z7408 u77 77)⟩,⟨(R u96 Z1646 96),(R Z3182 u54 54),Z6696,Z7791⟩⟩,⟨⟨(R Z326 u3 3),(R u112 Z2074 112),Z3706,(R (R Z7095 u21 21) u85 85)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2437 112),Z5342,(R Z7269 u74 74)⟩,⟨(R u89 Z1337 89),Z2823,(R (R Z6205 u74 74) u105 105),(R (R Z7461 u77 77) u105 105)⟩,⟨Z1765,(R u112 (R u96 Z3310 96) 112),(R (R Z6794 u21 21) u85 85),Z1765⟩⟩,⟨⟨Z519,Z2189,Z3831,Z7141⟩,⟨Z1031,(R u113 Z2507 113),Z5585,(R (R Z7305 u75 75) u77 77)⟩,⟨(R u96 Z1452 96),(R (R Z2970 u50 50) u57 57),Z6352,(R (R Z7569 u21 21) u85 85)⟩,⟨(R Z1866 u98 98),Z3351,Z6899,(R Z1866 u98 98)⟩⟩,⟨⟨Z676,(R u112 Z2279 112),Z4093,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85)⟩,⟨Z1167,Z2669,Z5764,(R Z7362 u75 75)⟩,⟨(R u32 Z1577 32),Z3080,(R (R Z6488 u21 21) u85 85),(R (R Z7664 u21 21) u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3493,(R Z7009 u105 105),(R (R Z1922 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2018,Z3649,(R Z7069 u77 77)⟩,⟨(R (R Z907 u2 2) u50 50),(R u112 Z2378 112),Z5053,(R (R (R Z7232 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1244 96),(R u118 Z2783 118),(R (R Z5982 u21 21) u85 85),(R Z7419 u77 77)⟩,⟨(R u96 Z1650 96),Z3248,(R (R (R Z6752 u21 21) u74 74) u85 85),(R Z7797 u105 105)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3765,Z7105⟩,⟨Z995,(R u112 Z2474 112),Z5380,(R Z7280 u74 74)⟩,⟨(R Z1359 u74 74),(R Z2836 u115 115),(R Z6224 u74 74),(R (R Z7471 u77 77) u105 105)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3320,(R (R Z6825 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z2209,Z3854,Z7148⟩,⟨Z1041,(R u113 Z2552 113),Z5679,(R Z7317 u75 75)⟩,⟨Z1466,(R Z2996 u121 121),Z6380,(R (R Z7575 u21 21) u85 85)⟩,⟨Z1873,Z3385,(R Z6926 u75 75),Z1873⟩⟩,⟨⟨Z735,Z2312,Z4225,(R (R Z7185 u74 74) u75 75)⟩,⟨Z1193,(R Z2678 u115 115),Z5832,(R (R Z7370 u75 75) u105 105)⟩,⟨(R u96 Z1602 96),Z3107,Z6580,(R (R (R Z7670 u21 21) u85 85) u105 105)⟩,⟨(R u34 Z1931 34),Z3505,(R (R Z7037 u74 74) u75 75),(R u34 Z1931 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z1972 u98 98),Z3613,(R Z7045 u74 74)⟩,⟨(R Z775 u75 75),(R (R Z2343 u77 77) u105 105),Z4601,(R (R Z7194 u74 74) u77 77)⟩,⟨(R Z1198 u85 85),(R u118 (R u113 Z2708 113) 118),Z5846,(R (R Z7380 u75 75) u105 105)⟩,⟨(R u96 Z1607 96),Z3115,(R Z6632 u105 105),(R (R Z7684 u21 21) u85 85)⟩⟩,⟨⟨Z267,Z2028,Z3672,Z7082⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2429 112),Z5189,(R (R Z7258 u74 74) u105 105)⟩,⟨Z1307,Z2795,(R (R Z6121 u21 21) u85 85),(R (R (R Z7428 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1656 96),Z3262,(R (R Z6772 u75 75) u105 105),(R Z7827 u105 105)⟩⟩,⟨⟨Z471,(R u34 Z2150 34),Z3774,(R (R Z7114 u21 21) u85 85)⟩,⟨Z1018,(R u112 Z2479 112),Z5543,(R (R Z7294 u75 75) u77 77)⟩,⟨(R u89 Z1397 89),(R u118 Z2867 118),(R Z6288 u75 75),(R (R Z7504 u21 21) u85 85)⟩,⟨(R u34 Z1821 34),Z3325,(R Z6856 u105 105),(R u34 Z1821 34)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R (R Z2238 u75 75) u105 105),Z3875,(R Z7156 u105 105)⟩,⟨(R u118 Z1137 118),Z2645,Z5707,(R (R (R Z7334 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1547 96),(R (R Z3021 u51 51) u57 57),(R (R Z6462 u21 21) u85 85),(R (R Z7656 u21 21) u85 85)⟩,⟨Z1887,Z3420,(R (R Z6947 u21 21) u85 85),Z1887⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1989,Z3633,(R (R Z7053 u75 75) u77 77)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z2347 u77 77) u105 105),Z4673,(R Z7206 u74 74)⟩,⟨(R u32 Z1219 32),(R u113 Z2719 113),Z5855,(R (R (R Z7399 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1643 96),(R Z3156 u121 121),Z6664,Z7775⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u112 Z2064 112),Z3701,(R Z7088 u105 105)⟩,⟨Z967,(R u112 Z2434 112),Z5309,(R Z7264 u74 74)⟩,⟨Z1326,Z2802,Z6140,(R (R Z7454 u77 77) u105 105)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R u112 (R u96 Z3300 96) 112),(R Z6784 u77 77),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R (R Z2186 u74 74) u98 98) u105 105),Z3821,Z7137⟩,⟨Z1025,(R u112 Z2484 112),Z5569,(R (R Z7301 u75 75) u77 77)⟩,⟨(R u96 Z1444 96),Z2959,(R (R (R Z6304 u21 21) u77 77) u85 85),(R (R Z7509 u21 21) u85 85)⟩,⟨Z1853,Z3331,(R Z6886 u77 77),Z1853⟩⟩,⟨⟨(R Z640 u9 9),(R u112 Z2273 112),Z4049,Z7170⟩,⟨(R Z1142 u85 85),(R (R Z2650 u50 50) u51 51),Z5742,(R (R (R Z7339 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1558 96),(R (R Z3049 u115 115) u121 121),(R (R Z6472 u21 21) u85 85),(R (R (R Z7660 u21 21) u85 85) u105 105)⟩,⟨Z1899,Z3460,(R (R Z6974 u21 21) u85 85),Z1899⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z2010,Z3642,(R Z7062 u75 75)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2375 112),Z4984,(R (R (R Z7229 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1235 96),(R u118 Z2780 118),Z5871,(R (R (R Z7411 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1647 96),(R Z3184 u54 54),(R Z6724 u105 105),Z7792⟩⟩,⟨⟨Z336,(R (R Z2105 u9 9) u33 33),Z3756,(R Z7100 u105 105)⟩,⟨Z989,(R u48 Z2471 48),Z5362,(R (R Z7272 u74 74) u105 105)⟩,⟨(R u89 Z1338 89),Z2833,(R (R Z6207 u74 74) u105 105),(R Z7462 u77 77)⟩,⟨(R (R Z1787 u3 3) u33 33),Z3317,(R (R Z6820 u21 21) u85 85),(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨Z522,Z2203,Z3842,Z7142⟩,⟨Z1035,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z5597,(R (R (R Z7308 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1456 96),(R (R Z2971 u50 50) u57 57),(R (R Z6354 u21 21) u85 85),(R (R Z7570 u21 21) u85 85)⟩,⟨(R Z1867 u98 98),Z3352,(R (R Z6901 u74 74) u75 75),(R Z1867 u98 98)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R u112 Z2286 112),Z4101,(R (R Z7180 u74 74) u75 75)⟩,⟨(R Z1172 u21 21),(R Z2675 u115 115),Z5767,(R (R Z7363 u75 75) u105 105)⟩,⟨(R u32 Z1578 32),Z3100,(R (R Z6492 u21 21) u85 85),(R (R Z7666 u21 21) u85 85)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3495,Z7010,(R (R Z1923 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2019,Z3651,(R (R (R Z7070 u21 21) u77 77) u85 85)⟩,⟨(R (R Z908 u2 2) u50 50),(R u112 Z2385 112),Z5056,(R (R (R Z7234 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1245 96),(R u118 Z2784 118),Z5996,(R Z7420 u77 77)⟩,⟨(R u96 Z1651 96),Z3250,(R Z6755 u74 74),(R Z7800 u105 105)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z2136,Z3767,(R (R Z7109 u21 21) u85 85)⟩,⟨Z999,(R u112 Z2475 112),Z5381,(R Z7287 u74 74)⟩,⟨Z1360,(R Z2838 u115 115),(R (R (R Z6246 u21 21) u75 75) u85 85),(R Z7476 u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3321,(R (R Z6828 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2223,Z3855,Z7150⟩,⟨Z1095,(R u118 (R u113 Z2553 113) 118),Z5690,(R (R (R Z7320 u21 21) u75 75) u85 85)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z2997 u121 121),(R (R Z6402 u21 21) u85 85),(R (R Z7577 u21 21) u85 85)⟩,⟨Z1874,Z3393,(R (R (R Z6934 u21 21) u77 77) u85 85),Z1874⟩⟩,⟨⟨Z748,Z2313,Z4285,(R (R Z7188 u74 74) u77 77)⟩,⟨Z1194,Z2681,Z5836,(R Z7371 u75 75)⟩,⟨(R u96 Z1603 96),Z3108,Z6588,(R (R (R Z7671 u21 21) u85 85) u105 105)⟩,⟨(R Z1948 u54 54),Z3527,(R (R Z7038 u74 74) u77 77),(R Z1948 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z1977,Z3614,(R (R Z7046 u74 74) u105 105)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2344 u77 77) u105 105),Z4649,(R (R (R Z7195 u74 74) u77 77) u105 105)⟩,⟨(R Z1200 u85 85),(R u118 (R u113 Z2712 113) 118),Z5847,(R (R Z7381 u75 75) u105 105)⟩,⟨(R u96 Z1608 96),Z3121,(R Z6640 u105 105),(R (R Z7686 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u48 Z2041 48),Z3677,(R (R Z7083 u21 21) u85 85)⟩,⟨Z936,(R u112 Z2430 112),Z5192,(R Z7259 u74 74)⟩,⟨Z1322,Z2796,(R (R Z6122 u21 21) u85 85),(R (R (R Z7430 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1657 96),Z3264,(R Z6773 u75 75),(R Z7831 u105 105)⟩⟩,⟨⟨Z472,(R u34 Z2156 34),Z3793,(R (R Z7115 u21 21) u85 85)⟩,⟨Z1019,(R u112 Z2480 112),Z5547,(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85)⟩,⟨(R u89 Z1401 89),Z2891,(R Z6293 u77 77),(R (R (R Z7505 u21 21) u85 85) u105 105)⟩,⟨(R u34 Z1822 34),Z3326,Z6857,(R u34 Z1822 34)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z2239 u75 75) u105 105),Z3877,Z7160⟩,⟨(R u118 Z1139 118),Z2646,Z5732,(R (R (R Z7335 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1548 96),Z3044,(R (R Z6464 u21 21) u85 85),(R (R Z7657 u21 21) u85 85)⟩,⟨Z1891,Z3424,Z6950,Z1891⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1990,Z3637,(R Z7054 u75 75)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2348,Z4689,(R Z7209 u74 74)⟩,⟨(R u32 Z1221 32),(R u113 Z2724 113),Z5856,(R Z7402 u77 77)⟩,⟨(R u96 Z1644 96),(R Z3157 u121 121),Z6668,(R Z7779 u105 105)⟩⟩,⟨⟨Z300,(R u112 Z2067 112),Z3703,Z7089⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2435 112),Z5330,(R (R Z7265 u74 74) u105 105)⟩,⟨Z1327,Z2807,(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z7455 u77 77)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R u112 (R u96 Z3306 96) 112),(R Z6787 u77 77),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R Z2187 u74 74) u98 98) u105 105),Z3823,(R Z7138 u105 105)⟩,⟨Z1027,(R u112 Z2487 112),Z5581,(R (R Z7303 u75 75) u77 77)⟩,⟨(R u96 Z1445 96),Z2962,(R Z6320 u77 77),(R Z7532 u105 105)⟩,⟨Z1854,Z3335,Z6888,Z1854⟩⟩,⟨⟨(R Z644 u9 9),(R u112 Z2274 112),Z4053,(R (R (R Z7173 u74 74) u75 75) u77 77)⟩,⟨Z1148,(R (R Z2651 u50 50) u51 51),Z5751,(R (R (R Z7340 u21 21) u75 75) u85 85)⟩,⟨(R u96 Z1559 96),(R (R Z3051 u115 115) u121 121),(R (R Z6480 u21 21) u85 85),(R (R Z7661 u21 21) u85 85)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3488,(R (R (R Z6975 u21 21) u85 85) u105 105),(R (R Z1919 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z2015,Z3644,(R Z7064 u75 75)⟩,⟨Z883,(R u112 Z2376 112),Z5014,(R (R (R Z7230 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1236 96),(R u118 Z2781 118),Z5976,(R Z7414 u77 77)⟩,⟨(R u96 Z1648 96),(R u118 Z3202 118),(R (R Z6748 u74 74) u75 75),Z7795⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3762,Z7101⟩,⟨Z992,(R u112 Z2472 112),Z5378,(R (R Z7275 u74 74) u105 105)⟩,⟨(R u89 Z1340 89),(R Z2834 u115 115),(R (R Z6208 u74 74) u105 105),(R (R Z7468 u77 77) u105 105)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3318,(R (R Z6821 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z2204,Z3847,(R Z7145 u105 105)⟩,⟨Z1036,(R u118 (R u113 Z2549 113) 118),Z5634,(R Z7312 u75 75)⟩,⟨(R u96 Z1457 96),(R Z2993 u121 121),(R (R Z6356 u21 21) u85 85),(R (R (R Z7571 u21 21) u85 85) u105 105)⟩,⟨(R Z1868 u98 98),Z3359,(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z1868 u98 98)⟩⟩,⟨⟨(R Z723 u74 74),(R u112 Z2287 112),Z4109,(R (R (R Z7181 u74 74) u75 75) u105 105)⟩,⟨Z1180,(R Z2676 u115 115),Z5768,(R Z7367 u75 75)⟩,⟨(R u96 Z1600 96),Z3104,Z6572,(R (R (R Z7667 u21 21) u85 85) u105 105)⟩,⟨Z1924,Z3496,(R Z7016 u105 105),Z1924⟩⟩⟩,⟨⟨⟨Z247,Z2021,Z3665,(R (R Z7075 u77 77) u105 105)⟩,⟨Z920,(R u112 Z2389 112),Z5137,(R (R (R Z7235 u21 21) u74 74) u85 85)⟩,⟨(R u89 (R u73 Z1283 73) 89),(R u118 Z2786 118),Z6008,(R (R (R Z7425 u21 21) u77 77) u85 85)⟩,⟨(R u96 Z1653 96),Z3258,(R Z6756 u74 74),Z7805⟩⟩,⟨⟨Z353,(R u34 Z2144 34),Z3769,(R (R Z7110 u21 21) u85 85)⟩,⟨Z1005,(R u112 Z2476 112),Z5400,(R Z7290 u74 74)⟩,⟨Z1378,(R Z2839 u115 115),(R (R (R Z6248 u21 21) u75 75) u85 85),Z7492⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3322,Z6848,(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z565,Z2232,Z3866,(R Z7152 u105 105)⟩,⟨(R (R Z1119 u21 21) u54 54),(R u118 (R u113 Z2555 113) 118),Z5692,(R Z7324 u75 75)⟩,⟨(R u32 Z1534 32),Z2999,(R (R Z6404 u21 21) u85 85),(R (R Z7652 u21 21) u85 85)⟩,⟨Z1879,Z3412,(R Z6937 u77 77),Z1879⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z2314,Z4309,(R (R Z7189 u74 74) u77 77)⟩,⟨(R Z1195 u85 85),(R u49 Z2692 49),Z5840,(R Z7374 u75 75)⟩,⟨(R u96 Z1604 96),Z3109,Z6596,(R (R (R Z7672 u21 21) u85 85) u105 105)⟩,⟨(R u118 Z1960 118),Z3528,(R Z7040 u74 74),(R u118 Z1960 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13154 ok13154)
