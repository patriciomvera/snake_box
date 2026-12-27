import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 11068532865974057410572) (lf 9150296715071022415900) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793849485) (lf 14094180434) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127590605) (lf 1125982378402283542) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112709673787531) (lf 918823944382414872) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633159703) (lf 9371783745845017919518) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 675614713312362504) (lf 14698586323) (lf 14698586323)) (node (lf 16711884985) (lf 91262820859940) (lf 16711884985) (lf 16711884985))) (node (node (lf 117110136316053) (lf 837764099630121004) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 9371927884122838220872) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278171) (lf 76968230076428) (lf 51133398278171) (lf 51133398278171)) (node (lf 3350935) (lf 13153894450) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 927853684363739212) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 1062938032275816462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1107963581577969678) (lf 17114587295) (lf 17114587295)) (node (lf 3309875) (lf 9224480030123436720196) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 12819226791) (lf 8043591149838238384156) (lf 12819226791) (lf 12819226791)) (node (lf 52232104534031) (lf 1157554859760517188) (lf 52232104534031) (lf 52232104534031)) (node (lf 17047339182) (lf 137449020801046) (lf 17047339182) (lf 17047339182))) (node (node (lf 43432789794823) (lf 878304192388087836) (lf 43432789794823) (lf 43432789794823)) (node (lf 8120639543) (lf 9371864816135868874792) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 1107960283042971656) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144052860663513306) (lf 115454224252964) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12282175639) (lf 954858789453594670) (lf 12282175639) (lf 12282175639)) (node (lf 8523341855) (lf 9372063002007264231514) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 115458116829196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 115462009143366) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843072142) (lf 1080983768276009050) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 135249863385206) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 747680011448008726) (lf 2105567) (lf 2105567)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879702697) (lf 8043699236229295472668) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 141304022384744) (lf 14966972615) (lf 14966972615)) (node (lf 16980533461) (lf 135247849357338) (lf 16980533461) (lf 16980533461))) (node (node (lf 26939175854093) (lf 878296495940796446) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622809) (lf 9372062976718496792620) (lf 16711622809) (lf 16711622809)) (node (lf 14967005383) (lf 129751499767816) (lf 14967005383) (lf 14967005383)) (node (lf 16980484317) (lf 1126035154961088548) (lf 16980484317) (lf 16980484317))) (node (node (lf 119307280490633) (lf 900819991971561526) (lf 119307280490633) (lf 119307280490633)) (node (lf 466993) (lf 88519813054472) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 9224434963340837355532) (lf 8389369941) (lf 8389369941)) (node (lf 3244315) (lf 16778215528) (lf 3244315) (lf 3244315))) (node (node (lf 30239724216359) (lf 6862900443329807499280) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211819656) (lf 135250735710234) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1597603) (lf 137448886583332) (lf 1597603) (lf 1597603)) (lf 3293515))) (node (node (node (lf 5033287691) (lf 954852740864573456) (lf 5033287691) (lf 5033287691)) (node (lf 11363464596172608782372) (lf 8043555122140730982430) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 639585916293333000) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 16778215450) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674566190327676371080) (lf 783718705078321192) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16778772667) (lf 8043699252721969889338) (lf 16778772667) (lf 16778772667)) (node (lf 1777753) (lf 1125974681821446152) (lf 1777753) (lf 1777753)) (node (lf 1056895) (lf 7453367402570055188518) (lf 1056895) (lf 1056895))) (node (node (lf 10404369013426366930954) (lf 981891933633462330) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105521) (lf 17248124940) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 91268994875406) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 115455700910130) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999397) (lf 6862900447727854010392) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 909818394999078950) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 945863683820109892) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 129754989985965) (lf 6862945485923151052828) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323533) (lf 1056872) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399366860) (lf 747680008495218710) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112710479126669) (lf 1080953530968047640) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642742935) (lf 8043735266125826129950) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 675614717875765256) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 1062940778772611108) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 954862087250813074) (lf 954857689941966892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091053) (lf 9298140910026889052236) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 747674506507878412) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 852018) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 1117004868713644108) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276964839618) (lf 17248190500) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1056863) (lf 891790798524825614) (lf 1056863) (lf 1056863)) (node (lf 3424565) (lf 945864780378947654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3342715) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 7379535384781250838556) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720590862) (lf 1157540566243360838) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 111225898279994892218925104) (lf 1107967979624480790) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 87420906365067) (lf 918841536836894748) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825541145) (lf 9372080988917983051816) (lf 3825541145) (lf 3825541145)) (node (lf 14564368533) (lf 7305658325498614562824) (lf 14564368533) (lf 14564368533)) (node (lf 1144052310303523002) (lf 909834881834975268) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 819742003801809042) (lf 1135002774548742190) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325179) (lf 9372081028500401651824) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 137448349712396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 137452242026566) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 1117024659922944112) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 10805755926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 1107967981638303766) (lf 2105565) (lf 2105565)) (lf 3260741))) (node (node (node (lf 110511187435657) (lf 734172510832263184) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 8043735265026314502172) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 5239505895649074839560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582581) (lf 891803990382395418) (lf 16980582581) (lf 16980582581))) (node (node (lf 82209907356971112272592904) (lf 837759151492251678) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67624059232283) (lf 8043618184630142189620) (lf 67624059232283) (lf 67624059232283)) (node (lf 14161600663) (lf 891787497708077064) (lf 14161600663) (lf 14161600663)) (node (lf 14093889002893577470014) (lf 111061815083046) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 32437673631771) (lf 954863187500105782) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 88519813251080) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 7748308128972945932302) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 891820483057057842) (lf 3375389) (lf 3375389))) (node (node (lf 3691307015) (lf 6862963493724590800912) (lf 3691307015) (lf 3691307015)) (node (lf 1486237360290627659) (lf 1318948) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876165) (lf 1107976777731325990) (lf 1876165) (lf 1876165)) (lf 3457357))) (node (node (node (lf 13624270987) (lf 1134996725959720976) (lf 13624270987) (lf 13624270987)) (node (lf 12685058197) (lf 8043591150937750011934) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 7748272096877392019464) (lf 14027432137) (lf 14027432137)) (node (lf 17114800375) (lf 107759119400986) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659219) (lf 900812295390167080) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 8043735281518988918842) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 675621317361451020) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 9224254833649393369126) (lf 2105599) (lf 2105599))) (node (node (lf 51129237069837) (lf 1144016570873266234) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630403) (lf 88520619311118) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 9529868302) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 1108015258624950322) (lf 3424553) (lf 3424553))) (node (node (lf 97318121824393) (lf 8043618169236979400728) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 1318962) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1107996568940625994) (lf 1941613) (lf 1941613)) (lf 3318163)))) (node (node (node (node (lf 106663500726410) (lf 3375481) (lf 106663500726410) (lf 106663500726410)) (node (lf 1062952877965025420) (lf 6862963500321660567580) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132676) (lf 16509747233) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 10066739222) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918820095555379338) (lf 734173611149213724) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974287311014) (lf 9371927861033094037534) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1531274456747122770) (lf 747672307484622856) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1702429936633724986) (lf 13288128548) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 30238650343447) (lf 1135001675037114412) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 9372081008709192351820) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 1062926485121433612) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 108864805060676) (lf 3211529) (lf 3211529))) (node (node (lf 52231030431759) (lf 981897979403911246) (lf 52231030431759) (lf 52231030431759)) (node (lf 1468216364308684806) (lf 1319060) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1056861) (lf 9076707889463073259534) (lf 1056861) (lf 1056861)) (node (lf 3391803) (lf 9224480031222948347974) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 8043618171436002656284) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 111061479784522) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011597390000) (lf 9076707893861119770646) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 113811198828687) (lf 981874339434151964) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 8043618180232095678508) (lf 12416639145) (lf 12416639145)) (node (lf 14295802005) (lf 8707610875103090622472) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227553852) (lf 108858631045156) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84628054252200188107210760) (lf 918833290969448500) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 10805739649) (lf 12819226783) (lf 12819226783)) (node (lf 1126020867820241098) (lf 7748515293456293724172) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293463) (lf 135253487173706) (lf 3293463) (lf 3293463))) (node (node (lf 1319065) (lf 1135043456478969976) (lf 1319065) (lf 1319065)) (node (lf 114912455614601) (lf 270362) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 91269397528612) (lf 1777825) (lf 1777825)) (lf 3227975))) (node (node (node (lf 109961364504713) (lf 783715955024183312) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686353) (lf 9298140883638609985564) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 630578717978099720) (lf 7583965263) (lf 7583965263)) (node (lf 16980287669) (lf 409626) (lf 16980287669) (lf 16980287669))) (node (node (lf 79724190736521) (lf 918823944785068062) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 9371846809433940754486) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577716375) (lf 7305793433487435923464) (lf 16577716375) (lf 16577716375)) (node (lf 17114816759) (lf 135251071254566) (lf 17114816759) (lf 17114816759))) (node (node (lf 50031738724379) (lf 1135007172595253302) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 88520619294732) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 1062927584632979470) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 945864778902454322) (lf 3490077) (lf 3490077))) (node (node (lf 100067236438178) (lf 9371765723749927010320) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410416455883) (lf 115459526115364) (lf 120410416455883) (lf 120410416455883)) (node (lf 974919) (lf 13557203018) (lf 974919) (lf 974919)) (lf 3457359))) (node (node (node (lf 24740957921293) (lf 756694357796782104) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772796951) (lf 7379535385880762466334) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 9933225992) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 945864778902454298) (lf 17114783927) (lf 17114783927))) (node (node (lf 86321931657363) (lf 981877088682983464) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107765) (lf 9371927876426256826426) (lf 8389107765) (lf 8389107765)) (node (lf 1777865) (lf 9933258764) (lf 1777865) (lf 1777865)) (node (lf 3162371) (lf 7748542329347709157414) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958028) (lf 927851487487967304) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 46734412161093) (lf 747686058359308302) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 115458251046926) (lf 14967070927) (lf 14967070927)) (node (lf 3522861) (lf 9076707919149887209540) (lf 3522861) (lf 3522861))) (node (node (lf 96768366002312) (lf 6420178592157042720796) (lf 96768366002312) (lf 96768366002312)) (node (lf 100344827939109294114897932) (lf 17248583748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 82466727739414) (lf 68726792233005) (lf 68726792233005)) (lf 3473761)))) (node (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 1360121175480778766) (lf 9371720694350722990108) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8707854107422429315212) (lf 16778535034) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114456239) (lf 115458787917846) (lf 17114456239) (lf 17114456239))) (node (node (lf 1171471) (lf 783715955829489692) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 121510330785989) (lf 891787497707962376) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067032763) (lf 15838576676) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1252030385236402182) (lf 837765199141748782) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4228309023) (lf 9150666044325327929434) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 9395650572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802154638) (lf 981901277938794580) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535120453701) (lf 17248190568) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 9224317870850037137422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440961) (lf 1126015363751673938) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 9371783744745506291740) (lf 3288670225) (lf 3288670225)) (node (lf 13893198023) (lf 1108000967859552338) (lf 13893198023) (lf 13893198023)) (node (lf 16846348531) (lf 111055640756250) (lf 16846348531) (lf 16846348531))) (node (node (lf 927837191354318991) (lf 1134996726765027356) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 9371864818334892130348) (lf 12416622745) (lf 12416622745)) (node (lf 14564352151) (lf 108860778528776) (lf 14564352151) (lf 14564352151)) (node (lf 16980599021) (lf 1108000964973576228) (lf 16980599021) (lf 16980599021))) (node (node (lf 119307280507029) (lf 1080962877555081268) (lf 119307280507029) (lf 119307280507029)) (node (lf 516153) (lf 630578723279699976) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 8707773006888699510796) (lf 6241869901) (lf 6241869901)) (node (lf 3473689) (lf 135254024044626) (lf 3473689) (lf 3473689))) (node (node (lf 1315075283132653572) (lf 6862891436130552741904) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819716) (lf 141301337702426) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 111060607123492) (lf 1990885) (lf 1990885)) (lf 3539273))) (node (node (node (lf 1006739467) (lf 900809545336029200) (lf 1006739467) (lf 1006739467)) (node (lf 168229171806259) (lf 9372080982320913285148) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 9224002615577585745928) (lf 5436448785) (lf 5436448785)) (node (lf 1117025763797401780) (lf 14093533210) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 114910844559503) (lf 981874339568369694) (lf 114910844559503) (lf 114910844559503)) (node (lf 137451705696443) (lf 9372026953419035902006) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108007568621060246) (lf 909801898499457032) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17114783967) (lf 91266444836902) (lf 17114783967) (lf 17114783967))) (node (node (lf 50031738707979) (lf 918836589504331834) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515697) (lf 88520081489932) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 882783596853886990) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 111057654333490) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241189) (lf 9372080975723843518480) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300482) (lf 11141128230) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584161865) (lf 16509993078) (lf 7584161865) (lf 7584161865)) (lf 3277139))) (node (node (node (lf 42334217805837) (lf 819744752580083736) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239992635415) (lf 8043618172535514284062) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 945837294735736840) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445145505848) (lf 111057654333466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117108525670547) (lf 1144006675268616232) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107381) (lf 9372062984415078187066) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 81373256548364) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 1062940778773151782) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489035404) (lf 1117002669690388552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459212463588810756) (lf 891801246435426318) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 2089183) (lf 137448483930126) (lf 2089183) (lf 2089183)) (node (lf 3162419) (lf 9224317900536851087428) (lf 3162419) (lf 3162419))) (node (node (lf 1417261) (lf 7600770212876601507868) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 13557309514) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823917) (lf 82466727821334) (lf 132507057823917) (lf 132507057823917)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 130304007577741) (lf 9297870667660967264284) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 17248698450) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 91269531746326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093899) (lf 927831143637172248) (lf 112710479093899) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 8043681222930297585694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 6124994647185017716744) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410315055288) (lf 882796790993436708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117110136348821) (lf 900814494413422636) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 51133398212635) (lf 9395453964) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 13288128562) (lf 3416479) (lf 3416479))) (node (node (lf 17044242358287) (lf 954875282128011340) (lf 17044242358287) (lf 17044242358287)) (node (lf 954875284611965122) (lf 1157554856136638478) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778333) (lf 7748515294555805351950) (lf 778333) (lf 778333)) (node (lf 3326259) (lf 7748542346939895201862) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3244411) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 6863008536317934354460) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623686) (lf 1126007669787672644) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1974385) (lf 945838390623223830) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 900809546141335580) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 9298140890235679752232) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 91268592222216) (lf 14295916693) (lf 14295916693)) (node (lf 1144052860663513274) (lf 6979731492) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 100615985488019) (lf 981880387217866798) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325111) (lf 9372081016405773746266) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9396092940) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408145) (lf 13288407110) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 1117012565295038554) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 137449759211642) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 10067542038) (lf 1826977) (lf 1826977)) (lf 3178821))) (node (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702673) (lf 9298077833243826683932) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1157560360003092588) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980533429) (lf 137447141048346) (lf 16980533429) (lf 16980533429))) (node (node (lf 26939175854089) (lf 783715955963707422) (lf 26939175854089) (lf 26939175854089)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 16577716435) (lf 135249057988616) (lf 16577716435) (lf 16577716435)) (node (lf 16980484285) (lf 11140481062) (lf 16980484285) (lf 16980484285))) (node (node (lf 7969822190145161576596) (lf 918834390481076278) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1056825) (lf 88519813136392) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 81373390209038) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 135255768875116) (lf 3277083) (lf 3277083))) (node (node (lf 30239321546759) (lf 7526983229984559317008) (lf 30239321546759) (lf 30239321546759)) (node (lf 972891882211803272) (lf 141304022384666) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 133056209371298) (lf 11141283878) (lf 133056209371298) (lf 133056209371298)) (lf 3342667))) (node (node (node (lf 5033385995) (lf 981874338628845584) (lf 5033385995) (lf 5033385995)) (node (lf 1387141674337476658) (lf 9371720695450234617886) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14027448521) (lf 78074452492296) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 137447141163034) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 810740302842593320) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 9298077849736501100602) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 9224479997138087886856) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 7748515307749944885286) (lf 1056893) (lf 1056893))) (node (node (lf 10404369013426501148682) (lf 1080966176089964602) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105505) (lf 891801246301208588) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 7748380186566983991310) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 1062964968028782642) (lf 3260709) (lf 3260709))) (node (node (lf 57727112224777) (lf 8043492068447412797464) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 945847192018108454) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 107762072485956) (lf 66528037642281) (lf 66528037642281)) (lf 3539285)))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 129754184654988) (lf 8043537106642709839900) (lf 129754184654988) (lf 129754184654988)) (node (lf 121509793800333) (lf 2105448) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366828) (lf 8707610882799672016918) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 112711552868493) (lf 1116982327987077144) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 8855419026968287068190) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 9076473698983914684424) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727731871803) (lf 1107976775717404708) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 954862087519248530) (lf 981879287706239020) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091037) (lf 9371927886321861476428) (lf 16980091037) (lf 16980091037)) (node (lf 52232909840411) (lf 9395535884) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 15838576690) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 1135019267223158860) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 91270270844966) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 9076689875064563744782) (lf 778273) (lf 778273)) (node (lf 3506485) (lf 9076743949046417866822) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 7527109337371195686940) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 108862456528966) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177937) (lf 7748515298953851863062) (lf 16175177937) (lf 16175177937))) (node (node (lf 96217938927759) (lf 927831143905607708) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 6862999537914772619308) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 7453232278088559411208) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 945863679390810148) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 819754099167117364) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 9372081032898448162936) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867210) (lf 76972793675788) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522833) (lf 115462277578826) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 1135039058432458864) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 17248206870) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 9932406810) (lf 1810593) (lf 1810593)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 734173610343907344) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 9298113862040845713436) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 630578717038575624) (lf 1712209) (lf 1712209)) (node (lf 16711852213) (lf 945847186716147738) (lf 16711852213) (lf 16711852213))) (node (node (lf 82209907429036952849072140) (lf 878304192522305566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638576115739) (lf 9372026952319524274228) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577618071) (lf 74773770420232) (lf 16577618071) (lf 16577618071)) (node (lf 115457138711704186634616894) (lf 115459861659686) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859676187) (lf 981884785264377910) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 909815644542287880) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 9529671694) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 945863679390810162) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 9150359758868735950864) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 2105380) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 974953) (lf 1212466) (lf 974953) (lf 974953)) (lf 3490125))) (node (node (node (lf 111060205011083) (lf 1144003925214478352) (lf 111060205011083) (lf 111060205011083)) (node (lf 103366442524820) (lf 6863008537417445982238) (lf 103366442524820) (lf 103366442524820)) (node (lf 16174948557) (lf 639585920856735752) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 1107993268392067098) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161191059) (lf 918826693899681832) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 81373255909388) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 7748524314949199642662) (lf 2105597) (lf 2105597))) (node (node (lf 10478164982626875817996) (lf 918844286085726280) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 88520215707662) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 107761669537806) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 891820485338775620) (lf 3522857) (lf 3522857))) (node (node (lf 101716168335497) (lf 9372026936926361485336) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 2105394) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 129752305074280) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 16510099574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734799) (lf 107762206408726) (lf 17114734799) (lf 17114734799))) (node (node (lf 918828891648401546) (lf 878288799225069596) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974287310998) (lf 9372026940224896368670) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1531274456747122756) (lf 9127100424) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 140204713140467) (lf 13556596772) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 30238650327047) (lf 1144008874291871788) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341791) (lf 9372026966613175435342) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 91268860657676) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260681) (lf 111063828348996) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550798358) (lf 1080977171206242382) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13893181639) (lf 108862456889414) (lf 13893181639) (lf 13893181639)) (node (lf 729169) (lf 9224281842053018107918) (lf 729169) (lf 729169)) (node (lf 3350935) (lf 945866979402203210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3473789) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288703017) (lf 8855274910680699322396) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 1157562556744679498) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023667) (lf 945838392099880982) (lf 2023667) (lf 2023667))) (node (node (lf 783713206245908618) (lf 981891931620196380) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639129) (lf 9297996777246626889772) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 9076545756577952743432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020102025499227422780) (lf 945866977925742628) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10330573028833030774792) (lf 927840490224205876) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325167) (lf 141303082745889) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868874) (lf 882782499758440460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375385) (lf 137452510462026) (lf 3375385) (lf 3375385))) (node (node (lf 1319057) (lf 1144052854756982908) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 1318938) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 1212452) (lf 2105553) (lf 2105553)) (lf 3260743))) (node (node (node (lf 109962438246537) (lf 810737552788455440) (lf 109962438246537) (lf 109962438246537)) (node (lf 32439284441139) (lf 9371927859933582409756) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 7231754255613330292744) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461781422292) (lf 13153894426) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 97316511015053) (lf 918841536971112478) (lf 97316511015053) (lf 97316511015053)) (node (lf 11585104751533025091634) (lf 9371864823832450269238) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16577519767) (lf 7453367386077380771848) (lf 16577519767) (lf 16577519767)) (node (lf 140204578889919) (lf 137450094542886) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 32437673615371) (lf 1144014371850010678) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548465) (lf 81373256753164) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 747675606019506190) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 108858631045170) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 8043618164838932889616) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 10805379108) (lf 113813212455051) (lf 113813212455051)) (node (lf 974887) (lf 14094073938) (lf 974887) (lf 974887)) (lf 3162451))) (node (node (node (lf 42333143965709) (lf 774708756306296856) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 7527109338470707314718) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 81372987670536) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822262) (lf 108858631045146) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 99516071190675) (lf 1080956280485314600) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 9298239979323086733370) (lf 4094009373) (lf 4094009373)) (node (lf 2040025) (lf 81373256105996) (lf 2040025) (lf 2040025)) (node (lf 3195139) (lf 945847188192903206) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 981894680869027912) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336097181701) (lf 10805690382) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587355) (lf 9530310670) (lf 17114587355) (lf 17114587355)) (node (lf 3359023) (lf 9224281871739832057924) (lf 3359023) (lf 3359023))) (node (node (lf 101166412513416) (lf 6641539521041959993372) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912724082885) (lf 13288128545) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 82470351618070) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3490145)))) (node (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 6862972507520915324956) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 17249026170) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617742) (lf 10067181590) (lf 17047617742) (lf 17047617742))) (node (node (lf 25840603766799) (lf 810737553593761820) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 9297996775047603634216) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 909801896485879816) (lf 14832804051) (lf 14832804051)) (node (lf 140204578857179) (lf 16509747236) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10268893331) (lf 900815593925050414) (lf 10268893331) (lf 10268893331)) (node (lf 8523341879) (lf 9298239996915272777818) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 107761535320076) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 135253084520516) (lf 3326221) (lf 3326221))) (node (node (lf 999887088878010510) (lf 1080980469741125716) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 48933166964805) (lf 129753177817196) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 1107963581578412046) (lf 1827037) (lf 1827037)) (node (lf 3473729) (lf 9224480037820018114642) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 8043681221830785957916) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1157562557281550418) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 115454224138266) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837191354310794) (lf 1144003926019784732) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622837) (lf 9371900847131911159852) (lf 16711622837) (lf 16711622837)) (node (lf 16577667271) (lf 111059801817096) (lf 16577667271) (lf 16577667271)) (node (lf 16980599005) (lf 1126015363751493668) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715094462601) (lf 1135006073083625524) (lf 101715094462601) (lf 101715094462601)) (node (lf 516145) (lf 1157502079175065608) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 945832894541742092) (lf 8389369947) (lf 8389369947)) (node (lf 3490073) (lf 137453047332946) (lf 3490073) (lf 3490073))) (node (node (lf 1315079681179164676) (lf 8043483056850111528976) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7969930299079227113608) (lf 10805379098) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 115458653700132) (lf 1876163) (lf 1876163)) (lf 3162443))) (node (node (node (lf 1812045835) (lf 900827137522073616) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 8043537107742221467678) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 666610819303325704) (lf 7583965257) (lf 7583965257)) (node (lf 1135040162306883764) (lf 851994) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 97316510998665) (lf 1134996726899245086) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451705696443) (lf 9372062982216054931510) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108004269683425430) (lf 9224281838754483224584) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114783935) (lf 1062940778772709414) (lf 17114783935) (lf 17114783935))) (node (node (lf 10404224882845128286218) (lf 927843788759089210) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515681) (lf 88520081571852) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 945833992576598030) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 1062960569982206002) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241161) (lf 5829873772398985314328) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 17248337958) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584161833) (lf 16778428538) (lf 7584161833) (lf 7584161833)) (lf 3293523))) (node (node (node (lf 81000834017446539126980612) (lf 837759151089598488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633258023) (lf 8855274911780210950174) (lf 65424633258023) (lf 65424633258023)) (node (lf 22683484243) (lf 81372988112904) (lf 22683484243) (lf 22683484243)) (node (lf 13872528070709319761976) (lf 115455700910106) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107373) (lf 9372080998813587701818) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1062930885316018188) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 1107976775717945382) (lf 3293443) (lf 3293443))) (node (node (lf 990895282853224596) (lf 1135017068199903304) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459212463857246212) (lf 909815644944941070) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826975) (lf 945833992576712718) (lf 1826975) (lf 1826975)) (node (lf 3195187) (lf 1062957271447568452) (lf 3195187) (lf 3195187))) (node (node (lf 26941055082509) (lf 7822131141761518780444) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 13557047370) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 945838390623109142) (lf 139104396091597) (lf 139104396091597)) (lf 3244397))))) (node (node (node (node (node (lf 141837671120900) (lf 3441009) (lf 141837671120900) (lf 141837671120900)) (node (lf 130304812884109) (lf 9371657643955939688476) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 852001) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 7231871356900223533078) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 954852741401444376) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 8043699237328807100446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361344659) (lf 82472499068936) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 945847186716147748) (lf 2056315) (lf 2056315))) (node (node (lf 810733705035423890) (lf 918828892922937388) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16980091061) (lf 9372081006510169096264) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978075) (lf 945832893064888332) (lf 67626206978075) (lf 67626206978075)) (node (lf 3449251) (lf 13556596786) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870935) (lf 981896879892283468) (lf 34636696870935) (lf 34636696870935)) (node (lf 1026932878649893058) (lf 10805739546) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778329) (lf 882783599270068238) (lf 778329) (lf 778329)) (node (lf 3375413) (lf 909835983359918150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3277179) (lf 4764803079) (lf 4764803079)) (node (lf 12819226767) (lf 8043600157037493141532) (lf 12819226767) (lf 12819226767)) (node (lf 100948774286038799349235726) (lf 909835987185123398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132188794928) (lf 82470351814678) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 81605370651179753903570950) (lf 900827138327379996) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3825639449) (lf 9371927866530652176424) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 747672308289945608) (lf 14564368581) (lf 14564368581)) (node (lf 1144052860663316666) (lf 135247849472036) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10671546515) (lf 1080959579020197934) (lf 10671546515) (lf 10671546515)) (node (lf 12819325103) (lf 9298276037806919712880) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 129751768203276) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 129755660517446) (lf 3440913) (lf 3440913))) (node (node (lf 270367) (lf 1135026963804553306) (lf 270367) (lf 270367)) (node (lf 57729259970569) (lf 88520752660502) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 909809598033641494) (lf 1810649) (lf 1810649)) (lf 3195205))) (node (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16174686383) (lf 9371864809538799108124) (lf 16174686383) (lf 16174686383)) (node (lf 13893165199) (lf 1126029660020228204) (lf 13893165199) (lf 13893165199)) (node (lf 16980582629) (lf 11140382746) (lf 16980582629) (lf 16980582629))) (node (node (lf 44531361882121) (lf 810737553727979550) (lf 44531361882121) (lf 44531361882121)) (node (lf 33539064487963) (lf 8043618181331607306286) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967005335) (lf 137448081276936) (lf 14967005335) (lf 14967005335)) (node (lf 9445872513899808129212) (lf 107763280150566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822190145161576584) (lf 927841589735833654) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96718788214909369626001440) (lf 9127075848) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 9933275150) (lf 8389369933) (lf 8389369933)) (node (lf 3293467) (lf 137454792163436) (lf 3293467) (lf 3293467))) (node (node (lf 3691323431) (lf 8043492064049366286352) (lf 3691323431) (lf 3691323431)) (node (lf 1663051) (lf 91268122460196) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 91269397626918) (lf 1941733) (lf 1941733)) (lf 3391821))) (node (node (node (lf 9597722763) (lf 1080953530431176720) (lf 9597722763) (lf 9597722763)) (node (lf 1387141674337476644) (lf 8043564129339985739806) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948559) (lf 639585917232857096) (lf 16174948559) (lf 16174948559)) (node (lf 8523800631) (lf 909834881834975258) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252850312) (lf 819747502097350696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 9371864826031473524794) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 639588115316588556) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 882796793409601574) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 1116994973108994106) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 88520082128908) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 747675610448707598) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 1126015363751493682) (lf 3309861) (lf 3309861))) (node (node (lf 89462576903014139050622984) (lf 7822176175558769311768) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 42336231399437) (lf 1157554857747251238) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 111060607369290) (lf 62129453998121) (lf 62129453998121)) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025420) (lf 9371702679952213475356) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886822541) (lf 15839010924) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 9076545764274534137878) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 1134996726496591896) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 9150566932148176764958) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995625029) (lf 9127018504) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243499579) (lf 409636) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 954862087519273109) (lf 1080958479508570156) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564735) (lf 9372026965513663807564) (lf 1564735) (lf 1564735)) (node (lf 67626341195803) (lf 882782497342259212) (lf 67626341195803) (lf 67626341195803)) (node (lf 3383707) (lf 16509747250) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 1135019269370642508) (lf 52231030431771) (lf 52231030431771)) (node (lf 5302198343) (lf 91269398274086) (lf 5302198343) (lf 5302198343)) (node (lf 761945) (lf 7748542316153569624078) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 9224317901636362715206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 3288719401) (lf 7600896313666168111132) (lf 3288719401) (lf 3288719401)) (node (lf 14027448523) (lf 1107994370789785670) (lf 14027448523) (lf 14027448523)) (node (lf 16175177905) (lf 909809595080851478) (lf 16175177905) (lf 16175177905))) (node (node (lf 113810124972175) (lf 954852741669879836) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 9371765739143089799212) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 7748380183268449107976) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732019293) (lf 107759119400996) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330573015638421454856) (lf 837768497676632116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819292319) (lf 88520082333708) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967399051474) (lf 1062926485121548300) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211543) (lf 13556842570) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 1144046257687216240) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 88520753217558) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1212442) (lf 1777873) (lf 1777873)) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 756694357259911184) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 6124949611188743929864) (lf 5436465229) (lf 5436465229)) (node (lf 16980418773) (lf 91266444738586) (lf 16980418773) (lf 16980418773))) (node (node (lf 82209907429036952849072136) (lf 900809546275553310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624193450035) (lf 9372080995515052818484) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577716423) (lf 1107960283043086344) (lf 16577716423) (lf 16577716423)) (node (lf 14093889002893577273406) (lf 11140923430) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 32437539397643) (lf 1080963977066709046) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564833) (lf 88519813693448) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 891790796242763790) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 107759119401010) (lf 3440925) (lf 3440925))) (node (node (lf 95668787273890) (lf 9297933711458680799248) (lf 95668787273890) (lf 95668787273890)) (node (lf 1486237360156401674) (lf 108862456250404) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 860231) (lf 13154549828) (lf 860231) (lf 860231)) (lf 3359055))) (node (node (node (lf 1155085) (lf 734172511369134104) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 8043600158137004769310) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 81372987555848) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 1126007667169984538) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 927833893154439208) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 9150566947541339553850) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 81373255991308) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 891803992664358950) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958042) (lf 918844288233209928) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1728707) (lf 141296773840910) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 108861181181966) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 7748542345840383574084) (lf 3391789) (lf 3391789))) (node (node (lf 828759099802173576) (lf 9372080980121890029592) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551661581) (lf 13153894433) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 135249863295080) (lf 68727060930605) (lf 68727060930605)) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 1360121175547961358) (lf 8043555121041219354652) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8707800064226900869260) (lf 17248993398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734767) (lf 108861718052886) (lf 17114734767) (lf 17114734767))) (node (node (lf 918828892453707914) (lf 756694358065217564) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107986675685179542) (lf 9372080983420424912926) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311307530437) (lf 74770146426888) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140443) (lf 14093533220) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10256632915856673923078) (lf 810743601377476654) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 747674507313201164) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 115461874925636) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614550798350) (lf 1135020366734786638) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113263121064130) (lf 111061480144970) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056857) (lf 945833994053369870) (lf 1056857) (lf 1056857)) (node (lf 3375425) (lf 1062964968028962898) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 3506557) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288702993) (lf 9150422815860589019164) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 115459526295634) (lf 14027448463) (lf 14027448463)) (node (lf 2056435) (lf 1107967979624923158) (lf 2056435) (lf 2056435))) (node (node (lf 927828394321764490) (lf 1080953531236483100) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622839) (lf 9371783753541599313964) (lf 16711622839) (lf 16711622839)) (node (lf 14564352199) (lf 9127215112) (lf 14564352199) (lf 14564352199)) (node (lf 114852675792889672121417788) (lf 1126010965704917028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84122774184073) (lf 954862087988478004) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 137449759055994) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 9224254819355742208012) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 14093713490) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 2105370) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 9932521508) (lf 1712289) (lf 1712289)) (lf 3342663))) (node (node (node (lf 109962438312073) (lf 819744752043212816) (lf 109962438312073) (lf 109962438312073)) (node (lf 168228903354419) (lf 9372026939125384740892) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 630578721601978376) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461781422260) (lf 13288128538) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 114908697059469) (lf 927831144039825438) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124558541550665754) (lf 9371873831031705026614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568621060294) (lf 882780300735184904) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17114816735) (lf 882796790993535014) (lf 17114816735) (lf 17114816735))) (node (node (lf 50029859659787) (lf 1144021519950659638) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548449) (lf 141297177427980) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 9529753614) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 1107994367903711282) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174565) (lf 9371864802941729341456) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221707) (lf 11140382753) (lf 120410282221707) (lf 120410282221707)) (node (lf 581671) (lf 1212520) (lf 581671) (lf 581671)) (lf 3195219))) (node (node (node (lf 42334217707533) (lf 783715955561054232) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680279) (lf 7600896314765679738910) (lf 34638307680279) (lf 34638307680279)) (node (lf 8855378520966094717072) (lf 882786899952435208) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13872528070710259417176) (lf 1107994367903711258) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 117108257235091) (lf 1116985077504344104) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107757) (lf 9372026955618059157562) (lf 8389107757) (lf 8389107757)) (node (lf 1777817) (lf 882786900220870668) (lf 1777817) (lf 1777817)) (node (lf 3227907) (lf 9076743931454231822374) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 1080973872671359048) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734143692805) (lf 17248141326) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070879) (lf 129751902421006) (lf 14967070879) (lf 14967070879)) (node (lf 3457327) (lf 945863680867319876) (lf 3457327) (lf 3457327))) (node (node (lf 828759099802173576) (lf 6862900449926877265948) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306155323595) (lf 13288874054) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 747680004066017302) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3514795)))) (node (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 11879702671) (lf 8043564128240474112028) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 141300532297778) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 129752439291926) (lf 17047617710) (lf 17047617710))) (node (node (lf 43432789811215) (lf 819744752848519196) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655849) (lf 9371783751342576058408) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 945830694041714696) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204578660539) (lf 16778215460) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100615985504407) (lf 918829992434565166) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 9372026973210245202010) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 108861046964236) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211535) (lf 137452107808836) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609750) (lf 1135023665269669972) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729259987013) (lf 141303083073644) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 1125977980356329486) (lf 1827033) (lf 1827033)) (node (lf 3506497) (lf 1108015258624950376) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 9371846795140289593372) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 141303082745960) (lf 14966972619) (lf 14966972619)) (node (lf 16846315731) (lf 6979616794) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 756694358199435294) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 9371927868729675431980) (lf 12416524441) (lf 12416524441)) (node (lf 14564253847) (lf 115457848393736) (lf 14564253847) (lf 14564253847)) (node (lf 16980598973) (lf 135247849914404) (lf 16980598973) (lf 16980598973))) (node (node (lf 119307280507017) (lf 1144013272338382900) (lf 119307280507017) (lf 119307280507017)) (node (lf 499769) (lf 725157614459142152) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 8707809035685718540300) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 15838576744) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681447600132) (lf 9371648630159615164432) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 936859236700815496) (lf 17247830042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876131) (lf 9932963876) (lf 1876131) (lf 1876131)) (lf 3244363))) (node (node (node (lf 5033271307) (lf 918823943845543952) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579237) (lf 6862963501421172195358) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 5534662808028219293704) (lf 5436416017) (lf 5436416017)) (node (lf 1135043460841767092) (lf 15838576666) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 114908697043081) (lf 1135014319085289502) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705696443) (lf 9372080996614564446262) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108007568620961942) (lf 1062924286098735112) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 9445881521099733975230) (lf 1107976775717503014) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404368998033204142090) (lf 954865386523361338) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105529) (lf 141296639705100) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 78072305188878) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 1107996566926999602) (lf 3522847) (lf 3522847))) (node (node (lf 26940786647049) (lf 6862891440528599253016) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 891803996489564198) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121032777) (lf 891820488291565636) (lf 8121032777) (lf 8121032777)) (lf 3342675))) (node (node (node (lf 81000834017453136196747268) (lf 878304192119652376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424633258007) (lf 9150422816960100646942) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505580115) (lf 1107966881321369608) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712130777) (lf 129749620686874) (lf 16712130777) (lf 16712130777))) (node (node (lf 99516339658901) (lf 810742501865848876) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107357) (lf 9371864833728054919240) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 1125981280099319820) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 1125991174495862822) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224588) (lf 1135017070347386952) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 945844441963970574) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 78072305303566) (lf 17114587343) (lf 17114587343)) (node (lf 3227955) (lf 1107993268392362052) (lf 3227955) (lf 3227955))) (node (node (lf 59926672416805) (lf 8043492070646436053020) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 17248632906) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 82470351699990) (lf 139104396091565) (lf 139104396091565)) (lf 3309933))))) (node (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 103365905588364) (lf 6346436651858344083484) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724033677) (lf 1319016) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 7748380190965030502422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293082253) (lf 981874339165716504) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 8043708244528061857822) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206032956583854226) (lf 675614714251886600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827377979483) (lf 91266444738596) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 954848893111279762) (lf 927836092177694764) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992669) (lf 9298113888429124780108) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195859) (lf 1062926485121351692) (lf 67626341195859) (lf 67626341195859)) (node (lf 3482023) (lf 14093533234) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915351) (lf 1080976071694614604) (lf 52228882915351) (lf 52228882915351)) (node (lf 1026937276696404162) (lf 10805739556) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778321) (lf 9076680867865308987406) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 9224281872839343685702) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3309947) (lf 1543626759) (lf 1543626759)) (node (lf 855780697969049742) (lf 9371765730346996776988) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720623630) (lf 945864784204152902) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161131920359472) (lf 1062931982679687190) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 81605370723245044522893318) (lf 918823944650850332) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8120639541) (lf 9372026945722454507560) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 7231871349203642138632) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135045111048782010) (lf 137447141163044) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12282224791) (lf 1116988376039227438) (lf 12282224791) (lf 12282224791)) (node (lf 12819325087) (lf 9372063014101892137072) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 135249326424076) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 135253218738246) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 1144034163059310682) (lf 270365) (lf 270365)) (node (lf 99135164195684672269221896) (lf 10066599958) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810641) (lf 82473305047062) (lf 1810641) (lf 1810641)) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 734170311808974864) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 8043708243428550230044) (lf 11879686313) (lf 11879686313)) (node (lf 14966972559) (lf 1157562559697469558) (lf 14966972559) (lf 14966972559)) (node (lf 16980582613) (lf 882796790993436698) (lf 16980582613) (lf 16980582613))) (node (node (lf 44533509398537) (lf 819744752982736926) (lf 44533509398537) (lf 44533509398537)) (node (lf 67624059232307) (lf 9371765743541136310324) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577618119) (lf 882780298319118344) (lf 16577618119) (lf 16577618119)) (node (lf 2089087) (lf 108862791794726) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161560200) (lf 927848737836482614) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564861) (lf 10805641224) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 82472901722126) (lf 6241755165) (lf 6241755165)) (node (lf 3326235) (lf 137455463252086) (lf 3326235) (lf 3326235))) (node (node (lf 3691372583) (lf 6715389541134645952528) (lf 3691372583) (lf 3691372583)) (node (lf 50033081294923) (lf 294945) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 91269398069286) (lf 15906676933) (lf 15906676933)) (lf 3440973))) (node (node (node (lf 13624254603) (lf 1116982327450206224) (lf 13624254603) (lf 13624254603)) (node (lf 12416622741) (lf 6862999530218191224862) (lf 12416622741) (lf 12416622741)) (node (lf 14027448465) (lf 7231763262812585050120) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538359) (lf 945863679390810138) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7674638256168252833928) (lf 837761900606865448) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 8043708259921224646714) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 78074720927756) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 9076680881059448520742) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025421) (lf 1135009371618508858) (lf 33537051025421) (lf 33537051025421)) (node (lf 1614019) (lf 1157554856002420748) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 9076545759876487626766) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 129749620686898) (lf 3326245) (lf 3326245))) (node (node (lf 89464347826477860678582280) (lf 9371765728147973521432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 409633) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 1062960572666839114) (lf 66527500509225) (lf 66527500509225)) (lf 3539291)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 129754989961356) (lf 6715389547731715719196) (lf 129754989961356) (lf 129754989961356)) (node (lf 130306960629901) (lf 17248911468) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399170220) (lf 9224119716864478986262) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 774704907479523466) (lf 1144003925751349272) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855785096552431766) (lf 9298140884738121613342) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429731908) (lf 74773770223624) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1702428837122097210) (lf 13153894436) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 9372062994310682837068) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 945832893064970252) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 16778215474) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 1144026466477916236) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528711) (lf 1212449) (lf 4899528711) (lf 4899528711)) (node (lf 761937) (lf 909805197034340366) (lf 761937) (lf 761937)) (node (lf 3506487) (lf 1062958370959196230) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 3288719377) (lf 7822257242551085383708) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 945866983227408458) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 8707773012386257649686) (lf 16174948529) (lf 16174948529))) (node (node (lf 113811198713999) (lf 954870333855924252) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 7527109346167288709164) (lf 12416639157) (lf 12416639157)) (node (lf 14832803989) (lf 747672311913824264) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227553884) (lf 945864778902454308) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330573028833030774806) (lf 900818892459933748) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325175) (lf 88520216551438) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967399051466) (lf 1107962482066341900) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3277079) (lf 129755928952906) (lf 3277079) (lf 3277079))) (node (node (lf 1319069) (lf 1144046259834699888) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 1157554856673509398) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 9932963866) (lf 2105561) (lf 2105561)) (lf 3211591))) (node (node (node (lf 92369178460297) (lf 774708755769425936) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686377) (lf 9150566931048665137180) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 76974940848136) (lf 5436465225) (lf 5436465225)) (node (lf 16980418741) (lf 1062940778772611098) (lf 16980418741) (lf 16980418741))) (node (node (lf 82209907429036952849055752) (lf 900827138461597726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624193450011) (lf 8043618185729653817398) (lf 67624193450011) (lf 67624193450011)) (node (lf 14966907031) (lf 1125974681821003784) (lf 14966907031) (lf 14966907031)) (node (lf 14093889002893308837950) (lf 129753513033766) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50029725442059) (lf 1116992774085738550) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105535) (lf 141296371826696) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 945833992576516110) (lf 16980353243) (lf 16980353243)) (node (lf 3473693) (lf 1107993268392067122) (lf 3473693) (lf 3473693))) (node (node (lf 100066833784994) (lf 9371720687753653223440) (lf 100066833784994) (lf 100066833784994)) (node (lf 1486237360290619402) (lf 111061479538724) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 860199) (lf 13288767558) (lf 860199) (lf 860199)) (lf 3408207))) (node (node (node (lf 15944059559941) (lf 734173610880778264) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 747678911131074568) (lf 16174948553) (lf 16174948553)) (node (lf 17114783987) (lf 909835981346619418) (lf 17114783987) (lf 17114783987))) (node (node (lf 115458788458643) (lf 954855490918711336) (lf 115458788458643) (lf 115458788458643)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 1777877) (lf 747678911399510028) (lf 1777877) (lf 1777877)) (node (lf 2105585) (lf 9076689888258703278118) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 927851485340483656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 88520215789582) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 111060204470286) (lf 1827035) (lf 1827035)) (node (lf 3506477) (lf 909834883848290372) (lf 3506477) (lf 3506477))) (node (node (lf 101166882300070) (lf 6346391615862070296604) (lf 101166882300070) (lf 101166882300070)) (node (lf 100344827939109294114947084) (lf 13154656324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 10066542614) (lf 62129722466349) (lf 62129722466349)) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 11142112670088899641358) (lf 9297933718055750565916) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132620) (lf 16778215457) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 111060741341206) (lf 16174932143) (lf 16174932143))) (node (node (lf 918828892453732493) (lf 774708756574732316) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1107989974220062870) (lf 9371765736944066543656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311307530389) (lf 882780298319003656) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204713140411) (lf 852004) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1252017190694215686) (lf 819750800632234030) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 4228309039) (lf 9372081013107238862932) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961242) (lf 8707610877302113878028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 13154189380) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 1144027565989544014) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 10805739624) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 9076743918260092289038) (lf 1056849) (lf 1056849)) (node (lf 3408193) (lf 1108000964973756498) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 9297996768450533867548) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 1157554860700041298) (lf 122609439695047) (lf 122609439695047)) (node (lf 1990867) (lf 294938) (lf 1990867) (lf 1990867))) (node (node (lf 927837190414786698) (lf 1116982328255512604) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622761) (lf 9298077842039919706156) (lf 12416622761) (lf 12416622761)) (node (lf 16577667283) (lf 107761266884616) (lf 16577667283) (lf 16577667283)) (node (lf 14020102025498287898684) (lf 115455700910116) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 101715094462613) (lf 981883685752750132) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 725156514947497992) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 891789699013197836) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 129756465823826) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 5829873768000938803216) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502109321) (lf 115459526115354) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 107762072191012) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408201))) (node (node (node (lf 1138699) (lf 837759150552727568) (lf 1138699) (lf 1138699)) (node (lf 168229171789875) (lf 9372062967922403770396) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 8707493781512778776584) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461781291188) (lf 13556596762) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 114908697059465) (lf 954870333990141982) (lf 114908697059465) (lf 114908697059465)) (node (lf 12752224443) (lf 9371900852629469298742) (lf 12752224443) (lf 12752224443)) (node (lf 999917878626533526) (lf 891787499989942280) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17114816703) (lf 945847186716246054) (lf 17114816703) (lf 17114816703))) (node (node (lf 50031738740763) (lf 900822190994817082) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105533) (lf 1157507577001721868) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 78068681310222) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 945866977925742642) (lf 3440927) (lf 3440927))) (node (node (lf 22542605918217) (lf 9372026932528314974224) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 11141390374) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121098345) (lf 15838904428) (lf 8121098345) (lf 8121098345)) (lf 3227987))) (node (node (node (lf 24740957888517) (lf 810737553325326360) (lf 24740957888517) (lf 24740957888517)) (node (lf 65425170161715) (lf 7822257243650597011486) (lf 65425170161715) (lf 65425170161715)) (node (lf 1728595) (lf 891794099207192584) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 1126008766681628698) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99516339626131) (lf 1134999476013858856) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 9298276008120105762874) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 909808497985142796) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 9224317884044176670758) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 1080973874818842696) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459208065542299652) (lf 88520215904270) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827023) (lf 135249460641806) (lf 1827023) (lf 1827023)) (node (lf 3506479) (lf 9076743947946906239044) (lf 3506479) (lf 3506479))) (node (node (lf 101166882300040) (lf 7526983236581629083676) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912724082829) (lf 17248600134) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 10066624534) (lf 139104396091621) (lf 139104396091621)) (lf 3539297)))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 105015105872015) (lf 6862999529118679597084) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 141303082745906) (lf 43435743043599) (lf 43435743043599)) (node (lf 16107815086) (lf 135249997512726) (lf 16107815086) (lf 16107815086))) (node (node (lf 43433863553039) (lf 837759151358033948) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 9371846801737359360040) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 74773770305544) (lf 14295916741) (lf 14295916741)) (node (lf 138005018534075) (lf 108856349179940) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10671562903) (lf 927837191689322542) (lf 10671562903) (lf 10671562903)) (node (lf 8523341871) (lf 9298276025712291807322) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 111060070252556) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244303) (lf 111063962566726) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619609742) (lf 1135023667417153620) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 135250735956086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 82473304490006) (lf 1827025) (lf 1827025)) (node (lf 3522881) (lf 1126035154961088616) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702701) (lf 7822338307344378200092) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 141303753916520) (lf 13893197967) (lf 13893197967)) (node (lf 16980582643) (lf 129749620129818) (lf 16980582643) (lf 16980582643))) (node (node (lf 9346855575561) (lf 774708756708950046) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 16577667223) (lf 9127657480) (lf 16577667223) (lf 16577667223)) (node (lf 139105067180221) (lf 137447141605412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 837769597188259894) (lf 101715094446217) (lf 101715094446217)) (node (lf 499761) (lf 88520619261960) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 9076861010750892507148) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 16509747304) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 141303082745882) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990819) (lf 135249863295012) (lf 1990819) (lf 1990819)) (lf 3260747))) (node (node (node (lf 1812062219) (lf 927831143100301328) (lf 1812062219) (lf 1812062219)) (node (lf 33538661834789) (lf 7527046288075924013086) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 639585915622244360) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 16509747226) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559497) (lf 774711505823563816) (lf 114910844559497) (lf 114910844559497)) (node (lf 16778756283) (lf 8043681238323460374586) (lf 16778756283) (lf 16778756283)) (node (lf 1108007568218308758) (lf 1107960283043528712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105473) (lf 7305793449980110340134) (lf 2105473) (lf 2105473))) (node (node (lf 10404369013426501156891) (lf 981886984287633466) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1450145) (lf 10805673996) (lf 1450145) (lf 1450145)) (node (lf 9298154428528259072156) (lf 1107963581577854990) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178789) (lf 1126010965704917042) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128485) (lf 8043483061248158040088) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 1157533967026012198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047028777) (lf 909834886801080388) (lf 7047028777) (lf 7047028777)) (lf 3391829))) (node (node (node (lf 86321394720907) (lf 900809545872900120) (lf 86321394720907) (lf 86321394720907)) (node (lf 65425170161703) (lf 9297996769550045495326) (lf 65425170161703) (lf 65425170161703)) (node (lf 22683533395) (lf 1125981279830884360) (lf 22683533395) (lf 22683533395)) (node (lf 16712130745) (lf 11140382756) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525703317) (lf 819749701120606252) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091067) (lf 9298140907827865796680) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 82472767504396) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 9224480013630762303526) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 1144024267454660680) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907840344261) (lf 88520216346638) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 1062927584633176078) (lf 14966972575) (lf 14966972575)) (node (lf 3277107) (lf 1126007667170279492) (lf 3277107) (lf 3277107))) (node (node (lf 59926403915789) (lf 8855148809891132719132) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629963) (lf 14093533217) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 1107967979624366102) (lf 132507057627309) (lf 132507057627309)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p31861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c54b905903ed414e37486ef15b21bac56e85eb0b2616a41b1835716ce01cc82950598dd21bbc56c86ed15b620142f18a970096274402689e720d6417c2d4836306ae41648379073155a01c482950738b260d841ab8210a0df1bac3748add0b261bbc56c836106ae2d9c2f682111559416637486ef15b2117c3768adb09da06a40368ff5819e1c943828737026520162c986e90dde2b643758add0b6616a483685ed0bd62ab45698ff520de416420d806d011602344e88a27035608f42a482f7100a1c8c381874b02e13fd637486ef15b21bac56e85eb15a617b455685930dda2b6c4a989550b5e0d8c1b0835d06ae0ab483589e7028e3f9410880e91fe941be5a786e90dda2b6c56b84e50dd62b7436f867b102a1c1439286ef15b241b42f58ad30bda2ab42c9836106ae417c108880580da022c4e881ab100941b62c98c3ca0d70aac1568a97009a279a82fc23b047a2a5c02589d0a0b3164c37486ef15b21bac56e837d15a617ac61e480588be033a2c9c5c520b217a437486ed15b61bbc56c86eb15ba1b7c2d785a90b42182c304905f100a16342c984e509d213b456b8ad113ce0df425980ff0202289c32a82f70c661adc26c882d026a1c0c832880313a208f43144805a0b217a437486ed15b61bbc56c86eb15ba1b7c2d9836306c2201451381a70a920bdc83586b706820aac156882d106a2a5c4f387030e12200c3a8862902e2116c22f806d15a2274402680e6900b41b437786eb0c12182c82c85e90dd21bb456d8ad90dbe41bc33d8813102a206c38187050e1220b4402873b20e6279c0d48133006241944e89075847a117c31450738dd61ba456e86df01fe03f456b8ac70a8241c617886b6a0df0ab415389e701fa2b1a836c6ef0dd6182430586e90b520d8c1ab906d144e02340bf506da0b217a437486ed15b61bbc56c86eb15ba1b7c2d7836306ba152417b86b720d620b41a082ab055a1c0c54b89e71006051c314804d08b62b42835c2f70a9219ec35b90699026419e417882ca0cb16cc1b183610116039a831c7ad0e0206f2830c7650f571fa43d5505f8dd2254c4aa86370b85417640b8830a0b71c2c39e50598dd21bb456d86ef0bae2b6282bc68b1785415656a856b14dd414e0be8a26903f01841e547d988fe1c3e00287d910021bda020c00500821bc440f870ea0a3143c23e457d8dd215f42db504f8aa205f2826c327033d412e82582eb05ce285a825ca1105ea28da824c3450cf240643cc503588d240d2823d01702e14116374861ca0870d3c2d0819ea02b166480a849299f306bc2a88cf8a08309040e581f4a07f0bf481ec1af02f53e8e1ac83491f4540ee1a8834905ad40e631a85c2a06f08fc106503586fa0eea67cc5710b6d33be67785cf19f140861b384630ae240bc81085b707a213dc1c44fff8dde3ffa819c5a10b460d92818c37d0aa6104a318c6ef0c6140be2a5854d07112e265c48b8706c940b63cb8344a043118c81085b6a05718f42975029848207da813c367070d403e8078344a04b06d40f650238c6619ca0cdc1ad033540861d684488b230a6c2c8501f84f2372280ec70b0fed406e0e5828ea0331c1440a50178b321d2c41787ec8edb20bc3b64261861e098280ac7ed202720bc3ef47f38e121fcc2cc50118b3a11223e5c7f50f95403e3ca8839907620e2806c3d10a551cb6410872ca01707b4804c1b503a13ad675d85111d690986172829b04a60d1480482608f0f20bc3c350098f0e20bc3cb500789f21a0a802c16320071f5c3a0c80f0e81400627284929fff11bc3184b5d96ba2d6c1b24ffd848e0c04103459185de16427fdc1b11fca16bc1b24ff982e209943a68789902e1e227fbc6390b853fd604280108b23094c187859104c13fce2e285c29fe313d47f24199835a06627f7c4691fdb0df41e14feb8dae18827f4c5750a552f6e5eb8bdb06c93f9e19182d69f730d9c7dc47bd88fe1ef439644fb8b8e170a0a2c1b109f605127f2c1b102893f8e1b380109fc306b419381989fbf0f347eec7a30fad3f6e17b8fd48e3f203c38f4fd98da2186a367c6e10ad21b3a7ebc6e10d9d3f563718549068a05c43cb8fd3905e1d2a7e8c6e70c4e3f061a2880710121e6a7dcc4a1090d1be600181630e861be43df83ce9f6f1f5c411c80f104530fe2e78f088f9b20ec3e647f9903e1fe22c8c7870f121c0c38287970e9a0d142c881708e5f20043974c299f720f3a37ac6f500091bf67db87408df7001437e86fa983b06fc37786ed0dd61ba42d485a1187e18e435086a31f82186c33984ff058614ac1368439183a3f142ea8c28983b175460e4c3f8ba630fa39fc18302c6029c39f871d90421c7261fc5cf187d3f3e2d985a10a4e132422447af8f5e1ef641087d48f47203c3de47798f46207c3bc4767803a06f2380c7010ecd3f361b583fd07113f2e7d787d29f5300147d481bc8fb71fa43ed4fc990021f627e3c0e900213f1623f82591f871f6c3f487809f831bb4374835d069e19cc265828e9f7f1de43afc81f0ebd1c5640f87149f7b1bb437584a30ca51dfe400877e9f770f347dcc0050f7a3ede40786f49f6b00740dc4fb19f620dda3e0c7e90f813ece1f183cc9f631eec7d7c81f0f453eb603280d1016d3eae0028fa98ebe207c3784fa780ca00427d2c8210f5d3e8e0da82269f43116c11d85e50c4d) (ReplayFast.packedGroup 6 0x417611c873aa0ab00c40fb50238dda1ba481150538b5e168426c50438dda1bac24f86370ca53fd61a281310f321cde40b8736824b3fd437486ef135a26bc0928010a02f29542a48ac713a204ba7fcc799068904962d08363069e04940ce4ff586c601948214fc385b62bd240ac6ef20891cee0d48ff48e4b1cdc40b8724831f06a440a881b0e0a1c2439287990e76032c1a2818f025d1d4e2d985a912aa3ef42e285c9082106460c8811b0322043c03686ef0dd226b44d78363002201940338ab9208629545498fc30dd61ba43778b2905ee15240d386df0b52168418c8ff902de1d243a8870d0e121d4c41a81930d66159c342852f16393fe637486ef06ae0d3c0a482d715e91e3641d878c83230d841ae8357069e06447fd4ab9810625520c8c6ef0dd226b44d7819100220d8c1ae85af02861bac37680f501e619720d0c52d0d0a1aca0c8c36306ba16bc0a186e90dde16841a7806503422a4c0c88ab914a906460d2806d0dd61ba43778b290dda2c9c36f83570a920bdc563874b0e061e5c7fc8abf03222a9c1558233068a0c6418981d11fce2bd20c8c6e90dda1bbc593804d008e2c0c4eb823503213fe637586e90dde2ca42a481a500da2b1c3a88709106a0bdc36f836106ae08242f486b683231bbc37486eb1652152422e86df09d2069c3f685990f2e1c8c17b85af06ba033c0658031007206444f583451fca0a847e1c12103a1308637586e90dde2ca436f85b30b5216841b1836106ba2db40368085010601940408067157e295482189d708220bd411a81a70a922a4c22e85e918422c7429786850d6a20b43818c4383ee1c8c01880ce9843069c0a58567202e05ba5b6c6ef0dd216cc2d4836306c20d5c20983d500d20f4c58e80e302fa410c58989d714aa2a4c04e814b16d92f962f4841a975f206c5c1c7f50e752d3e034801096231bbc37482230c392c3e37786e90c352c360908fe4958f0bdc0b84a9f8dde1bac2e2860a8fdf1bbc37487ef0bc22b1a3f7c6ef0dd22a7c58147278b321cdc40b87ee8e0f1c1c39347e78e161f9a585c83b0ea52bf62d785a101d603a426b4ae5a0ba1f8256ec3670b8e0e22568c13313a205c24aac9550ed62b446074adb8dda1bac37486330ce61954136825b15b311ec7e1825495af2ebc60f835d069e0a4c621827d03a12b561ae834f051e134c1484ad38dda1bac2de85bf0ca927560da81ee81f31bbc37586e901f227545944a27983e310c1ae834f144d2b4637586e915a217ac2f787c515852b4637786eb0dd22ca43e280f8958f179c5534a9f8bc62a7a55cc6ed0dd603fc07e865c95431bac37486ed16561bbc59485b30b5e0f0c58285e100722d3a522c1030ca527562f78ac281f31bbc37485eb0be22afa07bc6ed0dd603e407b865c900b41840dd472b8e161caa3b5c9550f8a255437486ed161e1bac58886ef161a16a41b1836106ba0d5c55c85ed187a17842f18afd154207dc018804b13aa1dac522817d0dde1ba458689d508be25543758b11157217b459982f5046e1b7c0368093019e019c39188050e0620b43584aad8dda1bac2d785a90caa197431b84b2952f069c7fc4a6f8b660d8c1b0804b01cd289e5f2829104f607424f3c37720c206e24e8c74b105e1cd24aac6eb0dde171430448078e0e201a402c6850dd21bac58885a90b420d5c1a782dd0a5e2b943458b0a8fbf0d841ab82068f8b0d841ab82088ed705940fc85ed00e2025c5b3465d8cba16e432b45938e161daa0e8c7c50dd21bbc56c86ed15b6074456885e109d2164c3758add0b6616a461e85ed0bd62ab456987df083601b4045808d13a2289c83582ad054e279c563810117311f7e3e284b10dd21bbc56c86ed15b6074456885e117311f1637481d112aa1f142e483868f8b1ba456b85a90b66164c37486eb15ba1bbc56c81d115a21f14569841b00da104403386ed15b617844a9895506ba0d5c61e85ed155a022c04689d1144e41bc15682a713ce2b1c00880f304d51f162f583711841074637489550b6616bc40280310fbe07441e185c9071107462d98805006216bc1e0905f06de164c37486ef15b21bac56e87df15a617ac59984570a8a201401886ed15b6254c36f836106ba30f42f18a9703ea074456a806d14de0fc483987c50e061fb440185991706274411e862497071ba42d9836306c2039405780ab20a92b5637487df15a6201401885b306c60d84073905313a129be37486ef15b21bac56e87df15a617ac40280310b2616cc1b1836100ca410c0728b8314de274404e839315a9417e40280310b5e16cc1e147df900a00c42d985af1fda1ba43778ad90dda2b6c82f8a970bc60aac40280310b261bac56e895312aa1b7c2d985af0b520d8c1ae8ad709ca150433d88130e061f7c83685ed155a41944e8803713ce051c7f280e909260dbc2089077083541b637486ed15b61bbc56c905f152e178c8365079802e0dda83bc067002141ce40280310dd21bb456d895312aa16bc1b1835d09da279c0a380f5002141ae37586e915ba0bdc2a486ef15b2117c11e81ab0dda2b6c36f836320d541be37586e915ba0bdc2a486ef15b2117c11e81ab0dda2b6c36f836309ca41ae33d8813102a1c0c382874b0e4a1fbc0b780cb0b32062c04c904314dd417e402803120b30d841ae81f6900b1ba43768adb0dde2b641b0835d100a)) (q (ReplayFast.packedGroup 6 0x12c48008aba81ef06841b4875300da1bac37486df0b5216841b18357069e004407b80eb01d2023c0ce8a9f13ae2b0c50c82f7034e15240b887510e1220d4359868505b614b409249d78ea601b406086eb0dd2275c2f68a5920a618cc37586e9069e16841b1819d018217b454a86ed0ce609b45f58c0313d62ed24ebc34f0b420d8c0ce86ed0dd61ba456b8bbf183e30dc319867304da275c52c8a9513d7052c0a48fc493af0bd436f8b3313a21bb43748a5701820d841ae8c3d0bc617845068a3d009607da4e8c549158e1fbc35b41a181821bac37481b51366244c56a8a9f0bda06824e7c35d06ae09ac56949af8b92410a4d6c54905ee1adc0b687ef906a1f963fa87508f8b18cc2e147b78b6616a454f85c30b92106a3a9c75306ae0d3c16b47978b92170a106c20d14a628e40ab8a04841b0834540814b15e11d4e3cb870b0ea51e5e37586e90c6a1a8a3aac4810a551d4e1ab8361040e030437586e915f62ad42f68a9f181d1c361be841a8e172ed460d82d117d51a7e41b81950e161d72092c6eb0dd22b0c5318abd20ae2ad207cc6ef0dd61dac30780f90249146637586e914b21b7c2d485a10d6e1ac429d86850a5e294a1f5cfc10c510e9e06086ed0dd22be42f18a9c841b05440a48a908343408c513419185a23f12092c6e906c20d5c5b3820d024a26f403c89ce824b01cc03a8a1881831bbc37485a906c60d5c09280c102fa295208dc3af00a1030637486ef03422c540608bb48187069c08d40c18186030408786ef0dd216bc2d485a106c60d741a7819d152605240a58af5163a14bc295869f032227ac3a981428343030c060810f0dd61ba43778b2905ee15243768b270dbe16a42d08363069e13941d3819d1526052c58e852f0a561a1423b86b310621c140d043a78dd21bb43778b2709ca1bac59480c305ee15240d381250b6616a40b6874d0e0a1f84249836f082625520e8c4e5034e0ab408dc13313a205b2061c3c50dde1ba40618b1d0dd21bbc1a785a10182043c1b1819d1526159c0a586eb16520bdc2a481a706ae05b43a4870d0fca1464342868b1f85030e37586e90dde2ca417b8549034e049436f85b30b52046c0b6875112aa1c2441a86b701862f920d0c7e10921046e08d83d512a9046e08d86e90dde26b44d7801083231ba437785a10182043c3758b290dda2c9c36f85af0b5213b4156848109b214b432f868505ee152435990690ced046e37486ef069e1684060810f06c60674549814915ea061c3758b2905ee15243768b270dbe16bc1ab82db0d0a149c077811b162a03ec07a8acb13d60a9c27686b3105a1364381865f102619da08dc6eb0dd21bbc59482f70a92069c09286ed164e1b7c2d9836306c21394359882d106220d438187050e121cd43f687e10ea216642498ac707d61dac1e88b1308a6113c4eb8b0301ce29bc0248031154e27ac155813281870bdc2a486df0b5216842e490430341030637586e90dde2ca42a480c10e061b7c41680c30bd20bdc35b40c3824a2d8460786e90dde04941ab836104222afc0ff8bca81831ba437781a7024a1bb459385b306c60d8439a80c113d613b415681310062039c4eb80370235030637486ef01822b2c40989ad135e1bb459386eb0b5e0d8c1b0835d06ae0d3c06181431ff603cc0808b1512aa13940c882ab05422a9c0e8804d05262c0c008863318421724329419186c60d742d7814312aa04945ab8361069e0d5c7fd86e90dda1bbc59386df0cf619dc1d3865f13ae01c455f9053042218dc3028fbc81871ba437787970dd62ca417b81a7024a1bb459386df0b660d8c1b0811f02422a4c0e882a106320d14061813501ce275c11c811ba0b22a9a061c6e90dde030456586ed164e16bc1b1835d028e030c4eb83a71731030e09286ef0dd208e411a8aa71ffa2afa060c7970eaa1cd437586e90dde2ca417b81a7024a1bb459386df0b660d8c1b082a702f627ac0c8858509ca13a458a8b0302361edc08f81211526074418c8345032e026407189d70182030a3dbc1250dde1ba44d689af0b5e0d8c1ae814312aa12c45aa411b8b5e0d8c1ae811b01ea050a060c6ef0dd216bc1ae833b047203045538197009a2a4c08f8fe481871ba437786ed164e06442748b030b0a1cd40bd89eb054e1e5c3aa86eb16520bdc0d381250dbe2d5c08f81211526074418c8345032e08e40618aa7009a2cea1d3c04700921fba0c8c6e90dda1bbc59382a70dbe204c33b867b0e6a05ec4f5825b0b5e0d8c1ae8191202e050c08d86eb0dda19741b1835d0b5e051c018865f0f6e1ba437789ad135e2c9c2d080110f8a0dbc2e4849f155a0df458187ef008e275c22e83a707161352556c6e90dde26bc3b5838500e601244eb47c5824a2ab45b685c50ed61f1407c8b9ca02f1bac37486ef0dda096c09289ad135e19744aa84b101ea2d565b6801083231ba437686ef164e0a9c3758b2905ee1524092836106ba2d545ab8a97026a2cec0fb81e3154d05ee15381a709da04ba092c6eb0dd21bbc59486ed164e01b40c889eb035213b4156812502f6405a092c6eb0dd21bbc59486ed164e0494549819113d60ab4276806d0dbe0d741a7810f02220744149865f0cee204c381874b157205ec52a4ab983521524563417b8dd21bbc4d689af0b520d8c1ab817b157203dc00850578296415a568c1a915a1) (ReplayFast.packedGroup 6 0x172c7434bbd8b92127c1c44b9d86ee2a4e54983ca973309ec6434b6d89e213725b3c51d0a4616da5abc5d10b963bb25aac5c907092cee133865896673ebc1bb4b2b95ae0dda594cfdd08f92c9e22084d896470c2c3534b218efe095a550c51115412c76387847a962f0a040168118962b0b943cf471b86ee01ec38d87ac96270ebc8134b0587560e52554c1d715512c0e3ea8afd8e5a046257dcfc908fd2be63ad834495eb1f443f54af189fe11fa571c13500a92b5e7d7800495ab007c37d4ad38df61e0412a4acd8c6a1aa435386d70d7a0d92565c4fd02112b1e34985c295871b5430d4ac190262afe83386b2957b102c1c44abb87c641e255ac465049e18c2556c1e3155300540dc4aa784da4022552c511072a1074550c3cf153f3f744104a9d875e0e0a54bc22303992a56222839495270e5c537c41d0729298e31a86bb0d4d296600f80bf00261bd438b807a94af3efc0de4a55803206e23cbc3670c6a1e5a529c135020d27467ef8820935b1e0c3e1482f883a0f3a410c51108fd205e31288070fd5203e2a6852c824b13ac0924517834a145a404c1a7208d06861b381a09003069c4e847fb85de2a5a3fbc1a71fa916460d3859081f7139c07d41d18a8607423fac1a713591fc60d38fda8753139c1d447098dce1c2236fc53f0dbd1c1637187048fd31b9483847a1834e2b1a3c9c2b1203519ee372867a8cf31b9433c46758dca19d20b7c1a702dd05b60d3816c82e3069c0b846cb8dc21b2a366c6e10d991b2637086c8819306ac06446778dca19da358c6e30d61033e0d580ce819706ac0654133835204ca096c1a9025904be0d4812e826306a409846b38dc61aca35bc6e30d6d1abe37186ae8d6b1b8c35a46258dce18923b8c7a10ee11d6e3fa875a8dff1e4c37f47838f261e0a3a3c7930e8d1c6e3c9871a8e8b1fa43a247318fd21cc238cc7e90e311f4640487d08f9320243e4477590121dd23f0c8170fc11e4641787908e8720043a147ed901e1fea38bc80f0e2d1c4641087108b331fdc2cc47eb8fe216623cec7ed0b311e6e3f58598868b1e741a246f18f360d12002c6f100091bfe37f80048de71bcc0024a3d86ce3e9a0c9c1a5032506560d28194819b06ac0664197834a065a314c45b0c5128e637690068ea31bac3a8472983661ca211bc1b1046d1c0e1b38702870f0bc41c340f3835603ca32bc53d0cad289e373907494330d9c8174a0d89ee40d2502c1af209d27b60d6904c93d711a481840e78366039a070c1b301c103960d980e4870b0d9c1c240e38366038a0bcc1af02f105f60d7817c87b70dac1ed419d835a06721c1c36707050e261b3838893b31b9c7d0438186ce0e021cac3690729121e1b6848687b30dac1ec43df86d60f7a0a3c1b1028d050e0d88142839b06d40e649d78c6e3ef21eec36b07b9073e0da81ce8d071bb4341419f835a067a36ec6e90db91b1637586c4877f06cc1df479983ce1da61a28799102e1da23cfc3450b3240743cf47958f2a0d124e4c3450f421e7a4dec06501a2024a41dc0d101651dce41d8772935f19cc14684d68def1bdc00249558902194a416c6eb0dd2149c350482590022092401c6ed0dd2030459085e315491f9e37786eb01822c6c3448aea8fbf018c28a83ce8f731a447db847e81031a3434580808f6f1bac3b58ae30d0e2b8239ecaaf142201cc4e4464d813a027c53243a9834e0aa4099412582660ea4092873c8c83190432685c28c531b9c11d85e50c511d762bc84d48ea704fc08443bf88e6094407243bd877a16b41df475186161b123a5c4690a9a16da313c6e70c4d1ca623880e28e1308c4312417f835e05fa382c2f70d691a7e29d86e30ace0694175868b02ae0c4c34f86b48e07171c1c246fd89e215dc23185b68dbf0dc422a83f08caf069c174815102d9145e0c985170fce1d7228cc1ab00e6151c0b84417834e0bcc0388170870f1b8c2a086b682b7001437e815a86c718dc1b680eb0946121a11bc4f5028506861c183870b8e105a0c7c3fd02d7019c04841258f421ee207dc54315a103de40580f58fea1ca2079c23d08be032a040c6ed0dd602043748b2b0182175c5cc40818dd61ba44d989b50b6616a44aa80f3010203d42dc85c90b8a1edc208806715fa004207ac6eb0dd203cc07a80810dda2cac06085b30b5e0ee458285e1181503d607980810dd61bb42d785a1135e12c4329863309a903ce3ef89550dd61ba43768b2b136626d406083630b420d3c0368085011602344ec8a59047a117c07b83fd002203ac074819d152a414c31980f5162e195c27280f313da0ab455080310e7503d607480eb20a6197c060845f047a1bac37486ed16561b7c07d80f5159a27b415382ef09da063c33b40f78dd21bac4aa808b13b2023452c808500da030422f823d03561bac37486ed165626cc4da83630b5216841b0835d069e004407580e90a5606745918a950a7a052c0b58bbd0e96178c4178c43155102064aa875300da03dc03380830102049460586eb0dd21bb45958955018216cc2d4836106ba178c2f08aa9160a07dc1d78a9f0821049606086ed0dd21b7c1b0835d024a295c50c89bd046e0bd42f681ab08be146441687030e46200c06790750062178c0fb8a0c824b255406086ed0dd21b7c2d985a9034e152417b817113a21d342f485ed0e0a104456087e106de))) (q (q (ReplayFast.packedGroup 6 0x4c439280cc89b7137c2ce84daa11f16d42d883b8a11b13c426a504185624102845c2ad0ced0dd61ba847a9fc33f8419384c5033d4226289847ca10f14c4260852ea10b11ec7e58378a10701a421d83daa1033ffc7ef8630a0ff0e5427883c2a0fb1ae43515079887e0f6a83ac289201141ce23880e4a0df0acc0e75059866a16040cf5045873a0dda81bc5730d3a1b72810c6350d51405e19786dc9fbb186c7e7c6211f7309143184fa1872a303e2b78c0e99f30f941bb4c478af6413a620d06b0d6530ee3a387c2986702fc01f4c1d881a0f0a60dc223201110667a9839f1e99105620c85a7082930561cf837698170af409447698a1e302a0f2c76903c9303e278874a98170f3c601cfdd08fd199e83086671fe52ff63d1881e97ef0fe41d6836497e315fc2c0862097d7091c17d82e097bf0dec5e5cfcb08f92f0e2bd819a976b13bc5d5c57706c92ad630e8621156a07325bac52707b92d9e30d80af0c392d862798682963f13bc24084d896370c3c14d902c8edb1db41004b118af22c4258cc0b9024f15ec093832d03392c4619786710db92c3e1fd83da961309440734b0182e60412321c6430b852bfe0a083b700a12bce293863d07ba001c2434ae18666186a56fc54d0aa6121a566c5a502ea1274085810705723f92530c06708020f6a040c081202d29760408acc942702047d0481981022d9a3a5c0810e951bf604086fc900b020481045b7810233e21b2c0810b6d0b86040836485bf0b7c1a382e0900704f42d947e78e023ed2040d07501011dae1ae8a8e8ddf052c51b46ed803a20141bc46eb86421b32374c56d06421e7a2d4c8390d9916865208a8502922b821abcaaf1426052452f434f961e284a07cc9ef14c2054452e4081a0e603e42d485a101020d3c5b0852a869f1bac3748357069e0b5c35240818102306a2d9c0d100a10d8615684ed0cf203063138807103102068398081098e2bfc60540819816200c60780f9018216a434285a10a522ff483988030b66300c2878b0101021f9c56f83610bd61dac20883af20b10d8637786ed0dd60d821aecaef0292294207cc0f906ba2ff24ebc52f090d1ede0758fb886c32c7c2eb8b1a86bb0d8407c85a90b420d5c1a7835d176a306c29782dd0a2a1f9c3b58af315be1764605476b8dd61dac58486890f6d0d864018c0f07c617245f8435d8dd21bac2dc86a305861a8427f86ef0c3a084c30d841d01f216a42d0836106ba0d5c1a78c1d0a562ed45ed8b1116ea1cfc4eb4b0f8296297a579c0f9100616cc2d4837f08212ace03183ce935f00741bb45af8efe095207cc0f90b721bbc374906f0c3a2fdc83c85af0ba23052416c5bd0b763f1a2d7c6ed0dd216bc2d089ae8323144c0c848158fda17ca385c069017503e65878ab309fe107407c882d15e62054109870b17562ed439fc05f004e1cfa559c0f9105a1bac37485a106ae0d3c0ce82dd0e162bcc60d8bb51756060c5594af3961e10fc5ba4ab394f229fc540c6871501145e02f8b2a81f303e458743d780ce0ff41ed40f981da043c41684770b7a16ec40186ef0dd616cc2d485a106c20d5c1a782d9002201a403383d307ae1c2c822819f01c640dc0be80f915e62abc5598a11156229742a285650d0e052c1908516953700e439d43a78412023a060c6ef0dd216cc2d080c10c36112458885cd0b9e2f7a060c0c1074e2c642638a9a963303041d38c3b0b5216842948c330bba1bbc37685d9163214445e143a7874e18e457f4aa580c62a925b0c63d074f0da41d38b25836a170a57bc63909b12bce6078bcb03fe2d82060c6850bb2030457986870bba1bbc37685a90b4214bc58c4af38bb21bbc37686eb0bba2c9256dc01d06f52a6e54d8c409007200c60549e7803a279a551cfcb08f5200e57f85c50c66200c37686eb0c66194c2448c0315b62faa54dc5cb188d275e7e78baa939f00747d8480386da17144eb89cf0b85020654d8080874f205437786e906c20d3c11384450c3502061d3808110052a6e37786ed0dd62a8c040868715e62bdc2f18a9a95471bac3f3907d0bc62a8c3448a98a0fb1bb43758b1f0d122bb2580c357069e0b7257fc5cb18292b7e37586e915be2c043448afea0f7210431250798dde1ba41b0834f044e10fc30d5075a0de41ce5fb85cd181520b631e882ca0e306d47fb5063a0c60dda837c6ef0dd210e430d4afb95f61ea2836c78104b1048e091819ca0d7419c3ce5069944e03dc0794a5980b22962420c80710814196033840307b5418615a8682a0bf05e40be83030211415e2ab82fd02f9414e0ce819f01d22d3a827c331033d41361598290954f084c553504785d61acc821d067205940d61f1837b079a122427f8486a06309b40e7502f864e0b5a811c01b1525407617c82d6a037009c5495017860208fc1b24bb9803e2a4a5dbcbb9176e0d92807c6350ca21a9a803c46b0c61400627a84d49ff704d40844fdf88ca0e527edd00f0d993f563d183cc9f87187c12880b696af174c5ab4fc187c60dea549c6f516561e8c54947798ef2095a7dfc2590efe1bda7decc6d002e36da7d0c63d090e12d45b34c4388622c125b6c63d090e0e0c2918b6c987b09f412c4b278b963ada14bcb2707290a5614b8349052930de048823f060e0822610c49f204d307e27f848709122b5e56b837a97cb03ac24e8486977f) (ReplayFast.packedGroup 6 0xd760d880b913d20d7457684ed055a16540d78a310366274c0d68a7903460d541af823d08be123c0c682f304122ac2247c1b113d206cc4e981ad14f206240c2831d0632137c5628acf006200dc8208a98831b063422f823d0f3e0d140b480f5170603cc0c1812e831b08f40c6818721410d762ca80b9036227a40d781b313a606b453c850d151a123c14f82a5159e2b24872866b15d6083422f856d036227a40d78a31035a29e40d1864b0c922ba41ae854309ce31022cac0b90b6a0d7c37390ea891f02e48718a8d091e06cc4e9850d21ca165422f8aeaa1c706b453c81af06420c64106866b159d2a360d780b9146206b453c82ef05ee2b24324835c8b2b06c44f481af146206b453c81a3068a40b45c190670b2a2ba42a184e70f3e061c09749e1970613ac52845958c8e0d742a486b2891f06cc4e9823d21ca2baa05cc50d036606b40d189e313c2052417489c5017216542c684e709da2a24546814d149e427c24789c8a13f06b4152864b14d1293e0d688370c8e293a597c5b106b608463348682829b06b40d7830f062a29b4335820c817306b44f081490366271417489e3035e053452d803704720aa484f820d01722a2c22f873b035a06bc1aa835f00da01c410880f8817306cc0d689c50346184c30a8a8701722994229864d06222cbc871509f93c60aa40d981ad0292271417481a30dc20c5484f414d835a27840a489e3029a0a7c1568a6d151a43d633690f18b620d6c341466b8b620d6c3358682829b27840a481ad029a0c441878a6514da41560e5835b06be07ba0a6c9e1029206cc0d689c5029a123e11e848e949f1acc547414d834627840a48a4f05d23fe439b89e3029a04ca28cc1330a32124c019803516552cc62f6820901f1294601c8132949f06b4373848fa1ca2a2a0a6c1ad13c205242da835f029a1b9c3188a8a829b27840d6814913c606cc4e28033029a00d437f87dd00722a0c01882e90b62068c0d785b513920d143f187e50a3216842478fed1511123e2da85ab0a8605c4036841b06de11fc24749e193c60d6c0d981ad034606bc1af81b113fa26ec18989e114a2293c32486471442043452482e5054a139c598909f14164394526823d1ff21cdc82a8132a13f00dc11c909f0265293e2d58355035e278452886c50c6a06b44fe8313116622c44f185b506be293c3188a4d21e20b94510864f0b8543c60d781b3137608f427682ad0dca068c4e4881d0bae19ea877c6610d9527860d681af13fa0c4c4f182eb13c2293c15681af036626ec0d185b506be18c4526823d08be3f440d7835f0b6a18c42eb8a4c93c30bac37181ad035e27f418981b31376278c28685b106b6068c2da835f13c208343188683149a197c11e86c9107a211483389c90d660a942a08a2121cf192c52449e18d56168c1a686690dba18d4353450d8b460d3434290e70dba19a487385ab06aa1a1436281ad035e43bc286815702a21a2c501450d8d0a168c1a686dd0cbe06cc0d78a350a1a27840a589b908be114c5198613145914364ee84ed055a16ac1aa86850d8a1bbc371850d0a0a068c87850f3836606b44e0823d14f528d60d681af14fa052c51a46ef835a06bc37749e1836606b44e0845f08a629ec3098a7493bb06b40d781b113ba052c4f050f18fe6206c33b50ef8d0a168c1a690e70dba197c2d583550d8a06cc0d681a30b6a0d7c0d8863121e643c453c89d315de27a45768aeb0dc60bdc15684ed047a43bc82d89c9030a04ba878c1b3035a068c16482cf13c605245468a8f138a43c454550f38366068c0d781b11462294452789bb13be293416482cf21e31b8c15684ed047a2724877c81d0ced43b65278149151943a60a48549151d278e0d681af0362278c0a489dea1cf16ac1aa86850d8a06cc0d681af0b6a0d7c10690df21ba274c873823d21d5439e0d78a310b560d5434286c515de152417b81ad14f215b419086e1034616d41af90e7139221147eb865f21d243ae3188aeaa1d3068c0d889e90366274c2d8835b08be1e7c276868315d9439e0d889e90b620d6c14f82ad159e2bb43368682a1cb16d41af8630a1c70334870c7070de12be6088829f15f2065a86fc1ad035e1a34344876aa1bb06b40d786870ddf1bbc53f50db8aa613bc1b243a786be0d540d781b3074d43662a68a62a1af0e541cb9084a1ab15bc26b50d38352069408b50d180aa0392867c05f0dfd129625284ab06c943361fd83dca1970a3460d4aa180c62a82864c30104d5431e0c18114a18b18cc7f950c3861208fc10350c18c721aa2802c20f0a26401285fc3dd08c20f7a85ec6350d721a9a60ac01718290f3e3e183cea177122408550b98416241285bc5810db90eb61d69026976b118431e8adf0c7a2ed42434fb788fa3edc34750b58b9a2d9252ac1ff14a942ce0d981b100a142c613c8fc4a15f06cc0d680b497c717545f150ad836606b421d80b4a157075c4f34a5794ae095a854cbf900c62eca853c7a3079142965fa839f168d428e0b6819316161d22831c01d20c54286097909f8e6e3fe216ec355069a0b7284ec2f70d65426e21f80b4a1330d6c1af81f6a12f0adc15781cea12b16e418083050c211d562a5856f0ea9083e289847e8417082c1a9820e97fb00ac20f8bfd0de91c6e1f2871aa127015402784f108e20d92848c23d08be189a26fc2ad09da)) (q (ReplayFast.packedGroup 6 0xd1440388371fa62e0c4f08a8302d206341a1879f0a8e150c2d0813315022a221a1cbb302ce05240d681b3138a0ba405c85e90b06189451b83430ed61ad40c486130c2a19345434343836606b45d981670292271405c81af0bfa105c07c418d8346059c174902d02d21bc44038707036606b45d98149138a02e42f481af019601c403980f90b4217fc3218a3682d306cc0d68bb302ce05244e282e9017217a40d7845908be168451b85ff01f201c43b64167976602e41ad81b3035a068c0d7834d036225844af8a7913d2274c0b3834315161fdc37284ed0b8a42f43f1820d064215b40c68aeb02d22b9c30b8ac5218a08bc04d86f115f21dd43cc8217037e0a420b4c1a3176606b453c81b313a606c44f48a8b0fee1b94276834302ce06bc05c85c512be258485e87e3041a0c840c68aeb0ada17a4229809d02d208d455885fd0ed615243f988350d6d05a6378879f0e0e05a40654a8b817217144af896114450d0e0b381b313a606c44f481ad14f22ecc05c85e9034606bc1a1829f055a0a943cc87f7159219ac106856d0c92192c3b58ae90a92139c35b8801106a01c403987f31562168422f85ff15d52a060188fec94ff1cdc0974a75900e18920b3cbb301720cf419f82f302ce0bbc17b8ab115922bbc2fe8aeb14ea06cc4e9845f036227a439d84e709da2ba432587f694eb06cc4e981b113d20d6c1af8031006e07dc54c4a6b8d6e116483543eb847a117c1f54a51835e06cc4dd8a31176602e411a823d142a17f451b47e38b460d343e286dc8f3b14ec35744918bf64372062cbb314a2277405c90bd0bd206cc0d681a3035e06c444f88a1137227d44fd8567041a1b8453586470c9204345178a1f0a6e139c1528ba30a2a144c5ca84910bae1f8c8098b5120b61e74062813294d706b40d789f50642159c37790dd0a7629ac3574a51817242f45d985e9035a06bc0a881571122224c4fd820d0d1a159418a8a5114060bac3588a6b8b5220aa528c1b1035e191c324810d174529360d681af176602e485e88b3116227ec10689fd0626278c0d182c921be0b443248a21054a40b43c38262946f06b40d78a4d02922a2a511c7c521e127ee2d1834d218a1b723fbcbb30fee2bb23b5cbb3035a06bc3b54817829228823fbc1ad035e43b23cccbb3035a06bc5678a6b0296288a386c06707b918063008ac68c9f08e43cc4643847a1892320c23d08be205a313c36d0b85175e033840307b902e605c8bb28a1b2d041d28bba8a17300c1e6435d855a13b4824418983121a2c3448a9083132a0453c418580ca42ba05cc1ad035e0d542d5850d017206140ab815103120d741069021062a1b143668a03107a14ec1758abe86bb06240d780b9030a055c0d981ad02a226dc87289ff08be1b9c449889103460d74285909110161fcc28cc53b0a6e280c32089fa8a1702e40c2815702a20d740c481af036606b44db90e513fe117c373850d03460d542d5850b0da21b14501853b05d63102285c1af035a16c41ad86830bae28021aec1af035a06c44ed84ed165e28020c4c1af017206140a88157035a224c448818905d60b9450189f30c9e190a0c4c1850172055c0a881ad035e1594106856313f218644f883110362276c5978a01055a06cc4db90e513fe117c11e81a30bae3f420c2c1b3035a16d41af81851382146487280b913ba062451a84ed034606b40d7818513ea14f41ae850b041a15943f9880b0366270453d9091035a061405c8189146a175c53d450b8b6a0d7c31881ad030a0d7405c89dd031228d427681af13ea14f40d1850b0fe6202c53d90f30bae189a375d05b0265142e05c8189146a06b40d781851192232c28683550b560d7c285856314ea184c53d870d0dd61b146228b310ddd1bae36886ea8e1b06b41c9843914e2178461846eb8b62168c26a84dd0c7a03b43538641090d06261ae81ad030a02e40d786eb0e1a06242b28b2f04190d760d681850b6a0d7c373835c8e1b06b40c281af13ea02e44ee85b106b6139c2758a7714e22cbc10690e521e61c34341864b0cda191c5338a6b0dde0bc4152831b0fed1c360d681b3138206bc4fa85b50b5601b4039870d14e51bae0d681b3138216d41af851988be0d720c4c0b9035a06bc0c289f50a7a068c3f9879d0b3220d47e9901320b606221aec63114f5062605c81ad035e06144fa814f0a7a277428681ad036627040d789f5213a29fc323864914ee299c15282ef14a214620c2c1b3035e02e40a589b921ca28cc22f81ad0312083437081850ace277428681a306aa16ac366884320421b14377853b0fe613b451a883d20ce210c0d181af0a761acc3f982f109ce287c3258a2e831306bc05c814b0b6a0d7c0c48631146506260c280b903120d743754a2d8da21a0a1aec1b3035e052c4dc8a1b0136117c11e86e70ace27740d184ed06ba1fcc3bb880b042e173c3134189817206cc0d7814b1372159c4ee8619145a02741ae81890dd72cbc51a418989da06221aec1af1142227c29d8537146e19045174189836606bc4dc845f047a1b9c2d881a30b6a1fcc3cd859910161f343958627085203342f0838b00620f045144185836606bc05c814b137227740d6833b064206240c2831d0632083450d8a230c2a19ac5198a3508be137c01b9055141102e605c85b506be0d7487545958ada1baa247cac10cf5) (ReplayFast.packedGroup 6 0x2e42e290bd113e22843f1820d0642159c06282ad09da1b940d180c70316206c40e87f31392116422f8a2b146617fc2fd904a831713b40c4c6612115031e0d781b313722ecc07a89dd02d200dc50481ad13ea02e42e290bd113e22843f1820d0642159c06284ed0dca17a40d1823d046a08bc0638a331422286c3cd87f30bfa1e3441a86ef0fd2062a0b4c1ad035e2ecc05c85c5217a227c45087e3041a03d44fa8567036626e406289dd055a13b437285e9034606341418a3302d20cfc11a8a110bfe17f45158a6b0ddd05a60d781a313ba06cc4dc81ad13ea159c1418a33064205a422c8189092228aa141c23d08be05a20c6cbb3017242f407a85051831062e0d780f51766052c0d989b902aa03144ee82ad06b60d7c0188035006607d482086fb037e1e643c0811104ae0a0a0b4c1690b321cac0664189836606bc4dc85e90346163c22c8a2b0bfe17ec82586ef139220dc35a4167807211740a6c6eb0b3103160628bb301ea05440a581ad14fa02e42e281ad1196232451140c581ea2ecc06281ad035e28d40ab8a0081eb2ecc05c85b106b606cc0d7814d116622c451889bb01ea08d411e8a15146e17e40b387f70f8a1a0a0b3c14d01ea06bc0d989bb02ce08e4505822f143a0d040d689fd0362277c1a684ed031204c408781110f2628920c4c14d01ea29443b581af036626ec11a8a1501722ecc518823d146e17fc5208545067e17a439a906703121ad20b4c18303161c9c0984167835e06cc4dd8239031903d60d681af029a27f40d889df036626ec5188bb306b60d7c0b480f503060b3c19e82e5144219243fb84ed02ce0b240984167835e053407a81ad13fa06cc4dd809b143a0274523861914622ecc106816703160c4c2d48732859f06b40d78bb3029a05a407a89fd036626ec04d8a1d013a291c30c820d0dc2060c51883130362277c0d1833907de1fdc1678ff90e6e04c4273864714910fbe27682ad1fe90ce60d7814d036626ec0d8833913bd0b26018803703ee282a0b3c1af029a06b44fe8bb314620c4c0d889df116222cc05c81a302cd03d60d7814d14622ecc0d689fd062606c44ef88b1116602e40d180f502cf1a1416485c50fc608343708a4d0fee13b41568ff92032059a07ac1b1035e05344ef81b3137603d419cc037031b282c018909882cf422c2e5867a81eb05a40b381af029a28c40d689fd062606cc4dd80b90346033407a818d06721fdc1678649217a288459a82e506890ce60d781b3029a26ec0b381ad13fa06c44ef835b069a137c0878111052628920c6c1af036605344dd8167019a1c8441c80f5146206b44fe83130362277c5d9865f031a1fdc26f8111030e28943658671041906360b481af029a28c40d689fd0626068c1678339068a0b940c64339835e053451888b111662ecc05c81ad0dce1b8459a8a37041a1a4c2fb85c2859f06c40d7814d13be0a940c6c649144105a60b381af029a28c45d981ad13fa054c0d989bb0ed605a42a285410b4229240c4818d0d4a0b3c1f7833901990fbe0d881af13be06cc4dd8039006a00cc51d8b2b06870df46114339831206bc0a68a310ed60bac05c85e90e46419c35842cf829a06bc0d689fd036626ec04e8a47013628745d9818d041a06240b38a31017217a430b859520f628da0c6c1af035a05344fe81b31376063452382cf0136186450e42cf829a06bc0c68a470ed605a42a08a49035a2ecc2a285a10b0628c417586e302ce27f418981b113be06cc4dd81a315f2289433587f7055a1bc438380cd006200e451d8393141906360d7814d0ed605a42a08a49035a2ecc2a285a10b0628c417586e302ce27f418981b113be06cc4dd81a3013a2be4512866b0fee0ab437887070fa203340658031007201b451d89eb141a0f141c5842482d31dac0b481898d0a168c1a681ad035e2ecc3b5814d14621a2410686dd116222cc86280b882d306bc0a68a3105d61b8c0b381ad13fa0c4c0d889df176602e42f481a30d6a20d441b89c9053e0ab41528a250fee2884335820d0ada1fcc27390e682cf06bc0a68a31035a27f418981b113be06cc4dd88b111662ecc05c85e90b62068c2cb858f08b2117c22985a1146e291c2ff85fb0ed6412c0b386b5106e272414f82ad144a199c3fb4167976606b40d786890c2608320a6cbb3017217a40d6816713c605240c4818d02d20ce4167814d0fee13b41f7876b21d21c14418873702662ecc0b38149035a06cc4e289e3031206340b4831114ca0c3c1a18a6c87df2ecc0b389e3029206240c68169029a1fdc27681ad035e0c54106831114ca0c3c53681b3138a0ba405c85e90346185451b845f082e03e43038a8500e6151c326880b01ea1f2c3f980cb07de108430c8a868c9b06cc0d689c50b1b117c321441788be01c4100876f01ea033c1a1c031006e410452d418d836606b45d981670292271405c81af0dce1b8c51b8a8f0bf617f4542809700e62cb20c4c1b3035a2ecc0b38149138a08bc11e8a65146e18540d981ad1766059c0a489c5047a28dc05c81af046a03e42fe876b0d4a062460c4169835a2ecc0b3814905d2278c0d181af02d2163427384ed15121fdc597909f041a2724527864721bd05a60d68bb302ce05244f18169053e0ab453690f50fed05a60d981ad1766059c0a489c505d2278c2d881a3035e16d437889c9205a)))) (q (q (q (ReplayFast.packedGroup 6 0x288e0178b1c94433f543d34a1f84920822322c6450d45287627784b29437166c2d284d6942b0b8481985b109ad283620783649417018c6a54a09988e04a2501cd950b96365a374c5d30dd12806033864306ca10ac1ed49ff87c62a4a4fec24b04a2024a4fdc613072927e61ef83db0ade203a4fac4370c8527ce180820880ff13d4278810700fe01424f8c2b91fe127a60d781b3011d278e01786fa8fdb06942cc47618fda1d824f0c5b90f25277e0ba809493bb0e7c59547af88fe1ebc1c849db8f860e341e549d385160884804464387ee190a4e2c3b100a122ce19188b2902f271440b89f302a229a240bc157102d271650f8ac90296299a09bc135026e04840e79029201127061ef90bf175526ee1438c0b039d26e67f382d711670c9480448a184424024197862091271b44350481d83d6073a409c3310c412006218862b0c3d1fde0d881af02091fd66be85cb1b011fa66b987e38b9635da3e8cd5d0b96357a3d0c24301c916be0dd85af0ec51e7e3cf8d8b0b9636223cfc5d10b9a366a101c20504060b823cdc7010f061d423ccc76b1ad91e4e36886728ee314441e6476f8eca1db63c087518ea206ea3b5c5cd1ae51d460e9903104a91cce5d781328e571f7423d472787620e5238dc54b0aa60f72387c6f10e0b1f7441046f180c61bfa377c51115651bae37585d30b963592375cd670dd3173c6cd46798ae6186a23cc67908f11b2e033842d07ee0f6a358c41d15e20f7a349c5bd0b76004233cc7d31f5e2b6a338c52716ea2ed41ef466b8b9e35ca333c51100c63eea330c5cf1af919361f08ada8c8710041b246418a5a00ca312c245044d180e21c860187b617e67d083de8b530f841cb8b2a8b431c3c23e45998dc21ba201ac4e700690fbe0d483ee87d706ac1f54597835619021aec1a906b914ce02e871a8a6301845fe451986d6414a092c1a9024914161728b1a89230eac5fb44258066297220bc2f71001068e23081a2831708f40c54343805e434a1a0c6e30fe902e627680b8867f152484e41f38b9212c481341f183e60d640f8433d89da422a19dc56f163d0ce62a48704866f15243d042cf80d242b2164c335216d0a962398b0885070ca481b422f8aba1d42106c2bd028508061b48b248347118c5aa418d86960d64147418b88be032c07b8642831314cc2cd853082d3086c8044167851a40220a6c4e90bc219e207cc23f044d03d60d482a52059031e1ac835304d5031609882850f1a1cca05cc2ad0cf100ce0d681af017217a45d980f5006605440ab814d041a031c06285830b0e158c4fc80f914060bac35a8833100e06bc0d981ad136e184c32189fe81f306b40d78bb3029a083407a803302ae054405c8891036626dc44989fb0d2618042e189f70c0603e404b807516bd031e0d681af02a2055c44888930d0a27ea062c1ad035e2ecc0a6820d018a03d401981510362055c4ed84ed036626dc37280b90bd2068c0b38337062227c40b480c714061ad441a87f308be18544ff40c7817203143728bb301ea00cc0a88157035a06c40d789db09da059c19b816903161dc419d81b3136e17a40d180c70fd6201c0c689f70402062407c420180ea08020c6c0c70bd206b40d7818c82d306b40d78891112614620b3c1ad035e2ecc06280f5006605440d8815713b613b40d989b70dca02e42f48167101a05a407c82e7046a062c2c7853b0a72280c4fb818d8bf618944ff418b906e17a40d681a3035e166435a80c7140505a60d781b3035a26dc0d181690b32116422f89f70bfe27fa0b4c1ad035e062a0b3c0c5176603d40198151035a06c40d7815713b60ab40d989b70dca02e40d1816901f2059c0c5c53b0a72280c30389f682cf2ecc0d781ad01ea00cc0ab81a3018a1b940a881b3136e06c44ed82ad02d203e427680b90bd2059c50181898bfa19044ff416985ce08d44e44167818a2ecc07a803302a206b40d881af02ae276c15684ed036626dc37280b90bd2068c17586b5139220d411e82350fe627fc07c84590bfe27da0a6c0c5176603d40198151035a06c40d7815713b60ab427681b3136e1b9405c85e903461a342b28315029a280c29d82eb0d6a20d441b87f31392116422f823513ee27fc2ff80f8829b00cc18a80f50aca1a340628bb302a206b40d881af02ae276c15681b3136e1b9405c81a3029a14e44fb85fb0c0e27fc07c823d05ce3f6a0a6c0b9176603d4019815102ae031c18a85650d1a03140d681b1035e276c27686e503461e6c41c90ee818f06bc0d981ad136e116422f89f70bf627fa019c0c50dca03d45d980b9036606b40d181af13ba13b415685c5217a031c0a5853d1382232446587e3041a15940b380f5035a06bc5d980b90b8a42f4063814b1192232c3f1820d0aca06cc4e0853d018a277427686e5034600cc22c87f310360622019c0f51766031c0a581ad035e02e42e290bd1192232c3f1820d0aca06cc4e0814f0a7a03144ee82ad09da1b945398033029a17fc07c82f300e22b420a6c1ad036627040d18a7b08be053201ac1330926404c39a4033835a29cc53881b3138213b42d885b5006200d40198b2b03160f0c409837d2026124c53b40c7817242f45d980f513ba06cc0d681af137227d40aa8169007200d40198a29018e14e429b850514562cac1a18a2e818f03d45d981ad035e27d40d989b913ba) (ReplayFast.packedGroup 6 0x2fde0538f08975f17a458cc36f074d145e0138516814f029c1f18a9f1c6e2fdc5d780a707c600745178d4b146e173c7224a37888a088c60d8a97009628dc58c4c1587c600745178d45152600b40108dc318e2012e222822318362a5c58c804b07292fde0538bf718170f8c54fca9f0ee12ebe05383e3175e396c5998bfb803a3a5a5e0c74302c52cce3b88aa50f760e5c5994a2f80c2406a284c5091e5927d61ef89f507b9228619582268bf3172c7934519859e17e2053ca2f1782146474980a70a13173c76440a7827a2fec78f80a71ade0fa600382231836111409380ba814f0074013805f03061ebc37d86f30fba1eb43b783e9083a029a1f4c25f003a1bcc396839521ae0e5c245848d08fe04644d7880d0a12094c1f4880902b51ebe01390ce8a3328bc23b810f01de17a41b78519074e04f474846b1800e10e430185b50b4616c44fc8a3109b114662f4836f17820e9c28c813d0b9e3b1a28cc5e9027a1ac46b6800d000e088c21f8ab5114202ec2c085188d63007401390cf0fba001c358805f004e1ebc3794bfd85a23ca20aac15508fd17661f681ff0bb12f0679685e906de2ebc1d3c0070872180c1ed85ab0b6a0e9c20d4baf827a3c8a517cbaf1cae2fdc2f484770b96001c21c86030b6a2f0451789f897ef04f472a4baf975e39e25dac3ed14b307fc52c4baf800e04f47398bbb0c0517e6841843b0bf12eb65f8819c9757018c2888fb28ee3018c3b84ba384a2093c02943cf80c6107c38e83ce96a33f64517862f1ffd2c265a880ed16112d4670c8b3581d6368a598cdd101d2385a597cdef01d236b2596ca911e292c7e2e28f2e952303ac6e6413d827a2a4258ec0b9175e04c24dec9bd1f592bee57d80eb01d237ea57dcd9f01da36ea09ec13d003a2922575c5cd1e7929de2e28e98827b04f453b438f8b8a3e5209ec5cd071e04f47968afb01d22afc575870e963714443ec4afb8b8a37aa574c5c51c5d2b262e28de693b737540758f3493a303b470d438f8f322bec03183e3071e00746d980eb1d2a14444e8438f8f322bec03183e313b600bc564838f0a222ba4584c0e91ba50e3e1e687bb071e2cca57dc13d15d92be636886a28e3301f438c876495df36e40758eb295db173479649db96561bfc4ed4aeb805e386a574c02f1c312b9e02f8d04959f173470d4ac981d603b46d14ac78afe0672560c1ff1f512afe2e28e7c956703ac72c4ab187da07fc03e4aa3803236da548c5c9148d04f609e8a82951f016c37f4a8d9a16006c7474a8b84462ad2543c04f0e520152406c3ed00b62caa3fec24b0c61164e3688ab4827b29242c98019027a17ce2e68d228b271e6453580e9027a17342c98d231c36016c4f145938b921ff43b285cd0baa171478b8d231c363cf4543805b005e097437f80050f5a1c540ff83ed037217cc4d78c1500f608e44ec81e783ce164c4064a8987da4112543c7650ede06f4542cecf03fe344a3a2c1630e8a1e02541c5cd1e112a062b9852c94fb173473d411582560452538c02514e129ee2e68eb6827b04f453bca6b01d62942535c5cd1ba9291e2e68f16827b173409e4a37849a29da3d8c2d120091ebe0c180a6827b04f42e48f168e3b00ac867437581a2023a09ec7b1000e1c741ed841d0e1a13fc1c5813d00560dd43d7480f8b9a1ece6ea80e91c351ec61c5813d0e3a1c3427f801d0f3200ac02f87d88f33173472d476195462b6a38ec38b027a00ac0038761072e0e7c1ce85d50ba20e341ba801d0e3a1e6402f87d909fe0f7c21e87b301d22eb43d88c888f672e5c6d38ded097e190a38ec01d0e3a396a3d8c0070dfe1bec3ec87dd0eca13fc23d83df091210f4321814100a2015404481d3021a096c0dd471d80be060c37b86f50de61cbc38f80a7022e0294657812b017a01421bac38d073a00ac5238dbd01d238f46fe805f0306029c3ea83750de5029e38e872d014d1e9617480fa8ec30f841c5813d00561d844d787a50f523e947e480070d620e423ccc7991be51d862e685d1071604f45238ebd1b7a0fdc200840308ee001c0748e3d1bfa017c0c187b1083a0f7c51887608f6300ac1c887b10f661c7c39780a7814e2a9c08c479981d236ba09eca6b0f32292423b83f70806001c21f813d07be28dc00383df09fe11dc1f085d10b9a203c1cf8a2b95f626ba407ccdf1462203a401c39d193d04f606883f70802100c003843f07be42bc7d68a371f72088c10e8643145614b430d8803027a1a5427b84f9009e197415b81ee94ef073480482b103ed29ce75181db1d0129c60178c8694d729ac3cc4a41874a078c4f3481580a2013c1cb81d313cd176e2f985e51f6917662ec89e7135e176c40a476187a214b42b98a411569177e0898fc48bb3177c2ec8fb50ec217ca536c28d039d29ae003907894d317347ba4a678b9a3d32515c3d11455299600383a690531e0c4144a5d8b9a3dba52dc02f0e1d29462e68f34949f17347c945a18a22018c2d04a4d8b9a3792524c5cd1d2d291e2ea85cd1d0d08361068052937b03440038c37137928de0038a3694833ee430d4a2b800e28aa40ac8150f4d28ee0ec81e3195928ae0688a2b0aea02d251bc5750ae602ec05a8fb916cd28d612182e09467005463a4a2b800e28aa518c5c5145f1b447e78fd8945703447d680b514530cc40ce4a2587be0f6c27f83e117bd)) (q (ReplayFast.packedGroup 6 0x340038af707d23a6c7498d5504fa20840138183160538f672287b31f1238f400e80a7146e3ecc7b08e611cae352c7e5c02700c22e727b0c10f014e3d827d9c00f001a40e25dfcbbf1d15390674d85cb1d2d38f672085cb1c793e5e6fb80e91b651ece3d98f890b963e5a7d6c32905ad3e9635c865a9f2f37640748e1e9c9f174c719c5cf1e7d276e2e785cb13b537ae2e58f309663397c66180171661360629580329a77007c3874cad8b9e34ea594c18302c51dc62888b290ee130563c18704973f00b46f54b318a22018c5984a0b80c2282a5cec50f0fb12cc601087d8957f173c71946418b9e386a16dc34d0b560d5416d8640945709244f940ef851a03ba1e4ce0304fa3b421d3c7ad0f862e721c7c38f1c9e0f241c78f07071e17a41b78a2b074e3c12241ce1101d2372a1e4ce51071f0034053800f0b86120c00680a7001e2cc4087800715ee2e7c59883c9182a3cac1c7801d157e3b2a60ac3c9182a3caa5cfc3c9173d30561e48b9f16620e3c00e8d81004e30525cfccad1cb12cc61e48b0882ab055458b43c987922cc45cf827d1456064423b80a71f4a3e5a6b3c05f004e359a7d2c10f1ec13e5e007800d0b8618d47994b31879228ac053800f001a170c598863508ee10e400389f887930034053800f0b8618d41e485e906de0e9c72b43c9879239825cfcf9314563e247988f89014e11dc007800d000e2bdc0748b9e9f27397c7c4c00d014e003c3e243c98a1e0f227c2c51318070b445e0c05f004e060c5e086f6945714441e4c3e3071e28ac20e8c03079128ae1ca8397145538c670180e91b8537b671a80e91bd938366f480e91c61276e6e480e91c190e3e7c289db08ee029c007800d000e0e3c0878af69f0b38dc4ed8c0b1d253d8e1688258973f001c5cf86028cdf10e430185c3069a0d7c2d185b1059e089c26c866f0c413d86007800d000e2bde21c86030b8627e42d185b115ed3d462228d929b7f173c7964aef895e196a1c7c3c5000e2bbc074838e97a3174c7cb4abf805a36024edcabf13b52e761f1806317392bee0b1811304b1020684b808095df001c5c386031b712afe6df80a7001e003457d8ea11c76173c74285cb17a23ae457783e91fee0f8c0318d5b1d76060c28a82d1157e0f326dfc0eb0b96131c6df4edd888a088c30f4e8180c22a4a73ec65b0ca639ee15d8b6097a3001c5e88602975f007c8674b9b8b96397a358c6ab0d612cbe1688e9c8d63096c32d40a7827a1ac40538ae981d2373a40ec51100c60f8c4de40a78d62029c09e8e148d63029c59786b1014e2ba400e8e7d0ff2001c2e2881d1c392ba60538e7a95933ce4416c5cb1e6920764168dd68d6317145d780a71592001c358882d17350a1e143881c8d632ebc0538ac90d6239f2564c00715d220b45644e7d814e2c2273dc0071bee20b46d949d193a23cd25d7cbaf014e001c70b882d1ba11ac623b86b09cf33f2c1bb4ba58052433a1c7cba50c05029e05380eb071e36ca569c27915a5393e0758dca9c5f006c6874df38b9e3cd26f5c2791f7d37962e78eb69b4f005c6d34daf9db2172c76e4da7874a008459540a7814e0e3c74a4da38b963ce2506c4091419365e36b86a29afb0f8428b4d458b9e3d8260ac3e91ae12ace76580eb1b850e3e1c78c15156530ee0318f0495671714785438f95660e3c61d8d4500c6017c2e78f2d01e235ca6a2cc3b005a173c6a28d7301e235f46cac5c51e7935f600e89ff1e593516016801d0de61cb413c8183023130ee09e8c238b9e3c8a1c7cc151b2a308c1c78c3b182a0fa42e28d74982b2acc1c78c23187603ac6a28c1500c6374260ac0eb182a37426a2c0eb01e2351261dc0eb187635f26cac5c51d9d35f62e28dd69aa32e341a24c3b987603ac5d78dd09847308c1c74c378b8a3c92611c0eb18450e3e559801d014e043c09e838f1ea217147b18c371dae00b46a88d811ead354609e86b11ea130de05385c51ec604f47a88c371eae30ec1f48d7a986f029c09e8c371ea10e3e5598d5104f2173c016801d014e04f41c78f891afa3e4c6c0c06313fd35f609e80a71f1200b400e80f11b2a017c6b3c1830dee1cbc08c4d519aa2359c6c08d7c9b17110c21983649b03029c61d8d7107d23b2a6b3cd671aa135f60538d049acf029c61b8f2a9aa304f40538f209a0b171479b4ab3956632b60758dac9567029c0878ab301dd30ee00e83e3145d2cce2e78e96963f11146b04b198a9e14aa55fcc3b02c5029e2e280a68e8b1d1412c4a21869608224deca2106f5029e4de801d014e3a624decabf1632029c58f8cad0e0a1bc4010802d16660f841f28d75088a0fa468b89bd19612afe6568b1f014e354455f85cf07d2393a58fcb1900c2009c37f87dd1042029c72e4b199632029c58f410d84b60594086812b022d2c662e28b191a092e6e5cd86029abf00747484d058b8a32b6053813d1e49321e72285cf1cb531162e78f589883173c7c24bf78f5e1caa078c0070a31029e07880a71d191fe61f18b328bb7173c74040f1988a00741f180a717ee310451780070ff2321c3b886670f7600847d785db135e07e40ff8397196a34646b485b301a203c40474c87814e39423fcc0a71b95176e7d789af0ff21d7c2ed4c45988a029c7828477186d31160538c41827a3c0a500c9f50a4a147c5004c37821e1ac2611c13d1b9d) (ReplayFast.packedGroup 6 0x172c3828e9b0e8e058c1618825165d1426086836900f6057c0aa81b50022007400d80671a1510ee1b48fa682ab01ec00e8e7f00f6007459941538b9e3152086cd5f00f701ec2ec8153021a018c3fc843b02aa14240898f43169e35d20aac43b02a604343f8836f02aa09f43ea8d671af110ee0a9810d08760b0c40088258c7211dc406c6d1099a430458c86a290031fe43f881b506d243147a247d59dba2a5c40086f1849e4202086c10d0bbf37ac79641138c6a1714100410d8a12044c6b787af0fba1cac6e885df0219142651b81528227044c7c28f32822735bc0a981b506d2057c284811300ae0042284c36f16063d44018839520fe11bc76e41538a121bc40a987b99da2172c76641538a12054c378c43b05a20b0c3788ed30c721ee43d787c317561b4483e8ece8f7318e45eb84cd163e1b441ca8fd909761aa4351846f0a9e0d92378c43b05a2018c01687d50de2168412d87c309122eac2e78f411b2a3cf431c8fa48bbf0b0c31c86d115e21aa22ecc4790bb21ebc7c287c30bbe10ec5d582c31e523c9431c86b915f1193e35c86a08bb320942ef8d6d08760b4479482c30c72088c2ec45df80f63c7a2ecc6d10d461ae455a443b8e1e144403185df02c60fa63a087d7104101ee21d807b0bb2193c02f802707d23a6c32787af0e56017c01383e90dee1dfc002875f02be1d4408a8dd88c9f1ccc3f445d988f201ee21d8e3100f6176401381b506d61f1453b87b900ce193c68545d980f6057c3c28d5480f706d41b5815f00f6017c0138bf7000a1bdc3af877f218a17640338751022a375c678864f901a0e5c21c8394822b017c01386f30e5a12240c1810d04b6094c08a45d9836a057c40742c5874a078c619407b80f6057c3c281b506d6431416280671aea176467342c596e6180a03dc15f0f0a06d40df836b1ae6017c01387af0dea001439587170ebe43146ea810d05960b140088c09180a3cf40338d2307da07fc52c8fa91f6a01ec12e864e9c6338c475e805f1ad93af67188d6d004e2fdc6b68dcf1f0a18cc0868f2905861b4435484ff0fb138c621d821f021e2eb60348223087e2eb405d443b887638c475e87331da209f46b386ea9ddb00242e14ebd9c6210ec77685cb1ddd38c621d815382a638ca08ac115021119162e78f9e8a331f940b8443b8a3210ec41287330b721912086c02700be1bdc3bf872f0912060c086464588721b447ec8621048a089c19583250c8a278228cc36b087620947fb80090a322f2e21c86d10c0618841a6835f044d10ee4128bcb1da62f2c23b8f850875044e289819102261f6221dc43b1ac12f2e5e5827903212f2e2e78f40969f009c1f44b17883e2a8257dc5d11985056e20e83d882b31744768410d82b6043412b41559e8e1fc47984153805a05541f48781187a054c0ac87bc95d3060c4634aa99f562aa2569c0670c05054e0168b1702a60fa241ec02d0e1d203e1b480108fe3144403182d10e0a1d1c3c18afb0de11f560168ad28f732f243014519801214623c5c05b15f62a3a21dc069087627e23c2c1b506d62d3a399c0690a311ab635c86108b331744786448b8ba23cc2241c5d10b9a3cfa23ccf270b963c8a1ccc5d11d350e1e00e908486872ba470a428b8e6619ea0afc0a71f66057a138c5d31e4d087e145821f2011061e287818682bf057c3cc827084eb174472f42718906057c72a418797963f020afc15f030e17347a041fd8ba23d1a0c3c15f09063ca20afc15f15063af20afc15f101e3af20afc1fd1d7a0b44289847f0fba1e0c12b802f151e1f5c4118741032209d41388f590f721a3c17882650f0a1e2c41c87e5066e057c0c38fd683fb3af4718880f0a260b442e8801d005e11fc0c887b90fb21f543eb87d30fba09b4138827500b61cb43a088230ebe3ebc3c183430d1e095c17881cf03a63ed41c386ad0be207f456d89af0fe2122c1cc859902bd0e1e17886e1082e057c0c38fd7107a419c1c386b70a8a11e2718cf871d7a3d847184f878baa3af27b0c2d10a2642c47aac5cd1d992a3e00d8a8e9d7b120c75e8f029ea73d542e58f529d7b120c75e85130906029c007800d1b9e03a470a8f590f8a3c9a412cc231d8d1ac63bf882504ae1ac43474f5984fa3f1277ac27d1acd3af61688f029d7314447994e3d8a263e1a241c477090537b635c860882ab00b40aa86fa9b1f37642e58dd49aef172c6c7448381e2001c2418f0517d2180a241c48301e23c24728838f1e160dbc38285cf1d8620046b48d771d19364e01380610dfd35de00e87ae90031114111804b072a13c440083c299b711c41e1448381e2120a598c5cb1eb120a641486909593018437d40f19f1203c45644b278b963bd24edcb271d711cc62e98e9a8cdf0ac414841558e621f6c0aa40f181e2174c07889db005a043c598801d037e3e24053800f001a001c7c9870f0cde3cc24edc0f10ba603c47c481bf13b637b2598c0f10ba603c47c485cf1d792bde02a80510f6709340f743e984fa1bdc3ec872f0efe04640ab8c3c81e31ecc0878f89014e38f457b80f1079206447d98ed28227044c3d840f1803a3e24078827d0322359c59883e91af12cc60538fb281e300740538fb31e8e0b442898b311e6203c45e08d769663029c7d98f47003a3f2c598804b1aed2c0e66d804b1b252bde71e87b31cfe3e24053810f001e))) (q (q (ReplayFast.packedGroup 6 0x5642b7822f021a2f5c76185bf0b7a196c15d86830cbe19a43518ed3058e130c1b285290b6e06ec2eec01d17ee409c76245b7845e05640da8bd517b239fc0f181df03c2328c3ca878d050a043c86a83b108560e52261c10d02b206d473f85bd143215442a68ec513f61d9a217c1b5001a04246e1428b861640f2117c1b51b8613cc27081b51d8608bc25a84b7097213d42788ec7052a0f240f988791282253c76282ad073a0e7c145422f8b3a1694086815909fe06d45eb8e7f1d9613d4278847f03e61f4c762875f003a06ec0e99093098504360da800d04b6370c0868b1909522b2a086c5dd0cf206d46e1825b02b22f5c0068009021a1d2c1ed846306ca16dc38d810a821b177433c81b5085e3b140868ed31d86370c12d815917ae16fc00685bd1c8a0b7c16889570d56196c085895d0a9e08bc1b8836507ea2562355c54b094614b233cc5dd021a06d46e181590cf2152c25185288cf3043412d81590b7e16f432d854f0a5d13f602e83e5079910be0da810d1b86096c0ac8bd70b7e00342de81f30962196432d810b071213e4117874b0bf615c433c410d836a370c0ac8bd70b7a0e1c0868ec5204e303c1c4410d836a16fc2de825b1b860e1c32d8659001a042427e86bd02b2153c0858bd7001228140868ec90ce21494765842f06c904360da8e451cfe16fc2de825b1b860e1c32d86b91d9e056427f83e300c60f343dd8faf135e0e5c086442f8b3e056423b86cb0a550e1e0ac84ff036a2f5c73f85bd001212242a584b1094612a47628ecb003a11f45ef87d30fba0f847d78379072e0e1c76786b90c1210bc29585dd8ade0562217ca250a4a364a1c3c1b51cfe00740ac8bd700120f8c1f68a2f1d92344c2b88a0106ca3914763842f0e3a35820acc1b51cfe16fc2de800902b20f7476483870d5612242ee8dc30962128c7628ecb0a1e3b4c52b825b0caa1ae476783e30ec1295e0da800902b20f7476485dd0d56370c2518ecb0a1e3b4c7618e7f09623b1400e83870b7e16f456d86550d4e040c16189fb14ad2b6e0da800902b20f7476485dd0d56370c2518ecb0a1e3b4c2588ec50ca21ae458f893093f706d473f85bd001207e404a8611150917760da85dd1b851de623786088bbb0e1c4d186ab091206d473f84b109463b14765801d08fa1f4c7d78379036a177476646ab836a00240ac83dd1d9216fc00684871d9616f41c3865307123b1435583e31d9e1ae4769850f1d7a3b0a355c1b502b216fc006848715b63b2a1c3c159036a3b0c73f85bd13f60e5c1c383891d8a30cc12d86491eaa26144c589af0d561de27aacc33057619240da81590b7a0e1c1c48ec513f613e400483dd1d922f5c1f283e31a263b3c3088609219211bc1dc8683099a0d947a8c1750abd30ce0da85bf001a0e1c2438ecb02b216f41c48ec500120f747648ec30cb630cc1f18ecf0d723b4c2878ebd9c8a0b7c7a84c33836a16fc0068387090e3b2c0ac8adb80120f747648c3313090e1e24489fb072e06d473f8dc30962128c76283871d9527ee0da89fb15b63b2a6c9c46506c927ee4fd8ebd08f52c7e1f18ece93f71f4c7d7810d036a00240ac83dd1d92364c2878ed3163e11dc2798e7f0b7a0e14762801d0b7e12243238fc10d423b3c3ae89fb0c11364e0da8e7f02b216f41c28ec5003a00241ee8ec908fe26144b987d306e20f941f1875f1332344c76786470c2226940fc81b9082e074c458808700a6218c01d8ca2963f06d473f81590b7a0e14762801d00120f747648ecd1eaa11fc4b987dd073a3b1c1ca84d3163e364c7014f55836a19a40ac800907ba3b242df850f1da61a84323810c9ea30b444af4b21865a0a4258cc1b50b7e16f412d86590952370a54fcb191d8d05661f081b517ae3b0c73f85bf001a16f40ac859b0b4a154c56f85590cb6096c54f8ec907f20ffc3218ec51d9e344c105801d03fe06f448589110ec61aac5904a9f836a3b2c0da8a9e82b306d40ac8f511d8a07cc6e14f51836a0f840ac8adb1d9639fc3b08ebd8912043256dc1b506c6370a261cca303c63b320acc3e1036a2f5c73f846909e20d9475e848906fa3b1456d87a91f9211ec76584c1098605647634ebd836a16fc00684871d9606d40048bd70dfa0f7c76483e1153f2a7c7224e318af21aa26f5cec90a1e3b4a355c2c30b7e06d4355868b0d4e3b4a6afc389181e121a619c5111c8930262e68ec697f7409c86d838497ef06d473f801d002a3b141da8ca2945f16f40da800907c20e1476283db07c63b22086c1b51eaa06d43dc81b51d8e16f48138ec5145e3b2c76184d31c0604347224b4f836a1ee2517c395036a39fc2de90271d8a00745eb8ec30012132426382951c060f24301894912822c7c7648371145d2c660da8f5496073d547634af987fa0e12578c1b500212b361cb838693eb019c4fa4a8980362a2203fc4ef00fd2a8e2a180348b2f1b9c2cb43eb8dce0faa299c01b0a6529de0da87c4904b0dac7fb480181d62b3220bc6e3082d1fe62e28fb28fe3006c55145d9836206bc0838b8a8a1304342e68bfb022a043452d8f2c822b04342e68bfb021a14240af85d900ae01a44f18a231d2e35cc3b287810ea204546ea45d98a1206d41b5815f0021142608685cd021a05562ea8ecc821b14240868155036a01ec00e801b0006057c685843b1aaa060c74b8e930a22) (ReplayFast.packedGroup 6 0x6b452f400b80162eca0d6c1b3035a06bc1a789f700e2270a1a7c1b3035a06bc03c8075136d002e3f38bdd151e1f0c02d8ba9035a06bc00586ad17f230345e483e503fe0d3c1e646ad8b8a1ab23f3cb63005a2f5c5b18021168e1f9c0d981b100a21f5484747e796c6009c017802d17522dc45bc87e702262e023f3cb63004e008459e81b10366013c0e98b6f005e2de45bd8bdd03fe1f9c1d34be78042009c59e4be3803a2d6a5eec1b3035e025c5af4bdb8a2a2f025ecc06920f1297e0d981ad035e297c4f78073137d2f365b1802d005e2f720aec18302b92ea60d981af05ba2ea40b58b5e97530d541a682d917d20b7401984ff16c606cc0d68bef18322ecc00d82d117822f645b94b9580561bea27dc36709f52e160758b9496c717645d4403f955200fa5a5cb6300322f32042c1b3035e27a404280908bb317645f44b258962041a4bbc355069a149c5a545d9964a176426480ed035a06c44bb8129051a2e124bbc5d901da0d6c0d6834d036225da592c5d909962c925ecc0692135025e0058096972b06bc0d884a1020d2e461fd870292ef04a426582908bb317645c88b9517c625dc16d45d9972a2e442ec800d027a2b6616d882510b517665c88b95035a06c4094828d0baa176456c8b8a92ef06b40d881b5051a04a409e8976972b2e441c585b10b4613525c8cb9101d206bc0d8810701d22e5456cc7f70912096c0d681b1025209b456c4bcf803e1f625cacc2709a62e5216dc5a305b525de4128976972b30e42e58c34970b30b42e58c2a964b17446094aa98e221bca4bbc0ed10b5224e60985cb180d216e2d183550b560d3442d400b91260d7c1aa8207036606bc4bb80910012002c5ec85c293cf007c7d58aac92ef0d7c1aa85c504110b762d185ab0a5e0b724b8c35b03660d7c0d881ef009d224e1dd835506be0824103840d17dd216e16b8d80902b2e540318b848c0b008c55444858c72224a1ddc35506be021410342dd85ba00ca042c08507760f841aa835f0412100c30289e687770dbc0fc83e10b6a16ac1e28411082617a430285ff010a2f3c5e4848500da06cc0d68b25102a0eec11180b2877716d41b785b107760f142d181b3035a112485288cf10b625dc4b8809d03152c9659283c517b1277601289dc97b3168c2d58bd52056168c2d5852a97ab0d541a68b4a890b06d41b482010022057c6008355069a12125e7c3e1179207e41ad835506be0d345e78bdb168e42ac1d28c06979f07e440a49e783f22f3c40a8bcf06aa0d345ea81b513ce0da4100801102be30bc242c48516970b5c01949e7969630941cf89e703c630c240ac1b3036220525eacb4b179e2f8485583a518612ec609c84a9020d0eb62538abd075a0d92253c4a7095a0d924dec3e513792d5656e83b8969f43143184b2989de15541b24b1f86920d1c1354b1985e60ba45574b0d8536094c1314adb96aa12ca566cacd1cde38f47c14acd95963e3428a8e70959714442878e7690832104366487d90f621f40084a35865628d2563c249040d230645f88c10021232e46488cb00210e1e0448386958706dc3584a9f8b8a184252bd0590c4128be60885cb180928965d8850917cd27ee1d781f293bf2fcc4d7c5cd1809201e24d82c68ecf0acc3b34709900e1c223dec06713d20d9432189de8f4f0c740ca4795844241d23c6c1050212155c0be476789ea2c323b1c54b0ae60d923b0c05f16511c766a78d8d0a2a3662364c6c90e031c0428885131ee51c067bc85151ed91b267368e670a1e3992358c6ab1c8638ec2878e388d573ad428a85131d6519e66f58ef71c961454778413b8e3604ea2eec54d07a214ba08cc7bd023116de50c852c8a53136c26c84f10729130e0598ac7016d0f262ae817c870f156c0be419b8afe02b40cd42c78c6e121a12ac32b048a0b82117c4411585056625e8147025104ee27789c0821b06d42de8e7f02b213fc09d8489045e0954762801d021a1944163841d08c211943048ecf085a3b247e083e3214e1e9a163c1b5058e2a7a086c1b51cfe0954762801d045e167c0ac813b0a961224004810d09023b2c50e8a25070e14a2163cb4f036a0954762813b091239fc2638395159a3b2a086cb4f036a39fc12a8ec5003a08bc09d8489021a118c232892f12723b341ce85e51d8e06ec26387010e563b2a12ac1b5027612c46e1422f836a2f5c0ac813b03bf152c277856f06c904ee0da815909fe3b0c2df85bd03be3b2c09d854f0a3a130c7698e450ec60b44358413b836a077c7658ecd02761d8c3bf85cd1d8e13240da810d1d86095416383c8827706d45eb822f02b215bc1b285dd03be3b2c73f8ecd021a16fc2de81bb03a6078c6519093058e04ec26e83b100a610be2338394827704d409d86830cb2194c182826a858f06d42638c0883c3357c81341df836a39fc76681590ade08bc08684ff17ae3b0c2df85bd08ee11fc3e987dd0ebe1e0c12b8255061e09b40ef86590ca6153c18283650bba06f40dd82e703a6078c6519093057209ac09a8e0309b209f433985b70d2a14a20efc10d036a3b0c0ac84ff08fe1f743c1825504ae0c3c3e9875f08ee39fc766856f045e2f545ec8bd7058e153c3248365085e0b04341865f0cd224f42ee81bd03760b9c0ef81e10b6e1e5429488390d0a1b222eec1b51cfe16f42ee42c7861e0b0c0da8e7f1d9a)) (q (ReplayFast.packedGroup 6 0x240488a2b0129251e0068806891f169c2cd834c838b07142a98905100a16f42aa8611091e16f42aa85530c22002438d8805095e379a402c557038a15542a98905001202542a5871b095e192c402849b128e0fb41f38dde928f347c48885eb121a242c2df83e3078e34c4483850f1a6a184c350489387da0f9c789485b9a4a2066797848f87ca3c6213fc0791a4907162de85550aa618440048557012a152c42d81c505f2298c13f848f131626944b3807902a2341a247cd2500f2261413b895884ff22c445c889f04ef1a2c7a241c590b6192c25785bd0aaa154c30885570a6a06d41358299056e0ae415781c5117222dc44a886d113a1b8c17a86b7046606a441888371392406419e827f04ee3b6a0e2c4af04d60abc15b885b018e192c2de85550aa618440048557012a152c2d3853505e607146928079130a262424788eb0bc620620e2c1b5131623dc4a88079038a345a42dc4af018e16f42aa85530c22169c42d898b0bde18c44d5485b8aa6155425780c70b7a18442d385f10bda20663188986891f09ac1a4829905722204276848f0d0a1a2c16c8958902b22e42f888a6900b169c2cd85bf0b7a0d341c485590ca51fde193901c8ec716fc2de81b50b4a167427784f309e213d425e84bb121e240c439829511fe1d8c16e8051049a07bc3f3c2b70cb11d8e0da81f111be179c01e874b995e337c13d8cca8e3f08f406646fd81d6128400546ed96221882338c00d027a170a321c1e903d60452145c55d0515180e360865a885f18dc24f800a833715fc05684670336067c827834906960cb407280e3026a10bc0338449072640240f78054885f119c07280e3085e119c07180e901ca04d4224836b0c022bc40ef810702ea07bc16e442f826a03a42178175095e041a300c13b07ba0224083439987323a422ecc945128e0042217c135097a046c1d8842f138916d6030841f0ed116c6231846f1fb116ae4b5896d0b850786365851f0235002e00581e08103002c04045a9801628d22d1c00b17f5129e00584a68afb002c5944255801609521d6c00b075904ee005813a8a1b002c4e0450b80161d8a0efc00b03bd12960058a0c8923002c30043bb8016362a1bfc00b14010d9600589f486bf002c338435b8016190a1aac00b15a50d3e00586028407002c101434d80161292170c00b1f410b76005909285b7002c60742cf80162faa0d9c00b092106c60058a12835f002c40c41ad80161d2a0c7c00b0df90616005880482d7002c2be411b80160d9208ac00b05c102961fd8adc812f143c285408586ce172453b40698dfe1ed41c8400b8016224a019c41f103d002e00585c9001602140198b8500d2131c5c940698baa2e2a019c033010a0b6c00583670bb20d6c1aa835f069a3fdc0048a15059e2f2a019c85b010a002c04b838907c2131c1aa834d05ae00cc27f90a900d22f3437f87c317ea17541e68be0812f0d541a682d70eaa00ca042c00b06ce06d456c863b0b8501a60d98069001606bc0c78097081a29940528069001606bc0d9818f012e0d9c2ec85b10b4606c408a8085023601441bf82dd20e2137208ac00b035e06c459240a5801625c40428b8500d2002c0d781b3031e216a042cb3f06b60d541af834d002a2e22034c00b036606c40428019002a2d940348b36810b002c1ad81b306aa0d7c1a681b116ba2f4c0098b4300d3046c2e68b4a801706b4042800b030a100c08a82cf17de05ac5b28b7f003601a40528397216502965b18bef1afa002a034c06917de2d8c0d68085022a0b3c0b58b7f004e002c0c2840316ca006c37a871f030616c42da83c3169a02fc052416b96c6002c0348bef07c2369c1a7839721662cfc0428115059e0d3c1cb90b302d62d8c5f7800b07c201a46d38085030a100c08a81af03622cdc00d8ad70912041c5a480eb01e10d3e0428115059e2d8c1a7802716e50d3e042800b030a100c0348bef07c22cac00e801b16b506b60d981b1035a2d040288bef010a002c0c2840316b2006c5b18115059e2dac01380690b51029653780a4835b2fbc5b1800b07c201a46d38bba830b002c0428bef0b6a16ac1a7841a822b02140058bef077616d42d581150836019c4f4411597ea01a4042800b08062fbc08a801b216904565b1802f00162fbc1f086ff0f5a411460340699766017c5b9808500d2016c5af4085810a2054005808517de04541f08b63167e369c5cb408597de0454042801d002e2d0a042c1150b5616d4005841317de0214032816b036206bc00381070912015c1f08ad682d72f9c5b141158b6a06cc2d5800b082606c45f7808500a20e5c0328057022a2fbc00583e116c62e1c00e8b2b004e2da208ac5b5036616ac005841303622fbc0428051000e013c0e98397035e1fdc083825b09121bb45e44069887e0612005cbef0016007400d806916b6025e0d981af012d01a6005801b036606bc0b58be280172d8c1aa835f0fce01b4034800b0306081c0d6400b80d21f9c5d4800b022a2bcc244805916c6009c37f87ad036606c41bc839700a2143208acb6300d2009c3f38059022a13fc5ea4115869a0d541ad835f0fb22eda034cbb31752002c5b189c300d225dc5be811516ed270e5d4800b16ea270c5ec8b7c9387002c1ed843900160f7427f87e700b62d8c5fa89b7805e1f623f3cb5f00160d3e0338084835b) (q (ReplayFast.packedGroup 6 0x157c27f81c704ee1b1c7a2827f113e01e4696882904ad09fe18282d11e1509de2df86a304ee17c47a2842304fe22ea211c5f10d1209fc44f427792b2263c3448f451a5207fc74e41c785be0be403780f3038605d42af86850d3a0b5c19381c71222225c48988bf067e20ac41c8594838f0be407981c302ea157c16b832506960c347f3851f0d0a00342df85bd0ca60aec135810700de184400480950712169c13b81c71032229c4c58943123a069c1798339038a1b8c115883710ba2724073829d008e23aa0e3c81500f204344a181c7123909de17c80f3038605d42af82d7064e0c3434e851f0a3a1a142de82c300de1844004809504b614d413b881505e605c43a487e5107220d4211833f1315108e2f889b311b615b43664277860a34b469c8d3d182a095a0bac5bf01e6070c2de8653057601bc29a83030ab61544135817504ee0e4e16b82df06521a8213bc00907ba16f430883890b7e1a9c13b895f120225642478305103234e428a8d4084ef16fc00684870b7a18441c4827712221e7438442778b7a184400483dd0b7e0034243838907261c24360881904ee26121c9c2eb00120f742df800d090e16f41c481b5120a242c48486790d921a2c1b886b3120620ac3e685d5159a0e4c4838563089a0f1c211479d80120f744c589a5103207fc358470980120f746928d290e12262c4d286c90e9f0f8c68f47098be21a2c4c246c180120f740ff85f10d622612341c1a70b4e166c29a81b501ce04d4023828f033a23c44a588d904660c3c14e8149068a1f940b6467586ba34a2247c9670be225621aecd1905a2340a19bc90500e60fb41f3884f01c62f64789430587de38fa155c5d5159907463458e6081e7153c004855907ba16fc0e1800d090e1574182806f0b4e14d432486c10d7603cc135810703a20aac1a58009012a16f41c481b505be1ac433c86c9091e0fbc1ae889f0cea055c4518891066e0cb41988895113a070444c435d85e605444ac896512ba01e4272835d02e1123e24788968ceb22b41b888a6855716fc0e1800d0a9e121c2ac86bb0a6a01bc182855d0c92169c36080f304d6041c0e8800907ba0b640da86790d62045404a859b0556225c44f83ef02ae224432bc11f03390aae155848f9212243c48084e50cae0d761ae874c85570aac0a883ef9a0607fc72e435da032174c2e7867485570bcc4ac896512ba01e427281710e9a1d3c80c82ab11ce0934127824110ae258c48c84590bde1c22155c2ab03b219ea0e8c90b134626644c288b105e6139403c81a702e21d343f290190fc2124c1b8897306ba0b640e8895e86bb1b94186834b066e23c411982ab06890cde026902483a306d408a822903a20aac478804d03e1074637281b5068a19dc187865f0522252a079c009012a0f742de83890b7e0034243834906b20a6415b82b9055e099c16c80f312162614458807919ee33ec1f18cf481e7002404a81b50d6219e40798897116e2254436889d113e1b9411981d703b20c3c173835d05020fba079c5bd07121b2419b80e7006203cc24786831312220458c895902a20742341c3e507da379a247c90900f2260a19bc1b50cf21ac419b884f10ba2184423884d05e601e40eb80fa866f03cc0e2c07100e62412079ccf719fa1454675406f80de15642ae86c1138501be18081c30b7e16f432982bb04d601bc27f80f31ea20472079c3010b4a166c07989f3029f129410340f381e6070c2df85bd0ca60aec2d2823f0d0619a430e40f3849617fc4f9406f81e601bc2ad854d116101be18085bf038616f432982bb04d601bc29a800d00120e2408e817512d6024408388ad114e17a40a781c5114503ce18085bf038616f432982bb04d601bc29a800d0012059408380f3134a26742a68a19131604744b580910bd2053c4bd81c589c60dc436f84930fc21f1a0a7c5a70b4a01241e1411d8b7a201410540f382ca01bc2cd8417066e17a43a7820b13e61c1c4b5834b049208fc125854d10c6248c4d080f30132026c0cf88d880df0c0429a85bd00da082c56382070bd20d2c114824b0d8218242ad854d091e01bc4d089a510c60bdc22f81c50d6d01be180806d1ffa2b1c10585e9040e0d2c114823f04961b042de86090ab615341ff848f0386031c006810703f2096c037834111ee24a408e8951038216fc0068adf036a0b5c86c8678823b06d4090818c80df16fc0068adf0b3600240a8814b05ae215c46590d900de067408e814e891f22c445c8849116a25c422f879d038b29d441941c38b7a154c2aa848f038601b40e2820b06022016304824b040d070e402854b128e123c2ab85550aa6002438d85a70b4a166c2de896d0c2212bc32590c906020d2414c82b705720abc0e188b1117221b444a88b712e213b43ce883120321cdc19e867b0cbe179c45184d90786043c355c0310261070e29a89f5082e27044d8414f836a05440a786ab0cf224fc47381c31f5127d60068009110e223417b86b7106a1f940b7815113d30b5c43e48058aae154c2f48805138725ac10549c18a6a16fc27689c111ee270c4e2c2d70d4d270e4d281b505b2259c358867905d2075c56849c18b3614d417b833715a21d343f28737106a04bc19c810f0d0a0b640ce89771296044446c49778d0a06d434586b10cf2075c47349718d0a1a2c16c889e92db155c2a98d2512d7) (ReplayFast.packedGroup 6 0xb7c10586b111622614485895f00f209dc1ae8f4480df16fc037830d8b7a196a17dcea7165e390a0c3c5bf0d4e1ac208ec337030e01bc2df85bd023a0c34498411d80de061c49d811d0bd2169c2f585f112721ff447e418780de16fc2de83370cb612bc19b8311062a0b2c12f811d00de14d42df85bd0cb612ac24d84890aae37346e9801d07c6061c40e898b05f6229a0b6c7ef02d90cde18a811d0bd201bc00685590aaa15740fd810b05ea33c218ac06f001a002418a85590a9e15542ae83dd0216374218ac06f0b7e16f400483150e36196a18ac06f0b7e16f45778dd0862301bc2df85bd061b154c32d42fb866e05b217ac5e903fe0f9c85c41fb8012157404a80910612287a08ec1fb095e07ec2a585570aaa154c004871b0912169c2cd85bd1bae18446e8834d093637346e982f5023a01b417d85111b590bee458841713490bd61028cf11b5a0f943b842cb987e04320fdc1fb1bae09fe03785bf0b7a180a0fdc06f0b7e00342de810b0aba196a0eacf011e3a0b4472941d185f6081a0e3c2bd03dd070e18485fd049608220bac5bf05f60e4a0b7c44d078e109a079c8a1124501de0eb81d9197d01be2df80f300ee01bc86c82f90a9a3eb4350406f83a201dc2a681750b7e03cc0e185bd0ca60aec00682df00de01b40b786e305ea07540e381fb04fe1a2c458807110c60b2c16881491d1a372c46c81ff020e416419a80ad01563c2c341862d0c3d0b2e03b854d02de07ec13f868b02ea22c403781d1059617a41a042cb80da0aa213fc1fb02ea01dc2a681d105be01bc0b781d5038e01b400685bf15be03cc0e185bd0ca6257c44f827f059a0ffc154c3ef1c6d09fe4af800d0012052c4658669059107ee0ba80770a9a074416f806f001200342df8adf1cc209fc29a81d102de0bd4359883700de3984371825b021a305c7878e9d059600640fd8310838f22ec4d381c712d107560b780770a9a0b7c0ea86890d0e257a0eac1d102de0bd4371806f001200340ba80770a9a0b7c2df8adf01e6070c2de8653057614d4359882b106e20e473081d504ff257c44f80710296215c46580091e76376c288819b07be3cca0eac1b5062a043460b8e9d03f609fc4e488b103aa01c447887b310c509fe18a85650d9905be0ba80770a9a0b7c07988b912ce26940a8816f13661a34730416f81e6070c03b800d02ea16fc56f88b903a201bc038886900da16f432982bb0b4e16942cd866916221b7416484d9068e0d2c094826b026a039a037c00d02ea01dc2a682df03a216fc56f80f3038616f432985a50b3614d403788b912ce2694179815102de396473087490a0e1a3458589b30cd2136436e82c9021e0c340c988da80df01dc2a682df038609fc037895d038e266213fc00d02ea01dc2a682df0b7e2b7c44f88b10d1639846948401025f3ae479d406f80ee15342df80f3038616f432982bb0b3609fc097806f04d60d1c1ba868b0d120aa44d343758b7e03cc0e185bd0ca60aec13f812f00de09ac1a380770a9a0b7c2cd895f0d0e25a4154c6690db901be006817500ee153416f81d10b7e2b7c07981c30b7a194c15d806f0b4e16942cd8269082e17a42f682a912be23240a582150f7a0b3672b850f1cb10aa6004868b0d12268446c89a7029208540478251022a0ccc3098923017626440518d4a825f09fc00480770a9a07442df80f3038616f432982bb0b4e04bc13484170bd217b4166868b0d12268415489a6859b002403b854d05be16fc07981c30b7a194c15d85a712be258c34389690553416419a81151f72094430980b6825f09fc0e882f5001a05d403b854d05be16fc56f80f3038616f432982bb00de166c29a81b5018e09ac1a3819f033a043c1ba82a908020b340f6812f0e6a3f4c0b8412f87521a2c443812f11e10ea6006800912be21f4473897707510aa617a800d036a00240b8874d08461cdc01881ed06ba21f4473812f89ce0aa40974423801a00243a6873706ba21f4273812c86eb166c2df80f3038616f432982bb04d60d1c32b427f83a20bd429a827e859b00241ba41d180ee15340ba80f300de244416681d0866f1fbc19f42cd81e601dc2a685bf21b21a8417c8fac83a3074416f890083a3242c44b81c782a2074203bc17501e601bc0e185a70b7a00241c4855f012a18440e38077120a244444b8901059a01cc42784230bd6243412883368847108c7858f4505a23972211c51f11262062166c06f01e601dc4888175112e0bdc0e389010012025429a86750d0a09fe19f8519106901de0e385bd00de03cc308800902ea02540e1855f071201dc45c898b12ce01e469282770a3e19d213bc74f1a3508561f78d0080ef071c2de806f01e618440048175012a096c29a82f504fe229c4ac821504ee1adc6928f45106e01dc0d382f50dc6043474c8f0b03f60b34188c9c903aa09bc2d74277842a071c13f8175114e03cc004806f012a16f430885a70bda261c13b81c510ba0944318427792b234a46858d1905a20fba10ac1c704fe25640ba88a70a6a03cc004806f012a16f4308827705ea1a1419f882b106a1dcc3f2821502e20c160ff8b3302190856182814911a2416404c8d25038a2174055891d04560c4410a427f8b7a01bc0798611001205d404a81c30abe0e242f8827f0a3e216a13fc5f104b6070c0798175001201bc04a85bd0c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a0bac87910ee21c40068009072a106443f408980f61a040068009057e0aec15a82c106a20d240ba8423072a104c044887f10f221dc438841984fe094c4f4427f8936106421440898d0201ec0ba806f0b7e003415d82b505820d441ac834904fe0824103808720ca01b404584af05b20224323831513ad02262f4806f0b7e16f432d860908e60efc08d809903be15ec0448417113e22c434f8890895f01bc2df85bd0d721824239811b035e127636a86a084ff0d441a482d704fd110e16c84431256238c497803d192610a408681d904f6337a214c1b50851110e22188e511d2239c1298419198e33241ce8cca883310641d083a51e91126e64a8e9f07423a8a221c1b50886240449f8957036e00f464a848f994209ec6484443836a110c116803d04a6240c0db8a72888706d464981b711fe094c214cca503b2332a13fc68100f605d4211806f057e0aec15a8351207a09fc451889b112a227444f8897007a094c0db8c9484ff1a0403d817508460afc15d82b5058209fa211c06f08e20f04174c4c1023509fe209827f05d2238c497803d18e1104e2de8c2085d3003417482651f4602ac0948423036e239447384131179108e47f8901117e104e1298111029237c2174c1b505d206dc47f890112060704129803d19490ba647288e704a6372a132c8e1036e23ea0bac07b0cfe1a0415a82c106b205d423681e501cd098e13c827b1b5108b6472803d12810796037811b001a15ec2bc812909b60e5460e8fdc82eb19fc34082b5058205d41ca81e50af613520f2c395001a11620bac07b0d0201bc2df800d0b7a002415d82b505820d441ac834908e2046c07380e507820f0c036809907160dbc1c4856f0af615e432386a105b23f7481e85e9011207940ba888710de1a7c43e41e5926e231434f892c82eb0bc40ba87cf03ca1adc41988350f921f9455c88a7115611341f841e58b1e1514214898082eb0bc48338fd30d6e2ae42a288a68113254444689a511b6259c45c853d063204441748149214501ee33f8681057e0ad4160807b0c8e022207dc06f00da081c0bf887300f221b2061c0af1f4502260378055009e11c408d80890772030c07ac5770af21882061c4710b7a0d441ac8fa3015e0344399820713d615e43088fdc811300341d7849f091d01ee34082c1057e013c018867f0b7e00342de82bb056a0a641a883590692196c084808900f603447d180c301f603d20b8c871038221d207dc06d001a00240b28543012a082435c82d902ea0bbc0b880fb0e9a21e443e8789161905d643b87a5125903d607a892b122a238c0e0810c81eb013c01881b501ea239443888e1112a06a42738317010e04cc46f873517060bb41158787068a098c5c6827b174103d60da80f510f221b443a81c1010e21cc0db8db081eb06d40d484e702661cd45c1878701ea0bb40ba81e50382371412f8db081eb06d413281b702ea08b407a81e591fe021c44e417591f6021c44c40f583820c5c6a840c380da0034084804f006206d44a4893511de22144c18921035208b40e08317018622b40438909036e0bb45e281e481870bbc2a38171171a3f4c07a407b85820afc02a804f08e21a042de82b5057619fc044838907720e2c006810900de046c18a85bf0cb600c414c835106b20d24394820702fe420c2218423015615bc2bc84cf05ae1aa40ba80c300f624d448488ef15862662061c8971136225456188b080f700c42a1855700f621dc40b84e7018501ee2ab8055072e013c05e8031001a0024209849d00f614cc47f88c110e604446d244138a8621c447388bd11e2139c0ab80c280f712740db87f11b3e36ec6da807b1b5505d62de838909361b244a5890b126e26144af88b1046606dc03c8590811300340378055009e11c408d831506b2022439484af00de0ee43998412811316fc2de865b00de01540278471023600c414c8351069201b4045808901a23e8c28381750bf61ae416c853511de21c447188df112a0bb407d45358aaa127444c889d112e226c45a886d0a6a227a24ec5430aae03ec24e455785d20bcc1778aaa8aab24844a489351212266c442895d0a6b08c40db86e703520982283c00d062a0154257c3af091d127643b8873036e1fea24dc8ef10e22a8c44a448f8af6116609484da88470da42bd863f1dda02ea1b2c1b505620d920e3c24f036a071a1d4c1b50cdd0a9e1538676872703f413543758c4a186a1b2c32f05210d7625c819c869b1754086434180de0e5419bc5770862046a18ac5bf001a15bc243431188b2151406586b520ce1c8a182c00d0012257c0a588ca82eb01bc23483b902ea104217dc1b503e109fe0da8db11b6e31b46de83a503b623a20c3c8f311ea1784474417585b60d9208ec5bf0b7a27cc10483090ca901be03785550b7a154c0c381750c2200242ab80950e36047413f8e931d320f9c18290b884ff01bc2a9818702ea00242ab8095023a342a0c3c06f0aaa152c08e85bf0d4e061c13f82fb062214547468b2f12bd0c46037849d00121c6c08e8db885f701bc2a58187093a16fc2aa86a7023a370213fc06f030e127408e8daa83f70b2419a84cb033905d603785550a9605d20c3c00900de1c6c2aa854b023a16fc353818712be0bec74682d11c6d01be2df800d00de153c24380090ab20f742de83890aba047435d827f03f6) (ReplayFast.packedGroup 6 0x226005807b0cfe1a04037800d05760ad4160829906a20d641a480cd0266112c2cf846708c611940448175024a077409482eb04c2042425184d50776067a175c17510aa25044a6823909d6179464f81b711fe0a0e39d806d040d049613f81b5021e099426e8941129a0e2c2f2812484cb09f413c8cb283bb06d46448c8103b2320a0bfc1e31c110336037892b10ee03ec233846308ca05d449780cd127104ce03780fb8aee046a066c5e50a650226005846108ce112c16080fb1101002e03d867f0b7e16f415f82bb056a0b0414c8349001615842c185850112033447188ed0ad2158c47c88f10dba0a0c34a868511ce196c47b82e506761acc0878a7f10610336340806f0016158408d858b0b12160c33f85bf0b7a0aec15a82990692033449589330ad2158c49e89370dba0a0c34a8685125a196c49d830f05d6120435984d5106e0e544e484710472214a066c34905320b0415a82bb057e19fc03d800b01121a04037856102360d440bf81330ad20332099c27f128a094c16b895a819b01ec15a82bf0cfe002c340806f0ac2046c1a4829905820aec044817f04fe161c2c2800906a20d642b183eb08e211a40ee83db04721cec099806d0e72081c38380cd0132108404f8fa304ca326a1f5c00b0ac60ad415f867f0d0201bc2b0811b06920a6416082bb00f602240bf839507d6106413043eb8b7e16f44a589530dba135434a82d98902196a0bfc1b5007a00dc046817f0ad2158c0ee8471045a25fc4b982530506255a0eec85510d6218c129828310ad05fe4b7847110bd023653981d703c63b62044c58b0b12160c2b0800d036a002443c887710e2220c2b48563111e221c36e82830d2a1a1443e888d04a60c3c172827f0d6629cc41b81dd1391002e03d867f0d02003415f82bb056a0b041a883590112002c43c8871108e220c22980fb110205fc4398209040e02342068409020a0f0c13081e5807621fa0bfc2c100160224441884708a603ec44082bf10e20aec43b82b510f201ec33f86810b7e16f40da81b702fe196c7f7839510fe00ec247849a82ff0afc160800b10e20aec43b81b70112220c423845301f6220415a887900f619fc340800d06a2191c084817f03ca0986283827e83cb01bc01d887f08d2046c18a81e4847736c40ed8dbc82ff01bc0bf886d00e233b207dc2c1108e0afc43882bb10ee0ad443c807b001a002414c835106b20d241f0823b0c8e042407d826110e6024c0db8cec84c300340da80090412070c2f486b911120b6443e8253061e0b9413f83eb03c629ca11dc847047206ac14c835106b2223437182f10a8a08ec4398209040e17a403686b7106620dc38389c901960c5c04c8fa310e908ee1f085bd001207e40db80750be2024c3088d108017022403d867f0d0206d415f82bb056a0b0414c835106b2098411d88e511c623b442684530016081c46f82ed046a1134475807509ce191c47b84230be2345c696827b1a7d139e037800d021223bc0bf84e70a7e22545a98808889b01bc234811b07860df447782db0af615e427388f1117a23e429b87ec80170afc11d88ed0112213422982b504c201ec33f86810b7e00342de82c1089a002c475444d80da0afc42682bb11c60ad447281a900f61a04004829906a20d641a483e10126082421186470d72070c47782d911e6139c29f88e70dce08f42af44238bd20f842de86090b1e23da11dc42304c2022403d867f0d0216f400482bb056a0b0414c835106b20d2401b885510a6217c2ab806d0aba2174049844d041217a411d864710d218242c7c2f10a8a11bc35b83c310660dbc3e483f08477214c0d485bf0b7a196c43086b90386139c29f82d910ca215c373823b0abf0c3c58a455d8b7e00342de800b88d20f0c1be800b03c9155e42981b5040e213c0db8a7304a60b5c42b442384c2022403d8681001a16f400482bb05820d441ac8423021212c432383c308d211bc304820901261e322aac94b126e094c4af453583b2326a211c07b0cfe0afc15a842311ca141c6394423884631ec0ec8c6c8a0f14d4211c1b518dd0986044807b0cfe16f415f82b5072a098481384b10aaa25044748175084614cc28381d9192915562aa803d007221322aac3950846141c66685d11991141e283853511ca076463d45078baa3262211c395036a32cc2e88ca884c30e54044807b0cfe06d415f82b504c2108c28388e5109a00e4299853d0a6a31ba29eccc7073a332229ac27b18f914ce0da874a8a170764653839d1951141e0da8175085231ec257c1d918dd10a664c8803192d108e03d82bf05760ad44a088e9125e05d481d895704a609fe2148c9484c306a4044807b0cfe1a0400682bf05760ad4160829906a20d2408486470832108c0ba827f128224bc4bd88590dc608e413082d712ad09861308253085109fe0ba806f001a041408483950b7e13ac13f82d702fa01b40ef86a7095e215c4ad845320b912be086844319260764647444385a23312211c8e511c623a447b884d09d60bc401c81330e6a1e1c58682d711cd1066006810909460e542cf84d482eb00dc01e8858811301ec33f8681001a0afc15d82b505820d441ac83490112042408284a30962191c66d839502ea10642cf847308da0e542de86090412110c2df89c500120f6c037852a8833336c2df80e7010e0b5c22186a70a16)) (q (ReplayFast.packedGroup 6 0x24e2194c43502350c161f68276857f0c140a8814911b10aee37386e51351053e0da87eb029e078c0eb8ee4829f06d42148cd481fb18d435c87b30b8a194c15d87f1060203f40a7824b022a124c194864f09c615c423285c300de0afa271c7f1029e17143d983010c6a1ae432982bb049604542498329091e1882227c5c3040e23ac47688ef11d223e4036844e89271ae431a8d96891f0ccc19286a28853142c21444558aea27b21dcc6a70ae61a8a0a7c6b90b8a1ecc31a86531cf61ae42e286090f661fc418086350ca619f41dc814f0f6618d42e286b90ca60aec3f883b906020454369856f0c9d08ee247854704750ee63f8823f0ab903f63d986350b8a1ae432982bb06d60da41b3836d077203f435386a30ae614ac2d28a2c87730ee4234877881fb18d435c87b30b8a194c15d87f106da0da41b5830101fa0c9c08a824b0c12153427984f881fb18d435c87b30b8a194c3f880fd0576432207ec6350d721ecc2e286530fe20db41b483010bd21a1416b8fe706960ca4103864f00da03f420486ae81fb0db4007836909c6069427990d5025203f43fd8493133e26d44c686e10ada1152249c417115e124c45444e391ae237446988cf0927138c1b884928a9b193c2a68fe88d5f13cc414864f09f319a43ae43b989f20ee22a0c7eb0a1632ba249c54109262b94357482b8a9a15c480647f18d5a171435c860b08d618d432987b305761fc4415854d1066046c2b986a305f209aa419c5c50d7218d4418c4f30ca520ae15d864f217a0ca417c80c7022920a62a6856f02351fc641486ad0b8a1ae4305846b0c6a194c3f8854d057d1fc63d982690b8a1ae430586350ca60aec32790bd06521fc2414c56f0daa193a0ecc4af19aa076465345278a4e0f622e3c3fb0b8e2e4427b83888fdf167c3f7481d80ca03442614817836a0da40788010902b11ec6b8480983660e22402c13500a1180e05a8a29016d10be2e28602876f001c2e4842e82830edc57f814101c607a402a4803802a2b521bdc7151f5e01f41bd81652175151e0eb81e31b8d151629683d88a8715142a385410a86290a2a3c545147e152458345458a7e15142a38a4a8ffb02ac62347fb914a105c4be47ed8ab21fb23f8c62d02291fbe21e8fdc8fdb17ec20841b7836e1faa127c24f03dd1b7e0058b60889f113c37085690dbd1fae2578429074a0e7c75844af992e3ab40ed8e82891f31ec2578c6c88ab115429f848e8f93138c27589e48dbf14fc27187eb0f921b7a3f2c46b02351f862ea810d0b851f3e1f9811a8f8f32e41b78c93021a06d465f81f1077a07643dec39d11d11ece31a85c51f491e960148c628f431b0c32990950cb9193e31a864e8f3b077c1ec478988562c123a5c2f9116605a43a54787890e1dce260849902351a6634c84c70ee3330c2e58cbe8e9f0f8c4e783cc8e9b12ec08d474ba12e045234cc70719710b6631b869905b11d2600385b90982121c25a82e50a360eac08d473988c611c405a47358b9e32fa021c9af17e6010c5ff84c7145d0e461cf802507211c4e09a81288087010c4ef40458b7a04f400840438e922fb40d481a50e722e9c02283af168a008402187130e5e045a022c74917da07cc5c74043835206ac1cb8735008a000402147358e6a2f1a3a4ca25174e26bc39c8bf28cdf119c337473989a628ba39ac1e318091ca625a811a8e47007400b8c928e3f1f6c410432f8ade14ba110c221156a0cbc804470998d23174632850918bd1c1e2e68cbe8d830dac83b46278c7a189a35bcf470b963d0235ac5130a2a3caa359c5d11e7115862d6901087a709f408c4345847e0824832820685db15d482742e587060f4c1ca42d585ca094c282879105a908ce11982ed06890126024856086ff019c1bf469f8ae2118408d46898aee168a341c34706a6089a340c5cd1c9119fe31a868109522cea337c0af0f4107d61208227069207d231fc6d11fb23f7431790068c53156c08346038c1a1844361855e851341d41448331025117f602a804f08e20ee22f6c61f09ce186a2d7c3ed03fe418a2c8d05f020d163e4f88106827704ec243458b89ea041a2c4c0d70169161e2e484b28b0b149c243458380b6004c37b4561848641ca226c3350899157e12782b102291576368861c86271b8c189904683cf18a401d85e503cd155e15e81ec8a6f01940cf4507863215ac0cb42c180720a7c275813084c7098c1608da089cf0ccc36e44e58c12430c306449b86961b7224ac5b9090d103621c8b050647126424a82e8859f0c8c16740f7a12203dc206448f89c60dc480a42a789ca0a9a226c5810339108e2a9842188d2046a20cc66916c1103622f871e87d73a4479281ff1a390eee17c832502290cee56e8fdc85d72c3c2e390cd030a2e420f2c0170036312a0bac17503ca211a160c27d203d09960da826504fd0afe279811a85030a045cc8c8a850306d41328281199905c60b88878856b013c2388054850721e4116803708e22152130c94d20d22152044c5790c3501ee239861a801701bc15f82c10d02002c044887100f603ec099c46708c62134092c03911d101ee15f82c1011221c4005868100de15dc08d844b08ce01ec23184eb11d101ee04482bf109a0b04438800b00f60a641a8835908ca1184479823d0506033647588f3109a16f4004809311be183403a85ef18ad) (ReplayFast.packedGroup 6 0x11ac1ed41e780de13cc08d8615067d068e3f586691cf502de038800d020a02dc07e8cf11bae07fc6d940b78af601bc277811b016e0034082807103f2062c2df85bd019e1fac005864716c219a435186a105b2068c3aa40b7801a04140c5857b00de16fc2de8009016e13bc08d846508d60f6c56d875503ce195435e902f05ce1aa20f3c0090af601bc277811b08d611941ed87550b7e191c35386a110b63f8205bc00d020a01c40fc857b00de16fc2de865919e213cc3f2807880e315ec038820b016e0d2c125819f10b2079c14dc4ef01f9079e037811b08c21832038c07103160144093857b00de003447f8903109e1e4414f84eb08ba033c0f382fb11be08e463885910e7613bc03c811b08d6192c3f541e7801a041463840cf80de16f435c80fd0d5a182c27787e4816f16fc10580b7040e07441a886bf0d4610644244071831601440d48127036a1a1443c887f108e21b40388873041617a405b887705360bbc067820703a20d4435f887b03da223418788710dc60ce411c9042819f08a4123823f049621c40b881e7111102de105857b00de0024180902f040e0d2c11f80c70496067c07e90bd0c1a02dc254869e80e321fc423845d10da01440d4807105f621c40ba829d1672033a139c27904f62c72067c1b505e608d403880cf189a09cc6284867929e179c4a042c1836a01440f888e511d221c4426818711e600e45138caf1996202c13c8b8305811fae0da805103e2082c2b188e910e2237c4268187112a00e40388c548ac701440ba82d38a6a32fa0c5c8850ac6062c2bd806f09e2046c237888f05762204435811f0012063c23483db08960e5c09385bf0b7a1a14449902f0d4e1aa482c8099016e1394861807902a2196468f87eb0fe2127c44d889d10ce09dc4a182d31261224e00681050af601bc278811b08d211bc0c785bd00120d1c0cf80b709ca082c44148858ac6062c435811f00de16fc442817d20ae2c8a442c06f001a417a2b1c18b110221ac08f800900de063c2bd84f1023611a41ed846f001a16f444286950c12158c3aa905e8ac7082c0068079020a33c20c5c88110d6047c004806f031e15ec278811b08d20f6c23785bf001a16f40488093060e224c304818b051640bc08487550d51062e2bd806f09e2046c234889308de16f430485e900da223c15d886b023e06a4225818f066a1a540cf80991132219c0c589a91112264c2b1898690cf06a4433884710be21742b1c4ed0ac605ba44ec89b0316217c1e3885c9137264c1e389869133218c0c589a0912f03e430f4893801215ec03784f1023611a40498091060e11bc0c78209047e187a447c00b09e20844442c57b00de13c408d846f031e186a440c57b00de13c408d846908de18342bd806f09e2046c234818f00122204049850513e621640cf4881841615ec03784f1023611a4004818f07b621ac08f846f0c360cd44408179110701e4678488180de00342c888690eaa403a437c651020d01d6105887310e22204423807504ee0712435c57b00de063c004860317851056004846d011e1052219c433072921a600682d705fa0be408248618b7e16f413586bd0ca506a60d581a9108d216e30a80b690b30024124823f016d2156004821d1f85214e0da8b20824b05d4426812510e121262df85bd0d72195241bc0ad21a10b5616a88ea8a0b0d1c51040798a0a01e4482483580de16fc0be86bd05fa1a8a306c5bd1bd904ce23180510b7a18340048093036a07c406681750266327c62a82f519b90336231846700a603344384833836a0cb482647fb865a0ea229ac535135217944bc45358bc6179c4ba4133836a336429a8caa819b118409980cc89bf00dc26f42d591e617bc46f40798a0a01e444b4151921a23fc44b8901109e23f448586e7047a0c3c0d3815105a91fae2de860d0012023c15485050fd51fc64c289a10bde34923f5cd1f1a32348428885548a0b1fac03885048fd7212403a88a689c716f41c4885d10b2138c43047b3995e175466b45418b7a0f8430481b5070a014c2a08975128225ec48d85eb03823be465881e31d1115062de83e10c1206d40a787b30fd62194492894d007607042a047eb8bca17ac7c7839f19b91ece0da89ab10d2254449485e500760704657450580f22172249c4930a0907160da8d171a22075c62b4079838a01e44274791909e00e44394047836a093402381ec8cf706d415e805103e1141648685eb12210b9e30a80b720b10306060867a85a70b4c2f7895908d2255a169c2e7047a06ac18782530a0a1e4416947798bce3bea2a4c1b508ce090c30f427384e643820b7c16f0a722bd219fc435001202dc239861e81b310d4004821d01b202da0b6c33f0a9205b22c4c1b5001209040f68589044d1b9637288c3013e212a372c0a3013a2142259c00b096518be239846f00a512ce0da824e81bf1b5c08a862f01be187c231805287e7002405984670175068e2d6806f001212cc0d183f307b51b562de846108ca1822121c243044d1b4e36a811a83bb06d457b417f836a077436981d702fd1b4e0da81dd1bea076c6fe46af836a08ea33ec1b50cfa076c0f18d528cfb06d46ae81d71ac917c62df85bd06062914135454d80c23c122a3c3250d060b5a285c279021913e60e1861c89c70dc40a744938bde17c44d541b7836a23cc4ba890d036e))) (q (q (ReplayFast.packedGroup 6 0x3400584f316c2077408d84d1025a08dc32386490215039608d80898aee0222045c1b503e2036404880e50cde037c06a808b0b7a0e14043806f001a04cc47488eb02e22d9c2bc811b09de13cc27a810711de038c1b88de282e30364048808701ca04cc44a81a70cde037c06a808b049217042df85bd038618c430a85e9040a1a840ef844e8267024433780df01b20354043806f0b7e00340da81710386185409686a10236077c099417181b2024406a808700de00340da8b670af2046c277813389ea041c11d40e58122039406c8091010e022c038806f001a06d400483f3017615dc08d84ef09ea041c17d823b001a041c2de838511de23a447583711bc631d41d084451bb9039612483bf01ca119c30f4091812213c427a805109e60bec0928cbf01c602442de84f309de16fc0e1865281c714d40c340df8b7e06d407c848f0dae032e0e1861a8193246c49385e711c1024606481c300e201bc0da80090122091c0f783490cf6063c06f40918196032418481c301b201c403785bf001a06d400480e3020603e430f861d0aba063c34a816b00a60d04230875d0122121c81e864701fe14d40928b5719bd040e05a84470651038e06486b90a09032e064830903860364036884d019608fc35c8208819723cc22f823d00e222f434288e10136032c39088391616038c34b869511ce23c42b381570f4d038e2ca88f8819303640378009025a046c064846b13fa0244183862b04110326037812d0236036403881b50012038c28280c908c2037e05a8896819301c400480d9025a038c0488307041208fc059824706b208a4282806f023601b400681b50d0a187c30e855d031e10c406f829116c213742f88129028e03fc08184e301921504468809b1239040e45e884d11c223dc47588f311c6026c17885eb0621038e2de84a50c110366038806f0b7e06d4004820b01b217fc303812d0206038c08d86d5016a187c24780f88207038c08140c98a6a0322096c5bf0ade1272081c20b01b2181c03785bf049211b40e883b90235038e14d820a81b3082c06c81c3049607442df86a30d4e0024071861307b5038e3aa80fc81c31b9446a885f0136247a06cc60d04150336464885701362462064c67d18d502562d681350762135a038c095019201c43fe8a56812b0324066845500e215ec03785bf0012119c08d80d917861ff40cf9059033612e41a386a3207a20ac27c809481b3046c27a80e301c2093416e40d3836a090a066c0c90af616fc0cf9059064e1aa2064c0710af616f400480ad015603242d684f10b460334081869507be034c3f6861e81a701c40568009019a040c34a83df019213d427880d90b6615ec2de85ad0b4613bc0da81f101a623a447688ef11d623c41b883c71e25034e06484f509e203642d98071019a034c357833509ea13bc0068107021205cc1338114823b05c40864103819213bc2df84f30b7a194a073c06f02f9036606c8071015a032427884f50156187c0ee82a481b301c4064857b0b7a16b403784f509e613bc2df835901ce1f9c16e40cd80e202b40558620819301c4055857b00de0cfc08d40718af601bc03884f50236047c0048bc3086a180a047c66909b901c62bd806f0b7e01c40478303019a032400584f30c92046c3fb86a3066a416406c8114819b0c0c0378103207903260c581b500a207c40928071024e16fc00480c906960cd433980fd106a1414049900705a623940c385328193062c0da8051011e07c40388303024e15ec03785bf001203343fb817d033a067c35186a900da043c04c811d023613841ae80c90ac604cc0e18fdd1056024a064c12510e223a4426812d08ba1c94064411d8b7a409c0da805103e204940d1811d0ac623a43e48174823b002423581c3012503360c581b500a207c40928699031615ec08e83410199068e0da81f104fe332c47481871fbe14f208ec18b036a01440f88125023a32d42708071011e0c0c0c58051024e15ec0d18115197e079c3098855033d079e29a8175836a07c443888e511ea061c1568174834706d402881f109c216b42de8359053219fc31886af10e2239447a818702eb09cc657411d831601c40478303024e01bc2f4817d0af60024036819d033e12fc04c811d0c26216a099c009038617ec049411d80a20b040ba85350a660982066c6d109a902de02881b508ea07c406685350265023e038808f061615ec2df800d00120a2c05b83c9021215f408e83350d521d541fb86b90a0a024a08ec57b011e0034038828b021215f40c5819f086613bc09385bf0946191c3c984d4811f01c42df85bd011e13bc32a800b016e084435140b780de0c9c434903e811f16fc18640718af616fc00685bd001201c404880b7020a023c32d806f0b7e16f4277811b080e287432a848100160844350408f816e0024038808f012201b40c581270af6070c1848607041208a4123823f023a15f4230861e823b00340828051036a08ec43888e511e623a442687c9053e116c54d40b7801201c40478091001a02dc3248607023a21bc06340b78af601bc2df85bd0fee1a8c3539059016e046c0ef8830816f1024230885913e501c605b818b00e207e42bd800d019e068c32486510fd6041c06390071105068e2bd807103f2033c05b87f7031616fc2de80090d461a9c82c81a303ce194c0ef875508ca) (ReplayFast.packedGroup 6 0x2403888fb124e21d448d82ad00f22474208841b07a201b4046826b0c02214422e82351535023648d887500de0adc16e88e1019200f465f4079807613bc03889210a7e13c448d837109ea21d42798927055a00d4018803d05f62382038c5bf007613cc2de84ef09ea19642788071056e069a038c03b011601e43b1822b012600ec25d81b5097a0a5427a859d00de0b7427984f109c201c408e808d01c623a447a88f3055a116c060408d836a0a54169803d045a02344664093807612ec0da84bd052a022c27984f109ea167403782dd019e16b43188251024a043465f828110ce239203cc03b09e601d4045859d019e13d42d68071001a002403c863104a202cc2b0835f012604b422c409386b20d2c01d81b5031a024625f829080f300ec27985bd0b7e13bc32c865309ea01c400681b50c3a157436b8695058e136c09482af052101d601d808b0b3a033c27a807100de01d403c80990122024c16e83bf0c3d024e0488071011600ec2ce80cf09e616f42df84ef0cb2194c35e8075056e09347f58114812300ec038808b0b3a033c27985bd0b7e13bc32986bd00ea01e404c84f1072a3e8c2d4812d021a1754138407980e2022c01d859d019e13cc2de85bf09de196403a84f10b5a13d4037807905ba0adc0ee4079836a00240f8807901763ee40718395021a17547914079836a07c41df80e31ae501d627884f5036a002405a805103e2049403a80e118c501d60da84f109e607c42d680539f72010e0718cbe8077022c03885bd00120544021803b00a601d41ed86ad00f211cc317846f01260e541c280d507d6024406b88191a3e071420f88ec81af2604468809d10b902461f5809103fe292206ac8bf120e0274427409180120f6c1f582771a3e107c4c0407980a6010c04c806f0236024407a81b503f101d6029803b00de11ac414811b0af205e2029c06f01ca00ec021809902a2022c03881b50012167c0cd8fd90c361a0c36b854901ae11a40498053056a0ec426e80e7026a220a029c0d708d206d401d859f1fb2010c04c807103363e8c30d86d705221a0c2df800d0b7a28e406f807509b20564094805300ea00ec2cf8fd901ae11a406f8c430086026430d86d70a9206d4038819b0d06022c06780790012024c1ed806f0a560b5c69280d5028e22fc04e8906828f0aa413b82bf114d035642e80d5109d01d601d859f1fb2035c23480df1886022c00480430132186c36b854901260f6c0da807103363e8c1488683019e05442648fe500ea039c03c8c4f1a4a0b540bf80370506044442540df877a2ef484640d7836a00ec2cf8fd900860264038819b1f46186c36b82910a921a0c04580cf02a216fc00685bd00120e54099847509aa137436f835f082604a420a814700a70e4c07f865880770544045806f031e15dc08d80cf0b7a11841c2846508ce014c0048093086210b406b88df1206213c4868905029e00ec2f2830519b9035e2de8009012617042df87e107d5010e045806f0012010c2bb811b019e119c2308093085a10d40e840d58bde2192021c06f00860354235811b0af205c404840d580860544038806f001202247ec811b08d211b41ca81030dbe038c6c485d11b35010e0a8808b00e201bc2de800907b61ab40f388550206037c0448fd90c36046c065844b0866035c06a838509aa010c36f82050d2a06dc48288d1130a25640ab82a8840b16fc2de89550d4d06de04580710b7e003421286a7090e0d8c0058651057606dc10485ef0409082645f89071206242c48781a50ad613a40b740438b7a0e1404586ad00120f6c03886970d3a0d8c0218493040b206467840438b7a0e142df890511d626044c388d10b5626144c583eb00861b9c4ec856b029e14ec405839b0fe5037e004807103ce02ec112806f020611cc08d809101be0b5a0f3c06f036a079c08d8091011203d40fcc3250c49079e04586ad00120f6c0fc861b0c3e1b5c06981e683f300241ed847303cf024c0e8cd551ade35d417a8ce68337187c23980e082eb07fc6ba415180e201bc0da800902a205d42bb811b00f6119430e82411f4607ba0bac15100e201bc0ba811b0ade05e63278fdc82eb186c310806f036a002403d817482a301c4037800d036a00242bc86d70da20d9408d81510482186411385890e7210cc15e812909b905460378579023606d40a8861f08de11cc33d824e82a301c403785790236022c36883650dae00340da80090c26119c230843101261d7426e812902a2155c09a888300de05e20a8c08b0012024c037835302fa0d4c006807106ca04a40458579019e06d434282d7033601e41a982bd0012024c2df85bd04d62d8432c848102a2085415f87f11122055c44f41a783ba0bea0d1c05105f501ee21a807b020505c62bb8170833704d40f8418b89de162a0c3c2b103dd05d67d1824e811b06d40bf826502220234445887f04fa09e43bc417181be188419282d68267014c31780d70a9104b62df879281bf04b417f8090816f119c2308465016d03760da8341097612f414a40d98ada065a065c4f108e2046a048c5bf0ade38c2045c06f0122022c0c784f108e2046c2bc80cb0259034646389450146245a045c0d90122021c124808b01ba04cc06881dd00aa0d4415b88490411034606c809101160374068806f09ea046c2bb812d01be070c30f413380de)) (q (ReplayFast.packedGroup 6 0x32606481b7058d0326290851b0e5102960648175014a0fec78a40a5819205d4039843907b215bc2a2854b014a3c520bac07308720e5427884c7098204041ec851b02ee046a080c3ff07ea046a049c439072a1304240809307b1032608080c9081a10e41ca834f0e9205c41c440c980e610e40ba83db07b2019c290851b072a13c426380c902ef11bc2f6414f829e3f720bac439072a13040db82db01260b1a080c43902020e5478a8171836615e43f7414f89ce1b7430f834b200d040678a843907b201cc2b785c90b6d03d667480191b3d01ce0db807308720e540b88b511b1d032608d841b0ade0f6204ac5cb1e2d02062e58f7480e710e407a873307b60e541ec851f0a4a13c408d846f0c361b5c30f80950a4e16c426c8c470d2a0a6c113835900ce1a0c5028291025204042a184390e660f6c1ca83d90a3e1494278811b08de186c36b861f044e0d642d882910452019c3418a05076207d434a80810c1e0dac01d869b0b861a7462385271cf60eac065839709fe015c12d86850192000414181bb02ea06f40bb873d029e01cc1ab80e7156d05de0f78d0882eb1d943ed817508fe34820bac7650f5606ec307873d029e01cc0ba8176829f272c4df89c7139a0a840a74283820e00a400f8283189a32442d78cb08377284450789ef142e281c14e814e8193032478a87d9037600640098c968377343400a8c52819303243ec8b2b000a1d7c1518d230376343a151c3ed1a090a6e10d89bb04d20452040c08101f103d601d86c101e906ee51d81ba8533007400b8c9c83f707ec7a6427783ae12ba117c5cf19a9080677181cb8b9e3dd207ac1cb01ea025421c820113e218a42c841cb81ea10e41ca84cf097a11a40d983c282ef3c647478d1b1ad6296465b4041803e01020bac0c906ed041e67381751aa903d604a843906aa0e5417084f108d20ebc10080cf01ea046c1ff855b0c7e041c09a84d881eb166c11780f50af2164420d862d0bf61a9415c83ba812b10e404a834706a60d4413b8109021613d417e830b02ee072c1ca82e108d21b4c352428b872a133c21041cb887213d439983d90a4a0e5408d846f076216c430f861b1fca1d9c113869b0396073a13bc439091213bc1bf8395069e0e5c02b82010a4e0f643ce84ff07560ec4399828a84030e541be8276812b080421c8395012a1e241be879c812b080421c84ef06fe0d3c02b8395072e1e34244873304ee149c1ec879d09fe0254145c28301920de43d687a91f92205423d8e5908f62ebc65e42839e2a346c6b58cb700262f3a13bc39508d20b8404985530af2193c20d42018872042408584f506fe05f4502855b07b1072e34a81cb08321972098c2ad0261072e100822304ee072c2a5848105da04a427781370b0d0806111857304ee072c0da85c304020db41769001025109fe08581770a5509de1338271814e3eca133c3330af21b72132c71b09ee046a130c5cf1a2907be0148ce4815304d44028055049a02a40f78349033d094601d8ff6849f01a41b8872a849714445ef4249814e16e400e82478dea1bfc3d182438f5a40d2120c57b0cad08fe27a8828832715ac0c9423d8b8a196c30884890c9908d632181cc8467173c6fa422d9d7e172c7604215831a2282104c43d023508167b385cb1ed107e61d78a9483cb005400c8c5083c30af483741d183a23d9428a8f5683a314442898f5e814f172405341c5875e2a920d3c40b070504f65cd8e5a814f029c07581e4814f07440fc81e5014e173c0d3813d1dbe001c1a78ee1038a078410280e91c0a391c01381830a220f4c773820907d21d82104c2c305a2079c77441c5834e029c10441a783f208f410a81a7045a10e40f08205046a01840538f15004e394c0c1851107a63c6c11981c5154e1d12119c2c305a2079c78e422d883a069e119823d03f207841028215034e08d40308027014e08fc3eb87411ca6060c28883d30f62058c78d822d1e3908fe05388211ca508f610a80a71c26134c11bc5cb1e3508d60538f128467029c78a4211800a1bec3af876c83c3029c09e8f1103c2029c108422d8586079a10ac0a7027a3c42108c7d51d8908262e78ee2840b029c6b541fb8b9e3b520fcc0a71e01079e2dc880c83cb029c6e641e18b9e07460538f16838b144439f41b7800e0d3a0d3c395000e0f7c16d83da82ff173c78b41798b1e042a0b8c03b06d205b631a8ff282470cb4091415986a20d4c5a78a3882ab21042c64151875e310c3448394829f069418940c5853e03120a3c01f058902de23180b6812b167c04a41418b5a0502096c2a30465047600b89dc81cf0bdc0b640e58b8a1e82070c58103f5037e29281e081b30dac3e240d781d22ec203fc00700fd035619080d8808b16ec02240cf8c7a1612064c01d03c9031e0078670818700741bc40c185620b3a049c4f70845023680483310331022e0038223017501e62e6815480eb0f9c02e850f1f7501c62b885dc80a70cc41958128807706d42de85bf00de00ec2ce84ef09e613d4278865900ea01c402980c7163e218430b8227056e030c071844505ba04943d9405380e201d401d84f30b7a022c2ce80cf09e216b427a867f03ba19bc17d812505f6014a01ec031007200f433782fb109901c603a85bf007613cc2de84ef0ca61af432c808b0b3a033c27885ad0b4613d4270806f001a) (ReplayFast.packedGroup 6 0xec04e852f132206b4037803b013a14bc04f899100920b2c2df800d090e398401d800d00121a343458997132a2c4432885d904a624ca04fc991009203440ab819911a9027600483df07b6034411f800907be0f6c068803b00de167c2d6846b08d214b430f8fa305da186c27383330b1204cc2658fe48093034401d82df0012256c02483db07be027404f8918814701bc27a811a813f002411f84f503be0fdc236820b10ae240404f8106813b002402483df07b600ec16f895b01a206d434183451202027430d846b047d0276006800900760b7c17688cb0ae60ccc06984f510ae0d6c080809d020d01260d1800d001200ec16f82271196256c068806f09ea01242bc811b01ee2464051806f09ea046c2de81b50c3e071c235846f11ce18bc33e8385072a255c2148c6a81ef15e400680091196256c01d8fa30c2a139c19989630cd2034c2c4896501ee215a024c0d109ea00ec16f895f12b600340048227119615ac4b4862106423e8c0a7861b127e052c421875b009203cc1b18142829700ec16f895f059616fc00681b50d9a3f5c343827b0cc6259c33c89650c8e121a024c10f1f4606d4341832100760b7c03780d5032602740a58857113e01241df804715c640f207bc8e7013a19f42f180f6844f03440ccc11f17850346068818d0332188210ac03b00de15d42974199801a06d40298374831b00ec0069059162204a20a7c1b50d063e8c12a861a81a3053c01d82df001a0024068887d031a068c4af418d801a002401d82df1786232c4ad818d1232028c6bc8d4b0a2a35ba0c6c00d001200ec16f8bc3119607bc49f811102eb00ec70b8def0a2a3882068c1991786053c165803b031a06f406881ef021a09e44a288c702ae395c6a58e61083e1a341528953098205d20f7c1b5042903460de8bc3059600ec086827903de0b446a586ed01a107be0de82cb021a09e45e1803b036a3ccc6bc8e6101a2055c14a88d5098e107c15241bd859600ec6f782d11c4106360cc8bc3029e06346a381a31322236404e8863037a028c49141bd837a2b8406941bd9f4606d434182cb00760b7c1228255044e15541b18b1e834700ec037832e831b053c01d806f065e2f0c01d81b5110e2364088894b031a2c440d14199829e03cc82c8813033103ce01d818905be03cc4af81ad807604bc1668e60825f1ad401d812e81e700ec0c482cb01e60b447998f3b1c4235e4288818311b103ce086803b03120b2c0da8e591cc237bc72b8d4b0a1e09e44c888d91296028c0c680f283472284310414f807600244fc800907be0f6c01d82df00de06d4290814f023607bc0d6846d072a01440d181250f8e07540de88e6847706d411d8c7b18ee1ef463a414f80120f7c29083db007601bc00685ad04c6125c2c884b70806053a131c4b9058a13c425b81b5052a0e5401d82a50596098c4a2838d12810b16165803b05be06d425b829504c624fa09dc5bf001a002409d42c188820a9215ec03b00de15c429742bb80de16f4813838909e2108215cc5d5054905c60da8170856b0f64216820884af0b4412b417989420e0c1d784b5094203ac26084c907060e241d585b90f0e046c2a88178855300ec31342a59e062ff472a42a389420682114c5c90c6e39f42ac8bbc83430ebc1418b1304520e0c0d085b915bd0a6e24c849505350a7624c81a68537126455e4277875609dc1c0428387560e0c13bc4611609090e266874c8453029c81341ef87f21f3a0efc3ff07ea20a428641b7880a0ed438141718c6e3fca0acc4bd02350396262811a814b1f0c3d683cb071a0dda049c7c30485022600a860480e710e40398093072a134c267808908de0294840849b1fb9025604a8f1a814b10e404984bd099e0e54269808908de046c1ff83d90f3a153c3168355069e00241b580a508de171432e861102b2081a052c439012612f4267839509a60224237811b07fe0f642a7879d0c5a0d5473d8a9f01ca081a049c355014a024c23b807308721ccc4fc8057072a0e5c0b881b707b20f840ef81ef004e35e46a58e79041d07be21c80730126029423b89f9072a0e5c0b8873300ae06dc1ec83e103be2caa0dbc4ff036e1f640efc01d0036342a0dbc0271a9614246b44171887201cc0498477014a27e41ca839700120dac6f78cff1c42083c00d87d31f5e0ddc1f083ed07b238742b790c50a510296049847700e606dc21c873303de1e241eb817109fe15bc4fc81df0a5a015c1728551075e05e423f8fc9014a37bc67f8c851a8e007c2c140a5814a07d6013802118c502963ec80a519e107be049847700e610e470981ef20ca1b2c53080671fba2a041ef41ef9ca61ccc6b5805f004e024c0398f1d0a26346c3ec80191d1d07662e78eac837b0764257827703c63b920b8c439072a0f641fd8170814b00640098c6c812710e40de83df072a0e5c1ec83e100ce029404987331ae2348472c801b03de145c70c41ef887206f41ca84f107b211a403984d3099e04040a741bd814a024c1a78067037601cc27f8733037a0294049856f00e614b42a8854b0b4e0dbc21c839509e20f0c0db8a531ba506f679d8e191ae239646018f068377007471741b383fe34820bbcabf1c0d032606485cf164d03265e88ef2811301cc21c861f0c3602242734093812610e406483950b3e01cc21c846f0c3e186c0bac4c709cd)))) (q (q (q (ReplayFast.packedGroup 6 0x240cb87570eb21cdc3ba821704de0704473804720161aac43e4037801a002401d82df119600e404c81b50d8e15b41908049008224fc14a810f01aa1d643ad877510861b3401b891901760fcc30e843f057a257c343896703862404115821700de00e4223811b00760b7c21f82bd12be111425c82aa806f0034004803b05be232c01c8099036a0124020893f052a043c06a87570e6e1d6c19086e1034a0cac10e8291075204841a8800b055e239c43e8965125a13b4098812d02f600dc480889f10ae021c1034041801a002401d82df11960c842b686c700720264165806f04fa198c06a89650eb613cc4218041020601ec057811b0ade0f7c0a54049801a002401d82df11960c842b6803901320b2c0da8fd710861d6c06a810f052a142c49f40438eb60352020c06f001202ec1f980fa807b043c165803b05be01bc0da84e1097a12fc25c84ef09e613c429682bb12ca255c4af8663007a010c0208e6b1f02144c7bb40439cea3e442898f8a80830a7c1cf839d04e500f60628ee7073e3bba01cc04900760b7c004800d011e21f40218bc31196024449f8111008201bc0c789570aee00e42df81b5085a046c279805312323e8c30c81dd007a19cc1408c8280a700ec16f808f00de01042bb8039085a046c277895d09e616f40c7868900120d3c024800d10fa010c5e188cb012224fc0888957059606d402984db1c3e04ec13d80711c0a0dc44ac405392ca16fc32f86730c26258c11880528123012401d82df00120034047887d008201bc0c7895709d6010c5e188cb036a2c440f782950cda25a448c865f12ca0c7c2b682ad1fae20fc80c8676811f00e401d85c10b7e16f4004834f0fc20a92029c45b0bc20d82021c039008201bc2bb804308560562021c049008215dc037809b05ba063c01c81b50086119c232809d024a132c36f80908087026c0208577009200340478129033e0d2c1a4806f031e010c0c6803b0b7a1a2408d8837097213bc30e852d00a5026e0208577009200340478129033e0d2c1a489d4811f0104037818f0072012404785ad08ce1194215809d00a2132c04d82b1204a0d2c1d4409b80a206d409290610123038c3d9408f808215dc0378043009206342df85bd023612e425e84bf09de13cc30e808f055e1962047c039001201042bb806f007614b41ee811b09e613bc2de818f0d1216fc00681b505220d1c1a58053070e062c135865880a700e4024806f001a06d402881ed024a18c42eb85910475010e01c8049008201bc00681b51f4610b4029843d033e046c0488128807301240208043011e167c827809b0072043204dcfa3001a06d4029812901f20a4433680b680730104021808f0862118c2338049059600ec16f81ef007209e415c893e811f010c02086171f46012403785bd01360434623818f0aee1a24051811b013e07bc27981dd05f619bc09280e300720a04117870915d2323a021c04100de010c086808f014715dc0ac84488137010403785770e521122047c04300820af4165806f013609e40c785770892046c25a80dd011d027e03782430891026e02082bd00760b7c0de817512bd023e0d6894a80870104024806f0b3e16b404d818d066e023c021403980a200ec16f800d001206f4642887d12ae00e442b404380920104233846300a2119417d81250085026e04d804080930104024857f20b2413c051809b88ca1872024c041009210b404f404980760b7c020809b01a201246a580ff0199026e0688041057a01242df800d01a6028c233809b01e6121a04dc041057a352c0d688d91246026c43140d3808200ec1a682c081a3010401d80d101a60d3415240d3888210c405140d1836a010430b803b0c321a0c15e82df00de00342de80091196257c4b489630ace0c8406980f707c214e422b80d101fe215c0aa858d0d0e202c4b387cb0d8a0fc403684e481ef00ec16f80f700810406155810c81a700ec16f8041001a002446580d301ef256423080f681a700ec16f804101fe034c42b40ff88ce03da069c03b05be06d434180410c2e258c06882bd12be14e42b3804900de13d419b818f12ae165c1cd83a31ce5034601d806f0bd217ac362896680930b2c020803b05be043402480d1057a04bc4af82d11e6635e479d802901a603de2bb80a281a700ec16f895f0b7a118c2308973070a26140ea837306e21682068c0410092027404fc06f09ea082204ec03b00de00242cf852d217d0126020803b00de13d42bb811b009210b42974049808201bc27a8577023600ec16f8009217e066415f85bf001a121c165803b05be0124168895f113e145407f8dd0809300ec2518dda80830b2c01d80d10092027402080d301ee0b4404f8189042a0c5446a8149115603fc6ed40f781a6010404e803b01ee06240d6899081ef0c54079c4a31b59034e024803b01a60a9404e82cb01e6352c20f8e5681e700ec1688f33083e35e2069c041013a13042bd84cf01e5010604e804901a204ac165803b00de034c07b8b2f05a204347998d791416107c5fe839509ea0e5c08d8c430762075403b8443003a010207bc0d300de034407b84f50332046c04e804901a200ec6a58e57083e0a941ca84c90762066c7d1814481ef034c04e804901a200ec037810d1cb206b46a58e571c6e00a4505841f054a13d408d87d9188600740ea40d380de) (ReplayFast.packedGroup 6 0x16c68f41558dfe1f0c1f28c1f09f9054e24480e6829f008c58d410383fe0fb4081404981c60124029414d84a23c9a073c0fd1e4901f600287150dfe1ffc1f381ff0bea039c03e404984e21754024414b854633ca0a4c0d10285012661180490b9e051626385d31e7d050e25a84c10075034631e80d0809337cc2ea80488267005400c81528163005405841258b9e332a024c049026600546118125038a1cd2092c01d02fd01260998015003a038c0df8c4106d20494024812d04a232ec1d781e70a8e15745d190808093038c099801d002a00640df8048827b374425d83af099a310c09dc4a7034e00ea058c5cf19bd012678f8cbb1e26347c6e883af0162012403f8296827314441e741339be619ac02f802901c62c6c6df41318b4212241c483e10ccd04be7d58a54825b18e4043412780522c6a092c5cf1edd040e08180048243038c6df40f38dfe03ca08fc5d51e41046e0c28af88223029c34440df80ce0dac12889e109e6037c38684010a1904360398e90820f007451940e38baa038a081cfa904b60dea080c0230f4903fe00e80191a6503ee02d805f19cd03e6801816081ef007400c8d1a81c7173c0398f2281b7017468140d783c207da069c151014e1a4a029ce5701b638dc06b813d00a6321c6f780d31cc212ec071850f099a28dc621811b1416352c01387d9003200546818dad191a102c2538a9c81c7131c72c40db811e014a06bc13d09a6034a006c5c903e612c4074800900a20e2423483c10b4a04e406b859102e60032029ce530f32014a06ac6d1151502961f180a480a7395472b8053190e04f406d8e3680a7035409e80e308ee062472b805315960b7c1528961014503ce3e184fc81c738dc09e8c871cae038c72a80db803a134c6f780db1416352c0138a9307c63972071cc8702263952070c01f00c21f62066c40f019903761f18e8081b73b743788a9681b30f8c52c40d59cb204f43cc84c71ca9034e3cc8e5481a314745f240cd866e0a2a065c36d02e103160f3825081870d9c05dc5c9015d02e6074800980123f8a05bc0091fe502d600480d88167002421d40b18012203a057c0090f8902b60048824815700247d340a980123f1a051c0092189027e0048a3c80230024008409d8012170a04dc5f708ca06bc350409182f212840758283034212d426088290536046a047c0090f2d021e00484fa80f70f8c0194071801205b2037c0091f8e04d40748065051204a4268819e80a700242e2863306d2170a028c0090b920d9c09a8fc701d212c41c48a5302120c0c006404f875e310c26685a280930ebc4028ae3009209340c340498012203c38984cf0151011e1cf80c28083131c26084b50b92127c1148277023500f628e88068077046c19b8726807300243604037841a0142006c55b010605f2005c0db03d2013a004c0090b9e0432004c009059600ec72d82d11e81002601c803b05be01bc0048037007a1b64024833f0236002c4b18613017612fc226400b80760b7c01b804700de00f436c803900920cfc08d84ef12ba138449f8919062e197c04c82cb001a002431182310c3e10fc15e895f021a09e40e088e700a6215c056824d1196159c0cb80410eae002c15b901912ca0a9c49640538072012401b806f007a1b6419f811b0db6002405e84bf0985012601d82df007a18644ad861512c6114437380370db2011c49f865f00720264037800d001219a44b282a10092232c05a81a50ad60c640658957029a13a4408881b0f9a2c2c3f98427032a0f14281852f12bd012601d82df006e00f430c86d900de002422680e109a614b44fc810112bd00f601d82df008e24fc01b865f007216fc006800912d219cc370803d0636002c48c821d044a0454171804901560904058885710fa256c30d86cf0966239c0d4829f108a08e44e4404980760b7c4b4803d1232011c2df80370ce613cc49f831b0cbe00e404c82cb00de003400488cb020615b40578fd712b6210c3ad810d04f2141a023c03b05be011c5888968808f00dc32f8039013200ec16f800d036a002401e8919044a011c4b28127119615b41908fd7107e210c80c875b01aa043c14782b3067a21f2023c66d006d00f636380370cbe00e401d82df00de084c18f833f0c4210fc22382bd0236257c2b28fd7107e4064279803b05be00e421f82bd12be01bc223811b088a00dc32f800d0b7a00244b2818f09ea168c25b895710fa1b24566839d017100de01d82df006e00f4093893e807b00ec16f8037059225a401e8621007210fc15e895f0aca24640378bf1067e046c270831f0c3a0b2c086827b04de07047eb88e7107e12cc80c867712c900f601b8331007a043c2bd819c807b00ec16f8037007202c44ad80ab10ae114c04c800d001200f441988530ff621f400588e712ca08e426f403d80760b7c01b8039016202ac0378009127e011c3018049023600ec16f8037059225a418d800d0012047c01e887c809300ec16f8037059225a401c80b112b602ac42b8453035615a430d86e101320024237846b12ae0f6c4ac821512be05bc275811f10f5011e2bd803780760b7c01b896904ce00ec16f803712d2003400488cb00720b2c0378919017602cc1f9843f088e184c0b582bd202e1b744b184e112be24fc1a4834b0462159c285804180760b7c49f8919063a00e404c82cb001a)) (q (ReplayFast.packedGroup 6 0xc0e88063154a1c141cb83b3031e1fd43a7801d0f5e081406e85c502660a1c3ca81850d86033469785cb1a5502860018f06809b020401d804d0192142405080b105a22a9438283970f060964269817d00c61444269850906d200743a786ff0392028c70540b18a1202c42698e008163142400e80630e0a1bfc05880290b9e3672058c4d31c1d028601d8081009a0324058819d0dd60074168851100c61c143a390cf0142058a058c03b009a03d405840c98192000c74a40c98192069426982d1003a018c00181151ac62e7c6a44115803a000c5ed81768193000c064404d807602040cd819f0a22000c07880631d3a0b4455287050e8e1e0c0b18259030209b40e7804d025204520cfc5090a2206fc031801d033e197c2698e2105a22a9438283970e8e1e0c3a780dd02c2058c12b825904be097418c8417050a3edc3c7848d0a31067e00e85090a22000c07880630d6e0b4455287050fb21d1c3c1816304b2060413681cf009a02840948d468143018c0508768819b080c06686108337000c0cd8d5b1b321c7400e82d10346134c0cf41a38006280a0cdc0030312066c3588ebb05a2069c2698bc3034637ea0d3c00313b5066e0d3819b09a600740d281a985a2000c0cf41a78a2a06960018f3a8103000c01d87010312020404a8d6b09a61c14709874703aa1d82040c0031ef2360c7a582d10102134c5e18e2b0347060c16f8a78832f176c751417d846637f208ac5091bed00ee0be81150976133401d85a7032d06860518e26832f0da41288a31083a2a820bec1150976000c1b4817d1d563a8475b80f10b9e3a1412884cd03ce00ec35d84851372152c17c827f1b7505f608a84bb00060da40168251099a079c01d82c30d76121427f854b0aa205f40cb8d63003a2f042698e0682fb0b0c1b482510006134c0be8f4b1af6388c00e8bc082fb134c16180a700c6000c0be801d033f35c45e08e1882fb0b0c0018e2b1b06060c3a2826d1bc21d2c0854115833604540be419d8e622efa0bec09518160da431a80b71d3104560cd80950a22018c55283970e9e0da431a80b7013a05f46ca400b8512002c08a419b80063ce4001882c833300747464081800602047bb41979dc600b4755414580c605120cac0230885000e2638002831b0174689417980ba346a0bac0731e25056600d80dc8007000c72787b88293006c4de40038292000c2228c1b02ea088c37641498faa000a099c1331c51050e27e87bf0f861d0c3bf878a81bb0f947d884fc8083016468140038082000c03980dd098e3d740398b3081bb000c03980dd098e364403980031aed037606e800300e6132470b40dd800601cc749807300a6037400184c705a2017c01381490df6050c836414980e600747b885cb1edd037600180dd098e359c0a1c07304fa3cc206ec073003a00540ac8f730292334a01ec05f1add000e263800302ea037400182a9014e00f40a140dd812a1c8c06e4003898e000a0a5c1071f79000e264800281231c8c01bccb7002a3a3a001c14b00060ebc1e28395096a024401b84670ee606740d0400380061f4400180dd003a361c2e58d848297000c06e81950296063425a8178832b316c00a8d4282f305e4400840705d106363918d59002a319a0a5c14b002a0064624414b98c2004c67241338b96389207ac5d30c8902c677f85cb1df9000e06e8003016237fc2e58dfc816300541e280b101ea04cc64540f5833a024407a4133802a172c64440b1803a384a001c0dd031a000c39883c5026606742e980b0826700640df8133012233ba001c0dd031a000c0c783c5002a052c0ce8ccd0b96332a0a5c01902960792001c197045a037474d80030329065e06e818d078a005400c8197033206740cd8ce2833b0ebc25a8395053a0cda0cdc5cb19c1066662c809119f9065e06e8015031a000c1e28195032e310c02982df1786060c168851503261be453c826d083a421c80482e10b361264273833a832b0f1413e8194832f32cc0488dc8832b014c0c9c183028b0b440a2418d81ba06340c98f4f0b963d320c9c01d031f3a942e58ea2831b063478d827d01ba00041e2805303aa060c61e8afd0ef5063606e801d00060f1474e8e9b04fa014c0c18b2f028b14543a240dd898e051437480dc828b03742e783690c6e02dc06e804100c200a42e98f9d028a3df20c3c05d00c2339a0c2c115043608d20bac2a91886029c19181b081bb131c06e87e31ae603760ba802701ba172c2648e1e82eb05d406e8041046d05f62e58f4282eb05d406e80610c6e05142e580cb1e8505ee2e58e8a82eb131c76885cb01b905ce20e87de813718f404d417180362ac2037c28d00dd051e00d814681ef03dc54640db80c6036a0b7c01b06f5037602084c906da3b340b88d731e2e05bc06e8f3c82df35cc0138e1a828b0e3c123402d8baa173c01681451e4500b62e7802c81fb03f479b415582aa3c02016cf35005a174c2e780a7001e094479f40ff80c6014a024c0ab1a5500b601680ff0b9e01242ea83670156005400c8d3703f231520b5c5cf024302ac691402d81fe05ac090802d0b9e0124071809f1a46014c02e8b1a81ff05ac2e785d502de012407180ff107a014a07fc01d01fe02cc7b5416f81c63cb20b5c5d502d6393a0b6c51100a505ae2e78f2309a6386a0acc01d1bbd055e0a98ad680b7) (ReplayFast.packedGroup 6 0x2a5c0e9863b010e04bc78540659d1a002602d802500ca0022045c019020501961b6822304a215743688ab50c4212dc04d4009804a0024075804300a6376c0328dd08013022c60d826d0086009402d84cb14920db4055800901ee02645764009983609b4021802509960db4004805300ae0b4412c85cd0f02386c090801913c50266567802f00a6036c1688fbe811700941b680ab152e074c021805b099629247998e211a5200bc00c805d0df61d9452a80a31e89019660d826d00c9016e0128003090611e2025cf1301e63742021c0430f09009651b804b04e20092025c04b004a3c8435980d50f0a022c012404b8f0a0094025805b011616647a9408b952e306c1118639043e432c2ae86d10abe188435f84470d42286c295405b8096009478180d50b31012e0258785004a014c23c90cb1c2a023c2848f108097009402584830c72087c1118c1b152e1574368855f0c421afc24286a310560304217404b804a088c2c98482804b016c783802500b6012c0298c1b04da3cec795806585a209640a2878103021f040b9808a80b728dc0258025183609b402d8f1f1e063ca42878e5500c62ff40a2825903021e0404587c1105d016e02d804b1506014c60d826d0322306c1368223004a001c799851100ca03a47108a5b02323f1400c80150302110c41d867480cb03bc0fe405b82ee012e01280438446306c21f870b17e2048a012ca37004900fe783804b1e55009601f80250f0a014c0c482df008602ac0328f8d0b9a3e62021cc1b04da088c04c81bf00b63cec7838f211a423cac16881450032145412c8ac50f021df418e89e31046086434880430eed01967838f2b05a214544b0403f82fe009651b87850312009460d82df04da00fc56682a512c202ac78f8f031a3a09644d684fc807f00940b3801d0f0a014c54b81d3183609b416f8223031205f4289818f043e432c0cb8065015620742618961017a0b4465a8c3b14e20e7c01f41978a26007402d89b71c220b4412c87810e3e385a0c7c18f0ba21c7c3c08f631e19063e0c88f0482fb00940b3878500a607f48658f3302fa1424710417d803a296c70841678f0a05da012ca37004a063c3c281970446306c029826d03223c0c7828d190032296c70881670b31016e031805a804b05f40c78785032e3c747948e611e663c3c694851100c6006452d8e21183609b43ec8fc5004a0144221419785be0624032809f002207543648960831f28dc1cc821f21962eb40bbc17700a505fe53d8eae82c30584750405583c2425c0f580550ea613dc2fe417d9ba61e140298c1b04da376c0c88dca82ef3a747468c1b04da06420b6c5d11f3505a62e8816882d717347bd41698b9a38d20b1cdd703fe33c208cc02f023105860258eb282b3008c098413d804600846fa40d7851a059c536816901ae2822099ce8f02be3a52094c7b50721049e168876081ff12241f08adc81e7172431b86fc81c312c456e40c98a261f62041c3c501fe020a062c08f1bb5020e1e28053146e020c00a804f09a6012c28880e10fb200846a34083946e013c02583c500a61c143a3851109a600ec001836918c632143b082c3018a110a027c0831c66013a041c5d3009f013c0418ed0809f013c51b87e881071ee4064804b0106172c079411582da038207ac13100a503ce51b8d72819b0e5c01f40c98b960f1401d8cbe8163143c07040a1803a01845dc409780e23c62027c04f0096020e030801f002a1bfc1e2870500a5013e1e2803b0ee1013600f8ac88097000c74a8003078a00ec029804b078a3b2c65e802d03ae062479d82df0a2a0b440f88a988097000c74a83c500a6000c025804d009e000c1e2803b197a005404c8b090ff2043c79d85150351012e00183c5007632f4025805300c63cdc02680a7009e000c79a81e310061d946e985cb14aa310c79c8d21099a0eb2026c003078a00ec65e804b00a6018c02780150132200c3b287811ba617243a880090962096c03583890106042a025c3c5037e00ec02680030532014c7658cbd0096348402783e500c62ee2025c0031d2a01b4025804f946e35c2025c06300060da4401801f175e209c37a83a70e823cdc0388f3b0a2a0b44347841702c1006e00d80f2809301741f280968077014c02483af152a012401d83690096013c0538011027a01aa025c03b0bbd0126024803b1e09012601d80491e26142470b84d30bbd012601d80031e5500ee02481c5007501261b4803b075e0e54621811100222a54035857700060ebc79a85cb1e72090c2058383094e374a01dc03b01422a540258397016207ec0af80b30a220da40ac8261009102c601d804b0162028601d80a10096033406440dd803633e2066c00301e202cc41087d70f46012c288836909fa05ac68940a18076000c54a804b072e080400180a11bca000c07880b30376028401680cd01ba145479d40cd8166000c65640c982fe3b12050c0031d9502060018ee30006072a026c0031e2900ee001803b010201340e880a10162065c0318369003a03245528705072e1bfc3a780cd00521982066c0a31db5032600e87f500c6049c6d740b180063b5c0018d44814300ec001804d03a2020403180a10162134c0648d571bf2009c0cc87d88193134c0318369003a2a943ec83970e9e03240518d7e81930da401381a0816300ec040804d0142))) (q (q (ReplayFast.packedGroup 6 0x4425885c91f9a0e241f083fb0b9217441b580af1e8629646934011800200442e4836b000202bc13a40119ba600ac86787dd041e0312006c011191a32f4015805f06de0e2c108825d004e003464240278056017c37b872f030626dc5118501006a045a008cc8d0056017c0478c79019231fa005c41f0fbd00060058e910002002c746400180163554005807300a6000416f801105a2000c0c486b1004e134c720404d9926005c747402780a62f0c53c81831bed004600580011d39002e0088f03002235b4013836d009a0004008807d1e3e02546e78093054a014c035800b003a0192005c0eb17b6002c70a406581e63c42026c001002201f40138f291b9e3c7c1528053009a03cc04c404d8a2a2f6c65c804d0f02209c12c86910cca3c9c2658e14804f0044790801100fa000405880951e3e373c2878027003a00647888d1d06ce3c8c0c482a500a60b7c0378061021e064c0c1826d011a29e2013c01100fa373c78f80751e22057c0138d1d0016019470a402782be143c03084fd02921f0c24486ff0f36009c12d8ffb1c2901d6008807d1e3e143c0008dcf06ce3c8c03a82a500a62f04037ce1500de17e203acf1f00c2373c68e8075004e385403580b880eb143c37f80750fba1f0c792905101fe0f32058c0111e420254008807d1e3e02c400a8cb8816302c465c407d80fa02fc0088dcf01d600e2066c15f0071030602f80c8817f004403e800700723c440af8f20800f001c01c407d8022347403e8f210002030478880bf054a0b7c6e780cb06c63c941f5820b07aa0fb455740c180220edc05fc36b0126373a04ac01100023ca2049c0eb15e101f600880011e5201f40498d1d00b23c440af8e55054a144c2848dcf1c2a04d402a8795030a09a408481050912059407c9088812732e468e8f23005e3c4203ec01100fa32e468e8f23012a3c946e7808387f6038203ec00100223ca468e80191caa3e1470a80511b9d00be02c8019012500460178d69000601cc01f802f002201cc01d8cb51e0a00540584011800200bc0398f5f0076333c0018f650022398a017c02f00e6020c6b7402f80e6000c01f8073005e000c00080bf003a01f400f80c1102e014c02b80c88183020c799407d807601f205fc0831e2502f60748038814300e4694402f80e600ec0418f2d005e028468f402f80b200bc6e840ad80be014a050cc431ba2172c2e483ad099a3cc204ac01500b207fc4f340659f0a014a01bc47d095a13fc15a400180023c0c0008d6900e63c14001809b196a3c1c74680530023005469d40018022000474880030266000c053800f02a202840b08d5519263a4c00f8e371f2e14440c183d304a23a6a000c011014e00dc0008f1102be02b2000cd6d014e003c0328f1f012a00046e783431caa03ac0c18f210a220f4c0a640ad85523c8204ac0a7001e02540a640659ada001c68e801900c9001e053800707ae0ff408d83dc80cb029c1e280651e4e025672a8ef5068500de0038003102e02f478a8d6b012a00ec7898037022a32da04ac0070006205c05380ad012902f605080a7001e41c402785de8143029c0038789092210dc08882651011026600e801519a100460088e911aaa023c747810d1d2600ec0308c930e46007c08989ff1d31004600880991b9e020c6e84099802201cc6e7409780b22b9a03ec083197500be00c8cbb1e5a007c05f81f303c60332008c08f005e01f404b8099013602f401c8053002235ac65b80371a763c4a008c3690022015c01c8053003a142408980a109a6013c65d8d6f175e200c39587650f0212243a8825b026e0422050cd47190a385c0508e1c817b346c6738c4f0226349405080731a3d02861f180a0813300fc01c8d20812f00bc03e8f111ada3c8468e80971972007c00e80391e3e018437a87a31caa16845d58152812f00bc790800b1c2a142472a400b826a002c1348b00801704d4143800a80fb00bc04c8369017a01f46b58cb700b2200c04b876503fe2ab478b407d80e60064342803f018214240fa8113019e35bc6ba805d00f9033e02c80d1019e32ea068c019000a3ebc03e80dd19820e9479e40c182260304269804f197635bc067cbb51e5d030670b8d47190a036470e40bd8132026e039803a813300647888d6d00b2026465c801f0de61c440a38f22813300bc7908f1101320dac72a85091c2a04d46b68059003201b4143828900e23c941f583ed030a0d4c1348a87020a074c0b2871914a902666b6805900323c7c1f280991c2a009c045815681333c7c1f28019026a1e54143818504d20424244824b00a5024e00f8aa9028d021e387805280cb02b478f402f805e000c78f84a3019d00be017806d078a0db40358af0805f000c01784cb1c2a03cc043863d00060db47888d6d003a009c1238c3720e100be01780f3010e034431e800306da0aa47888d1d1ada38543ca84b9002203942cf8537137630dc3ca801d00060924049801f0f3632e412d813516020612017c065005d021e001806100c63532032c10f078a18f400184a10f6e014c5b684ff0a46018c26e83e1079a062c3df81650f3e1d0c0ae402f855218f450580031e2235b400e8027048e30da004c025005e03ac0048dca805f0024012836d005e02ac68c402f804a016c26580091c2200bc0218f0500ca18ec00c805d02aa010c782805d0032) (ReplayFast.packedGroup 6 0x1a659a8641001a380a033c0731d9101963dc8ec906d218cc05b8e7f1d9a0f940368a851482026c651405d89a6380a00dc05d0035010e021800080c33b2c02dc15f1d89013601680e31d2617540168685078a016c01d8c93004601041e2802f00760134043405b9d2200b4794403f807e034a02cceeb0b9a3bca02bc3690175015600a8c7080a30fb4855404b82f23c4a019c0331e05011e02e83e5204501160018036808300dc0398b33005e00ec2e78035197e008c00a85c901e900fe1d78c43072a110403f813a807b061c0328d6e806f175461140358b9e01cc796403380e63c12017c003007d00ae02e8148804f0634764402580c600f2004c0090001007602d800080230f1401d400f800603c2006c0250001002e59980011cfd001e1b68637002100160018e9080030004524800d000200140058001000e03cc5354007800229440078001000e17342da8f40800f001c5768000801f00040028007011e003c00e8a69162e014a007c01d14b9001e0028001000e002e00e8a46800f001c0008005003217ca002c0010ed600d400280cb005e0014013800b0002003c02b8a510056107c01b402b82be2e543b7825b00561bfc3d6838b091629342e2863313a601540c286c30cb608f4244830706f2288c082839d026a38b2007cf15005600cc5ca8dcd14ba174478d838b0ede096c2e280a30c66003c4e98055030a1b0c32d84890b42014a01bc02b0dfe093c298403380c23c4a017c005019600140008027005e00ac37f87dd06d617340388f411e6a083c72d402f805e012a002c0050002009c01980ad008200ac6eb8f2f083e00dc6144041808202b401586ff0f8601ec5764041815a00ac2e68f6f083e30a46e6803789fe0d8a019c005000200cc02f80410072031c31d82748067000457580010016009c002803300561bfc3d6803701d600e404585f2806f18dc0638dd500722a2467840338066017c729403382d600ac5ca876500662a4401c40338de61cb46e6803703a6073410d8032806f295468d4033839e2a1c136812b026a384c8638e52800b00cc01380011e0e0014533854d00561bfc3e1803700a23d6a01bc6ff014a3c12002cf07000a016478080cd1a310016533815f00723c2c015800502be34640ff804707da096c0b78dca806700040138037008a00cc0308f2a80673cac01586ff0f8617340198f1507c63e52022c04500af0184576404580561bfc3e1804515da014620f824f0065011601585cd1ede107c614850f008a3c7201bc03714a20002025c05f1cb100de000800b0056009c0178b950dfe1bd43b287810e2e1d4412d85d10b9a29ac025815f0e5600e4244810b0212059409a80370a12340c0b88e5c806f33fc0b88e1c805f017c02080cd1ca5009e01a800d004e000401783c50056014c86787c3177a0f84019402f804e00040178aec804f0034013800114a20f1409c8052804f00340138001000e2bb2018c0a31e61009e000800b00d201440138083149d009e01580570dfe1f745ca87810eca05042e8803700a60dbc1b380310ea20974035802715e2028c706403787f62b74244803680a301a4005800100a2025c5ca876500ce06e40e981cf039a0cac10d8a87027e04d414985c9016a3caa028c06900160dbc1b38031000201045ca87650f021d4412e805100a601ac01380a91c2d01460208b950eca1e043a8825d044201441f781b903a6073c0e6821b150e04fc09a80c3052501461b78031004e01442e480b502d101a6005800100d2015c01586ff036e374c3ee83670ba201bc0518de880df0e2c5c885c707f62d54244847d09fe12ac15a405780ae017c175805280d300040208b950eca1e040b181b903a6073c1368dad04b20b44062406783663cda020c0fb0081011601580610dea1e8c37f841f103e093c022406580b2347a025cf17010a3cfa023c0591581002e005803595060002005c00b00020054383400d8ed60002005c0010ed600040068053006a00ac86787ad0f86017c023804b15da002c662839f1576032c7a2404b80562bb420f812901960aa41248cc0808f00ac86787c3008a012c0058f1d01e6376a022c08f148d00d6000800d0056014c86787c30fba011401a8f2b041e3cca022c053008a00ac86787ad00ca04e465e839f008e2aec24480fc80cb014c79585d10a12057c79880d71c2d011601590cf0f8601140328035801600d2032cf2b01823cca022c02b219e1f0c022841f011e1bbc78a4045811e3c4a01ac1391e750036006879900010036000802b00be1bdc3a190cf0f5a00343838035008e047424483e115e618dc06382c709fe17342418f410996049c70d40358002291c017c63706d600462e4809c801b00040088a7d000200340088e5302be32340178def0ba2035c72f402f82be0e7c0158039008204744db806907c213fc0ad40118002003400880351e2a0114690802f1e69011678a805f023a0f8401586f70e860dac03380390e1a01141388b0909fe29dc093816c806b00ac86787dd06d600d42e28a7700e217441078f46806b00ac86787dd006a019407480bd00de174406b8f43176a349a037c5d101ae3c6a032cdcd1bae057c2e88bb5041e376467880a1051a037a01ac05f148e14240af811d1c3a00e41f68cfe802332f4000800d196e14240af8c8501ae2bea006c001001a)) (q (ReplayFast.packedGroup 5 0xec04885d3000e142400580110026013c2698d26802735bc0808025163500466a3804f19fd002e0078009005e0134000803b012200a402f8ba501921c1479940098006001c0078ecb00123b2403280111a26328c02780171c8a34ec6b0400980e6003a003c00700023b12003c001001e05d41e28001001e020401d804d1e3a024465b850f0046001c0278e53018235aa003c023078a012c3ec4001800e00240208ec713f60002003c38b00120052000c003001a00040398014800300540208ec90016001c0008d09192206742698013005604f4387401580822c0a005c0410f72000400580411a25002e003800100823b345818ca300e6078c013800b00420172005c04100e63b2400c86fb00161d9452a8ece801701040968054800300040038041000200ac01c8035006e013c0058d611d92328c00a801f0b9204c201bc001160500d60008041007e2c0a015c0531c9a01cc340401d8a1e3d02007c03716050026001800c800f000c0208eca800300d4000400598763942001c0450006007426580091e060014001800f000e3c42007c0031b9e000c0228043001e016468e8f1f00a6016c0e9836309fe00ac15281428057000c27e802b0f7612243af8a5501cd016e54b8000801f0114000836d001d010e021804580f2011202ccacf0006385202bcd1f03fe3cba022c04500063b1a02acb9d1da5003e00780aa8073003c01c404f801e02ca01ac09f001f003c23b803500aa0184031805500b600d402c804f00ae016a027c04f1d15018e2e5805500c5013e027806680c700d4766405b80b6003c23b800d1d8e00d60208059006a09e4007815f00c600b42e78f7f032239a2031c00f02be076202dc05500f1016678485cf1d86015600784770019003e02c85d500aa003a02ccab3001e002402ac00301d6373a007c00d1d9601045968f07001e047a01ac06f006a01a407680590baa01a40768055006a3c8202cc05900ab01a4269806901da01ac01ac055006a01bc03480e91b89015601a806f00e201540348e8709a605ea02ac07100e601c401a806f1d92013c2698068806b01c4039805b00e200ec01a806300a63a3402a812480c700d46224055814e00540ac403580de01a4038805b007607c407480ed009a014c16f8189006a144402a8c93165e3a5c0ed8a9880ab144402680a700aa01dc09881951531016e038815f00d2016c03d805300ea018c789407581d200ec0a5815f00a601d4754814f192d01d60af80e901da00b4364807480f701cc03840758076041c0af87d9004631d202dc06f00b501c6038806f1d9a17341a140718baa0d0a037c06901da0032035cda313a1) (q (ReplayFast.packedGroup 2 0x3c0398009000e003c01d802f000201340028cbb00923312002c023000a011c749400580da174c1b48005001600f454a83970062015c0288f2e801702240188056800b008c02685cf003a006a000c0010012003c01d8091005e0e2c00580331d1a32d401680231e1e00145ce400b80a6003c004802f0002) (ReplayFast.packedGroup 0 0x1800d000a173c0008dd4800b370c000c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31861 : (runProg 6 (evenMask 217) (s31861,get4 s31861 0) p31861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h119 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s31861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u21 21),Z5070,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1959,(R (R Z6466 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2777,(R Z7319 u82 82),Z2777,Z2777⟩⟩,⟨⟨Z277,Z4086,Z277,Z277⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨(R u107 Z2110 107),(R Z6765 u82 82),(R u107 Z2110 107),(R u107 Z2110 107)⟩,⟨(R u122 Z3094 122),(R (R Z7490 u82 82) u89 89),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z501,Z4326,Z501,Z501⟩,⟨(R u96 Z1556 96),Z5782,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2302,(R (R Z6932 u77 77) u82 82),Z2302,Z2302⟩,⟨Z3328,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z724,Z4590,Z724,Z724⟩,⟨Z1759,Z6150,Z1759,Z1759⟩,⟨(R u112 Z2437 112),(R Z7126 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3560,Z7768,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u119 Z1192 119),Z5122,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1992,Z6552,Z1992,Z1992⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7342 u21 21) u85 85),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z318,Z4148,Z318,Z318⟩,⟨(R u32 Z1420 32),Z5389,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,(R Z6804 u82 82),Z2171,Z2171⟩,⟨(R Z3152 u117 117),(R (R Z7515 u82 82) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u107 Z548 107),Z4394,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u32 Z1582 32),Z5867,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,(R (R Z6975 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3392,(R (R Z7653 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z775,Z4694,Z775,Z775⟩,⟨Z1828,(R Z6227 u10 10),Z1828,Z1828⟩,⟨(R u112 Z2475 112),(R Z7175 u10 10),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩⟩,⟨⟨⟨Z165,Z3884,Z165,Z165⟩,⟨(R u96 Z1232 96),Z5160,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),(R Z6672 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u122 Z2978 122),(R (R Z7409 u77 77) u82 82),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z356,Z4196,Z356,Z356⟩,⟨(R u96 Z1458 96),Z5507,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u107 Z2226 107),(R (R Z6824 u21 21) u85 85),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u122 Z3201 122),(R Z7566 u82 82),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z606,Z4474,Z606,Z606⟩,⟨(R u32 Z1636 32),(R Z5970 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z7030,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3445,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z941,Z4773,Z941,Z941⟩,⟨(R Z1869 u116 116),(R Z6342 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2520 113),(R (R Z7214 u10 10) u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4022,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1328 u10 10),Z5217,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2058 112),(R Z6734 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3004 51),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z401,Z4258,Z401,Z401⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5720,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2242,(R Z6873 u116 116),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7589,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z643 u9 9),Z4536,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1656 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R (R Z7095 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3491,(R (R Z7712 u89 89) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z1004,Z4926,Z1004,Z1004⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,⟨Z2645,(R Z7250 u10 10),Z2645,Z2645⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5077,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1966,(R (R (R Z6471 u21 21) u85 85) u116 116),Z1966,Z1966⟩,⟨(R Z2781 u117 117),(R Z7326 u116 116),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z288,Z4106,Z288,Z288⟩,⟨Z1403,Z5293,Z1403,Z1403⟩,⟨Z2136,(R Z6773 u116 116),Z2136,Z2136⟩,⟨Z3109,(R Z7496 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R Z509 u66 66),Z4342,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1560 96),Z5809,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R Z6946 u82 82),Z2308,Z2308⟩,⟨Z3337,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z738,Z4610,Z738,Z738⟩,⟨(R Z1763 u66 66),(R (R Z6180 u10 10) u82 82),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2459 48),(R Z7139 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3566,(R Z7776 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3872,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5138,Z1201,Z1201⟩,⟨(R Z2002 u55 55),Z6576,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2866,(R Z7351 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z328,Z4156,Z328,Z328⟩,⟨(R u32 Z1430 32),Z5417,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2178 122),Z6809,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3157 u117 117),(R Z7523 u82 82),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z559 u67 67),Z4414,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1602 96),Z5871,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,(R (R Z6981 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3397,(R (R Z7659 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4710,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,(R (R Z6246 u21 21) u85 85),Z1843,Z1843⟩,⟨(R u112 Z2479 112),(R Z7186 u10 10),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3637⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,⟨(R u96 Z1241 96),Z5173,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z6713,Z2025,Z2025⟩,⟨(R u122 Z2985 122),(R Z7414 u77 77),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z375,Z4210,Z375,Z375⟩,⟨Z1476,Z5603,Z1476,Z1476⟩,⟨(R u107 Z2230 107),(R Z6830 u89 89),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3233 u55 55),(R (R Z7570 u21 21) u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z621,Z4486,Z621,Z621⟩,⟨(R u96 Z1644 96),(R Z5986 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z7061,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,(R Z7688 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u51 Z956 51),Z4802,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z6354 u21 21) u82 82) u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7225 u10 10),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u122 Z1352 122),Z5242,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2067 112),Z6741,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u107 Z3031 107),(R (R Z7447 u77 77) u116 116),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4274,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1522 32),Z5733,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6901 u10 10),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7596,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z680,Z4550,Z680,Z680⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6102 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,(R Z7725 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1021,Z5007,Z1021,Z1021⟩,⟨Z1936,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1936,Z1936⟩,⟨Z2734,(R Z7270 u10 10),Z2734,Z2734⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3858,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1147 u82 82),Z5091,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1971,(R (R Z6485 u21 21) u85 85),Z1971,Z1971⟩,⟨(R Z2785 u117 117),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z295 u66 66),Z4122,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1408 u89 89),Z5306,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z6793 u82 82),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z518,Z4362,Z518,Z518⟩,⟨(R u32 Z1574 32),Z5816,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2313,(R Z6954 u82 82),Z2313,Z2313⟩,⟨Z3352,(R (R Z7643 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z744,Z4630,Z744,Z744⟩,⟨(R (R Z1787 u33 33) u43 43),(R (R (R Z6186 u10 10) u21 21) u85 85),(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,⟨(R u48 Z2463 48),Z7150,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3591,Z7796,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u32 Z1210 32),Z5143,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2009 119),(R Z6606 u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2892 u116 116),Z7375,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z346,Z4170,Z346,Z346⟩,⟨(R u96 Z1444 96),Z5459,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2182 122),Z6813,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3180 u58 58),(R (R Z7533 u82 82) u116 116),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z590,Z4434,Z590,Z590⟩,⟨(R u96 Z1606 96),(R Z5887 u10 10),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2346 u77 77),Z6994,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3428,(R (R Z7665 u21 21) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4722,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1851,(R (R (R Z6301 u21 21) u77 77) u85 85),Z1851,Z1851⟩,⟨(R u112 Z2483 112),(R (R Z7202 u10 10) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3994,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5185,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),(R Z6720 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2991 122),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z380,Z4218,Z380,Z380⟩,⟨Z1485,Z5671,Z1485,Z1485⟩,⟨(R u107 Z2234 107),Z6839,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u119 Z3248 119),(R (R Z7576 u21 21) u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z628,Z4506,Z628,Z628⟩,⟨(R u96 Z1648 96),(R Z6034 u10 10),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R Z7077 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3456,(R Z7698 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4848,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1899,(R Z6374 u82 82),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7230 u10 10) u21 21) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3684⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,⟨Z1363,Z5258,Z1363,Z1363⟩,⟨(R u112 Z2074 112),(R (R (R Z6752 u10 10) u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u107 Z3044 107),(R Z7454 u77 77),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z486,Z4294,Z486,Z486⟩,⟨(R u32 Z1532 32),Z5746,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R (R Z6905 u10 10) u21 21) u85 85),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3317,Z7605,Z3317,Z3317⟩⟩,⟨⟨(R Z697 u10 10),Z4560,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3534,Z7746,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5059,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1950,(R (R Z6456 u21 21) u85 85),Z1950,Z1950⟩,⟨Z2754,(R (R Z7296 u77 77) u89 89),Z2754,Z2754⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5101,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1975,(R (R Z6490 u21 21) u85 85),Z1975,Z1975⟩,⟨(R u119 Z2833 119),(R (R Z7336 u21 21) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨Z2167,(R Z6797 u82 82),Z2167,Z2167⟩,⟨Z3141,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4378,(R (R Z538 u9 9) u43 43),(R (R Z538 u9 9) u43 43)⟩,⟨(R u32 Z1578 32),Z5863,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2319,Z2319⟩,⟨Z3378,(R (R Z7647 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R Z771 u77 77),Z4654,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1819,(R (R Z6212 u10 10) u116 116),Z1819,Z1819⟩,⟨(R u48 Z2471 48),Z7157,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3616,(R Z7822 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨(R u32 Z1218 32),Z5147,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2015 119),Z6646,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2930 113),(R (R Z7403 u77 77) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4182,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1451 96),Z5480,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u107 Z2219 107),(R (R Z6820 u21 21) u85 85),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u122 Z3189 122),(R Z7550 u82 82),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z595,Z4454,Z595,Z595⟩,⟨(R u32 Z1628 32),Z5955,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z7011,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3436,(R (R Z7671 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4757,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1865 u116 116),(R Z6324 u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2508 113),(R (R Z7207 u10 10) u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4010,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5192,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6730,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2996 122),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z389,Z4234,Z389,Z389⟩,⟨(R (R Z1514 u85 85) u89 89),Z5704,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2238 107),(R Z6857 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u119 Z3254 119),(R (R Z7582 u89 89) u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z638,Z4518,Z638,Z638⟩,⟨(R u96 Z1652 96),(R Z6042 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R Z7085 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3464,(R (R Z7706 u89 89) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z993,Z4903,Z993,Z993⟩,⟨(R Z1918 u117 117),(R (R Z6403 u21 21) u85 85),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u51 Z2634 51),(R (R (R Z7236 u10 10) u21 21) u85 85),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3703⟩⟩,⟨⟨⟨Z267,Z4074,Z267,Z267⟩,⟨Z1374,Z5263,Z1374,Z1374⟩,⟨(R (R (R Z2105 u9 9) u33 33) u43 43),(R Z6757 u10 10),(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R (R Z2105 u9 9) u33 33) u43 43)⟩,⟨Z3077,(R (R Z7462 u77 77) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z492,Z4310,Z492,Z492⟩,⟨(R u96 Z1546 96),Z5751,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),(R (R Z6911 u10 10) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3324,(R Z7618 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z719 u77 77),Z4578,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6134,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R (R Z7117 u21 21) u85 85),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3553,Z7753,Z3553,Z3553⟩⟩,⟨⟨Z1095,Z5065,Z1095,Z1095⟩,⟨Z1955,(R (R Z6462 u21 21) u85 85),Z1955,Z1955⟩,⟨Z2773,(R (R Z7309 u82 82) u89 89),Z2773,Z2773⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1137,Z5071,Z1137,Z1137⟩,⟨Z1960,(R (R Z6468 u21 21) u85 85),Z1960,Z1960⟩,⟨Z2778,(R (R Z7320 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨Z282,Z4090,Z282,Z282⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨(R u107 Z2125 107),Z6766,(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨(R Z3103 u116 116),(R Z7491 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z504,Z4330,Z504,Z504⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2304,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2304,Z2304⟩,⟨Z3331,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z735,Z4594,Z735,Z735⟩,⟨(R Z1760 u66 66),Z6152,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2456 48),Z7130,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3561,Z7769,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3869,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u119 Z1193 119),Z5127,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1998 u55 55),Z6566,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2840,(R Z7346 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z320,Z4150,Z320,Z320⟩,⟨(R u32 Z1424 32),Z5410,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u122 Z2172 122),(R (R Z6806 u21 21) u85 85),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3153 u117 117),(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z550,Z4402,Z550,Z550⟩,⟨(R u96 Z1599 96),Z5868,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2333,Z2333⟩,⟨Z3393,(R (R (R Z7654 u21 21) u85 85) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z777,Z4698,Z777,Z777⟩,⟨Z1832,(R Z6230 u10 10),Z1832,Z1832⟩,⟨(R u112 Z2476 112),(R (R (R Z7176 u10 10) u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩⟩,⟨⟨⟨Z166,Z3885,Z166,Z166⟩,⟨(R u96 Z1235 96),Z5163,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6684,Z2021,Z2021⟩,⟨(R u122 Z2979 122),(R (R Z7410 u77 77) u82 82),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z359,Z4198,Z359,Z359⟩,⟨Z1466,Z5508,Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R (R Z6827 u21 21) u85 85),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u122 Z3202 122),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z614,Z4478,Z614,Z614⟩,⟨(R u32 Z1638 32),(R Z5974 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),(R (R Z7039 u10 10) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3446,(R (R Z7680 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z944,Z4775,Z944,Z944⟩,⟨(R Z1870 u116 116),(R Z6348 u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R Z7215 u10 10) u21 21) u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5221,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u112 Z2061 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R (R Z7443 u77 77) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4262,Z403,Z403⟩,⟨Z1519,Z5723,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z6883,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7590,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z644 u9 9),Z4538,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1657 96),Z6066,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z7100,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R Z7713 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1005,Z4932,Z1005,Z1005⟩,⟨Z1930,Z6422,Z1930,Z1930⟩,⟨Z2646,(R (R Z7251 u10 10) u116 116),Z2646,Z2646⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5083,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1968,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1968,Z1968⟩,⟨(R Z2782 u117 117),Z7327,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z289,Z4110,Z289,Z289⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨Z2138,Z6777,Z2138,Z2138⟩,⟨Z3115,(R Z7499 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z510 u66 66),Z4350,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1561 96),Z5810,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2310,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2310,Z2310⟩,⟨Z3339,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z739,Z4614,Z739,Z739⟩,⟨Z1765,(R Z6182 u10 10),Z1765,Z1765⟩,⟨(R u48 Z2460 48),Z7143,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3569,Z7780,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1203 32),Z5139,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,(R Z6578 u116 116),Z2004,Z2004⟩,⟨(R u119 Z2869 119),Z7355,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,⟨(R u32 Z1431 32),Z5432,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2179 122),Z6810,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3158,(R Z7524 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z565,Z4422,Z565,Z565⟩,⟨(R u96 Z1603 96),Z5872,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2343 u77 77),(R (R Z6986 u89 89) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3399,(R (R Z7660 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4714,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,(R (R Z6248 u21 21) u85 85),Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R (R (R Z7188 u10 10) u77 77) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3639⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,⟨(R u96 Z1242 96),Z5176,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,(R Z6717 u82 82),Z2030,Z2030⟩,⟨(R u122 Z2988 122),(R Z7416 u77 77),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z377,Z4212,Z377,Z377⟩,⟨Z1478,Z5649,Z1478,Z1478⟩,⟨(R u107 Z2231 107),(R (R Z6833 u89 89) u116 116),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z3234,(R (R Z7571 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z622,Z4494,Z622,Z622⟩,⟨(R u96 Z1645 96),Z5998,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3452,(R Z7690 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z967,Z4810,Z967,Z967⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z6356 u21 21) u82 82) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R (R (R Z7227 u10 10) u21 21) u85 85) u89 89),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4046,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5247,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2070 112),(R Z6742 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R Z7451 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z441 65),Z4278,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1523 32),Z5743,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R (R Z6902 u10 10) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7598,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z693 u10 10),Z4554,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6110 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),(R (R Z7108 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,(R Z7735 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z1023,Z5053,Z1023,Z1023⟩,⟨Z1937,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1937,Z1937⟩,⟨Z2748,(R (R Z7278 u10 10) u116 116),Z2748,Z2748⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z1972,(R (R Z6486 u21 21) u85 85),Z1972,Z1972⟩,⟨(R u119 Z2821 119),(R (R Z7333 u21 21) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1409 u89 89),Z5309,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2162 u10 10) u58 58),(R (R (R Z6794 u21 21) u82 82) u85 85),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨Z3132,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z529,Z4366,Z529,Z529⟩,⟨(R u32 Z1575 32),Z5834,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,(R (R Z6959 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3355,(R (R Z7644 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z747,Z4634,Z747,Z747⟩,⟨(R u107 Z1796 107),(R Z6198 u10 10),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u48 Z2465 48),Z7151,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3613,(R Z7797 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z146,Z3877,Z146,Z146⟩,⟨(R u32 Z1212 32),Z5144,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z6628,Z2010,Z2010⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7377 u116 116),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R Z347 u67 67),Z4172,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),Z5462,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,Z6816,Z2184,Z2184⟩,⟨(R Z3181 u58 58),(R Z7539 u82 82),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z591 u10 10),Z4438,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1607 96),Z5934,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2347 u77 77),(R Z6995 u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3432,(R (R Z7666 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4730,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,(R (R (R Z6302 u21 21) u77 77) u85 85),Z1853,Z1853⟩,⟨(R u112 Z2484 112),(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3998,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1255,Z5186,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z6721,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2993 122),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z382,Z4220,Z382,Z382⟩,⟨(R Z1488 u21 21),Z5679,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u107 Z2235 107),Z6840,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3250,(R (R Z7577 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨Z632,Z4510,Z632,Z632⟩,⟨(R u96 Z1649 96),(R Z6035 u10 10),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R Z7082 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,(R (R Z7699 u89 89) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z989,Z4854,Z989,Z989⟩,⟨Z1901,(R (R Z6378 u82 82) u116 116),Z1901,Z1901⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z7231 u10 10) u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3697⟩⟩,⟨⟨⟨Z262,Z4062,Z262,Z262⟩,⟨Z1371,Z5259,Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R (R Z6753 u10 10) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u115 115),(R (R Z7455 u77 77) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z488,Z4298,Z488,Z488⟩,⟨(R u32 Z1533 32),Z5748,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R Z6906 u10 10) u89 89),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3319,(R Z7612 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z714,Z4570,Z714,Z714⟩,⟨Z1725,(R (R Z6122 u21 21) u85 85),Z1725,Z1725⟩,⟨(R u112 Z2430 112),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3536,Z7747,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5060,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1951,(R (R Z6457 u21 21) u85 85),Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7301 u77 77) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u119 Z1181 119),Z5104,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1976,(R (R Z6492 u21 21) u85 85),Z1976,Z1976⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z308,Z4138,Z308,Z308⟩,⟨(R u32 Z1414 32),Z5371,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 Z2168 122),(R Z6798 u82 82),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3143,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R u107 Z542 107),Z4382,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u32 Z1579 32),Z5864,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,(R (R Z6972 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3380,(R (R Z7650 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R Z772 u77 77),Z4658,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1820,(R Z6214 u10 10),Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z7161 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3617,Z7832,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R u32 Z1219 32),Z5152,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6652,Z2016,Z2016⟩,⟨(R u113 Z2933 113),(R (R Z7404 u77 77) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4186,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z5493,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2223 107),(R (R Z6821 u21 21) u85 85),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u122 Z3190 122),(R Z7551 u82 82),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨(R u32 Z1629 32),Z5956,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R Z7016 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3437,(R (R Z7672 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4763,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1866,(R (R Z6326 u77 77) u116 116),Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R (R Z7208 u10 10) u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4012,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z6731 u10 10),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2997 122),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z391,Z4246,Z391,Z391⟩,⟨(R (R Z1515 u77 77) u89 89),Z5706,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u107 Z2239 107),Z6862,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u119 Z3255 119),(R Z7583 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z639 u9 9),Z4522,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1653 96),(R Z6046 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R Z7088 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z7707 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z999,Z4904,Z999,Z999⟩,⟨(R Z1920 u117 117),(R (R Z6404 u21 21) u85 85),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u51 Z2635 51),(R (R (R Z7237 u10 10) u21 21) u85 85),(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3704⟩⟩,⟨⟨⟨Z270,Z4078,Z270,Z270⟩,⟨Z1375,Z5264,Z1375,Z1375⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R Z6758 u10 10) u116 116),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57)⟩,⟨(R Z3078 u58 58),(R (R Z7468 u77 77) u116 116),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z495,Z4314,Z495,Z495⟩,⟨(R u96 Z1547 96),Z5752,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z6912 u10 10),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3325,(R Z7621 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z720 u77 77),Z4582,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6138,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z7121 u89 89),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3555,(R Z7754 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z1107,Z5066,Z1107,Z1107⟩,⟨Z1956,(R (R Z6463 u21 21) u85 85),Z1956,Z1956⟩,⟨Z2774,(R Z7313 u82 82),Z2774,Z2774⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3828,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨Z1962,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1962,Z1962⟩,⟨Z2779,Z7322,Z2779,Z2779⟩⟩,⟨⟨Z283,Z4094,Z283,Z283⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨Z2128,(R (R Z6767 u21 21) u85 85),Z2128,Z2128⟩,⟨Z3105,(R Z7494 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R Z506 u66 66),Z4334,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1558 96),Z5788,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2305,(R Z6939 u77 77),Z2305,Z2305⟩,⟨Z3333,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z736,Z4602,Z736,Z736⟩,⟨(R Z1761 u66 66),(R (R Z6174 u10 10) u77 77),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2457 48),(R Z7131 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3563,(R Z7770 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3870,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u119 Z1194 119),Z5133,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1999,Z6570,Z1999,Z1999⟩,⟨(R Z2864 u55 55),(R (R Z7347 u89 89) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z322,Z4152,Z322,Z322⟩,⟨(R u32 Z1425 32),Z5411,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2176 122),(R Z6807 u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3155 u117 117),(R (R Z7520 u82 82) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u107 Z551 107),Z4406,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1600 96),Z5869,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,(R (R Z6977 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3394,(R (R Z7655 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4702,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,(R Z6238 u82 82),Z1834,Z1834⟩,⟨(R u112 Z2477 112),(R Z7180 u10 10),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩⟩,⟨⟨⟨Z167,Z3886,Z167,Z167⟩,⟨(R u96 Z1236 96),Z5164,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2022 119),Z6686,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u122 Z2983 122),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z366,Z4202,Z366,Z366⟩,⟨Z1472,Z5537,Z1472,Z1472⟩,⟨(R u107 Z2228 107),(R (R Z6828 u21 21) u85 85),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3208,(R (R Z7568 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z616,Z4482,Z616,Z616⟩,⟨(R u32 Z1642 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7041 u10 10) u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3447,(R (R Z7681 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u51 Z945 51),Z4779,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1871,(R Z6351 u82 82),Z1871,Z1871⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z7216 u10 10) u89 89),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4034,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1333 u10 10) u58 58),Z5230,(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨(R u112 Z2064 112),(R Z6737 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3017 51),(R Z7445 u77 77),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z404,Z4266,Z404,Z404⟩,⟨(R u32 Z1520 32),Z5724,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R Z6887 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7591 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R u96 Z1658 96),(R Z6078 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R Z7101 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7717 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1010,Z4945,Z1010,Z1010⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,⟨Z2647,(R (R Z7266 u10 10) u116 116),Z2647,Z2647⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u85 85),Z5087,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1969,(R (R Z6474 u21 21) u85 85),Z1969,Z1969⟩,⟨(R Z2783 u117 117),Z7330,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z293,Z4114,Z293,Z293⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨Z2141,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2141,Z2141⟩,⟨Z3121,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z511 u66 66),Z4354,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1572,Z5813,Z1572,Z1572⟩,⟨Z2311,(R Z6949 u82 82),Z2311,Z2311⟩,⟨Z3341,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z740,Z4616,Z740,Z740⟩,⟨(R u51 Z1771 51),(R Z6183 u10 10),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2461 48),Z7145,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,Z7781,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1206 32),Z5140,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2006 119),Z6594,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2870 119),(R Z7371 u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z335,Z4162,Z335,Z335⟩,⟨(R u32 Z1432 32),Z5453,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z6811,Z2180,Z2180⟩,⟨Z3166,(R (R Z7525 u82 82) u116 116),Z3166,Z3166⟩⟩,⟨⟨(R Z587 u10 10),Z4426,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1604 96),Z5879,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2344 u77 77),(R Z6987 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3424,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4718,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R Z6270 u116 116),Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩⟩,⟨⟨⟨Z187,Z3986,Z187,Z187⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z6718,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 Z2989 122),(R (R Z7417 u77 77) u116 116),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z378,Z4214,Z378,Z378⟩,⟨Z1479,Z5652,Z1479,Z1479⟩,⟨(R u107 Z2232 107),(R Z6837 u89 89),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3235 u55 55),(R (R (R Z7572 u21 21) u85 85) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z626,Z4498,Z626,Z626⟩,⟨(R u96 Z1646 96),(R Z6006 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R Z7073 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3454,(R (R Z7691 u89 89) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4811,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6366 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R (R Z7228 u10 10) u21 21) u85 85),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3680⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R (R Z6750 u10 10) u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u107 Z3035 107),(R Z7452 u77 77),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z447 65),Z4282,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1530 32),Z5744,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R (R Z6903 u10 10) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7599 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4556,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6112 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,Z7741,Z3528,Z3528⟩⟩,⟨⟨(R Z1036 u82 82),Z5056,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1943,(R (R Z6453 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2749,(R (R Z7281 u10 10) u116 116),Z2749,Z2749⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5097,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1973,(R (R Z6488 u21 21) u85 85),Z1973,Z1973⟩,⟨(R u119 Z2822 119),(R (R Z7334 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z298 u66 66),Z4126,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1410 u89 89),Z5312,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2164,(R (R Z6795 u82 82) u89 89),Z2164,Z2164⟩,⟨Z3134,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R Z533 u9 9),Z4370,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1576 32),Z5849,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,(R Z6960 u89 89),Z2315,Z2315⟩,⟨Z3372,(R (R Z7645 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z748,Z4642,Z748,Z748⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6202 u10 10),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z7152 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3614,(R Z7818 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,Z3878,Z152,Z152⟩,⟨(R u32 Z1215 32),Z5145,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2013 119),(R Z6630 u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7386 u116 116),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R Z348 u67 67),Z4174,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),Z5463,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2217 107),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3182,(R Z7545 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z593,Z4442,Z593,Z593⟩,⟨(R u96 Z1608 96),Z5951,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z7000,Z2348,Z2348⟩,⟨Z3433,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1857,(R (R (R Z6304 u21 21) u77 77) u85 85),Z1857,Z1857⟩,⟨(R u112 Z2485 112),(R (R (R Z7204 u10 10) u82 82) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4002,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5189,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z6725 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2994 122),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z383,Z4222,Z383,Z383⟩,⟨Z1489,Z5686,Z1489,Z1489⟩,⟨(R u107 Z2236 107),(R Z6842 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u119 Z3251 119),(R Z7578 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z633,Z4512,Z633,Z633⟩,⟨(R u96 Z1650 96),(R Z6036 u10 10),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3462,(R Z7703 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z991,Z4875,Z991,Z991⟩,⟨Z1906,(R (R Z6401 u21 21) u85 85),Z1906,Z1906⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3699⟩⟩,⟨⟨⟨Z263,Z4066,Z263,Z263⟩,⟨Z1372,Z5260,Z1372,Z1372⟩,⟨Z2079,(R Z6754 u10 10),Z2079,Z2079⟩,⟨(R Z3073 u58 58),(R Z7459 u77 77),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z489,Z4302,Z489,Z489⟩,⟨(R u32 Z1534 32),Z5749,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6907 u10 10),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3321,Z7616,Z3321,Z3321⟩⟩,⟨⟨Z715,Z4574,Z715,Z715⟩,⟨Z1727,(R (R Z6124 u21 21) u85 85),Z1727,Z1727⟩,⟨(R u112 Z2431 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3540,(R Z7748 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R Z1040 u116 116),Z5062,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1953,(R (R Z6458 u21 21) u85 85),Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7307 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 Z1184 119),Z5110,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1977,(R Z6500 u89 89),Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7338 u21 21) u85 85),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z309,Z4142,Z309,Z309⟩,⟨(R u32 Z1418 32),Z5372,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2169,(R Z6799 u82 82),Z2169,Z2169⟩,⟨Z3147,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z544,Z4386,Z544,Z544⟩,⟨(R u32 Z1580 32),Z5865,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,(R (R Z6973 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3384,(R (R Z7651 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R Z773 u77 77),Z4666,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1821,(R Z6216 u10 10),Z1821,Z1821⟩,⟨(R u112 Z2473 112),(R Z7162 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3618,(R Z7835 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨(R u32 Z1221 32),Z5156,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2017 119),(R Z6656 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2936 113),(R (R (R Z7405 u77 77) u82 82) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4190,Z353,Z353⟩,⟨(R u96 Z1456 96),Z5502,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u107 Z2224 107),(R (R Z6822 u21 21) u85 85),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u122 Z3191 122),(R (R Z7555 u82 82) u116 116),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z600,Z4466,Z600,Z600⟩,⟨(R u32 Z1632 32),Z5958,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z7017,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3439,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4767,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1867 u116 116),(R (R Z6328 u77 77) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2510 113),(R (R (R Z7209 u10 10) u82 82) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4014,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1309,Z5211,Z1309,Z1309⟩,⟨(R u48 Z2048 48),Z6732,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2998 122),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z392,Z4248,Z392,Z392⟩,⟨(R (R Z1516 u77 77) u85 85),Z5707,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u107 Z2240 107),(R Z6869 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3260,(R Z7586 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z640 u9 9),Z4526,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6048 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3467,(R Z7710 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1001,Z4910,Z1001,Z1001⟩,⟨(R Z1922 u117 117),Z6414,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u51 Z2636 51),(R Z7248 u10 10),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3706⟩⟩,⟨⟨⟨Z272,Z4080,Z272,Z272⟩,⟨Z1376,Z5265,Z1376,Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6762 u10 10),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u122 Z3081 122),(R (R Z7474 u77 77) u116 116),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z497,Z4318,Z497,Z497⟩,⟨(R u96 Z1548 96),Z5760,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R Z6916 u10 10),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3326,(R Z7622 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u77 77),Z4584,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1749,Z6142,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R (R Z7122 u89 89) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3557,(R Z7757 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z1108,Z5068,Z1108,Z1108⟩,⟨Z1957,(R (R Z6464 u21 21) u85 85),Z1957,Z1957⟩,⟨Z2775,(R (R Z7314 u82 82) u116 116),Z2775,Z2775⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5073,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1963,(R (R (R Z6470 u21 21) u85 85) u116 116),Z1963,Z1963⟩,⟨Z2780,Z7325,Z2780,Z2780⟩⟩,⟨⟨Z287,Z4102,Z287,Z287⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨Z2134,(R Z6768 u89 89),Z2134,Z2134⟩,⟨Z3108,(R (R Z7495 u82 82) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R Z507 u66 66),Z4338,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1559 96),Z5800,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2307,(R Z6941 u77 77),Z2307,Z2307⟩,⟨Z3335,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z737,Z4606,Z737,Z737⟩,⟨(R Z1762 u66 66),(R (R Z6178 u10 10) u82 82),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2458 48),Z7135,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,Z7775,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3871,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1195 u85 85),Z5137,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2001 u55 55),Z6574,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2865 u55 55),(R Z7348 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z326,Z4154,Z326,Z326⟩,⟨(R u32 Z1426 32),Z5414,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,Z6808,Z2177,Z2177⟩,⟨(R Z3156 u117 117),(R (R Z7521 u82 82) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u107 Z557 107),Z4410,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1601 96),Z5870,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,(R (R Z6980 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3395,(R (R Z7658 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4706,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1840,(R (R Z6245 u21 21) u85 85),Z1840,Z1840⟩,⟨(R u112 Z2478 112),(R (R Z7182 u10 10) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3635⟩⟩,⟨⟨⟨Z184,Z3974,Z184,Z184⟩,⟨(R u96 Z1238 96),Z5167,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2023 119),Z6712,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u122 Z2984 122),(R Z7413 u77 77),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z372,Z4206,Z372,Z372⟩,⟨Z1473,Z5597,Z1473,Z1473⟩,⟨(R u107 Z2229 107),(R Z6829 u89 89),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3211,(R (R Z7569 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z617,Z4484,Z617,Z617⟩,⟨(R u96 Z1643 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3449,(R (R Z7687 u21 21) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R u51 Z954 51),Z4801,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1873,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R (R Z7221 u10 10) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u122 Z1349 122),Z5236,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2065 112),Z6738,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3029,(R Z7446 u77 77),Z3029,Z3029⟩⟩,⟨⟨Z405,Z4270,Z405,Z405⟩,⟨(R u32 Z1521 32),Z5727,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7595,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z679,Z4546,Z679,Z679⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6084,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),Z7105,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R (R Z7718 u89 89) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z1014,Z5001,Z1014,Z1014⟩,⟨Z1934,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1934,Z1934⟩,⟨Z2648,(R Z7267 u10 10),Z2648,Z2648⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5090,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1970,(R (R Z6476 u21 21) u85 85),Z1970,Z1970⟩,⟨(R Z2784 u117 117),Z7331,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z294 u66 66),Z4118,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1407 u89 89),Z5305,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2158 u10 10),(R (R Z6787 u77 77) u116 116),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7502 u21 21) u82 82) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z512,Z4358,Z512,Z512⟩,⟨(R u32 Z1573 32),Z5815,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,(R Z6952 u82 82),Z2312,Z2312⟩,⟨Z3351,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z741,Z4618,Z741,Z741⟩,⟨(R u51 Z1775 51),(R (R (R Z6185 u10 10) u21 21) u85 85),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2462 48),(R Z7146 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3578,(R Z7782 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1209 32),Z5141,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z6602,Z2007,Z2007⟩,⟨(R u119 Z2876 119),Z7372,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z336,Z4164,Z336,Z336⟩,⟨(R u96 Z1440 96),Z5455,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2181 122),(R Z6812 u116 116),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3179 u58 58),(R Z7532 u82 82),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R Z588 u10 10),Z4430,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1605 96),Z5883,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2345 u77 77),(R Z6990 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3427,(R (R Z7662 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4720,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1848,Z6276,Z1848,Z1848⟩,⟨(R u112 Z2482 112),(R (R (R Z7196 u10 10) u77 77) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3990,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5184,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2990 122),(R Z7418 u77 77),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z379,Z4216,Z379,Z379⟩,⟨Z1482,Z5658,Z1482,Z1482⟩,⟨(R u107 Z2233 107),(R Z6838 u89 89),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3236 u55 55),(R (R Z7573 u21 21) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z627,Z4502,Z627,Z627⟩,⟨(R u96 Z1647 96),(R Z6008 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R Z7075 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3455,(R Z7695 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4812,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6370 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R (R Z7229 u10 10) u21 21) u85 85),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3682⟩⟩,⟨⟨⟨Z258,Z4054,Z258,Z258⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R Z6751 u10 10),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u107 Z3037 107),(R Z7453 u77 77),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4286,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6904 u10 10),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7603,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z4558,Z695,Z695⟩,⟨Z1712,(R Z6114 u82 82),Z1712,Z1712⟩,⟨(R u112 (R u107 Z2428 107) 112),(R (R Z7110 u21 21) u85 85),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3533,(R Z7742 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5058,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1948,(R (R Z6454 u21 21) u85 85),Z1948,Z1948⟩,⟨Z2750,(R (R (R Z7295 u21 21) u77 77) u85 85),Z2750,Z2750⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u55 55),Z5100,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1974,(R (R Z6489 u21 21) u85 85),Z1974,Z1974⟩,⟨(R u119 Z2823 119),(R (R Z7335 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z299 u66 66),Z4130,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1412 u89 89),Z5362,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2166,(R Z6796 u82 82),Z2166,Z2166⟩,⟨Z3135,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z4374,(R (R Z534 u9 9) u43 43),(R (R Z534 u9 9) u43 43)⟩,⟨(R u32 Z1577 32),Z5852,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2318,Z6966,Z2318,Z2318⟩,⟨Z3375,(R (R (R Z7646 u21 21) u85 85) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z749,Z4646,Z749,Z749⟩,⟨Z1818,(R (R Z6210 u10 10) u116 116),Z1818,Z1818⟩,⟨(R u48 Z2468 48),Z7156,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3615,(R Z7821 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨(R u32 Z1216 32),Z5146,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z6636,Z2014,Z2014⟩,⟨(R u122 (R u113 Z2927 113) 122),(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨(R Z349 u67 67),Z4178,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),Z5479,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u107 Z2218 107),(R (R Z6819 u21 21) u85 85),(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R Z3184 u58 58),(R (R Z7546 u82 82) u116 116),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z594,Z4450,Z594,Z594⟩,⟨(R u32 Z1627 32),Z5954,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R Z7003 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3434,(R (R Z7668 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z894,Z4751,Z894,Z894⟩,⟨Z1859,(R Z6322 u77 77),Z1859,Z1859⟩,⟨(R u112 Z2487 112),(R (R Z7205 u10 10) u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3653⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5191,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6726,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2995 122),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z386,Z4228,Z386,Z386⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5692,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2237 107),(R Z6850 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u119 Z3252 119),(R Z7581 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z634,Z4514,Z634,Z634⟩,⟨(R u96 Z1651 96),Z6040,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3463,(R Z7705 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z992,Z4900,Z992,Z992⟩,⟨Z1912,(R (R Z6402 u21 21) u85 85),Z1912,Z1912⟩,⟨(R u51 Z2633 51),(R (R (R Z7233 u10 10) u21 21) u85 85),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3701⟩⟩,⟨⟨⟨Z264,Z4070,Z264,Z264⟩,⟨Z1373,Z5261,Z1373,Z1373⟩,⟨Z2083,(R Z6755 u10 10),Z2083,Z2083⟩,⟨(R Z3075 u58 58),(R Z7460 u77 77),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z491,Z4306,Z491,Z491⟩,⟨(R u32 Z1535 32),Z5750,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z6909 u10 10),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3323,Z7617,Z3323,Z3323⟩⟩,⟨⟨Z716,Z4576,Z716,Z716⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6126 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R Z7116 u21 21) u85 85),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3542,Z7752,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5064,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1954,(R (R Z6460 u21 21) u85 85),Z1954,Z1954⟩,⟨Z2771,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2771,Z2771⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1191,Z5116,Z1191,Z1191⟩,⟨Z1990,(R Z6516 u89 89),Z1990,Z1990⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7341 u21 21) u85 85),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z310,Z4146,Z310,Z310⟩,⟨(R u32 Z1419 32),Z5381,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2170 122),(R (R Z6800 u82 82) u116 116),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3150,(R (R Z7513 u82 82) u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u107 Z545 107),Z4390,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u32 Z1581 32),Z5866,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,(R (R Z6974 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3385,(R (R Z7652 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R Z774 u77 77),Z4668,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1822,(R Z6226 u10 10),Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R (R Z7174 u10 10) u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3619,(R Z7842 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R u96 Z1229 96),Z5158,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),(R Z6668 u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u122 Z2973 122),(R (R Z7406 u77 77) u82 82),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z354,Z4194,Z354,Z354⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2225 107),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3193,(R (R Z7556 u82 82) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z605,Z4470,Z605,Z605⟩,⟨(R u32 Z1633 32),(R Z5962 u10 10),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z7029,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3443,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z936,Z4769,Z936,Z936⟩,⟨(R Z1868 u116 116),(R Z6332 u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2519 113),(R (R Z7213 u10 10) u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4018,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1312,Z5213,Z1312,Z1312⟩,⟨(R u48 Z2050 48),(R Z6733 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R (R (R Z7432 u21 21) u77 77) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z398,Z4254,Z398,Z398⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5712,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2241 107),(R Z6872 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3264,Z7588,Z3264,Z3264⟩⟩,⟨⟨(R Z641 u9 9),Z4534,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1655 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2399,(R Z7093 u82 82),Z2399,Z2399⟩,⟨Z3488,(R Z7711 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z1002,Z4916,Z1002,Z1002⟩,⟨(R Z1923 u117 117),Z6416,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u51 Z2638 51),(R Z7249 u10 10),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3708⟩⟩,⟨⟨⟨Z275,Z4082,Z275,Z275⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R Z6763 u10 10),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57)⟩,⟨(R u122 Z3082 122),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z498,Z4322,Z498,Z498⟩,⟨(R u96 Z1549 96),Z5781,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R (R Z6920 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3327,Z7632,Z3327,Z3327⟩⟩,⟨⟨Z723,Z4586,Z723,Z723⟩,⟨Z1750,(R Z6146 u116 116),Z1750,Z1750⟩,⟨(R u112 Z2436 112),(R Z7123 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3559,(R Z7758 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z1114,Z5069,Z1114,Z1114⟩,⟨Z1958,(R (R Z6465 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2776,(R Z7318 u82 82),Z2776,Z2776⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31861 ok31861)
