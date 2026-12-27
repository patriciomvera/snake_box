import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27013 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 9372080975723843518480) (lf 2113542) (lf 2113542)) (node (lf 1062952877965025444) (lf 1157540562082611208) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965201) (lf 675618012786769934) (lf 7583965201) (lf 7583965201)) (lf 66528440148023)) (node (node (lf 1171471) (lf 9297933718055750565916) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 1062938032812687382) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 111055640870932) (lf 118211661586583) (lf 118211661586583)) (lf 3449251)) (node (node (lf 819742003801809042) (lf 9150422816960100646942) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 96718788214909369626001440) (lf 1157559260491448428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 90170288537626) (lf 14832738461) (lf 14832738461)) (lf 3326259)) (node (node (lf 8191210140627843104918) (lf 7896125297933001785398) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 181425459003467) (lf 9002902895471056437256) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639371844329504812) (lf 1099008059235991602) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3408249))) (node (node (node (lf 4764852231) (lf 8855211858086892765208) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 88520081686540) (lf 7583703085) (lf 7583703085)) (node (lf 118211795902611) (lf 891790796242960398) (lf 118211795902611) (lf 118211795902611)) (lf 13872528070710259286072)) (node (node (lf 1187857) (lf 7379535384781250838556) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 1157532867380150308) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 1062964968028782612) (lf 5973286937) (lf 5973286937)) (lf 3457297)) (node (node (lf 7969822190145161576584) (lf 7379508369780556333096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1614019) (lf 5682236760618164142088) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 111061009776666) (lf 17114587351) (lf 17114587351)) (lf 3342661)) (node (node (lf 160531650773029) (lf 9298140900131284402234) (lf 160531650773029) (lf 160531650773029)) (node (lf 59928820162629) (lf 639588116256112652) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734799) (lf 115462009143366) (lf 17114734799) (lf 17114734799)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 7822338305145354944536) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638579237) (lf 78068681285646) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 9076743918260092289038) (lf 64327135043605) (lf 64327135043605)) (lf 139104664527037)) (node (node (lf 14161207443) (lf 9371900838335818137628) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 141303619682354) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 7748371183765775745046) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 837756402579759250) (lf 9371864818334892130348) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 918844288368394372) (lf 5682272789415183171592) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105567) (lf 9002902910864219226148) (lf 2105567) (lf 2105567)) (lf 3162451)) (node (node (lf 1384489) (lf 9372062998708729348180) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 738667308058443788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577380161132188794928) (lf 7379382255796850196496))) (node (node (node (lf 1207006484530069517) (lf 7526983236581629083676) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1499191) (lf 141300398063636) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 738675003700232212) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056881)) (node (node (lf 47832447000599) (lf 9371720695450234617886) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341855) (lf 13288128545) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 8707754997987748134934) (lf 6241869909) (lf 6241869909)) (lf 3424553)) (node (node (lf 990895282853224602) (lf 7822257255745224917044) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12101460473106039095304) (lf 9076536749378697986056) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16174882985) (lf 1098986069003108402) (lf 16174882985) (lf 16174882985)) (lf 3539297)) (node (node (lf 19998916652) (lf 725156514947497992) (lf 19998916652) (lf 19998916652)) (node (lf 13893198023) (lf 7748542315054057996300) (lf 13893198023) (lf 13893198023)) (lf 139104664576181) (lf 7527046280379342618640)))) (node (node (node (node (lf 13020315780) (lf 7379400274593406222360) (lf 13020315780) (lf 13020315780)) (node (lf 8707709976289488437388) (lf 1107974028146950152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 693632411296284686) (lf 14027448465) (lf 14027448465)) (lf 140204444672183)) (node (node (lf 43433863553039) (lf 8043564128240474112028) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 10805755926) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 135247849472020) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 963870386419851410) (lf 7896125284738862252062) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2105535) (lf 16375881844) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 945840589646479386) (lf 8523604059) (lf 8523604059)) (lf 3375425)) (node (node (lf 270367) (lf 9298122883533751631926) (lf 270367) (lf 270367)) (node (lf 129207314784459) (lf 9002920909869565952008) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900154029) (lf 16375513138) (lf 130307900154029) (lf 130307900154029)) (lf 3506553))) (node (node (node (lf 22541129293831) (lf 7379508360984463310872) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879702701) (lf 945844441829752844) (lf 11879702701) (lf 11879702701)) (node (lf 120410953375891) (lf 1098956382189010958) (lf 120410953375891) (lf 120410953375891)) (lf 16712130745)) (node (node (lf 44531361882121) (lf 8043618171436002656284) (lf 44531361882121) (lf 44531361882121)) (node (lf 12617998490) (lf 1157554857613033508) (lf 12617998490) (lf 12617998490)) (node (lf 16711885015) (lf 15838576660) (lf 16711885015) (lf 16711885015)) (lf 3277077)) (node (node (lf 50029859676187) (lf 9372080988917983051816) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 7305550239107557474312) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 129752707727386) (lf 17114587295) (lf 17114587295)) (lf 3457353)) (node (node (lf 95119098552453) (lf 9372026963314640552008) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082885) (lf 78074720927756) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114685615) (lf 9002956974950468698186) (lf 17114685615) (lf 17114685615)) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 9371909843336049639448) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412501) (lf 945844441963970574) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530437) (lf 9076897040647423164430) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609204125884)) (node (node (lf 46731190542357) (lf 9150566931048665137180) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058205) (lf 1157554859760517188) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 882787994900512790) (lf 121510733439179) (lf 121510733439179)) (lf 3440925)) (node (node (lf 981886983952621714) (lf 9371909854331165917228) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 47834058006599) (lf 7748308125674411048968) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 9076707901557701165092) (lf 2105565) (lf 2105565)) (lf 3342675)) (node (node (lf 11879653541) (lf 9372081014206750490710) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 90169349013516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547) (lf 5829873768000938803216))) (node (node (node (lf 112710479126669) (lf 8043492070646436053020) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639127) (lf 141303082745876) (lf 12416639127) (lf 12416639127)) (node (lf 47834326425623) (lf 1062934181702746132) (lf 47834326425623) (lf 47834326425623)) (lf 2105585)) (node (node (lf 10256777031044749778950) (lf 7379508364282998194206) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819292335) (lf 945866983227408458) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 111060741341206) (lf 8389369941) (lf 8389369941)) (lf 3162411)) (node (node (lf 17044242358287) (lf 8855355988668131672116) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490512069) (lf 909801896485994504) (lf 13490512069) (lf 13490512069)) (node (lf 16107765928) (lf 1062958370958917682) (lf 16107765928) (lf 16107765928)) (lf 3342701)) (node (node (lf 7315234853) (lf 141296371138568) (lf 7315234853) (lf 7315234853)) (node (lf 13893197967) (lf 129751768203276) (lf 13893197967) (lf 13893197967)) (lf 136905641074869) (lf 7822230214356251344912)))) (node (node (node (node (lf 11074117765) (lf 9371648634557661675544) (lf 11074117765) (lf 11074117765)) (node (lf 1360121175547961358) (lf 88520081440780) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027399313) (lf 84671925010446) (lf 14027399313) (lf 14027399313)) (lf 135805995245751)) (node (node (lf 113810124972175) (lf 7822230220953321111580) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524441) (lf 891801247240732698) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 13153894420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 48929945346069) (lf 8043735266125826129950) (lf 48929945346069) (lf 48929945346069)) (node (lf 2105533) (lf 5239505895649074839560) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 10335174682) (lf 8523604047) (lf 8523604047)) (lf 3506497)) (node (node (lf 1319071) (lf 9372080996614564446262) (lf 1319071) (lf 1319071)) (node (lf 1053955576194228418) (lf 9002956938666584981512) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 139104127393965) (lf 111063828348996) (lf 139104127393965) (lf 139104127393965)) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 7379517368183718068248) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 1107974028415385612) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 8707745986390446866446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727329366109)) (node (node (lf 82209907429036952849055752) (lf 9371783744745506291740) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 11007172644) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 6051225692985136201750) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 1270064574955225115) (lf 9150395803058917769260) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 178125984563269) (lf 9076437670186895654920) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 909817289648783396) (lf 761945) (lf 761945)) (lf 3244363)) (node (node (lf 94569275629700) (lf 9298122895628379537484) (lf 94569275629700) (lf 94569275629700)) (node (lf 130305886871749) (lf 1062926485121302540) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654084772014) (lf 135253487173706) (lf 139654084772014) (lf 139654084772014)) (lf 878304192522305566))) (node (node (node (lf 900812294652502148) (lf 9372062965723380514840) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702591025317) (lf 141297310679060) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 738672804676943892) (lf 134704470319301) (lf 134704470319301)) (lf 1720445434923302974)) (node (node (lf 1243039680132481045) (lf 9372062967922403770396) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091037) (lf 17248583748) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 1062931982679687190) (lf 122610245066907) (lf 122610245066907)) (lf 3408159)) (node (node (lf 33537051025421) (lf 9372026947921477763116) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839052807) (lf 7748326140072920563720) (lf 5839052807) (lf 5839052807)) (node (lf 2105553) (lf 9076861023945032040484) (lf 2105553) (lf 2105553)) (lf 3359067)) (node (node (lf 1450153) (lf 9372063014101892137072) (lf 1450153) (lf 1450153)) (node (lf 100948774286038799349235726) (lf 945832893065084940) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727597867093) (lf 8043483056850111528976))) (node (node (node (lf 112711552835717) (lf 9371657643955939688476) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388695) (lf 1318932) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 90163309215764) (lf 119311441748167) (lf 119311441748167)) (lf 3227907)) (node (node (lf 100615582834835) (lf 9371765731446508404766) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325167) (lf 1062964971585765458) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 129752439291926) (lf 8389369885) (lf 8389369885)) (lf 3326251)) (node (node (lf 52228882915343) (lf 8855392017465150701620) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512009) (lf 1107960283043086344) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1062960569982206002) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 97318390243469) (lf 738678858701897736) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 78068681179150) (lf 14966972559) (lf 14966972559)) (lf 1117027414004367540) (lf 7822320286348798918672)))) (node (node (node (node (lf 1006706695) (lf 8043492068447412797464) (lf 1006706695) (lf 1006706695)) (node (lf 1433743) (lf 725164211797442572) (lf 1433743) (lf 1433743)) (node (lf 185823505580115) (lf 8707601871202370748430) (lf 185823505580115) (lf 185823505580115)) (lf 1117028513516011702)) (node (node (lf 113260302041231) (lf 7379517370382741323804) (lf 113260302041231) (lf 113260302041231)) (node (lf 33539064487963) (lf 1157560354500165658) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401625) (lf 945866977925742612) (lf 5973401625) (lf 5973401625)) (lf 3244303)) (node (node (lf 84628054252200188107210760) (lf 9298140884738121613342) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 7748263089678137262088) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 9002902905366661087258) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 1351717) (lf 9371873833230728282170) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 134149546344456) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135037413930401964) (lf 134153572876356) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3473789))) (node (node (node (lf 84122371432581) (lf 8043618169236979400728) (lf 84122371432581) (lf 84122371432581)) (node (lf 168228903354419) (lf 141296773791758) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 7748542316153569624078) (lf 1744981) (lf 1744981)) (lf 14020102025498824769596)) (node (node (lf 7674638256168252850316) (lf 8043699236229295472668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 108862456250418) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 8707556839604143472662) (lf 51133398278219) (lf 51133398278219)) (lf 3473689)) (node (node (lf 102815008792731) (lf 8043618180232095678508) (lf 102815008792731) (lf 102815008792731)) (node (lf 112713432342661) (lf 909801896485748744) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056849) (lf 7748515306650433257508) (lf 1056849) (lf 1056849)) (lf 3457357)) (node (node (lf 12215238824) (lf 9372081008709192351820) (lf 12215238824) (lf 12215238824)) (node (lf 130305886871693) (lf 675616913275142156) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 135254024044626) (lf 1974385) (lf 1974385)) (lf 1144052856904466556))) (node (node (node (lf 42333143965709) (lf 6420178592157042720796) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 141298250317844) (lf 134153036562613) (lf 134153036562613)) (node (lf 990910679573217476) (lf 945838390622994452) (lf 990910679573217476) (lf 990910679573217476)) (lf 2105473)) (node (node (lf 30238650343447) (lf 8043537107742221467678) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 1157554859894734918) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253867162) (lf 7748515298953851863062) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227941)) (node (node (lf 85837127663781805736230924) (lf 7379508373079091216430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661167575234) (lf 7305649318299359805448) (lf 117661167575234) (lf 117661167575234)) (node (lf 16242262210) (lf 891820483057057842) (lf 16242262210) (lf 16242262210)) (lf 3440993)) (node (node (lf 3959808045) (lf 88520216551438) (lf 3959808045) (lf 3959808045)) (node (lf 114912858300559) (lf 9395650572) (lf 114912858300559) (lf 114912858300559)) (lf 1675405039931916340) (lf 7379409277394614468624))) (node (node (node (lf 918828891648401540) (lf 6862963500321660567580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639465) (lf 141297310908438) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 1062939679260966932) (lf 119311441649815) (lf 119311441649815)) (lf 3318163)) (node (node (lf 100615985488019) (lf 7822257243650597011486) (lf 100615985488019) (lf 100615985488019)) (node (lf 499769) (lf 1098993766457311314) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 7748371185964799000602) (lf 14832853149) (lf 14832853149)) (lf 3195187)) (node (node (lf 86441664369572614550765582) (lf 8043618185729653817398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7969930299079227113608) (lf 9002893888271801679880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930605) (lf 1062964968028782642) (lf 68727060930605) (lf 68727060930605)) (lf 3277173)) (node (node (lf 130304812884133) (lf 1157532865501102088) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965261) (lf 1098956382188765198) (lf 7583965261) (lf 7583965261)) (lf 8523817079) (lf 9298059812248247402512))))) (node (node (node (node (node (lf 1204357) (lf 5829873772398985314328) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1157554855733985288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448525) (lf 7305586271203111387150) (lf 14027448525) (lf 14027448525)) (lf 136905775538391)) (node (node (lf 17043571204103) (lf 9371720694350722990108) (lf 17043571204103) (lf 17043571204103)) (node (lf 8120639513) (lf 1157554856673509398) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 115454224252948) (lf 135804116164759) (lf 135804116164759)) (lf 3482023)) (node (node (lf 963857191877664914) (lf 9297996769550045495326) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564861) (lf 1157560360003092588) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 882790193923768346) (lf 16980353181) (lf 16980353181)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 9371864823832450269238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 181425459019851) (lf 108860778528776) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441399271468) (lf 1108015258624950322) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424633))) (node (node (node (lf 4764917767) (lf 9371720692151699734552) (lf 4764917767) (lf 4764917767)) (node (lf 3288670225) (lf 882794047046451212) (lf 3288670225) (lf 3288670225)) (node (lf 120410819158163) (lf 909805195020877838) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710125068344)) (node (node (lf 9346855575561) (lf 7527109337371195686940) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752224443) (lf 891802896977936420) (lf 12752224443) (lf 12752224443)) (node (lf 8120901657) (lf 14093533204) (lf 8120901657) (lf 8120901657)) (lf 3490065)) (node (node (lf 972878685320454280) (lf 9371765736944066543656) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1630403) (lf 6051171642093026263048) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 8707809043382299934746) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 160532187643941) (lf 9371927876426256826426) (lf 160532187643941) (lf 160532187643941)) (node (lf 59928551661581) (lf 7305550241306580729868) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734767) (lf 129755660517446) (lf 17114734767) (lf 17114734767)) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 7896125281440327368728) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834789) (lf 88520215904270) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 115458251046926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104127525053)) (node (node (lf 14161240211) (lf 8043744272225569259548) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 141303753916466) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 8707601875600417259542) (lf 50033349713947) (lf 50033349713947)) (lf 3293467)) (node (node (lf 981871590655615122) (lf 9150539918246993887276) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 954873085387358340) (lf 6051207670890045292552) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1826977) (lf 108862657576996) (lf 1826977) (lf 1826977)) (lf 3227987)) (node (node (lf 26940786647049) (lf 9372081013107238862932) (lf 26940786647049) (lf 26940786647049)) (node (lf 8117504253868195217548) (lf 7305649320498383061004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974509) (lf 7526956208386795044880))) (node (node (node (lf 1207006484530167821) (lf 7600770212876601507868) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 65425170161715) (lf 108862456250388) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 84665750994964) (lf 1761367) (lf 1761367)) (lf 2105599)) (node (node (lf 30238650327047) (lf 6862972508620426952734) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819325111) (lf 13288874054) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 108861718052886) (lf 6241869901) (lf 6241869901)) (lf 3457321)) (node (node (lf 8117414157133615939724) (lf 7896044232040197341236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101460473106039078920) (lf 90169080578056) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711753897) (lf 1107993268392067122) (lf 16711753897) (lf 16711753897)) (lf 3178861)) (node (node (lf 19998916654) (lf 1157502079175065608) (lf 19998916654) (lf 19998916654)) (node (lf 113813078204559) (lf 111060070252556) (lf 113813078204559) (lf 113813078204559)) (lf 134706483601589) (lf 7895981161854204739600)))) (node (node (node (node (lf 9463472261) (lf 7526974227183351070744) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 10805641224) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 7748326143371455447054) (lf 14027432137) (lf 14027432137)) (lf 136905775308983)) (node (node (lf 9961448981879765196806) (lf 6862999529118679597084) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16711622839) (lf 17248206870) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 409620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 1253401) (lf 8043699237328807100446) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 17248977012) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 1062934181702942746) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 270365) (lf 9371909859828724056118) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 9076707886164538376200) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091597) (lf 16509747250) (lf 139104396091597) (lf 139104396091597)) (lf 3539321))) (node (node (node (lf 40133315338247) (lf 7527082313574408159256) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879702697) (lf 1157540562351046668) (lf 11879702697) (lf 11879702697)) (node (lf 133605092909203) (lf 1107963581577969678) (lf 133605092909203) (lf 133605092909203)) (lf 16712114393)) (node (node (lf 82208726765350394861289480) (lf 8855274910680699322396) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12752216218) (lf 1098968479837356068) (lf 12752216218) (lf 12752216218)) (node (lf 14564384921) (lf 1108019656671526932) (lf 14564384921) (lf 14564384921)) (lf 3293461)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 7748272096877392019464) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 134150754304026) (lf 778333) (lf 778333)) (lf 3490121)) (node (node (lf 99517145063557) (lf 9372081006510169096264) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323595) (lf 738667307118788620) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772278959) (lf 115462277578826) (lf 15772278959) (lf 15772278959)) (lf 878288799225069596))) (node (node (node (lf 756688309946753156) (lf 9150666008041444212760) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 33538661720085) (lf 1157554856136638478) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771155) (lf 134149948997646) (lf 134704738771155) (lf 134704738771155)) (lf 1153060608667254972)) (node (node (lf 46732801155093) (lf 9298140883638609985564) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 1098986072023400516) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 891795194289471510) (lf 121510733439131) (lf 121510733439131)) (lf 3473693)) (node (node (lf 1286173) (lf 8855419034664868462636) (lf 1286173) (lf 1286173)) (node (lf 5839069255) (lf 82472499068936) (lf 5839069255) (lf 5839069255)) (node (lf 1810593) (lf 111061680865316) (lf 1810593) (lf 1810593)) (lf 3391829)) (node (node (lf 12416524453) (lf 9298239996915272777818) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 882782497342373900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880275) (lf 6862891436130552741904))) (node (node (node (lf 112711552868493) (lf 8855148809891132719132) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577405111) (lf 134151224066068) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003799) (lf 1098962979258581012) (lf 65426781003799) (lf 65426781003799)) (lf 3162371)) (node (node (lf 10256777044238889312262) (lf 8043591150937750011934) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292319) (lf 1157554860163170378) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 8707809041183276679190) (lf 6241820701) (lf 6241820701)) (lf 3244331)) (node (node (lf 34636696870935) (lf 9298077846437966217268) (lf 34636696870935) (lf 34636696870935)) (node (lf 110514274869385) (lf 945830694041829384) (lf 110514274869385) (lf 110514274869385)) (node (lf 16644636840) (lf 1098987168514752562) (lf 16644636840) (lf 16644636840)) (lf 3285391)) (node (node (lf 7315234829) (lf 725162012505718792) (lf 7315234829) (lf 7315234829)) (node (lf 14966972615) (lf 134149814779916) (lf 14966972615) (lf 14966972615)) (lf 139104664330421) (lf 9371765723749927010320)))) (node (node (node (node (lf 13221601413) (lf 6641539518842936737816) (lf 13221601413) (lf 13221601413)) (node (lf 1450159) (lf 141296639574028) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 738668407570071566) (lf 1728595) (lf 1728595)) (lf 140204310192311)) (node (node (lf 113811198713999) (lf 8043591149838238384156) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622825) (lf 1157540563290570778) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 909835981346619412) (lf 5973401685) (lf 5973401685)) (lf 3293453)) (node (node (lf 31337759301641) (lf 8043744273325080887326) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515697) (lf 630578715964833800) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 9002893898167406329882) (lf 6375989279) (lf 6375989279)) (lf 3522881)) (node (node (lf 1319069) (lf 8043681238323460374586) (lf 1319069) (lf 1319069)) (node (lf 1053962173263995074) (lf 9076743914961557405704) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1135039063399416012) (lf 9002956971651933814852) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 7896026202248525037592) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653521) (lf 10805673996) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 107761669537806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329366077)) (node (node (lf 79724190736521) (lf 8043681221830785957916) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 17248321572) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 693636809342795798) (lf 14564270233) (lf 14564270233)) (lf 3375385)) (node (node (lf 1270064576834273307) (lf 9297969755648862617644) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 178126521434181) (lf 78074452492296) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 945846087204618276) (lf 761937) (lf 761937)) (lf 3293515)) (node (node (lf 98967322140804) (lf 8855419052257054507084) (lf 98967322140804) (lf 98967322140804)) (node (lf 112713566560397) (lf 1098955282677137420) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957100495022) (lf 9003074072938827055186) (lf 131957100495022) (lf 131957100495022)) (lf 1144021519950659638))) (node (node (node (lf 900812294652559497) (lf 9372080980121890029592) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702859460773) (lf 88521021014036) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 82466727706644) (lf 134704738771141) (lf 134704738771141)) (lf 14093889002893308837950)) (node (node (lf 1243039680132513813) (lf 9372080982320913285148) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341815) (lf 909835987185123398) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 1098960780235522070) (lf 120410684874907) (lf 120410684874907)) (lf 3440927)) (node (node (lf 51129237069837) (lf 9298276000423524368428) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512367419398) (lf 9076491713382424199176) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1712289) (lf 129753378816036) (lf 1712289) (lf 1712289)) (lf 3318163)) (node (node (lf 1515689) (lf 9372081028500401651824) (lf 1515689) (lf 1515689)) (node (lf 12322848423588720590862) (lf 1062926485121548300) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727597867061) (lf 9371648630159615164432))) (node (node (node (lf 112711552966797) (lf 6862945485923151052828) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287310998) (lf 2105364) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 891802890870751252) (lf 135804250415315) (lf 135804250415315)) (lf 3252619)) (node (node (lf 118207768879251) (lf 7379535385880762466334) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 1157554860700041298) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 134150485868566) (lf 14832853205) (lf 14832853205)) (lf 3506477)) (node (node (lf 52231030431771) (lf 9298113875234985246772) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399365) (lf 9127215112) (lf 14027399365) (lf 14027399365)) (node (lf 1925323) (lf 1098989367538040882) (lf 1925323) (lf 1925323)) (lf 3482023)) (node (node (lf 130304007577765) (lf 88519813251080) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 909805195020632078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135041812513849524) (lf 7896107262643771342864)))) (node (node (node (node (lf 1543577607) (lf 7379454317788934766616) (lf 1543577607) (lf 1543577607)) (node (lf 3288719401) (lf 1157509776025010188) (lf 3288719401) (lf 3288719401)) (node (lf 185823505596499) (lf 9076536752677232869390) (lf 185823505596499) (lf 185823505596499)) (lf 1144050661371592886)) (node (node (lf 113261375783055) (lf 7896026204447548293148) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124059) (lf 10805788698) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 1098989367538040852) (lf 8120901717) (lf 8120901717)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 9371927861033094037534) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105521) (lf 8707493781512778776584) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 108861986488346) (lf 17114587355) (lf 17114587355)) (lf 3227973)) (node (node (lf 29140078370853) (lf 8043735281518988918842) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710789) (lf 135249057988616) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399170220) (lf 135253084520516) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 7822320290746845429784) (lf 92918464454789) (lf 92918464454789)) (node (lf 168229171789875) (lf 725164211931660302) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 8707773007988211138574) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025498287898684)) (node (node (lf 7674638256168252850312) (lf 9298077833243826683932) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 115459526115378) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 84672461881366) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 102814874558611) (lf 9371783753541599313964) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111478853765) (lf 1062924286098046984) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 107763145932836) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490125)) (node (node (lf 1425576) (lf 9372026966613175435342) (lf 1425576) (lf 1425576)) (node (lf 121509793800333) (lf 82472767504396) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200706608) (lf 134156257230956) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 5756068777307456864272))) (node (node (node (lf 42334217707533) (lf 6641539521041959993372) (lf 42334217707533) (lf 42334217707533)) (node (lf 134152768102564) (lf 10804936724) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098999269854716114) (lf 1062931982679457812) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1056895)) (node (node (lf 47830836387863) (lf 6862963501421172195358) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 1098987171535028294) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253801626) (lf 9002893895968383074326) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260709)) (node (node (lf 103914386186381) (lf 8043618181331607306286) (lf 103914386186381) (lf 103914386186381)) (node (lf 117661570228418) (lf 7453223270889304653832) (lf 117661570228418) (lf 117661570228418)) (node (lf 974919) (lf 909834881834975282) (lf 974919) (lf 974919)) (lf 3473761)) (node (node (lf 163831125229612) (lf 10805583892) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027448519) (lf 107761535320076) (lf 14027448519) (lf 14027448519)) (lf 1675407238955171892) (lf 7526983229984559317008))) (node (node (node (lf 918828892453732493) (lf 7527046286976412385308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 882794047717539862) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 11006148628) (lf 122609976631495) (lf 122609976631495)) (lf 3326211)) (node (node (lf 118208171532435) (lf 7896044219945569435678) (lf 118208171532435) (lf 118208171532435)) (node (lf 499761) (lf 1108000967859552338) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 8707601877799440515098) (lf 14832804045) (lf 14832804045)) (lf 3227955)) (node (node (lf 87421577519247) (lf 8855274924974350483510) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663051) (lf 107761266884616) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1098993765584617522) (lf 62129722466349) (lf 62129722466349)) (lf 3342709)) (node (node (lf 130303739076749) (lf 891801246032773128) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 9529622542) (lf 5436448785) (lf 5436448785)) (lf 69827109511255) (lf 9371846788543219826704))))) (node (node (node (node (node (lf 1597573) (lf 6346382606463792283672) (lf 1597573) (lf 1597573)) (node (lf 1062952877965025420) (lf 1098966828892192776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448521) (lf 7748308128972945932302) (lf 14027448521) (lf 14027448521)) (lf 136905775538359)) (node (node (lf 25840603766799) (lf 6862972507520915324956) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 1157559254720086038) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 129749620244500) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 963870386017198226) (lf 9371783745845017919518) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564849) (lf 15839010924) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 891797393312727066) (lf 6376087639) (lf 6376087639)) (lf 3522871)) (node (node (lf 8191210140627843072142) (lf 7896161326730020814902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120410416455883) (lf 7748542312855034740744) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 15838576690) (lf 132507057873101) (lf 132507057873101)) (lf 3449251))) (node (node (node (lf 1122313) (lf 7379481339386699038744) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 1157532865769537548) (lf 7583703081) (lf 7583703081)) (node (lf 133604958691475) (lf 945833992576712718) (lf 133604958691475) (lf 133604958691475)) (lf 16712130805)) (node (node (lf 26939175854093) (lf 7600896313666168111132) (lf 26939175854093) (lf 26939175854093)) (node (lf 104466222637210) (lf 909817295487451172) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 1099008059235991572) (lf 14564384981) (lf 14564384981)) (lf 3522833)) (node (node (lf 1269787) (lf 8043618178033072422952) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 639585917232857096) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 115459056353306) (lf 17114587343) (lf 17114587343)) (lf 3342663)) (node (node (lf 160532187676709) (lf 9372026955618059157562) (lf 160532187676709) (lf 160532187676709)) (node (lf 100344237589254090412032012) (lf 7748272099076415275020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16174932143) (lf 134153707094086) (lf 16174932143) (lf 16174932143)) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 8855355973274968883224) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140480991253) (lf 78073983025166) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 9003074035555431710734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153060609204256988)) (node (node (lf 115459056910483) (lf 9371909845535072895004) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107357) (lf 1318962) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625000986) (lf 9076536757075279380502) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3375389)) (node (node (lf 981886983952629915) (lf 9298113870836938735660) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 954875284410613892) (lf 675614714251886600) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1810649) (lf 7748542328248197529636) (lf 1810649) (lf 1810649)) (lf 3277139)) (node (node (lf 1333096279248805896) (lf 9372026971011221946454) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8707800064226900869260) (lf 7748371178268217606156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974481) (lf 7895891089861657165840))) (node (node (node (lf 86321394720901) (lf 7822131141761518780444) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258007) (lf 115459526115348) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 909811792090447892) (lf 48934106587207) (lf 48934106587207)) (lf 2105597)) (node (node (lf 47832447049751) (lf 8043564129339985739806) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 13288611910) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 7748542320551616135190) (lf 8389369947) (lf 8389369947)) (lf 3506473)) (node (node (lf 990895282853224588) (lf 8043618184630142189620) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912455614661) (lf 882780298319118344) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644964552) (lf 13153894450) (lf 16644964552) (lf 16644964552)) (lf 3244397)) (node (node (lf 1417261) (lf 725157614459142152) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 8707809035685718540300) (lf 14966972619) (lf 14966972619)) (lf 139104933028053) (lf 9371720687753653223440)))) (node (node (node (node (lf 11074084997) (lf 7895909108658213191704) (lf 11074084997) (lf 11074084997)) (node (lf 3288719375) (lf 17248092168) (lf 3288719375) (lf 3288719375)) (node (lf 14027432081) (lf 8707556835206096961550) (lf 14027432081) (lf 14027432081)) (lf 140204310421719)) (node (node (lf 9961593097067841052678) (lf 7379508363183486566428) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416622761) (lf 738678859909857306) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 945863679390810132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 13745439023113) (lf 8855355976573503766558) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 16510099574) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 1098962979258777626) (lf 8523604055) (lf 8523604055)) (lf 3440961)) (node (node (lf 270361) (lf 9372026953419035902006) (lf 270361) (lf 270361)) (node (lf 8634058124478226456770) (lf 111059801817096) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091565) (lf 108864805060676) (lf 139104396091565) (lf 139104396091565)) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 7822230218754297856024) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879702673) (lf 1157554856002420748) (lf 11879702673) (lf 11879702673)) (node (lf 133605361344659) (lf 9529868302) (lf 133605361344659) (lf 133605361344659)) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849072140) (lf 9150422815860589019164) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 1157559255659610148) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 16375513108) (lf 14564368585) (lf 14564368585)) (lf 3326229)) (node (node (lf 50031738740763) (lf 7822230229749414133804) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857270853) (lf 8707502788712033533960) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 135250265948186) (lf 778329) (lf 778329)) (lf 3539273)) (node (node (lf 99517413499013) (lf 9298113888429124780108) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 76969169551372) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114456239) (lf 129755928952906) (lf 17114456239) (lf 17114456239)) (lf 878304192388087836))) (node (node (node (lf 900803498022609028) (lf 9372026936926361485336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325524299813) (lf 10805690382) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330785989) (lf 135249460641806) (lf 121510330785989) (lf 121510330785989)) (lf 9445872510601273245884)) (node (node (lf 46732801187861) (lf 9371927859933582409756) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 1157559257807093828) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 909809593067388950) (lf 121510733373595) (lf 121510733373595)) (lf 3490077)) (node (node (lf 15944730714125) (lf 9298140892434703007788) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528711) (lf 693629112761401352) (lf 4899528711) (lf 4899528711)) (node (lf 2105561) (lf 8707809048879858073636) (lf 2105561) (lf 2105561)) (lf 3424597)) (node (node (lf 11342749833) (lf 9372026973210245202010) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 891789696731332620) (lf 1695823) (lf 1695823)) (lf 135256306770130) (lf 7379400270195359711248))) (node (node (node (lf 95118293049477) (lf 9150296715071022415900) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819292311) (lf 141303619682324) (lf 12819292311) (lf 12819292311)) (node (lf 65427317907479) (lf 1107970178647539732) (lf 65427317907479) (lf 65427317907479)) (lf 3187075)) (node (node (lf 10256777044239291965446) (lf 6863008537417445982238) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 13557309514) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 9002956946363166375958) (lf 8389369933) (lf 8389369933)) (lf 3260715)) (node (node (lf 52228882915351) (lf 9371864822732938641460) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399367) (lf 1062924286098292744) (lf 14027399367) (lf 14027399367)) (node (lf 136355549610152) (lf 13288128562) (lf 136355549610152) (lf 136355549610152)) (lf 3408241)) (node (node (lf 59926403915789) (lf 725164211529007112) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439662223) (lf 135249326424076) (lf 122609439662223) (lf 122609439662223)) (lf 1135043461982863572) (lf 8043618164838932889616)))) (node (node (node (node (lf 13221798021) (lf 6862900447727854010392) (lf 13221798021) (lf 13221798021)) (node (lf 12819226767) (lf 725162012774154252) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 7453223274187839537166) (lf 50033618231379) (lf 50033618231379)) (lf 1144050661371822294)) (node (node (lf 113811198828687) (lf 9371756723147742019612) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 1062938033081122842) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1098987168514752532) (lf 5973401673) (lf 5973401673)) (lf 3326221)) (node (node (lf 84626873552489231146975240) (lf 8855419026968287068190) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515681) (lf 630578717978099720) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 9076680874462378754074) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 1319065) (lf 8043699252721969889338) (lf 1319065) (lf 1319065)) (node (lf 1053962173398212802) (lf 115457848393736) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399415980) (lf 115461874925636) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3416479))) (node (node (node (lf 9740061028098951421958) (lf 9371765728147973521432) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32439284441139) (lf 17248124940) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 8707754993589701623822) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 14020102025498824900700)) (node (node (lf 97316511015053) (lf 7822338307344378200092) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 107762944606258) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 7231817313704694988822) (lf 16711884953) (lf 16711884953)) (lf 3408153)) (node (node (lf 1270064576834289691) (lf 9371765739143089799212) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 178126521466949) (lf 738665108095533064) (lf 178126521466949) (lf 178126521466949)) (node (lf 729169) (lf 1107975676205875236) (lf 729169) (lf 729169)) (lf 3342667)) (node (node (lf 98967590576260) (lf 9298140910026889052236) (lf 98967590576260) (lf 98967590576260)) (node (lf 130306960629963) (lf 1107962482066096140) (lf 130306960629963) (lf 130306960629963)) (node (lf 139654084542638) (lf 129756465823826) (lf 139654084542638) (lf 139654084542638)) (lf 981891933633462330))) (node (node (node (lf 1155085) (lf 6198817663272125448220) (lf 1155085) (lf 1155085)) (node (lf 103366442524836) (lf 141297579147284) (lf 103366442524836) (lf 103366442524836)) (node (lf 134705007206597) (lf 882787994900283412) (lf 134705007206597) (lf 134705007206597)) (lf 17114783967)) (node (node (lf 1237015) (lf 6862945487022662680606) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 945864784204152902) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867210) (lf 10066739222) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 9372062976718496792620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 84671522357256) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 134151425392676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375457)) (node (node (lf 1384585) (lf 9372081032898448162936) (lf 1384585) (lf 1384585)) (node (lf 114912858300615) (lf 1098955282677383180) (lf 114912858300615) (lf 114912858300615)) (lf 66528305913909) (lf 6346391609265000529936))) (node (node (node (lf 774704907479523460) (lf 7379454319987958022172) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655833) (lf 725164212468531222) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 909817289648668692) (lf 119311441748119) (lf 119311441748119)) (lf 3260675)) (node (node (lf 118208171548823) (lf 7527109338470707314718) (lf 118208171548823) (lf 118208171548823)) (node (lf 516153) (lf 1098993765584617505) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 135249997512726) (lf 14832853197) (lf 14832853197)) (lf 3457327)) (node (node (lf 86441664369572614550798358) (lf 9372026952319524274228) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14564270277) (lf 7305793433487435923464) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1107996566926999602) (lf 1941613) (lf 1941613)) (lf 3506545)) (node (node (lf 130304007577741) (lf 141296371384328) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965263) (lf 945833992576466958) (lf 7583965263) (lf 7583965263)) (lf 1135043461982617780) (lf 8043681215233716191248)))) (node (node (node (node (lf 4764803079) (lf 6641602569237720039448) (lf 4764803079) (lf 4764803079)) (node (lf 3288719377) (lf 738678858970333196) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 90169483231246) (lf 120410953392339) (lf 120410953392339)) (lf 1144050111280234678)) (node (node (lf 927837191354318991) (lf 8043600157037493141532) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341787) (lf 17248239642) (lf 4228341787) (lf 4228341787)) (node (lf 5973385241) (lf 1107996566926999572) (lf 5973385241) (lf 5973385241)) (lf 3408145)) (node (node (lf 972865490711134344) (lf 9372026940224896368670) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 2105505) (lf 76974940848136) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 7748542322750639390746) (lf 14967070879) (lf 14967070879)) (lf 3260741)) (node (node (lf 1315079681447624741) (lf 8855419042361449857082) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 42336231399437) (lf 639588114242846732) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161551) (lf 9076707920249398837318) (lf 16175161551) (lf 16175161551)) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 7896107267041817853976) (lf 110510650499205) (lf 110510650499205)) (node (lf 168229171806259) (lf 1157509776159227918) (lf 168229171806259) (lf 168229171806259)) (node (lf 46734814781461) (lf 111060204470286) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792886373586534460)) (node (node (lf 7674638256168252833928) (lf 8043708243428550230044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 129753177489458) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 738672805616582678) (lf 52232909905995) (lf 52232909905995)) (lf 3522841)) (node (node (lf 120407060603027) (lf 7896125292435443646508) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289221) (lf 1098953083653881864) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 7453376408669798318116) (lf 1827037) (lf 1827037)) (lf 3359055)) (node (node (lf 1491112) (lf 9372081009808703979598) (lf 1491112) (lf 1491112)) (node (lf 130305886822541) (lf 693631311784656908) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132188794928) (lf 135255768875116) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6346364587667236257808))) (node (node (node (lf 42334217805837) (lf 6862900449926877265948) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036538020) (lf 17247387668) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098997070630109380) (lf 1098960780235292692) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1056893)) (node (node (lf 30238247673863) (lf 7527046288075924013086) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228243487) (lf 1157559257941311558) (lf 4228243487) (lf 4228243487)) (node (lf 990912328639266970) (lf 107762206408726) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309861)) (node (node (lf 121506572230797) (lf 9372080992216517935150) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 7748371176069194350600) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 945863679390810162) (lf 16712081609) (lf 16712081609)) (lf 3490145)) (node (node (lf 163831125229612) (lf 134151224172660) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858267791) (lf 8707754992490189996044) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320629) (lf 7895918111459421437968))) (node (node (node (lf 918828892453707908) (lf 8043555121041219354652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 945844442500841494) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 107756703334420) (lf 135804653068499) (lf 135804653068499)) (lf 3350935)) (node (node (lf 118209782145171) (lf 8043618172535514284062) (lf 118209782145171) (lf 118209782145171)) (node (lf 466993) (lf 14094180434) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 9002749782979330211866) (lf 14832803997) (lf 14832803997)) (lf 3277107)) (node (node (lf 105014032031887) (lf 9297996782744185028662) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081294923) (lf 7748524298456525225992) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 1108000964973576242) (lf 68726792233005) (lf 68726792233005)) (lf 3252619)) (node (node (lf 130304812884109) (lf 909815644542287880) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965257) (lf 5682272792713718054926) (lf 7583965257) (lf 7583965257)) (lf 69827109511223) (lf 7896125277042280857616))))) (node (node (node (node (node (lf 1597587) (lf 6862891440528599253016) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 1157559253780561928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174948559) (lf 82472901722126) (lf 16174948559) (lf 16174948559)) (lf 140204444672215)) (node (node (lf 43432789811215) (lf 7379481341585722294300) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 1157560354231730198) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 134148203626516) (lf 122609976533143) (lf 122609976533143)) (lf 3547567)) (node (node (lf 963870386419859607) (lf 8043681222930297585694) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564833) (lf 17248911468) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 909811792090644506) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 1318945) (lf 9371900852629469298742) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 8707773004689676255240) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639725) (lf 1108019656671526962) (lf 139104127639725) (lf 139104127639725)) (lf 3473785))) (node (node (node (lf 13745036271623) (lf 6862999526919656341528) (lf 13745036271623) (lf 13745036271623)) (node (lf 7583703057) (lf 891801246301208588) (lf 7583703057) (lf 7583703057)) (node (lf 133605361377491) (lf 1062927584633176078) (lf 133605361377491) (lf 133605361377491)) (lf 16712130777)) (node (node (lf 26939175854089) (lf 7822257242551085383708) (lf 26939175854089) (lf 26939175854089)) (node (lf 104466222637210) (lf 945846092506480676) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 1108015258624950292) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 32437673631771) (lf 9372026945722454507560) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 7231763262812585050120) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 9076861018447473901594) (lf 14966972575) (lf 14966972575)) (lf 3424585)) (node (node (lf 99517413531813) (lf 9372080998813587701818) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114897932) (lf 8707502790911056789516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114685647) (lf 135253218738246) (lf 17114685647) (lf 17114685647)) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 9298077831044803428376) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412517) (lf 891801246435426318) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400518164) (lf 129751902421006) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153060609204256956)) (node (node (lf 29139004497941) (lf 8855419025868775440412) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058221) (lf 2105394) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955624935450) (lf 90170020102166) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3391773)) (node (node (lf 981886983818403986) (lf 9371900847131911159852) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 9002920925262728740900) (lf 1810641) (lf 1810641)) (lf 3293523)) (node (node (lf 10920724719606218129416) (lf 9372062999808240975958) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8707854109071898132620) (lf 9002749775282748817420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691) (lf 9371630615761105649680))) (node (node (node (lf 112709673787525) (lf 7895918118056491204636) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544570728470) (lf 141301337702420) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003847) (lf 945840589646282772) (lf 65426781003847) (lf 65426781003847)) (lf 2105593)) (node (node (lf 10256632915856673923078) (lf 6862999530218191224862) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325087) (lf 17248600134) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 9076707893861119770646) (lf 6241869853) (lf 6241869853)) (lf 3522857)) (node (node (lf 1302559) (lf 7822338320538517733428) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 891787497708077064) (lf 119310502125765) (lf 119310502125765)) (node (lf 16644964520) (lf 909835981346619442) (lf 16644964520) (lf 16644964520)) (lf 3309933)) (node (node (lf 3020201997) (lf 88519813005320) (lf 3020201997) (lf 3020201997)) (node (lf 122609439694991) (lf 115458116829196) (lf 122609439694991) (lf 122609439694991)) (lf 139104933028021) (lf 7379508356586416799760)))) (node (node (node (node (lf 13221568645) (lf 8043483061248158040088) (lf 13221568645) (lf 13221568645)) (node (lf 4228243471) (lf 725157614727577612) (lf 4228243471) (lf 4228243471)) (node (lf 16174948553) (lf 9076491716680959082510) (lf 16174948553) (lf 16174948553)) (lf 140204310421687)) (node (node (lf 9961593105863934074886) (lf 7527082315773431414812) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16711622837) (lf 882794047985975322) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 1107993268392067092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 31337759301653) (lf 8043708244528061857822) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548449) (lf 17248993398) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 1107970178647736346) (lf 6376054815) (lf 6376054815)) (lf 3473729)) (node (node (lf 270353) (lf 9372062982216054931510) (lf 270353) (lf 270353)) (node (lf 981897982156300482) (lf 8707809033486695284744) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507057627309) (lf 9002920942854914785348) (lf 132507057627309) (lf 132507057627309)) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 9297969744653746339864) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 1098966829160628236) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056162730178) (lf 7305793436785970806798) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2072701)) (node (node (lf 82209907429036952849072136) (lf 9297996768450533867548) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 1157560355171254308) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 16509747220) (lf 14564368537) (lf 14564368537)) (lf 3211543)) (node (node (lf 1270046982769180699) (lf 8855247897879028072492) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1459212463857270853) (lf 9002650693891923230728) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 891802890870865956) (lf 778321) (lf 778321)) (lf 3162443)) (node (node (lf 98967590600869) (lf 8855401037858544992332) (lf 98967590600869) (lf 98967590600869)) (node (lf 121509793849541) (lf 945832893064839180) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084772046) (lf 134153975529546) (lf 139654084772046) (lf 139654084772046)) (lf 981891931620196380))) (node (node (node (lf 900812294115631236) (lf 9298275989428408090648) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987297813) (lf 88520752545812) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 693636807732150292) (lf 134705007206611) (lf 134705007206611)) (lf 1720445434923499582)) (node (node (lf 1243022086335823893) (lf 9372026939125384740892) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091053) (lf 13154656324) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 945838390623223830) (lf 122610245066955) (lf 122610245066955)) (lf 3359007)) (node (node (lf 51129237069845) (lf 9371927868729675431980) (lf 51129237069845) (lf 51129237069845)) (node (lf 5839118407) (lf 7453178234893030866952) (lf 5839118407) (lf 5839118407)) (node (lf 1777825) (lf 115459727441956) (lf 1777825) (lf 1777825)) (lf 3539285)) (node (node (lf 1384613) (lf 9372081016405773746266) (lf 1384613) (lf 1384613)) (node (lf 43435743043599) (lf 909804095509250060) (lf 43435743043599) (lf 43435743043599)) (lf 2007157) (lf 7895909104260166680592))) (node (node (node (lf 112710479093893) (lf 9297870667660967264284) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577454263) (lf 141303753916436) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 10334978068) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 87421443301523) (lf 8043600158137004769310) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 17248632906) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 115458787917846) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 34636696870927) (lf 7822347327737772490804) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564270279) (lf 1098953083654127624) (lf 14564270279) (lf 14564270279)) (node (lf 1941739) (lf 945866977925742642) (lf 1941739) (lf 1941739)) (lf 3441009)) (node (node (lf 90673421238059478307602444) (lf 1157509775756574728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893165199) (lf 738668406630416398) (lf 13893165199) (lf 13893165199)) (lf 1135043461982863540) (lf 9371783738148436525072)))) (node (node (node (node (lf 882795696314450053) (lf 7379409281792660979736) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1564847) (lf 1157507577001721868) (lf 1564847) (lf 1564847)) (node (lf 185823237144659) (lf 7748371179367729233934) (lf 185823237144659) (lf 185823237144659)) (lf 1144050661371822262)) (node (node (lf 95668115996815) (lf 6863008536317934354460) (lf 95668115996815) (lf 95668115996815)) (node (lf 1531963) (lf 1098966830100152346) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 13288128532) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 84628054252200188107210772) (lf 9150566932148176764958) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105529) (lf 7305541231908302716936) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 107762474844186) (lf 14967070935) (lf 14967070935)) (lf 3178821)) (node (node (lf 1319057) (lf 8043708259921224646714) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 129751499767816) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 129755526299716) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3441021))) (node (node (node (lf 9740205152083657170950) (lf 7379535382582227583000) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1378133375436881971) (lf 88520215658510) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8929206034056095482002) (lf 108861181181966) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025498824900668)) (node (node (lf 6493974569610265067656) (lf 7896125283639350624284) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 141300398063666) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 7453178242589612261398) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 87421711769747) (lf 7527109346167288709164) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747322053) (lf 74770146295816) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 11006263332) (lf 1056857) (lf 1056857)) (lf 3391821)) (node (node (lf 12282355881) (lf 9372026965513663807564) (lf 12282355881) (lf 12282355881)) (node (lf 121509793849485) (lf 9395404812) (lf 121509793849485) (lf 121509793849485)) (node (lf 139653681889454) (lf 134154512400466) (lf 139653681889454) (lf 139653681889454)) (lf 1144046259834699888))) (node (node (node (lf 24740957921293) (lf 6346391615862070296604) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 90170758299668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002018649834406084) (lf 909809593067159572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153061708849987774)) (node (node (lf 17044108140551) (lf 7379454321087469649950) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341791) (lf 1157540566243360838) (lf 4228341791) (lf 4228341791)) (node (lf 8191345281055680184474) (lf 7305793441184017317910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 9372080991117006307372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113263121064130) (lf 738665109035188232) (lf 113263121064130) (lf 113263121064130)) (node (lf 1990891) (lf 135250937036836) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 11342749833) (lf 88519813898248) (lf 11342749833) (lf 11342749833)) (node (lf 14027448523) (lf 1107962482066341900) (lf 14027448523) (lf 14027448523)) (lf 68727329169461) (lf 6862900443329807499280))) (node (node (node (lf 918820095555379332) (lf 8043537106642709839900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639543) (lf 738678859641421846) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415303) (lf 945846087204503572) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 118209782161559) (lf 7600896314765679738910) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 1098993768604794962) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 7453223280784909303834) (lf 16980353243) (lf 16980353243)) (lf 3162419)) (node (node (lf 86441664369572614550798350) (lf 9372080995515052818484) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13490495625) (lf 8707745983091911983112) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 13556596786) (lf 68727060930637) (lf 68727060930637)) (lf 3539313)) (node (node (lf 103915460010125) (lf 882794046778015752) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 1062927584632930318) (lf 5436465169) (lf 5436465169)) (lf 2023543) (lf 9150485859658302554128)))) (node (node (node (node (lf 1543626759) (lf 7527046284777389129752) (lf 1543626759) (lf 1543626759)) (node (lf 3288702993) (lf 1157515273583230988) (lf 3288702993) (lf 3288702993)) (node (lf 133605092925651) (lf 882783596854001678) (lf 133605092925651) (lf 133605092925651)) (lf 113643749955258445950812216)) (node (node (lf 113261375897743) (lf 9371765730346996776988) (lf 113261375897743) (lf 113261375897743)) (node (lf 3959840795) (lf 882795697723179044) (lf 3959840795) (lf 3959840795)) (node (lf 8120901705) (lf 13556596756) (lf 8120901705) (lf 8120901705)) (lf 3440913)) (node (node (lf 972878685320454294) (lf 9372080983420424912926) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9445588753034933305504) (lf 5534662808028219293704) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 9076707896060143026202) (lf 14967038159) (lf 14967038159)) (lf 3293509)) (node (node (lf 1315079681447624741) (lf 9150566947541339553850) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551710733) (lf 6051171644292049518604) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175161519) (lf 111063962566726) (lf 16175161519) (lf 16175161519)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 8043681219631762702360) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482805) (lf 738678859104550926) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 8707809036785230168078) (lf 64327135158293) (lf 64327135158293)) (lf 139104664527069)) (node (node (lf 10403111059) (lf 8043735265026314502172) (lf 10403111059) (lf 10403111059)) (node (lf 8389107741) (lf 141303082745906) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 7453223278585886048278) (lf 52232909905947) (lf 52232909905947)) (lf 3244315)) (node (node (lf 120407194820755) (lf 8043699245025388494892) (lf 120407194820755) (lf 120407194820755)) (node (lf 954875284611965122) (lf 9126969352) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827033) (lf 8707755005684329529380) (lf 1827033) (lf 1827033)) (lf 3457359)) (node (node (lf 1491118) (lf 9372026969911710318676) (lf 1491118) (lf 1491118)) (node (lf 130306960629901) (lf 84671790792716) (lf 130306960629901) (lf 130306960629901)) (lf 1657395039200477232) (lf 6862873421732043227152))) (node (node (node (lf 1207006483456327693) (lf 7379409283991684235292) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1098981675520925860) (lf 107762944606228) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 10066509844) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1056889)) (node (node (lf 47830433718279) (lf 8043555122140730982430) (lf 47830433718279) (lf 47830433718279)) (node (lf 8523341871) (lf 1107994370789785670) (lf 8523341871) (lf 8523341871)) (node (lf 999919527894007962) (lf 7453376400973216923670) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326245)) (node (node (lf 121508719730843) (lf 9371765743541136310324) (lf 121508719730843) (lf 121508719730843)) (node (lf 40136939708425) (lf 9002749773083725561864) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081577) (lf 1062957271447273522) (lf 16712081577) (lf 16712081577)) (lf 3514795)) (node (node (lf 19998818348) (lf 1319041) (lf 19998818348) (lf 19998818348)) (node (lf 122609439695047) (lf 108861046964236) (lf 122609439695047) (lf 122609439695047)) (lf 139104664576213) (lf 8043492064049366286352))) (node (node (node (lf 7527046286980976582788) (lf 8855211860285916020764) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825541145) (lf 1157540563022135318) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 108856349179924) (lf 135804116164807) (lf 135804116164807)) (lf 3416479)) (node (node (lf 118209782210711) (lf 8855274911780210950174) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056825) (lf 17248698450) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 9076536759274302636058) (lf 16980353229) (lf 16980353229)) (lf 3309875)) (node (node (lf 8191075032088930599054) (lf 9371846809433940754486) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 181424653697099) (lf 8707754990291166740488) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639378441600868428) (lf 14093533234) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3375481)) (node (node (lf 846773498580074636) (lf 945844441561317384) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 6051207674188580175886) (lf 5436416017) (lf 5436416017)) (lf 8121147479) (lf 9372026932528314974224))))))
set_option maxRecDepth 524288 in
private def p27013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x395e4bf889f11e22c042dd80250cc61ecc2a8854d0a920c7418b83371c620f04534812308b220d42e4810d0ab22a0c1c38e4291e3198c333898f0cca26442a685490b9e17444c3833708c1227e2dd802512fe198c334898d0cca26442a8854d0a9215e473e89351cbe1fac72b83cb00aa01cc44f8e6b130e39bc73b88f09cdf16ec01286630cce263c2a6831d062e128c74048f18cca198c4c882bf09e219a44c68401044e063c333898f0cb20c744784e6b8cca198c4c882bf09e219a44c68401044e063c333898f0cb20c742e8849b11e3188c3c087830cfe1a04363869f0eb2055c056853b024a05c40408e3b11e1395e3318669131a19944c88579126a39f42dd80250cce263c32c854d0a920c7418b831106520cdc4c385d1093613a431187810cfe1d2c2238123106a03247354dfb8cc619a44c68665132215dc4bf8a2d00b2393c44f45bb92fe198c333898f0cd2263433289910f6615442a685490b7615e42bb8935130639f473a8e710796015403580730fd6227c0c7822709e20afc72b869d0cfe1b1c0ab81591cde116424b84a3131620d42108dfb1ce539f63318667131e153418e8317050639f4740c123106939d63318667131e261c24d866513221744334898d0b7615dc4c18579126a25fc32c831b0622188c3c186810d3e39d472f8a070fd6089c2fa8e571cff082473dc1a70acd39d63318667131e261c24d86651322174432c86230f061a0434f8669131a16ec2bb89830af224d44bf85510a9239d472b83770795395e02a806b0fd6063c72b45bb92fe198c333898f0cd2263433289910cb2280c73a85bb0ede1a043c18e7d1cf6261c2e8849b0c4539ee3318667131e25fc5018e7d0cd2263473a85bb0ede1a043708e7b094620d402481c5124539f614082831246012441a4e7b92fe280c1bb86630cd2263473a85bb0ede1a043c18667131e19642a685491cf3188c73bc5cf08c116ee3318669131a19642dd4e75844a089c49180470fd539ce2a6831d062e048a738c97f0cc619a44c6866513220cdc4c1857706ee280a737c12512fe198c333898f0cd2263433289910cb215442a68549063a0c4423081610b9e227c3118e65029a1e0c2bc85770d0224d44c1869f079601ac3f58e67844e395e20080b092ff15bc3318667131e19a4332854d0a92164c72b8e670936127c4c3897f066e1162736c22708021702734c2b90c79399e72b86690cca15bc2c985950cc6152418e83111cce39a4735c89f00e60592734c5750cc6199c4c78669131a19944c886590a9a0c7418b84f1057e18f4732879305fa0a04141867f124620d43b681230b8201241fe897e9ccf198c333898f0cca26442a685490b9e174422d89869ccb0afc27886230c7a398e3c08e618f2a1e4a72fc551063a0c6c03580bc9caf395c72e4e5b9cb60cd272ec6670cd2159a72dc7210dbe069272cc6dd0e3f1d4c38f4e578cd219942b785950cc6199c4c789910f660c5c72a825712be174c5854e558b92156235ec6870d79394e70287809ca328b40f38aa89c9f152418e831102c9393618883090549392e33486650ade164a724c41b0e8b00043a2876b0ce9391e0bd81429c8b04343f0c001006e1a2c335478d873a079c05187e08d171e343454e4389020d6a720c0c3001138fe12781a4910338fc15982af110138fe43c82bd115d38f670d870c9c63102c7184e1f8a82198c70f4e3b861215040c1413b8276002271cc19302c138de29d86530f3e1d5271ac193058a0b8c18f4e3384520812718c33706f138be256845a9c5b0c8420285191c5238842aa8385095a0d12512ca23144a0c7a715c33709f60f0a714c4f309ea0d1252cca5914ae0c7a713c70b060138862028e210aa9389619083429c2b38541804e238b8e185a710c36707e5387e1f985730b61387634387609c371a043c14e198f2a1d2a3aec6850eba14ea70bc2bd0e7713b42be81ef074e1bcc3af873a9c2b1c243cfc7a10f3d1abe3c786ae9c2708bc16381a7143b287c50e831e9c2308bc16381a703fd2ac65588ab3063d383e0ca81210a9a0c7a12bc1a7058e095a376c76b0dd938361cb837e824306540904e0b8702382637587428d331df434c4e07872e0e02329c65b0ca538163ca86c69c0719842df8e0186021dc43b9870e9bff1e8439e435b86460d6a3b1c78d0ec51ac63b586b09bfb15242a0831d061204fc26c80c1030137ee2a885490012003c6fcc00b0795374e18d8311002a004c10446f18cf2078a35fcdd30d7d19f633e86f08cf31bbc33bc0010cf219da6e7c3831b9e078a34bc78f0d2d37de24081089beb130c6eacdd5070519c633880008e63003c00446eb8efa1cc2339c6eb034219cc36c46df8cfa1b7a6f9c32500260ecc1a24df18cd2199418d831100260ecc2c9820100f937be36b86e89bdb372c3a04dc38002370c0d246a78f1a1a9a099c14d026537ae11d8de308311d1e3a987469bd31dac3a24de786d215926f2c41b047a378e3a387530dfd378600980089bbf05340694ddd819629b26edc6f70daf1e3436b4dd9848e08ea347c78d0d1d375e3b586fc9bab00043988dd38efa19c26e8cdcd0661373e37787338ea61cca6e6c72f1b971e3438b4dc98cce198c23f86149b8f068c6e2c0011b871b5c3c6866a8e471e3c3914dc18efa1baa6dfc481086d272e2bd857d1395) (q (ReplayFast.packedGroup 6 0x1e04131c6590c4505d633186670cd2274407980f1138a18041d3413984fa062c25180c7022d03ee33286630cd2274c33389d100aa1c14426818d09460a0c56189750272098c09c82670cc619a407d891d0e0a21340c687b70a920c741888161024a04ec7118009134a1e4409e82d70d122734367850b02e9388e33286630cd2274c33389d1158625d42e982b904ce1edc32c8009027a39ac4e641398cca198c33489d30cce274456189750ba6099c07d891d0e0a213414184a300aa1edc32c83170612035406d80d9138a0e9c13985f70c22187c3c0867f0d8e394c4678e230012030c2f781389ca7063427880c71d21388e2a4831d0622058256ec12915391b8e3b986e2959b06347454ac3862e0c4472b82549583199c3318e2292bf199c33284510b9217b2386c30102321c3435bc7850d6d099e33186690e0a213418b83110022004c133868184aa39ba133c6650cc619a44e9866713a215342a4831706223a9a07dc6690cc619944e987b70cce274418b8311061203ec133827301f20024008801304aa25d42e98e6f1551099e33186690e0a21343db83170622099c0048de10022002c12a86810b9637244af4703959a2b72340c6670cca15342a4813908b217d2133c6630cd20c242a0831d01f609c40c081250bee199c4e88705109a0a0c251818d00aa19944e98659112a030c467813909e20afc2e781571ca6187a07dc6630cd21c14426866701f6185c2e385cb02731994331866913a6199c4e8854d0a920c5c188825908b62b0207dc3a70cc6199c33489d10e0a213414184a3031a015433289d30f6e152418e8317062203ec00480110016004c12a89750ba6099c06a813902c2098e46784f1018e3a444c681168273035433286630cd2274c18887b701f6002418b801104aa25d415c87030016199c4e88705109a0a0c251818d0cb2154418e831b02f602ec3ff8139022e297451c89e90d6e098c0538681155f1c3418041398cd2198c3db80fb00120c4418b801104aa25d4382884d0cca031c467806d00de04e44a0859b134a25b411a8d8484cf39bc5428a07021a29b207dc6630cce19a44e8854d0a820c7418482670c02271407d848f01860602133c6630cd21c14426854d0a82099c05f80c3150e123c75542678a820c741848267030122562a4831d062204dc0b04703958619a433183170622004412a8aaf14de09144ba426781aa198c333866913a21c144268283094619641888309112a173c30f877f0d121c0c13382d31d3d3ab633f87810c45225633286630cd2274c33389d10a9a152418e83170622030405f825908b605844ba89bf112a174c5364eab81c22712754c3170622097a753c46104be2b064df8ac112e93a962e782589c7b38f41804e1f8cd2198c2a88e1f0b693a660c6811b01622a6635b87850d3d1c1674b8ea50cd2198c33389d101de3a6407980f1017e247446789c5074e186c3008ea115311a1e3c582670d0e1c12752ce9b0cd2198c3db80089d47136c4e64ea186220c240938e9f8542269274ec5cf0ba609644ba4e9b8a9a0c7418b800b02453a662a4831d06223a5c05f81609d2f0c7418b854d023d3a563af86ba959b281c1af8acc9d2715bc2ca4e91857e0562734c5d31cd13a3e29d86a18d6e1e143ac46838d061a82746c56f0b613a2e08d898d02b13a160e681b29bc7199c33286630b8e185430b85ef08c6098411f8b03882e378c11c4abf95062afc18b830904e62c0c13283a692db19a4332866312da3a144e94e8990a218044244e878cce199433189d50c022722742c57b12ad3776334866506360c440ff859a92db19a4331896c936f19a4333856c92db15dc2be895092bf19a433385510a9a0de42b249419cae392c3318669136e19944dc896d0af2257c4a04ac18ba63772554caad15820914536496d9c962afc72b8aa90cc63a0c4b6824514d13a0e18b831104a93a061bb83409cfb39640d14e778cd2199c0ea85669ceb1a1c3524e738ba6031c5364e718636395c3318e4b0cca26e433489b7062208244a085791ca139be33386650a9a15242f785f50b921162735c4e50c71397e2a8831d0636011c05e4e578cce19a40e785669bf70cc456cce590341263e33486670cca17bc2ab8592931b1b1c3ca86b493171a0c3b84987894639924c1c31b062200240d6897f801608224afc31b0622080249ac6690cce159c024856492471e1c394c7730e51225606580c91129227e0088008906b002c00447398e720d8a3d9c19904bd1ce619484608dcf1a1c37343a7874e170633486670ac90e9e4bf86630cce263c334898d0cca26443d9889f130615dc1d389870ba22c042dd8ac90bda1724579843d14d116ee3338665062e0c442fa8345002a09521d3c8350652198c334898d113e260c1fc8665132215dc2768667131e196418b83110b7601541d387370e7219fc341876d0f32170417d8221044a18f449a89230b9e174c4af87eb834e097a2ddc663113e260c2dd80250aa20c7418d80bd1bf61faa41ac5bb004a15342a883790cc619a44c686651322227c4c1857712fe152418e831714d2048c22c8835021a2a0c0608481020923c605f8008913f227c4bf88f116020e5c72b835d12fe198c33386650a9a15042fa85ed047e171c2e48b0315e62afc11c86f70cda1c5c1988ac906d22b6424584671315) (ReplayFast.packedGroup 6 0xc5c02180d5014e383c4268283094619944e986591cc902a62a880fb014a15241e183c70aea198c333866913a20c6c1848311062e010c06a80a71c1e213414184a3063a02f43ff866513a60afc278818b0cb215342a085cf12be18f43c9867f0eae1e0430f85f7091e2714235846d14562804054853a814f029402180d50cca198c33489d3057e13c407d87b70cce274432c85510a9a15242a08025014e26fc382884d09460a0c26385cf04c639c471583c7078615d4228863d0f2619fc3c0861f0bee123c4e2846b08de0d6456b426383161994331866913a613c415f827d04c6055c07d831b062201744a8820501f6198c334818b0cca274c27882bf004a09f4131815700ba25441cb8705109a199c4e884a30506126c0638975098e173c02180d50cb20c5c18485751bba18f40d387930cfe1e0430f85f704e606f2263c6650cc619a44e984f1057e009413e8705109a199c4e884a30506126c0638975062e0c4412c42638cc619a40128705109a19944e984f1057e09f433389d109460a0c24d80c712ea0c5c1888ea50d8e19fc3c086630cd21c14426866713a2128c14182628937062c263427d814a010c06a86690cc615242a0831d061209f2053c0a50086035433186690a92150418e8309014e09f60928181123a04a475140a78cc6199c33489d10cca274c02180d5057e13c42a6831d062e09f2052c04301aa1994331866913a60afc278866713a2153418e83170a1e04940528025014e26fc13ec27d0936062c14180c9098f046c4c68154814f029428786690cc6131c4e684d3008615342a480a708b219a433187b70e61029e26980d50cd2198c3db854d0a92150418e83170612000c6fe811f08b2247442680d901b60e9c4e28273091a18442ac836b07120d02052c6690cc6131c4e6804301aa03ec3db8551063a0c6c18b8311061202f470787ff109a02946fe891d01b2036c1d389c504e618442ac857107160e2410289bb013225044b68087149502963348663014e02944df40a78cc6199c33489d106360c24188831700860354707884d0506128c33289d30cb2174475680a6814b198c33487b7001210e4331866906360c24188831700860354707884d0aa20c7407d80bd0ffe143c26389cd09a61d2c4d4803113c6280402c84191ce21d04052866d13f21c5c19a49278a9a15041ab848c8e9715342a4833b08b1131e3348663098e14144e2804301aa15342a0850713760c2418e850b123a06141f1848d0a1e12dc061814b028e0c44151473b86220c24151470b8bc61562263c50f024a0dec33286630cd2274c15f84f10cce274432c83170622131c3a886890f223a7431c450f8086035433486630a820c741848181123a143c56e89cc8a1f010c06a86630cd2153418e831704fa143c33186690612150402180d5063a060448e854901b6271438589bf083a1362385c0c914a91c1602180d51d2d143e33186690612150402180d5063a0604750891c84fb047c42642679cc6187a077c41d08b102963348663001e0ce419e89a9137e0294077417586220c6c0ff86690cca25042cd896d1ca103de308855880871994331866913a60afc278866713a2196418b8311008619fc3c98e5701ee15d4734863d12ea173c12f40f79cae03ec334866306360c5c18883090412254407b817503d228720bac0f70cc619a407d83110636395c10481eb12a103de33186691cae010c33f87930cca274c15f84f10cce274432c8e690c7a25d42e78ea881eb1aec34287890c4503be33186690aa20c6c18e80fb017a1ffc2a68317024627a4018884c814f198c334855106360c7407d80bd0ffe1e4c3a586c70cca274c15f84f10316199c4e886590a92174424d863d0aea0294748844700b20ca41e58e70814b19a4331854d063a0c5c06481231099010e33286630cd2274c15f818b01f6199c4e886590aa215342a4831d06361ad43c080a512ea010c42684a30506046408b8025019202f44df87ff005e00c449389a9014e06640d3895100ae39e410f8329066e25041fd873a814f196418b831101ed010e2a6831d062e047c07d86630cce19a42a8831d0636029c3ff80bd008601142b640a78cc6199c33489d1014e271407a828101de249a07ac6630cd202944ba80a7138a198c33486590f02199c4e884970a9a0c7418b8311024603d400680f784be173c31140f5862e198c333866913a2125c3db8659062200240ba82590b9e187a077c31d062e153409186630cce19a44e884970eae19944e984f103161edc32c8049007e26a41ff853b0a1e24740778008814f198c334870b0cca274c15f818b0cce274432c80f501ee24741d3827705b60c043318669014a25d4333854d063a0c5c09180a704ce1ffc021856c84cf03ec33486630446087c4938e1112a1029e3348663008a01243ff8223124d029638586d10d6a1994331866913a60afc0c580fb0cce274432c8551063a0c6c13e8139109a099c2968497093e27144d48e9701ea03dc48e83a705b60c040bc808101721ffc05386690cc6153418b82f70446029449381790092247407a8120814f198c334866713a2099c24f89a9092e271429686b50272213413e870b0da219944e982bf031603ec32c8a1701ea03dc48e83a705b60c040bc8223014e249c02489e284cf198c334866713a209f433289d30ba6))) (q (q (ReplayFast.packedGroup 6 0x198c33288530f720c742a68549062223c40b088d30192270c22c80c1001104e633286630cce275418e83170a9a048c42984a30506173c32c86230f121d7c35d818d0442035408c85c10f061e143ac87810f2a1cdc3dc85510a920c6c188832912be0ce4133833713720d0c0b280bd11a6200409c802f00b225dc4948e1101510d0e02183f90cca198c3dc8659063a15242a0831100aa23c40b088d309de14ec1d2837b09ae273c25e84c11525099e33286630f72170419c86590b9e0c7418b854d0246214c33389d50442035407a85490622270c1a280c911a6058405f826686730ce419d85ba8443170433286630cce27542e7831d062e153409188530506196425186230f061e143b7838706d239741a18355137a010c1fa8e6f0cca198c32c8317062209540d38957044216fa1a1c6630cca0c7418b854d0246214c3338342870f17043328663063a0c5c2a6812310a615441bc895f070d0e9e33386630c290e1e2a68541091a199c331834384c6171c30a42638cca198c18b830904c509f6140828312520124429426384e612fc4c840fb89e23a443a5863c8073108c07d83230cd2199433185510a920c7418d831102ca098c05f83431282166c054827d017202f40bd80090cc609f40078039092e1204081434384ce11b2054c6690cca02a44a042678cce199418b831100120cf400a82550be9098e2a4855108460c4418e81650686098c1918267074e0c5c184846d04e6171c2ac86670cc6185433285ed066e249c1c3856f078d098e18e83170a9a047c188854902ca19a433286630aa20c6c4a0859b12da29a45418a2d04c6125c24d80bd140604343e3449b8646003c1b58340892f25b45798a690cc615342a48459159210f4460805d128d0d0e21180fb0cd219942a0831d0612030c4af846d1282166c4b68a2d15920e7457584d302861c140c2426788460984560826712be11b44a0896d0cca19a41a1846d8aa215241e183cb0ae2126a1a1c59b157d099e1308ac1063a0c5c2a6811f062215240b284230b9e010c33386630a82123c13384bf092e15e423688d10686231224bc6670cc625544a483438c020d0a236c261158215342a0848f0b9e108c1888549063a059418b811f04ce12fc0c680fb024a0c8c33486670cca198c32c84970f6e271c06480e113822a0c22c846d0b3512fe33286631d0e0d0c4e444978cb21c5a133c0430cce199433186591046204442888531092131c15e84f104ee15e424b82670c79108e07d85cf0646199c33286630cb215342a48541063a0c6c18b8311040a07fc2ba81650846002405f80c3097e047c3e9881110a2214c27882bf0c7a1e4c33f87810cda0e9c5608277091e212426384970c3d19b6331831d062e0c8c07d8311063607fc2a68423001202fc08f854902ca12fc3e988110316199442984f1057e049410285750b9e196431e879b0d0a1b340ab80c30aa20c24139866d0b8e00942ac80bd0b121f1c02c8940897f03ec1918311063607fc2118009018602fc3338665062e0c2453c8a7f0fde0c4418d82050a9a15041308ac1091e06f4708898f097e39ba3e9c10b06220c6c0ff832301f6108c00480bf01861f4c2a4831d02ca08142ba85cf0cce199433186590a9a1504086866d074e2b04070848f1392271c38b88c48cdb0c4418d81ff0846199c332854d0a920c5c18482730b8e17bc2f68e11087211643368a011bc627d23e9c6670cca0c5c1848a5d14a2299c3e987ef874e09cc3f2c5c71bc610e42f647d384c209945608a6e81eb063414184a301ea045a3dbc4f1057e18f40aa874b8f361cf63af86cc8e2f0a0c4c3470b8b8e1562336c36b00a1131e33386631d1112fe19186670cca17d4236c33706b1108e0d680151cdd0d0e0708a8681f7393407d417582ea2334458812d10e105d623689050252268a0b1c3230ab103ee2a48311063a058c19186670cca15442a0831b01f6136c26c850f0b9205d42f785ed0846002400681ad097e02f41a144bf8aa215241c4849b12be0f2a0bac311063607fc02186650cc6269c49d857902ea39441c4849a81f71524188831d02c60c8c3318551063619b428789a3097e02e471d87ef120a04a450d8a3d00ae01640518087098e39c44f78999040a07fc2c4800d1d0a0f8438580fa897f143c2a48311063a058c33684bf15391c1619186670cca15442a483e3071e0e542ab857106ae17b4344c337079512fe04086630cca269c15f84f11346173c1a380430cb2150418e8309025224140c086c715fe18e426184bf0f222bbc34483e30e7a26641fa83d08d8f0c8c06085c91b7d19b633188b10a1f2a7414f8ac6898f198c4708add129d126e33486650b290d0e33486651282166c4b6834288db04ac093891a8687198c18d8311145a081413ec2630fa601743f2426380b2016c44140fb8a9215441e180a786460da41a140438cd2198c2a4831d062203ec0218165119d02961b5804c808703ec33186690aa20c7418d831706220c2402180d5014e02f470787ff109a02944a0805913c6043450940a98b3625b451640a58cc6199c33489d106360c241888317008603540538e0f109a154418e80fb017a1ffc052866513a602a413185d10ba626fc4ba8e2b135226dc01889e300ae1fac4a842638aa203ec0528549078e15d433186670cd2274418d83090622) (ReplayFast.packedGroup 6 0x4221feca35073e2c1a1fcc087011223921d3c9b5136615e449f43a58316032413f811a870f0b340b2434385a2192a19dc40b09ea155218ec6610b7d0a06332828f0bce18b20b2c19302c9098e15f863a844b003c7404221894e147c202855482ef063c02c84ef02b105860c582bb00ae056209ec247049e31fa09dc0010d7e04ba022c283094614ec350811680730a0411080450102199433187b900860c742a483110072009405980091002098c0c78227080202bc469869b02c204ec44a813d0f4204944d3891f139e1b3c16b850b02ed00e601c83170622198c332854d044a152423089c30cce27541c386630cca0c7418b854d0246214c01c82250a9211844e182210f720c445038a6d019204344698a8511e20582110c2250016004411042818cca198c72788d304c7089401c86650cc615342a48317062211844e18263019a0d0a131c6650cc600e42a682250a9211844e1866713aa0c5c188838714d9089611280390cca198c33389d5063a15442a6854906360c5c188800f002600540b280bd04be048c469880112ee214c0638a6d13d2175401889c3067626aa112c6650cc61ee4004822500721994331866713aa0c742a683170622170453683770246214c13183a4844b1994331831d0a9a0c5c2e083770246214c13189c3019208944694263807215342a4845b084a108406083a704c5099e33486671bcd01fe56c8332808b01fc02285c106e20da4110c0390cca198c18e854d0a920c5c188825f02460884230897710a629b406589c281530a040e3407f808a199433186670cd20c742a8831b00fe200405d83710ac901fe022807f06e201fc00680a103ae013a03fc04500721994331866713aa15342a48317062201fc02a8011015226ac1338a6d06d211841d2c9c3070f17541a1427d8b963722133c6650cc6015405489ab063a0c5c2a6812310a6011401c8549044a234c06489c306d21182054c6630cca0c7418b854d0246214c01c866713aa010c0188387140e099c4f4407f8cc6199418e83170a9a048c429819900721524188816504fa234c06480c7138625dc230807f00ae255c0d38e5c80ff0ca433286630cce275402183170612278c1c3802f135624a419b8e130151011601c86650cc60c742a8854d0a920c6c18b8311008a02ec400807f0246059442988d304fa031c1a1c25912ed09f650989e9014628e203fc0450cca198c3dc831d0a820c2403f891f030a060c13e88f082730ecc03b407f8cca198c09c88d300aa154418d831d008a02ec400866713aa010c2a68541062e048c429827d06860ca41c389ab074a00bc494807f14720214043895d137a0fcc2d58e571be10e9602286630cca154418d831d0176200409c88d306861534021866713aa015418b812310a60ca41c389ab04fa19a44f4807f0acd0e1e2518401044e063c01880b106c61a9438a872c8687198c332831d062e15340918853007215442a4837908c226ac4e18031019227a213ec0390cca198c2a8854d002600441bc82210e0626aa09cc6650cc61ee413e8009002601bc036813912ad09f6332866304fa26ac2a8831b063a011405d8801000600e433286630f720c742a685490a820c5c188812302c2214c47880c3027a00c422d848d139e28044e18415139109f6022854d0aa20de400982250cc6199418d831d017620043dc85490a820c5c1888309024627a40b08853005e23c4494818514a2387c48f80d9036e2642112c0390cca198c3dc831d0a9a152418b8311024605844298009018638bc12c89c3019625da03fc0390cca198c18b831111a6032406389c312ee0cdc12f81a700fd011633286630cce27542e0827d0b8208941bb80450cc619941c387710ee61e1c33389d50cb20d0c494804903ae214c25182210c450e1e02186590b7d0d0e0e08e5c8273198c33289b90072010c33481e50af6166c5808ac904ce29a205cc0c909d62b32022c02500721994331866713aa010c18e85510a9a152418d85350a6610041fc8801137202e4023804500d601a402a892910a6255c469828105762b340648138844b010c3328663044a089c49480471001099e01c86650cc615342a48329088204e2110c0390cca198c33389d50a9a152418b831104be11844bb85d5138504e623089c281eb1dd4020c75f0d4500f61138401015900e62e786650cc6199c4ea86690cb20c742a48311007200f42e0804102ca234c09c88530506128c31187830f0a1a7c3b780f51cbe159a07ac18b004a010c33286630cb20c6c18888010096089c2008e6d03ae03d40584139926a00e2020c0390cca198c020893510a5010602a8039004a173c33286630cce27540218659031a0a0c25186230f061e1434f80411cce2002020c6670072170433480470acd00f601c80250b9e1994331866713aa1ee402186690cb20c742a483110006003c0058e6f02ca234c0c5803d135615b41fe849f007e00ec42988010506089c31187830f0a1a7c3b780b11cda015c2ba898312ad00f633286630622152418e800b02ca234c0c5800d004a173c33389d50086196418d8041007a214c40082830946089c20086230f061e1434f876f016239b407ac0570aea08244ab40398b9e1994331866713aa196418e85510a9a0c5c188812310a6170411080d501ea04e473783790072099c008825484cf)) (q (ReplayFast.packedGroup 6 0x26c42a8859b127a015c2bc87fd017a075c7284df189e6136a6f1c0150681378616682049bbb0bbc0c1404980920a440914ddb86ba15a26e8c20b100137260e78a17037a06cc1428dbf85d209ca34ac6950e692c066e089a895e70e6c19a8381087212dc21a4aeb84c206f256ec67903c12b660e781bc95af082c13085aa958710e42174ac1864e3902098c4c10d8204c255fc2c704520c7a549c0190ee528ae5158a29063d29e653c81de8e8319e40ef432d865a1c6c375837f079a1d041ad4a87836606c411f81e5047215ec0ef4a85895e047a541cc1f06be2c9253fce1b0c4529e60f281b094df101c1ab4a699c2a193a533c91b102129560a5806294a311ac50947378dde1bfc39b4a4b86ba26aa196c32d06ba0d643a0c4630e8128f60f580609473105c50dc35d08c60d6250bc1cf037525b64b68734898f131c0df4a1384ca2342503c29f0b5525561bb895494070cd421c843494030e6c19a47738ce226ac375877293eb375c26049ef87b625724f4cdc50341278e270833493ab0a2c31649d387b60db41ab49d184ca08f249ac3cd126a0d5a4e7c1e10af608ea4e6c4b7086a10e44e4c91b0669271e00f867a938b11441a249c38dde270638f873306621dce3b9837e937f26dc21a49bd803e19da4ddc013068126e621989b780060d124dac1d3037526ce6e583308e83105c3a187410dd6372c1bf8773065926ae48d83309353006c33849a783a609a40de49a5803613024d1c35d067d0c1618283130426074413981b89333375c11e4991842607440dd498f887e105a3e9c4c30fa5261e70483829307099448e47458e8a105a4bbc35b06b20f341ae89759ba20dfa4b6c67d03bd25761b2835692af0da41ab4955801e38924a8c6d50601253e1e68167013d25261b48358928f004c7128341094a13ec2aa493b895218b249ac35d109924a639987470beb0dfc1cb85f5067d249e1908558923f0e6c4268dcd06fd247612382389237372c000490583d20692470c1c10379234e00c867a91a3043400d88cf81d61ac426048cd803219da462c6770dfe08e2460c67b0e6a0dfa458c1bf037605f444ac28704e5220e4c5831c84a309440e581b28e531aec394836090e3092411c42d18a060b440b247818f02398431c4853842607240dd485187760d12426c39b066121260518060904710e411f85f090230e6c21e8334900309840df47ff8706118c1e6835a8fdf130c1ab8359079a118c3e9c3831c121c1a38ac4c30e291f1e00d86768f731d1c36e47b78d261bba3d0c21903751e561f783568f2709143af478f887e0924581478784c21e160df81bd0ee3082c0e087708f071d7c0d282610db206fc6e0877d8416077a3bcc4c30e0e0a7c3a18de51b8209840f1820b037d1dce1ae83cd06ad1dc633981de8e2710f4389476f8032028c338869100c11dae33b87658dba1bbc3a84761848e1d7e11c875b9bb606923acc29f0cb11d5e38d86bf0b051d5639787350dae1d4e33e875183421d360ef874b8382082c0dd473f848a00646e14737853e08ec0f0823f03ca06d2396c2c304091bd63ae87a68aff18bc2dc857e8423084437a866a8e5700541a24727879a0dfa38bc01503691c5670587068e27105c6f683348e230c8c478470f873e0dfa384c4c3053e0e0c11e87010e691c1e261841a831b16f44c586ba808b063402240fb831603ea05cc49d01710e9624e83a484c7197413147058cbe39a2328c18b1d21188e32f86228c43197c31041578316055a0aac18b02a905660c581588c9f196c328418f8cb6193a055c18f0155187e32f861e8c6f197431b40b1831e02c2056c18f0159046e0c6811a822f063408b4115831a045208cc18d023118e632e86388c7b197431e46358cba18d231dc65d0c7516f633085bc8e071d7c39546d58ebe1b5233dc7070cf51c0638387008d5b1c1c35646958e0e1a52361c7530d851aae3a986aa8d271d4c34946fd8ee61cfa37ac7730de91bb63c2874c8dc31e1439346cf8f421d42366c76b0ef11b063b586c08d531dac35446bf8efa1d92348c77d0d211a363c7868c8a771d8429d46bb8eb614ea352c7590a751a8e3ab853a8d431d5429d43018e220c02335c70f0601000633580008cf719ec000418986423782057c18f015d05e60c48178870f01b41c343438cca0d0a09cc01302710ce61908338807b063c01e46858cc239b233fc3211c5119d62568e308cdf102c7154257851a095a05ec197017902de0cb80b68177065c05d434186420d021c8c325072106160c88184830306440c0434586420d12219c327086510c61938430885f0c9c217433f86420cfa1acc32306b10d5e1918356886b0c9c21a4437864e10da1c6c32507190e56192839482470654091411d832a047208fc195023d0e3e192838e87270c941c9464d8cca1932316c6670c5905fe0c8817e830706440c146578cc6195a325c6650c95192633286488c8f199432346458cca1912112c321044919b63c286e08cb308f42bd81e08c030c0429d8e1d0e2517d621c84168b7f1c2418045bb86021c5438945ab847a078c2bdc6ed0df915b61f7835a8a6b02cc03c44d7817e05ec0a444c784c208f2260c6750001023e051808e897f19bc000449f88c6098430d449789a60e52236c5490a82136c06184d4884b3a6c727442388b217b2210c0bf02f6) (ReplayFast.packedGroup 6 0xfd437f8239047e174c5858e6f0fca126c587846b1c3d0fd64a089e915de1c7c3e38a0d0936204456843d384c206fc0de820b039a077c5808a0c857b09143c981a50dba1aac33b80dd019d0ae609b854d062e03540358b07023e29cc15e80c315fe27a44d885510a92252c15c42bd928227a433485771ca21fa441042b9928227a457788dd103e055606b810d14ce283424d8ad0826f00e458386650a9a152418b8311018629cc57f8ac7026e1f94585825908b6092421f8972826f2bfc06a86650a9a150418b8309091e2c3c139846b0bfa2622035c0d513d20c8c2a08309030201ac0aa8137001219942a483111ce2109415c8ac9108e0594539810d0016283215cc5490622004c0b2415593d2099c0aa41ad816601320aac15500d603542a08309030226c433285510a9a152418b83c1035a2c1c061811f14e611645648847019226b20d6c54d062e035408f85510a9226c41e0806b0cd2199c33281ad108e0ae415e83f512d50af6332854d0a9208fc0638e6f14da11842ea89ac8573199418d831706220c2415c8a591d0639bc4b58a5d048e29b215cc665062e0c44063825512d506b62a6831701aa047c4a08aef0cca0c441cd8a2514c200440058aa113f204343408ab704b20914417415580d626c433285510a9202441e08ac91175024613389e880d725044d8866900d60ae415e82bf02aa024458386c507a606b46e9887b0aee21fa0d6cac910f6223c0d6868080d703542a08309030200e4035815507a6024436285cf13d2107413381250a9a15245648ad11172142427286390f221b3c262841314e6116421e88b4883b27a433386650a92150426a827d12be17245878ac90bda17ec20e88b68d8b2c1c1e989410cd21524188842502ca0624005806d14e62b24506810d108a15e440f43d3936215442a4894d078d024601c89e9012209f4069c5f9161d024658585d30ba2250406a8541061206040aa8b070a92135406986ff07a6051c738854906220594008806d01210f4e14b823b158d034e35580d314e5055606a85410612060418b8311026e030c57f8ac707a61f9412c815487a72b1c57f80d50a9a150418b830904e6123c587826508d6226a0aac54d0a92116c58585d10ba62242035c0d50a9a0c5c08f84f101aa15041848181024a250457789b10cd2199c2a8854906360c4403583c707a6174431c879b0e7a05540ab80c9019a0e7c422882b0af239fc40f43d381aa1504184818100d626c42a88549078e2bbc2a683d30d8a24ac00a8e6f144a11844b38e73108124ae4d885510a920f1c4f48aef15820ff4742854d0a922c2c22d85d312cd1b161e9806b136215442a483c70cd2199c51a8e7b0cd2199c1fa8aef12820e7c06a8541061206042a6831b062e0c4456081b115fe096456387e5091e2c3c235893c87eb06ac2b343d381aa1504184818100d626c42a88549078e13c4092894106360c5c1888209012218e43cd873d02ae09544f48e8515de25041cf8aad03da2aa449540918cd20c5c18885cf0ba6097c048892f0afa25a2048c5770af224aa035c4f1029603542a083090302049401c805502ae1b14365873d1bfe1a0c3cd86390b9e17442e980d50a820c240c2894113d20d1c4d886690aa2152418b831100d60f4c1e0801300ea02441ab833704b228b44b843d3810219a42a68549062e0c4403e807b00260044048846104be25bc4b8851107ea0f4a035c0d50a820c240c08185128219a42a68549062e0c4403589cb160e004c008846104be259c2bb8970960f27a41918008939703542a08309030206142a68549062e0c4400180c300ee096422d80b314e620b43f4c10d141901ae02a80810cd215342a48317062201ac4e580c30fd2096422d803d12e1272e2a88549136225360c483c08fd315342a483170622030c12c845b0fd100e64f485510a9226c44a080391297099c1e0494193622c1a263c20b098d00e601c8940927f19a433283a7127e25342bb894a874f0794334866513960e9a742c2671cdd39de00a81b08fcb199c33287e495cf002c56049e99d0a199c334856703820c6c18b8311061239dc72b8ae7141a2ac400e89e89d0b395c7264e818e3e0cca73cc1e90f0939c64d885510a9201bc1e34e419342049c4654ac9936239045834a2d8af224b21d3c6690cca0e9a512c31b062e0c441848a2d073e28941cd8a2d93622b241ce8a2c8a6b002c29a4e6d86fe1ccc36e4e6b88760cca734cdd70471399e105809e80871afc2c04039808615dc01c4e6589a60e4a731c8fb11da038440a4e5f87660e4272ec20100e939461cb849b1c8139364d8831b062e0c441848b0703d22ac2725c5f70ca5287e0f481eb143d38ee0068e3a9c832bbc1cd8ad09c7707340d849b1936238c61ae85c0936319a4332831b062226c42b785950b260ef472b81fe9c57093c0d149b19c960e5c33386690ace26c40db8e570cca38ac5508e310f0938ae33486651c5638c60f28e929c5726c410581df1c530cc4711cdcb0dd1387e5458a7311a2283220ec5490a82107426a496d92da0dfa70ec397067d38562b785589c27372c1994e0b9c1616f2708c1e503bd03e607c81808ce719cc0f04e0f9cc21a8a032c14100ca025a340c31706221a02705c98b0f4937f62b883b9072126c633486631d1926be2b88390927b015433489af0cca)))) (q (q (ReplayFast.packedGroup 6 0x288c18a8197061e0c641838195119e27842a88053143a01a445d48cf94221b1446d80e313ea20c4510483d9b961b5c19980cb034520c60638236904b065c0ca81c1005e014c4f046c5916a288c00181970322064c0ca87c11012205c07188df144220c441281b700a6206c4f08029039a1b141388a15119e118c1ac8a2708d228a42e584330872266438e83328d8b06540c988090322205c0e680e31062288448584b700060c541838a3104e6040c2318de5145212042ad8a26839b000c0c88193052e049c0a08a1881c7000c0c8819504c2040450a80e311c20732071c191032a038c06e8816839b000c0ca819104c2040450a890d116a288c41e81cd03562784508810d006e20a434680cd0d8920f60018195032209840808a15116a288c18a830f06320c1c50e8a1100d2205c48580e5107a03bc41d80cd1b8d01a606480c700d124ae0d187c70db924360c8819511ae036440d48df832e064446f40ef8a9e152c077490b832a064440b80030326050c41f81291431237e1058085012e283a46dc197032606543e68809005e21d445dc8b7036e06540c988090322217c00181011132036450a48b78326064442f8197116e1f3245ac003032e06440c98195001e004c50889e1116a1f3442f8809021a00bc50a8875020206dc45bc0971176221a45ac00f0026278445b81c1116922de007801313c2284400a8003062a065c0c8830f032a22dc08680c7142a040412a87e711d224840db809712b222ee0428a0e916f004c00a88ba916b004c00a88b5116e22ee508830706320c541878a1d032a09545108245105122de5088315032e0c3c063802f04aa1f9a45aca11062a0c3c0ca881b018e0954490428d851a0a140de402d8d561c7c33b80d1005a0cca2eec37106ad0a3e2b3828f040f177412c420384060c34103489180420f3c460488f844e100418e487f8506128c08c8a99015d21ee141861e909f12b4252835883ef07e40f982a883e307c40fb82a89097105c423cded066516d61f18390893f0d6c24f85b4908b15cc1f48390908309b40df482f88d2105a415c6ad0e4120860e6800d142e06cc71d8811837a0ba414280388fd30a240de47e589ee192a3e9c1ab03751ede0e7828b03791d0e29282ed85da195a39dc35706b60c6e28b831a8e2b148c6ee47139c1e18e2367c50102c91b1638c83328d0306d414681b08cd308640df466789f60aaa1e4c1b1058e06ca1e2c3c90a8e0f12332c35f0661198e08680368bfb146c32b45fb83aa06ea18dc4a7063517061c18e09083516de1d78367055514a629385290b6d15f622083328aab073c2b54551832e065400681cd0095153615181408a9316542cb82cb09fe19222a0c52302fd148628f82aa8a1f0e6c1bf44c58182120c2e58432896b398431d449f8a420bb4309865688db0ec44d74457859e16443254425896a0a540914423896a047a20ec48906b50ff64c6811687eb07ac51e87b703bd0f4e165864a877f0ef44dd42318b8616ca03ec07d00ee08c405d43a78ade0efc19dc5c30b2d0ce60e9826b037900e601c8abe863f00e44a3431b80720cea110c03904410c5e01c8e2c862300e471a430980723882155c0390aa90aa601c831e84bb0aa418182aa84b70974185825a857b1b7c0d0426786ba0d4a0aace411231024609488ae80d339f41994039807219a433386630ace395c2b98ab31c9a1dc42d84039936215442a489e9129627a40aa8e3101222b441338039151627a42a483111cae0af40f280690e2238e403e42bd8cd2199c2b38e57038237ec559426793d20af41338ad0857b2bbc15e86690cce29cc18b83cd06fe1cbc6e5830906610c5e01c8a8b13d20d6c72184630e262bfa184c35d0ac90af657789b11592004c1fe427d83d6077a03cc51505c238da01cc079007203544a089e90a9a0c5c7288121141a09f40868a7284fb19a43338665109615dc42740d385c2193a03cc0910b820d7456889e906e2283400d89aa80d7269435880e680d3287c4a0403980d200e406a89b10aa215342a48541062e0c2403580d304fa0f0415e85c7091e09cc5878ac900f10af633386650a9a1524211427d93d2199c332854d0a820c5c1888015067209541ac85ef0b8e123a069c06b136219942a8854d0a920c5c1888b0b15fe02441e0845715a22b2421d89ad0ba609644b340798bf617f44c0406b93d209f4069803880d301ac01c80d500d201e43338663160e1cec2368145153a0af457f83d30636127c57f8b0708da2bbc4f4831b08c60d6c1e68709158d0c6e57784c3128227a42a8831b08361f4c38a8743079a0e5c7288dc100ee0e9c05d8e6703bd0f4e57f8aef13d215342a0848f161e0d6c2fd83cd0fa50af639d89e904fa2c3c2fe89e904fa25043348665062e0c24061850f04e62b1c4be897b0af2196215cc79f0c9d05561338ac8826f22e44858127132901e60348b0700d611b439d8145146a26c457783fd0a92150426d8a9d0aa20f1c4a0831b06220c2410282a7127e07ac039812d126d01ce42b88df0256236a034c549062238e409b894100e615e42be81e501aa01ac58380c315fe29cc2a68317023e393c4f48aef0cd201e4034890d02aa211203cc9e9136215442a4894b00f101ce06a8137160e2b1c0618aff14e6393c0a589e906360c5c1888309057201cc15e8ab107a6) (q (ReplayFast.packedGroup 6 0x49c44c81970fbe009c33d87210e9200c448380c70562061c0c985bb155e0c043a786b70e7a045c0bb813702c22444197819b866e2b3a0b0c177032e06442a9854b09d605840ac80550ede0f2c1e38a370652066c2218a6308d2106a1fec02f04460ff408d418f8326063c31888ca8eff17e432946318a960c3c325418f8322064c43482d711320acc47488c90506128c0c981910a860c1c582818f0cae05d40c8819310d2145432e81970fa2061c3bf88c7044e10042dd86010f1618c4311477f8322064c43485150cba065c3e881870c9e1e8c3d387a91c3616ec311821d0c6222243ae85a507ee22f20c7c65d0326065c3e88191030e17dc310877f0f161e7c2dd821d044e222446385a3031e05d2474c8e91131242e2f488be91d32c140c981970fa2064447488c70aee15e409b887d1216282c018802f1166158c43b490b832e154c2a581951216158c1bb8df90095242e0cb830f06320654029804d03ae25fa474c193032e1f440ca855f0aba21dc470c053005e282a46fc10701b22a2246dc19703221f5c11388fe91af06440c98901025222b2048c19103260242467c191032606544038129102922ee01e814d022d22de4648127122d22d609384f1123122660c88193032a2064093880e911b02bc341866a90eb036413a895102f10246048890290a30304001883f83aa06f4028856b0512108a41ec319061e064c0cb8e5c906f0d5c1ad835d08c6212a414c1e70341115607f85230301114e22984550555206e1d88392902f07a40f0480984e219a23fdc359080a0d6a3fccdef03491fde167822903fd1fd61c9840307291fce1938e548fe31cd41c147e78006391a3ecc3250186125c26987cd8aae10da3e0c01310a11d6e1d9838e8da710f420c46d188fe0d6a23ac47508611b262b983948d8b079c6ef81a50d521b6a2fec46d0a320e4a2f7c3690ad10bce0e78568854f065c0c9830f0aa6152c18c83c100f6073410041db800601da0e6c1970326004403b41c384c223840ce41ab832e06440cdc3e30131055e52484d31475044e18a830f06320c1c51584d3143103be548835f13d9038e3ad823a80530d7c01440698c4a17ba014c54f032e06440c9854b032a000c45a80e3002200a43e687c10fb2044c06480c70fe21f9c23085e90bd6173c3fb87f90506128c15f84f100d203bc3fa812902ae29fc3644069832e06443ec81950f82064c3e681030fe6036c53b8a7b00d207042b54113832e064401481950f82064c3e680e30016004445a8003062a0c3c18c830713ce276c52f8a59054e066c07781130fe2293c275849d02020734179819703221f640ca87c103261f340c3830703b61fec28a8179003206ac414827f03860adc08b83fd8d6e2aba179c6d10da6381435b815905f2045a0edc6130bf9073617982f507fa05620cdc19703221f640c987cd02861fd40948a5282270c54071830f060e0c640088a590016279c01488b514be07340e081bb0416070c0cb81910fb206543e080d70226000c15389db03261f340c380ef0fe213ac33888291b820adc0cd81590e7a0c0416b81da839b065c0c887d9032a1f0406b81cc854f065c0c887d9032a1f0408187f301b6293a0e6c30f062a0c641838a590357065c0c9800113561b5c1cb86c5034103361878307054d02ae15f8638805329c407188b5015606540c888170326202400580110006065c0d5883b028220dc09389ed151a0334014801b0106206c53a8a3b039a0402066c82900020334709483b861e0c1c151482980021b5c0cb8193135606941cb86c583ca01ea0d5c9f7153e06ac3628297105229ec3e3801b0dfe00043458037038206f41308ab5048a08da414c1950326202418a8191061e040c077883b019a095441446c5832a064440b81931012050441b8127151d06ae0ca8191102e064c4048143107e04a454740ab81c6002c00888b5000606ac05589f7004e043453d86c5048a2ad2362c1950322040413088c5156902ae00180e30022002c0d5883d0d8a031c43a819101c6004418a830f0156020c44640ab805e088c13f80ab0d3e19b40e2488d84aa23a2443c6250ad51b1600180e30022002c41e802f03560c540c9830f0d8a27ca43ac197032619ec00089ab0e421b5c1cb833300f6032c0f281a4907b06ac0c88193032a01a441e885f10ea221c0db8101113203644f580270001221e0c9819110be06ac18a8197061e025c443808514861b1612a8245111906ae0cb8191032606544f8810d005e29dc08081ab10be21d40db80970d8a221a0d5c195032227c40868a77020200bc0cb80c70356248447481b7012e2564362c085147d06ae18a830f04a9038e45a8315032e06440c9830f06320c1c51186c501c61f6442f882511ae2844063806911d206ac50e40e381c628420e6c1b7012d038e00186c501c6035c50a8193032e22dc3e68a21032a06440808261039a08f437f871f116a288c0648332916f000c0ca81910d8a038c06b8a150202065c0418027141e278404b81b700a50736001819503221b1407180d7142a04040cb8193039a1f3445b8825036e21d2071c6c5116a288c18a819703260c3c18c83071422038c0e687cd11b620944f0800d119e0002071ca110d8a22d45118197032622ec3e680e3019228844188e810dfd233e41e8a1c91771b144128a11116a) (ReplayFast.packedGroup 6 0x18c444780910eea1db415f80411cc2053c13185cf0ba2174c2bb857911f2239c47a817700e502ae4ef8191013a01e40c98209023602ac282850911f60f1c0ba411b8322027403c88cf093a128447c88f30562157446d819111fe08240cb87d70ac6235401780b10082046a158c191032e1f5c0c9885d0aa6152c02a80590d1223d2104c191032e1f5c08bc40107fe23fc2ae88f2815701e40c88193013a217427381970fae233c0c3875d0d4614ec3cd86e51c0a386473a86bd015623fc2af855d11aa23cc111827f119502ae03c81910326027442e84e7032e1f5c467830f0aa6152c2dc82270156173c326809104c615dc2bc88f500e6045c47c817711ce09ec72988cb00aa1a2447941778322065c3eb8315061e05dc02a80b1005e097c0d388d482ef0c3c2a9854b063208241e581a7066e15a208bc191032e1f5c0c9885d061e0c6406485d70ca2239c02a82090332069c46a802f04fe071a055c191032e1f5c0c9885d061e152c05589030c9a17942f388f911ce09ec15b88cb02ed02760cb819300f204a43e582b1115610041138191013a05d408b850b05b7193c44187a4856306440c9809d02ea196c08b819700f204a43e5850b119e0654318864f01221e8c3d387a909ca2c1470d82b111ae157c2ae88e110e50ac60cb81930f96061c14184a30c461d7431983f70b76229410e85a5110902760cb819300f204a43e58191056222ac2d185a1110a02740428a4c8563064c03c8129119e06440ca82b111ae18241e388df112d0ac60cb819302521f2c20082270cc2142c467818709460ac40c9830f0a96139432588ae85631d7408dc7750639045e0cb819300f204a43e588cf03220bdc170816f02d60b7416d8175110a225c2d186091156235c200887f005e06dc43940798322064c08d88fd022e267403c817385c20b740ba85a312b501e60c9811b1152064447e8117133a18c472082bf09e2065441c8079133e128c14189df032e1fb40c3817302ea145432787a70f521d742dd83f7043a063e4cb85a512b505ce0cb87ed032223f40c385a30b42256c4cb821d0a260fdc30040d38a2a034a0a7c7810c45045e0ca811b107201e44cf89df032622a40cb87ed032223f40c3830f0a9601143258e40807b05cc20082270c020c040a7815300823a5401e8169022d05ce1138172808b089c2518283057e01140b9c17302e205b418080411d2a22ea022c2bf09e2100411384a30506180429d816f02d639d401e814d008901e64ef811b032a20e40c988a9032e1fb40c888fd0a9e0c540c3830f0a960ff40c7827f04ea09ec492897912ca157c304899d02ea100428a82b10c9a18b42b18e410bee264c27884a100f10ac60ca8839032622a40c888fd030e173c2f485e713363904275849d0e25063e08d844307fa063c0ca8839032622a40cb87ed032223f40c3830f0a960c641808e27155e010474a82f51cc219b44c983f9124a00bc1d2899b05621934720855d09e2098c0e3899d033210042bc80b11272015410443f98236110c1fe818f07f1110e0c888fd03260b8416d81750c1225e21fec193023622a40c888fd061e152c15b82bf12ca1bd472043f9832a20e40c988a9032e1fb40c3830105ea158c4c942f59d2a010425088ca8563173c2f28e4109e218e20c7c1970fda088c11389250abe267208dc1970322061c0c98899031e049c15887df023614b429b8531093a126425084a31222244c483891705ea0f1c0ba83f907fa16ec111822711b2158448a43fd832209fc2b188d887f3153c18a81910f521e7432985f70c5a173c2f28446878f150c18386070cad0bd60c8819305a60b6447781618c1205d208dc191031e049c0cb87df0562226418a818703260c3c0b088d9005e088c13f82f502ea0f1c48a866108020fe416988ef0c12245c08d8e990162031c34f88eb1c3619b431180a90b9e1eca08dc27f044600bc0c88193061e0c6402a8057029a01cc08d82090d72066437180a887f309fc111802f06020ff40208442878f065c0c887df030e16842d1890f013a23941fb83f905aa276444642f5913209fc0cb8191024e1f7c111802f0562061c32d82d907fa16ec180814d0f520104058852f0c9d05860c8818f024e065c3ef8899030e064c187854b078e058417a8275050609ec477891711d6157c48a84010c1205d428885f70c16244c28686530f4e1d7445a86f58bce1932288c191024e065c3ef82b10a9e0a044ea88b51232173c31c85110f3118262a183070c12195a0b0c18f024e06440b082d505a623940db88ee8a23262c4474161831e049c1e3819703221f7c0c38193061e152c0b0821d044e239448a85610b4a168c483890f02ea0ffc288864b0c9e22d437a4161831e049c1e3819703221f7c1588899030e2abc18086b70082232c48381610ac6245a223c639123105860c78127032205844758899032e1f7c0c383c705622abc35b83010082232c4838561122a1cf42dd874f0f3a0c3c2a588e90c9a173c2f5891109d605da0b0c187031e049c1e382b1155e1adc44c80c702c2046a0bbc0c9023605dc2238027135523a60c782b1024e06440c988b51232098c31c85d30af2173c475825700e5232e01883ff1193046c221c14d01610f1e0c886610cbe24542af891682c306440c78127061e152c0b0865d0c9624620b0c18f0322))) (q (q (ReplayFast.packedGroup 6 0x5660c888fd0156064c0b9819f07f2197c07d81ef02a2065c3f680790aea061c0c981590b76063c3ce893900ae28bc03d858b02aa13c431e4159832a20e40cf83f90946197c0f78151032e1fb40c888fd015601e42ba81870326087c10e893912b605642c785a302aa26540ba84f10c7a0fec28a8e0e833f03ec0f78151032e1fb40ca8839015601e42ba81870886067c4ee82dd133a157c2ae892500a600bc502419f8156110c07d81ef02a2065c3f681951072064447e87b500f215d40c3819309d605d432d82db133a089c01e85bb0a6212743ce899b0c7a17944d040fb83de05440cb87ed032a20e40c888fd015601e42ba818703260bfc13a828304f60f4c1fc89650c1205d428a819f0bce17a40aa899b09e21274064863d01f61e6c02b80590eba24e409b84010b1e26720cfc19510720a0c1fc827f124a0bf4187854b0abe2674324819f02a907be187854b0b9e07bc12bc649134107be27783f90ba2266c2e98965032a20e414182b7032e1fb412b893900ae087c2e78151015601e42ba854f062a0c3c2a5825f08c2066419b81ef13260bd437944ef832e1fb412b8939043e067c4ce865d02a2065441c80ab030e110c2af855d124a264c13f82f506010ade0cb87ed04ae24e410f819f133a015c0ca88390326265403d82b707f2157c2ae882512490ade0cb87ed07f6095c49c8057043e173c2a78315061e152c2e985d112ca266c12f846103320ca470b42578b9e065c3f68315061e05640aa818f0446089c492899d0abe0fe42e987eb12c9063e0ac8155032e1fb40c888fd00f2067c4ce858f132a0fec02c82570d0602b40428087031d095e0cb87ed00f205640aa819f133a163c4ca8059032a20e418a830f0d96394c12c8964833f13c432e8151032e1fb40ca8839032223f405580790aea061c0c9804508020fe422186850eea1ddc4c580410b76143413a892507a6158c304899302ea128428a86ba82b305440cb87ed032a20e403c858d0b2226744ca805909de067c365815904ae031c4b24257862a0c3c12c419f832e1fb4200822700f215d44c585bc82a302ac0cb87ed032a20e403c82fb0576054415b82bf127225944d0858d133a15e4017819f124a173c12b4579832e1fb420080790aea02c402087750b79067e49c80790b0e25940cb87ed032a20e43da802f004e249433b81a70dba067c2ac85e1155515de31e83fb1c1d14de0c981970fa222a40558079043e089c43e858d024d14b60ca8193101e177c2f088bf1126032c52d4513832202ac28985110252233c2f288f9019229c2288c0ab0a26233c03c85cf0aea06440c987ad09d605d429685e50bce229c288888a8a5b06440c9885d05c2142c04884e50a5a18d2289c0790b9e02ac2ba8191032604ac09687ab09d605d428482d90a2621bc15986370a5b0ae43c84513832206540c988030bca179c432885b0a23032c53841278322064c463812712291436017827f016205442dd44eb8a860c1c32b84478ade1c2a1fcc0ab07f2267a0aac0ab0322064c0aa43fd824e224a1fcc191032622da1e9c0ab0322064c4bc88ed0252225a18ec191032a000c08142f78b86159216fc56f0b8616c216ec2270802380415842db8b8601e216ac3e90d910ac611385bc831b089c200818c82ef15c41dc8392829f0c942ac411b8aa6152c1928321078102ae0c88193028a2a6a054c6250ac90276312856680f306440c981451536065c0c8819300f20274096812b0f9202a44358227080202ac08d817505b20b6a08dc0ab032601e404e812d032e064409587c9015221ac2008661030e0c3c2a5811b111e1dd43ae84e50c9621ba08dc1930322065440184990946219c1e3886c8157064c03c809d025604b40c8854b01560acc156886f07a6216a055c09d00f204b40958191032614240ba850710c616b442c82d5032a200c2828867078e21b414181970f9202a44358401044e061c70140a980f20274095812d0322064c05485090a0e05d42d08862815301e404e812d0256046c0558191032618c443782b309ca19740cb87c9032a200c0c3875d0d4a1e6c37286e10c7202a442f803106c60ca40a7886d0abe014c505414f8b9e06440c9854f0a96174423088648153173c0c881930c6221bc0cb87c9032a200c18a830f0aba158443688550ba600bc11180a90f66216a08dc191032a064c40184a10946217c2ae886c815702740c88079025a04ac0c9863110de0acc32e81970f92065440181870a5e0fdc1ff886310be16842d2855d02ea216443682d9043a0a0c534409d80f2065c0c8818703260c3c2a588cf013a21743eb89df0156235c141811b0a5e10041fb88ff11ee16842d2864b02ea238c04882df043a0afc534411b80f2233c05588d709460a0c4ef81910326027442e84e7032e1f5c0c3814f02ea14243ae853b0f4e39d435e811b0c9e0bdc465820911e600bc2b088d4829f277c03c88cf0156235c25181910326027442e84e7030e05dc29d86bd1cea1d743c48283032e1f5c0a788f705ba168c31888e30c46024410e80890ba2232c05688f9056223ca16ec191013a277c03c88cf0156235c251819310ba139c0c381770eba1dd447f88db0639082635e8e75119105de04e819100f2141c47b814f8b42046e04e88db032223fc03c88cf0156235c25182830326217427381970fae) (ReplayFast.packedGroup 6 0x128433086850eea0bd43ae82750a1205841e94041807a02ac0228129032204ac4808195102a065c3eb84e700f215d446a802f0082173c2898091057e18f43cb86b7074a23e42f488e7018e29c2020c0ab007a01140958195032204a440a81970fae00bc11189010f6201e42ba854f062a064c3168117008202c402b805900e623d42c485590c0a180c7318107151101060c881970fae153c08b8195102a00bc111854b0d3e010435b86e10eea0e942de88f911fe157447984a10e71011601e80ab00f215d40cb8193010a14440228083119e1f2c06c80ad08020ffc455855d114102b60cb81930f9621cc0178223015a02ba06cc19703261f2c439802f044609fc0c8885d062a15d40c3830f02d205bc2e188ab0cc21a1416e87750eee3a543738115038e0664125825f1115034e2448358815b065c0c987cb10e600bc111819110ba142c2a781870a96065434f80411cea1b843ba85bd1156157402988a113ae12841b1853b0652138423088a6810700f405580790322064c09688550106170c4354083832206540c980ab007a04b440181970f9200bc111827f00f215d434287770dce0712022c0ab007a021403c8575008a158c05681970322061c0c988cf0f96217445588a10a16198411384010d0a1284018877500821c0c3ae80af06c6138c2708083139102b601e80ab00f215d40cb8191030e064c0ca812d0f92200c435885f0cc2089c2008685094200c43ba898b00821c0c057836106c6008433d8721015a1aec27189e2815b00f40558191032614242828175078e219a042c1910326235c096886c808b064c022855f1159011601e80ab0322064c096855f10d900f60558197032600f445487d1008a088c1138877024e03ec01e80450156064c45481970fa2089c0938085044621dc10e888905fa06444348195101e128c056811901b206dc44e40ad807a011429b81550326065c3e8821f10fa01e405588a9044e049c2c788b909da0bec2ba84b50d69021e0b481711d1e0462042c193032e1f441118877032a203c0188561116501160c88193007a21a40ca880f032e1f4445487af015601e418a830f015a034c0b4813705f20abc14c82ad10fa224c2c3804507f2128c0428119005e21dc0d3825f0a5a1562042c193007a034c0c88869032e1f440428889010e22f42d688a9015605d40b882d705721aca09bc191032602ac01e80ad01a621a40cb87d1010a222404388bd0b5a05d432d817102d222a416b8195101e153c18a818702a2054c1fc81370b7e2abc3cf86b70ca604642fb849d0c5a179445f415389460a0c3864151832600f40c88869032e1f4405688a905ae06544078187005e00c443b88b30ac60fe432f828302a1034e0c9803d115202ac14d8195032600f440780ad032e1f44069802f10ee00c4459856307f20a0c32f88a9032221a416b818702a32abc70d8195032600f440788771166158c1fc828309460c3c2a586490b9e188a069c0ad02a2064c01e88a9032221a416b81970fa2153c0c380af0082034c0a983f9026e0a0444989df055a0c020a9c193032e00f43e88151032221a40ca880f062a0c1c43f80d501b209cc44e40d38326065c01e87d102a202bc34d879f008222a40c8886905ae065440780ab0bee034c1fc887f01b2036c0b6889d1186194c309817481a702b40c9803d1152064443482d7030e04dc4ef8301055a034a09bc195032600f4407827b01a7011444940ad82a2064c01e88a90156064443482d7032e1f440aa81530a5613b42748137117e02b40ba80d302e602bc34d81590f3e392a0b9c1950326203c0cb87d10062009c45989ab033505660c9803d11520554159865d032221a416b8195101e01e42ba854f062a061c34e80411cc20c0431b82830b9e18b41fc40d3807a064c0c88869032e1f4404388bd010a222405580ad02ea054445480790aea16940698e0b024d02b60c98191007a21a40cb87d1015a22f40ac80850b5a22220acc03d032602b445e815502a613a445f8191015613b409b852b11520acc32e815110d20b5c0ca880f032e1f440c38875113a18241fc82830cd60c0434186d5015e05e4012803101b622cc46183550ce902b60c9803d02aa054c27488bf032202ac27681370a5622a4159865d02a221a416b8195101e065c3e88187010e21d444e860907f20a0c33586830dfa02bc056802500620154459866f0cea0dec1a383d082a705540c9803d11520acc32e8151032221a416b8195101e02ac03c85750a9e0c540c3863b0f221e6c3ce879f0b7609d4141827b113a0fe4449860902ea1454329875d0bee1274485862c82a3064c01e88a9032221a416b8195101e065c3e880ab00f215d40c385390a660fec2008137024e163c2c58155110218ec3ce85bb04fe0a0c43b80fb8abe0fe201ec0ab007a0a7c5624045861e152c2f38648807b02ac03c81970322061c0c981950f6a23f441c87ed02a203ec0cf83f90cbe128c02284eb02ea0b8401e899d02a6265c2d2895b043a02141084153830e02ac0c888fd032e1fb40ca8839033e0fe432f84a301f605440c98079008a1ed4275817505c200f44ce851503de15d41fb808702a6087c49c858d02aa13c43ae879b0c79054e33586010d06054c0564045832a20e40cf83f90cbe065c3f6819111fa02ac0c3830f0a9605644ce804504ad)) (q (ReplayFast.packedGroup 6 0x69e0ea8050833f1d24390841706960cca0cdc35f0665063e1b7847906b1063627984fb0725061e33d87490e0d05e62ff85d882170f5c1d68390806f042c01b417586e20d620b9c45f0a8a11720b8c29f13ea37620b7c1e90ff2205a0b6c2610c3105ae1db82aa82c313640134159896e049a0aac3e10722054e39d839482a30f8441b4137804611a43a24127872e0e4a08fc397149504661718272822f0d942db4073880601ca08ac3b10bf903ee00581ac81b315c440d40d78ade08c2063c327092d02e617584548163154441040ad852a108a055c4ff08ad01262598048812313f41c340878a060d0a042c291023d020e2e1856680f3094c0d74073880a0d02022c0031c49010626f853d09b900f610981be806309c40df402f89ee1922013c191032601e42ba80ab007a009c095812d006205d4017852b0a5e141c431804110de0acc31d87991316064c0cb81910f921684158886a808306440c980ab006205d401e8027025a04ac03c87ab061e152c2758648805f02ac013829d0322064c0558041007a009c0958195025a200c25181970f92197c03c8575008a1ddc0418073055e087c017853309ca138c43788610b1616f4435402f8f3a15d40c88187032614ec31d802f10dd020e0c9819703221f240c380830a760fec20088610b1e21aa041c19103260212022c041015600f4013812b032206540c9812d10060a0c0cb87c90cbe01e40c3808300e60114042c4e509c621bc2c88860808b02ac0c98191007a009c09681870082197c09581970f9206544018283010601cc25180790aea0114437858d031a21aa041c2af043e16ea022c041015600f4013812b032206540c9812d10060a0c25181970f92197c03c8575030e0acc31d85bb0f36089c10f875d10d601cc1fd858f10c100c602080ab007a009c0958191032a064c09688030506128c0cb87c90cbe01e42ba81870a120b64018886f09ca0acc31d879b0f3a1d742dd83fb0802087c430886b0b1e01ca018c02705b200f42848041015604ac0c88195032604b44018283032e1f2432f8079030e00c427188610b1616444358073044e0abc534403180f202ac01e8027025604b401782d90a1201040c881950326200c251865f030e1a843cf877e805f064c0cb81910f920fec20088610b1621aa013c0410cbe00f405580790aea065c0c881870326233c2518283008a173c013812909ce1f5c3d884eb02ea1424017803107fe03ec041875d05f6087c3cd863d00e61634048402f807a06440c980ab00f2011401381290f6213ac0ba8509032e1f5c27385cf0082233c251865f030e00bc1fd875d0f12021a017c03d0156009c0948191032601e402287b109d605d428481970fae139c02088cf0506128c32f857511ea00bc041858f0b0a01cc15d8057159a031c47380b90ab2178c47c40838322065c3eb818711fe236c20080d8805f064447981970fae128c32f802f015a2352013c0ab007a233c0cb81930f96020c01880271142021427184e1114626ac0cd88a6810b00f40558191032621740cb87cb119e01e402287ad09d605d4170850b0b9e010414184a30cbe061c04280b10f121e2c3ae85bb07f6100445188ab0b1e162c44040b18946021e2fc887a810b064c0cb87cb015600f44678083006222840178873044e158445540838322064c0558079008a1eb42758175007a217428581970f96173c02088cf0506128c32f8575030e020c05888ab010a0bec10f88790b1e16344518577012102160c98187119e065c3e5819110ba142c05888ab05c2021404340b1844e100404340838322064c42e80ab00f201143d684eb02ea0b8401e81970f96233c020865f030e139427184e10976045c04888a3114e2bb445585910bd60ec4113887911162b3c15a833502a61c8406b867a808b00f4055830f0a96020c27280448107065c0c9803d0156020c09487cb016222ac2858041119e128c32f80790aea061c0c640b1832600f405580830252142c02088cf0946197c03c8187022e045443981190a761d7473a879b026e21e40588127114504de08b81930aea0c54187858d01221c143f5888a8163065c0c987cb043e016c05880310ac22282093c1170aea064c2c7858b110218ec0484119807a02ac04181290326065c3e58041119e0a0c32f807903220fec1fb88a3114a163c43c85a1043e05d41708084822b01e4055803d0082233c14184a30cbe04a40c981970f96061c467850b022e04541fd88a30b1602442c78881005e088c2ba80850c7605ac3cb86b70231045e0c984e509c602442c588a2822b00bc1118087810e14ec73a80ae810b065c0c987cb0aea061c29983fb1146163c2c58881012216ec3ce863a810706440cb87d7015601e40c9808511b6087c10e807311c6163c47a83fb0b4602ac01e8191032605d4284885d09ce010446784a30cbe01e42ba8187061e152c3ae879b010502b60c881970fae061c2b080ac81f700c41ff80d9841214ea042c03d0322064c42e84e7032e1f5c02080ab119e128c32f80790aea061c04285c3015b063447f4085815600f403c81910a5e15d404285bd0b8623fa042c191032621742738575061e152c3b68e610107098c022c6490121010601e80ab00f215d40cb8191030e064c0ca80450252139c09587d7102a240402085630abe23cc08b88ff11b6) (ReplayFast.packedGroup 6 0x2e400f8c12821f15d4001832903c6043c0608cc6821f15d4001832903c6043c061829f02da274437f871f0e6603ec05c8111182905b60b68d48821f001c00185cb08fe1a842ac835906b605d408785a70c2a18a42b18625079306cc1e48258821f11fc2e5834716b6006c14f810e8d7f285c0e781b3102206c2114ca17039e082c53c4039851a00e20f1c1cf045105b606080c303c5043e08784c11a8e375c312816d0479078e1cd877303c61a8400d8b6106e2214235eca5702aa31d235dcaa702a9198e00d86628d732d4405f8b488d6f302c05f8c048d6b0fbc10c849f0cd108a60d981b1079206f40dd828d0452081417482a703e103ee49a850e809f013c07d469b87460cd220eccc1003e305a024c04900621a6c20e85271bb905562b9815488571acc21586528d6715cc2ac46a3873625da350c39b024a25dc244847f0189078e06281e319891a7e1248d408d3b1b7c33e86368d37107402480950061106e14f84c30ef2118c1ad83cd0e1237446e74151887a0542069c29f0965012613884890092034a083c41b1bda0cc2024c1bd0092041a1d0c43d05e90d864fa887085830b0412c41e388fe25da088c169003e130435886770dfe1bbc14f81e30276082c0df82611062039a087c24908822724260867b07421aa46eb86cd0e42034411c85d90666043c088810d04ca188449183608d1319742514661821a19844d2468583d2077a341c50f1b9a280233ac1e7073a270436e86ef09d919be36f8701043919b6220810d01a119ae14f82368cc31aa4068452d853e091411d83f90dee0704296465d8736270232dc3970661196633b849c8ca70f841ad43ed87da0f741554651817230fa027c4ab009d193e10585b2856f079415b44e589ca08f2326c2f9093919260f2877c81bb092406e463d8986261c36940dd81a2037411c463b890a18e61f5835a8c6f07a43a84613887a184a319c43d0c6518d61cd832c83df0e6c0f74633938e0bd2023c3ef04321e8404d804706ad04d6360813483df07bc3f7872f06ba26ca318c261140d188e20980d50c09054e0d581528c2719ec17ac7490e420bd217cc43d05f1182e06880e1082d182619a860782b21062302c125018902e62b682190cd20fbc05c809e8c03000c1f081550722152c2a9883d079517fe0f485fd803e1daa2dac36f08ef11dc1ac43e383da1dba0a9c5b507c6054a0c0c529030117e669980c1197917ae1e784430fe1179e66680bf1a0d14ce29980c3018232ca285c43b0a15179616e824f18f9178e6e1824f190117862f080c3018232c22f0ccf9017e33022efccbf017e33da2dfc707069e0e0a2dec1e90b771e1c3c945b78416253a2bdc29f07fa15ec6ec45a39a8a030465f45a18b42030c0608cb68b43347405f8ce48b2332640608c568b1b32640618c648b170a7c56e458798a2030463b45859942030462d457d818631da2bccca1018631a229cc5390186030465c41c78e8e071a2bbc43d026d14c62bb85310182313a2bbc125018614c2222c6ed0889157e63280bf18ad15760ea87a08a7707ac0f0453999d602fc691453783ce370a299cccf017e3422298cc59017e319a297c527030114b636b84ba8a571d244174521849e360228ac2710f09144e21d882e8a23342c05f8cd08a1b10f4285c19f069a19ea1a8c6a70ded0d361a8834d109514261d189aa8a0f10f421d8ca48a070a7c278c1e701c513be1228bb289db1d3441444eb848e071a274c43d033d023634b808c89cf082c2fd44e5826a1b0c37f42af84920aba271c24709bf008426ec677038d12ee12281a285af18bc16b43d1803a0f4225ac6ef0dfe12ce26381e2894707a43b244a19a2e0a7c6b2416f853e09140b7449d848a071a24bc0210ced11e61278dc288bf0914482445d88d2008c7244457853e37642bd881688ab091c16e4443804219ea211cc53017e318a1ffc1e907fb0a7c0f043fb853e07541fcc1bd15ae06ea1fbcc51017e31821e9c2711cf10afe00e82be87a3008c5a2404b809a012c1ae81c11bf50f1e2348e48876f09c40de43ad870a04fc04c43a586be15f21c3c02308d2061a0e2c35f087607121b1c35f087a07160e28332809f02cc001804e810b0d4c33d8724809f03ec042804e8697093c22080d110560cd21a1c4411391010e021871a860307043d042ff85de060217ec43f026d0bee4e086dc85f31c7c3a382f594720cca178c48106b10b9638f873315e50b8e1cd877285c30e541c8851709ea1362028c00306e2014216ec1e91b8501d60c9819700e90b6e011867685b320bc1af884685af06942c186bf0db10b0e4fa823a857f0d7c4d542bb842e06fa15cc29f03d20ade3c282610cb10ad614f816e85670bc430b416b875a05aa158c1bf112a06ea14dc1d5037904b6171829a825304a4096885b025623aa096c12d07f904a644589650252239a157c29f04750ab61ca87f50a410a6e17281be8533258c47380db104d0a5628e817e85070394070881285030474416427f85de0612116c22d0175087e10f8bf9048a30a213dc47106de0d6213ac2c300f5098e390833484bf31342ad8c3684af068c125ce690db508c60fe81f50551088e36f87010359087e123824f17e1087612381ac8413130c14f8dea83df130c1c041c78dba1bfc0d6c1ad0345071638e8de9105d06b60e08aeb0471))))) (q (q (q (ReplayFast.packedGroup 6 0x79437b85970dae0e5c25d83310382376a087c7c7172503563e38b8e818b014405c8107093a0374023852d0a721ae419688cd0d6d01460018051085502e605c80d501ba013c1408d4e8173043c06e8047023e0494062805101ba001c70a80b9051e305c5ae8151919a034a08fc00315e21afc6a6410f81ba011c29c86050bc1041e0838151021e0a7c4e886ff0cee007c3e3812501ba011c3288677003e0fe419681d51655043e0a880dd009e04940698677003e02e46204107820e037453280470af205440aa856f065a16342b68bf4820f041c0a880dd023e043c14f89d10dfe0fe43e3861483af1f1c37f415181ba047c2c381510b2229940aa4151808e1614298856f053e034c4e083970b860adc2cb411f81ba075a083c04f195d037606e804f020e035408f80c5024a193421e815108d6105c3a489c7008e354c1968c1c82a3011c3268d51065a18041d0411f820e037463d804702a2047c0238151008e32a41968c9f17f615b600f85fd0ee607941cb833a865b170c35a41518ade32a2028c1d500a205d2083c10702a2041c06e804f065a193420dc41b1a950cb632685df008e19342b6856f087a1aec1d083eb0cfa0cb41cb85c30b2e07943be81bf05da0b7a2b6ccc3017e33ea083c56d0ae60f843648391096e0e5c083456d883a049405c841b053e0fe45f980d303aa19dc00c8b38883b1b6462f42a5887619bc17a4173872e07942cb40f387be0d6a06ec0dd01aa013c14040dd81ba03cc06e8173008e055454080bf152905ce09286a081e7001c2b8817281d7006c08680ea80a303cc028428180063722114c003045105ce1478558815b0914111404f854a02b42fc804f02a202b620e80dd015a013c15280d5000e000c22385b50856096c19481731a9e36dc5ca824508820a0220ec0ad008e36d206ec605083902b6056804f054a15b406e428181aa009408682808adb001c70a864d0ada184c00f8c1c8adb15bc2b640dd808e19346a940ad854a013c20e857d000e111c06a80ad01b915f6152857d009d18160038e15051f000c2e1828e81bb10f41d086ad0e0219ec06e8b9886a30d44068457d887a000c0868605134a0704354857d0365181600d89a5000237a434584171436198a27bc4f70b25013e15280d50c0a013a2ffc39d0ee516be33b80d2809f013c36d415380061afa069c6ff0dde034a08fc153023d15b61f7856d0b8618342d7404f854a17fc06a80c50b6a001c2ac85c701aa011c6548a71195a10ec41b8683193e0bd4196867b073a007c00d8bb717f6013c59f468387aa0f7c15583b5099a0e4a32ec39d0659047e08f8155003e28da30fc67b1c921cd43ff45ff8ade011c65442a58bfe33bc15285ff0c9a317a152c5ff05710586183854b061e0a940b045ff817e012215cca8900061afc66341ef80322d2a0f1ce3d0c3d011e0f1804682db1c7c251404783de05b409282b9008e02e432e83a101f635bc0608ccd0bfe308a32ec69d008d14ce13880c481f71c8439a80fa83df011c15c8245056a05b60f7816d0a65169e561833283df011c0f780c30d123482299c0470b4e07ba125c24b097507be29981ef1b5514ce29982b907421aec1e686e107de10f434185a1938e308a299c6e30b4214cc15c804708be197436e46e3857210f437086350bcd1b86023864d05730ae464546db9946030c6374633803e05a407bc0f70981157e0f4875885730ae42af81ef008e078c319455f808e1a240f1855e8db302fc637436f86de18ac2b245a78332169a36ac01f023d15d61238cac83bb082c0ee41e3865215d4023819903c5168e11f85a2826b007c0b4813509810ae615c8046820f0d5c1ad835d08c6041a16bc23f05ad18ce2ff8bf305c30fbc3d086b50ac20d5a0f7c689008d03de35880ec808f07bc023815103de03dc170460199fe306c05f89c71989169e194857503c715cc30040f7808e07bc0f180f68847189430b40f782a203da147c6bf039e0c3c14781b281ef108c06a800700061afc0e78307062a06f413983e10ae603dc1ad4423942e073c0de82610416108c0018a8683df169c0f743f7854a009a0f7c0470c661b5463a81ef07ed1b56023843d0c6a18cc02385df1a620e8414f867d09671c04259463398f6011c21e86350d760fbc3198c148d97331c05f8d008d7b171c2d141e38ae6049420983e103c51aee21e88368d47335405f8d108d430f842b981e28be3057403e45a38c4a17c22bec23f01a10b8e11f88c485c30dec35e41e385c20d6a0ebc00314ca1afa088c5dd06e207540dd85a50ad102b60eb8371015a0142087c57d19f1011e087804702221aec1f08155039e0d6c53e80fd0379044602385750652078c001811083c7043c09280c5000615d419481e3024a043c02385a30d460b8c05c80fd182e06f400c861583aa2d72023c10f008e169c2fcc155023e06ac00f8a48823f0f842b98357023e0e422d3c575083b000c19481e2808f035408786bb1a8a0e6c3b9841d0036011c5ae404f82ea0dc4027442b86e220fa056c0ad0ad5043e0b6810f0182000c2158587149e1afa215c10f018615d4001832903c631d41cd8773003e02e45f7410f821e05b6003842a8223078c2f0410f800615d419481e3021e030c680410f8aea000c194810f0222078c2fc4111821e15d4001832903c6030c698839b0ee6) (q (ReplayFast.packedGroup 6 0x15ec54f40fd872a28cc53882a7032e064c03d804b0b66079407e86dd161238fc1e04133861e04cc18382a30c8d04ce1ca830f060e0a8c01383150006053c32980c3085209645628a71004e12dc31e8191032a193c14c8249048a2a5c5178aab02661b0c39b4651888209244b043958ca20e54329cacf00a22bf2301c603156919460fd84d98b921362327c29f1535192e21c89a28c47030c31145b38016192c2d943f789b60fda237c191032611bc0a146238322064c311464b819a01d2025c0110095191e0c88193028118f61538a888c47134c0a14611848a2a9a301c051157516ce0cb8193001601da026c00f06ee01322c7ca910b13298c0a68a268a9b1f3c3f1805d0ff911be26983948053153c2a983470051012e0cb819300ea012c03b402986f200a218ec39713550a9e08d82a708de0c7421381fb09b30c9c359446f854e10b606083270011092e122824a87df0ec41a0433d867a10d21e0c315061e0c641838ab0854f0a9c1cac1610322064c18783070a990a9e05f81618a860582140c55b1411081e234846f15f507ee09a815703b5077625b8e4883b7150c187854b060e0a8c26a80268353065c0c883ef0131055e0c88193061e0c1c061854c829f065c0c981da826b150c2a584db023501c60388008822709cc14d40cd865207941cb819103260c3c2a9854b060e012c1e181fb02260e140138281004e0a5c18a819703220c3c18c830700a2033405f80c314fa27fc515801b0ede19dc52486ef03ba025a066c0cd004d044e0fd830f0632012c10285890a96154c19483c303ca0e5c0cb8191029e01441ca8099022612dc2a1854b09b2030452681350ede282a09aca21142a286414f813482270494061815702261dbc4ff414f861e0c6402582050b12152c2a983290786150c0c88193060e06a41ca814f0b920a8c10341a9854e0c64187804b03fe06a40fd854b0aa60ca41e18325040a163c2c4854f062a15642b4856706f218b4301835a854f152c2a98329009610ac1e1428182860a82103c14109b107ee0258319061e15440ff404d832e0654026411b9076009a07eca0b0f8e2a22025c04b03f601c419482a7023608042a8854f0aa6073c2ac820706f2194c00481bd01fa18441404207839e06cc2ac8315061e081c2aa4201861e0c1c1c482a3004d012e038804b072e0c3c18c8201077216242c7862280970ca40f283970a86154c2a5837b07820f0c0fd85890b1e01c4216804b154616cc51f83f3079e193c4b645b3832e064431e404b885a065c0c8804b0b6618f610c80968b67154c194854f06f20dec2a183f30b661dc42b44631896e0a5c013442d8646058c0048051085a013c55d442d861e0c1c216462383ca2a940258aa5061e0c1c311832302c600240288ae9085b030c21683f68c4727f4194854f0aa60de4569835f1bf607042b4404b832e065402546218d0e188222dc4fb08b5185e25889d48c2b191c3f2844f0c9512be25584af0865184e11980bc8c1b0bac082817e8c13130c68d4607845e378227ec4fd08b5181621c8e248c030b240b2444f889e177a1a8c43f04920d4443845fd842e21022d4c015036506360c685a88bf313d41c284da8a5f025c297809a8bc313f471c45df8b9210d22dac59f142d16a625282ac86370c6c71245a3873a0e0218dc345063610d22d0c43b109516667128341094a199a1b6c36d14de15922c8c6550c2d16361d98340811f1a640474587887619ec4e487490c0d0d36008834c80cb000c03241158ae20452052c00f0149042e2b9810a8b0b0a5c0b381488afb10e42d1457786ba196a019c03300c1060610c83e90302027a1fec55b1a9108ee14f823b0df637041fe456d881e129c1bc448f8bba05d41b881d50a3e15ac254848e8a7306ec0de820b0c6114c600286be8a271d243908608893b10f421d8c9a88570c9400440698b8e01a220ec46710950fe62868c80838f071c36942b98c5e07942cc428f8ab6361a104c55b1a690146104828f00a21b2c00182b9017e2a6c35f405180a2082414783f9083a10f435180ad033d0fe668d80bf19c50a3e14780511ada15dc645428f87f215dc001828f18f629c435f428f87f2156c6578023000e0a3c65684471952108e33b84a287f301440a98051192e10f4122849d0d561d1c068841701be19da1a6c1b3036a072c0f8421584de08540df42b78b52108a147c5130cde1d22104c209051e1434645428f851e0a7c10480d307f219dc1a6843d039e31ea147c62304120a7c2ad80d307f214b424b8677195e2fec00e81d510122d2a104c051192e10f46b6820902a7350c571815284130a7c12282b504121b146f58da31b3e2f7c25b81768453156c6c5411f8ae21c2a087c21901ad041e2e386250bd903762e1859281ab15cc38540518826011c027805101ba03542e186b5020e1aec1d083e10b41041e64086d517e1014602780d5020e1aec1d083ef0cf6271c00d80511649041e083856f0b861ad45f8801f0cee1dcc37783970452165c63881e50bf9041e0238c850d760e841f789c7184d035602781070d760e841f083ef01aa308c33d801900a22da206ac6bb079a0352083c04f1915037655e81551ae1035631e86a2818b170c2b440b9848a2312027c0b9018a041c028849d020e1c7c12280dd009e011c06a856f0b86043c13287930472) (ReplayFast.packedGroup 6 0x9c18d4039804e00e20abc0270b310556013818c829f009c156414d804e14c209cc027069904d601386be8263009c1f6412f804e05aa08dc02702a9045e013823081e3009c22940ef804e07c2072c02703ed0386013811681b7009c18f40cb804e0882064c027062d0296013830880bb009c155405b804e0aa202cc29b034e03c41448a8480af05ec210804f82060a24091402986d60bc2013c0290326065c013813903f501361cb8726804f07ec31e80ef0046013c311804d052e009c25b805915f9014e190870a809b03bc029883b009e188c31e80ef0046015c02681970322064c0ca8027028212dc1d68059149a27fc05280a30f7d014e1538543068e153c0278623091a18f4011831503220c3c18381950aa2095408d82a3096e0a6402c80530c22299202bc0ef01ca28a431e84690046015a02cc3c70c79014e31e8abb08d204ba026c0cb026a01340728a4701c218f45248469023612dc029404d809e055c0268a29026a289c31e84690196038402bc1dd0235013609a80cb01c2013c01482a70a9e150c0cb819103260c3c18c81fb0c46046c24684b7009a015c10281ff08da0f3402d80c91212219c02c87dc80b700a46f1835d032e065402d80c900ba1f12064c63d08d22bf202ec193032a203402c884280b718f406d808480af00a431e813100ae028c02d80db044a032202bc63d0262015c06d81970326153202bc197032a015c02e8394826b0d1c077c631009903960ab804e81c300a431e8197032a008c077405b80ae016c0a740cb809e055c42281da814b013c061863d14ca04344ff404d809a04d4052867b15721d240fd8135014a013c092814d083210e409a804d014a18f40278125029a11ac56f80cb00520c8418a8191061e0654531843f15b6038446280e50506206412a870b07121caa070c135014a18f40278125029a11ac56f843f15b6171c0148439047e09142f98aa30e2e02ac39540cb826a0134052804f024a18f40708ab902c2053433d88c50e9210640658a6282c304d402680a50c7a2ae4070802915a619ec33b8a630e921cd437f810d10e227ec56d800f1c0e00a41a289c50872106456a40a58052118c4a4404d8052065c0ca804d014a06a41e04135826a0134027812503f604d4724814c826b07ec01481970356065405283c1009e188c7248afc825f392455d40ef803e0f040528a46819339244ff40539c922922027c543061e152c18383f700a62c340148193032e04e415383070ab615cc0c080c8809b00a4026804e819b0f3c1bf40c981922a442c7812f148d0326014813507c2255a03dc3b10ae2164a03ac0030679014e014832102c2172c2ac85730269013e31e8023003627ea025c47f129100ce21c882e805300a40fd820100f500a602582a70a8607ec01486230a9e00cc2468125159e18f418a81930a960c1c0ca80510c0605345328459009e09cc1038afb04ca226c41980c91309013e31e81fb006600a40928acf00a20534011862314ca0c9403d83970e161182025c1fb08de00a2019c1fb005201ec0c881930066050c1c2835706ba07ec0d5807b0322064c0148143070a17741e0831d159d00ce0fd80290c462b3c0278602805300cc01481fb00f60c3c18382a106ae0e14013403383f601ec01481ab159e0e5c1ae8371078226aa014c1fb064a01ec56780cd072e18f4153854f0a86154c2a58033079601542d980750096000c0778023005227244f38439087a11044ff8053140903be0018acf03f60c9403d83970c7a0a9c2a7854314c627ec551801b0696272421c843d15aa014e2e485df08660e243858490806718f407781fb00f62b3c06683b900a600cc14081b1035e003411f89fb14c61624067c10d134a1aa40674281839e00ce02980331545044e36e8828806703bc02986510c7a07ec03d83b905022b3c513839703ce044c4fd801b135226ac348803282270a9c18a830702250a06513807b072e20a40f386dd0d26162403140538c7a065c0ca80230cf61c84140864706ba07540294647959e196c03d428183f615c419286470e160a0456746478c9e18f40118acf0cee1bfc328864706be282450289f1130627ca328c1fb0ae20c94329464f83f615c4192864f0ca2194e2ac85cb02c119462a9854f06f20c5431685548c9f2b3c0fd83250e160a06323835f050103be567807b0c7a2a440118397032e065407781d51496014a077cacf152203bc323c63d00462b3c18e807a86972b3c03d83970c7a0434014834b15b50f061e0863c8c6312dc08d457b83ce1dba02ec05d0f790e560cb8193032a015c402805b0f7504be31e801f09821b0409741318af60e5202bc193032a202c0cb8195103e015c3e1412f82d204bc31881308af7065c0c881930af6218402b87da8af7065c0c8819300ba016c3e4446186862bda214c4b70b450f0600d801f13c90e560cb81910326237442b80590fa907361ce88c0829f064c0ca880500b2207a0a6cad50c462a42099c1e515b904c600f8169026103f625b8dd4811f023c338407b8a9e0c54187854b060e0a8c1ca8ac504b21184099807b01fa064c0ca864f029e2a5c535814d114e201c065888a829f193c0a7865114a5053e0c98a71029a110445340fd83262b2c5478a5f0492193c0a6888a80f704cc5628395032e064c07e8acb14462a3c03d81cd03ca))) (q (q (ReplayFast.packedGroup 6 0x42606187cd1cc901ee2b8807b01b204242cb436587b20f9a084c2cf005d03ce08480f2866f03046fb428380260a0a168c4c901fe0e3a119c57307220e4c1eb84ee821311241b3833e81e703cc1e5838d09de0f7c16840f386aa155c4dc8449089a0d641b280f300b9013e0278108817b030c033840b066e0d9c22c843080cf13d427d8430807708cc2068067007602f2163cd1b053e35b20cac195058e0812160c7170d020b02116c3b3018608b21eac55708690d56301847b08e20ea41ea835504fe0cfa301c95d08f611c41d484ef071d0e361e584ef0719126e24d8be503ce353224dc1eb093508be117872c8197032c27645f9802210aa244c50105990ed622687c087570d9419f840312b901d61b4807487530ebc1d4414f8ae20ed41d58489029d17765c280a318710b4607f805c81230244168859a8bb3172470a413192ae063c098457f8e6a15fa176c60f05d9010e0f580428ba70e8c2e940438746010c19844ef899e13ba2eac3b5075601722e9ce2904f9121e00c87e0855b0d5c1ad84870559174612285368b7f0ec419d41c98392072c02d41398392072c09c825300b515966e285648b67079c36f87528b5b0da43ca42ab81660aaa16bc6bd05ae041a22dce2508b60d022ccc1e90ce5107621d841c8b2328041cd875685a705a4076c46901d909de2ec82d304ee1882195c3770656067a2c7c42908690bee1ce82fb10511636005842a8b1319c433d86eb0aff1c84579448d8aae269c0e986290c3216442b584a7091915d61358ad8809b035c026833b8ade0cea2b2c2210e9620a22a9c7f507260ed402e43e787ce0172239c44b08e610ba2a8c36708e20d62074c169021a03a44d2454f8a9e15444a185d712a515462ea85d31289153e49989310ba224b22a6ce2b0f72263a23bc36708ed152e2a0817f0a4e0d6a148c2910fd1151e6bf8543898635da29ac01909b914c600c86588a470994319452188f231f228cc4530379034606f80d08a0b007c46244f3803e19ec26088c50e921aa430544ef89920172237c39b14020cc421c835d08dd03e617580f8881f189404e83798ad6103c1bc43e18b9e0f8202bc0bf00ad0c5e061831681ab0c9406a44ed80261632270c5190bf10dae2e5836a859718942e385ed05961af2249c00302ad111610c809e888311140f381e9174d109614f86f087eb028c1d183f48823129c208805c87c30fb421f84411ab904f62498d6b027a34ba0f8c42507c207c45e044a5987630c41ce8ba6893707a45e241fb83f6079c0f48bb08927124c12282471929124e34f8c72832f13840cb448989ea145c02e446f820e15fc0544461878e1166268805c86ef19ec392873506ee067a229c26f04d6016a222cb9f03d63062212c3e10492091c5d544218b9610da20ac70f073e028c397868f14791026059852e880b0e9472c8e2a8803007433b42ff86d215941b7862701e9055e1b481568133026417f809a87ef0c9c1f9c5cb1c2907b60f6839f10910fbe1f78c5d19b610f467643ef87de31642208cd887df10fc21d8c5487db320c643843b18f90f865e384ef17a90bde25384a905ed0ea61d4805c875b000c13883ac812702ec049823303750f6e22885de87970f544ae43c7886e10d413fc47b089a01720abc35902ae0d5a04ac527012a09fa03ac4510b920cfc03a8e2486a70d7c00e83530706118c25b8333087210c2074c6b101d10b1616281648783005409a43ad820a109430c422787d6089a049c40901250e5626187330e8e16fa1c2c55b1715023600c80a3011a12fa1bbc353082a0e0a1b5c003069b11fc1a5c437067b10cc1ad87fb0a3213cc427805c863f12c43164073801e05d44aa849b0bba129427d851f00e6017218ec14d0ab101661908377001e255402c800886370e744ba43198b9610d421984c908e6017218bc4d307660ea41d7844900ba08b429185270fb108b60a48143058a1b3a049c09304590c560bb8dfd0a320ee400983ef00e60d14256867f00b90c4e12381e70ebd0c3e051839f07e90c366ee810885df210413682ef02010b360a182cd028d0c2625b8a02860f02440a342938526339c2408d9c852711fc2418cde81ff113419f82930a8e151429e83550f820d144df800f0aae172c1c9849101fe0fca173c5930fee165a07fc9910cd2086405e80ff012d0a4e4db843081eb379c2f782931276252206ec56f0c7e0372057c88f01ea02ba166c2e703090ab6205805c8557002c29a82cd00ed09d61628274815f100405742a9855234fc0f58bc2855307a40f38bdc854f172c23e8436854300540dd81bd0b5206c417480388533274c13d805d08f618e2141c46d01b203241f742818812184a118c4b1080a0172113c3db00b908961de83448443079c3a042078c1a060a100cc7b049235520ffccfd049231820fdcc7903d62eaa0fbc2450ae907c61278bac83bb31ac1228d0c83b7076c122852083b732141238ca4835715d464541a9849e36220d3cd5f073a35c20cbc505082a124c22286a4815f089c0574195861a0c4c12c41938e421b7c38d8dc103ce13b20c8c1e703490636138848906b60d640df81bd0ac616b430d416b82d62d5c5af8249166906065a78b8716b62e2422b8b6882d705ac5b7824f166d05ae12382451679055e28f83410806055a0b0c1e71091009e2e484510866) (ReplayFast.packedGroup 6 0x30c1a6801f0036044414c8b3102ba02dc13282de81ff19dc36e86ff01fe0a6405bc0c3016d03fe0fb81ac816f132c2274093816e024c240817504f6030431c80a58bfa040c0c18288812702dc00bc48102ea12043fd8e430126005a033c0a5099603fa00bc9a70902252413d80c1064e264411385fd0996019c02d815f0352005c00441a984ea051a05bcd37016e146c0d486d108fe172c1e6835906ba13840258d64835309ec0d4852100ea25241b4895701ea0f3420388c104fe3872290cbd90bfe35920d4c1dd064e35943448d85191617640d483c2816f030c1a680b70a370444244c489164a007c5a244898032006c60040b7822202dc13d82fb93de030c1b4894912ae11ec13f8227067e132c24440b781860a64265815d089e02dc58a8b6503ce0bec34487850382146c5b640b7816e0da433d8735129209ec1ab89d304fe0f34706833e878b030c0c440b7818602dc14c84cb02ba113c5e58d6103ce148205bc3c50ce21a4405b83c30ade15540f8821f03ce0e7442443c582ba0a6205bc37b078a080c3448991184e2f4c05b878c82bb030c29e815d09960b321eec3dd12b901de1a285e100ed00d6086803489cb2f3441a8b668987130c14f8a070e1216dc272456d9c5635821f6c2db0dfd0f861f683e1087a35ea27ac1c1081d13b62ad8b70878719ec3908dc30b2e371a1a0c67b0e6a0e744e685a281af035c324833a80fb0efc1de807c85bf2c441898b2e80fb0dcc03e42bb86421cc2131c39d04c508ae2ad8d748443130c2f541dd8026055a0ebc3690fdd043e1ba84ec8193156c6b1404980260ecc72f839301920d02020c041021e01246808d1100b232ec5aa87c70dba1bfc0eb821d1a55075e190844718de117c6944071848e0772024c10f008209c4018820b0092340468d807100b22d52038c01d1cf219dc1108d290dde2efc03881de821f34b430b810f0082344402c894908c632ec6378a1316a9043e0878d2c833f00742338e48821f185c0878d21008234046378d110b7a31bc6948d11048a25241b485ef12ae0efc23181c1079a2efc0f3819d12521b72087c0411a4a12044a4407183ca0ef419d40419a2e01040eb8071033e202410c810f0bf6008c313419f833e13d4087c3391322043c22982bb00b5067e1db8031134e17f411581d500b6043c00e80211641043e33d819f087210ec1658d2a8083346c690804103ae01c40878d008083075c0388d010826010469082df0c12097468282c70f6a169c2238d1885bf3444152856d1a55043e0c683c305c20b7c00f867b0ee60e841cd8c6880e3075c0388d01021e156c68a410f9a42043c2ad8d2707360afc5a981d509461e8424b8c0e821f156c690810f0af22d4c0ea87a1018a303c1ae837780420dda2bcc01d0a6b0d7c1bb40719a02346c0388d16891f006430f446b848e14d2038c0710c250f0e3448cb885bf1a2460640719a5a075c2098071091e32ec6888b5508d609944688c6e80e3348420980510646269c2e189d3132215bc70a85fd0b9a016c32085930b2a0e5c0f2807113860f0c29e86570efa0b7a0ebcd2503ae345a176c6651b9a03320ebc1d705da348430e85cb064e3404311862119760b6c36e86ff094606b41228e150af1189e00e8b408c4332cc011867709461882311ccbb1a36172c23f86d106b205d41e6835d09c2006c5aa461d83ae3484176861d0b960c9c65d80230b12385469446219c2a342a30ec34d1a35186e12384dc89eb008c0108bfc85db120c27a42e585ca128a0ebc1d70c2e34b2087c3cd021e0bb230bc55b1a35075e0eb8d24855b089c15641d79a5a345c68081d70c2734843448d288aab17240b1450584ca14120ebcd010c2e186c309855503ad18661cb833a83af32ec30c81d716a9184e30982988c370c8c70a861b0f0a146c0db812a8c3707940f38bbd074e0a6230ccd2b130632ea30bc3230bb1184e4c8856f0b86269c2fe80c10902016c03386430b25184619385d88c1f172c305460d8b9616221ecc5cb07b1169e123843b1bd51646122823889c319ec6ea8721096e169a16bc1e905ad05ce0b988c085af0e6c16b84390b22396c317823f00d10e36010838c80eb0da4228807512ae138419f460b86423852301c0d70e860b7a2cbc1c10aef0794242c0c50aee0cea19ec48106790af60f482bd0afd04ae16f812b01ad04060808715020900de08281c1006d0db60e78596856718942e389490bde0db419c848503a20acc07882ca8bdf255c0dd85a50bdd0ace229805b056606fa2cbc1bb0b8e02742cf81628adb171c1918e148aab07541b880c48a4b079419d451b818a185c04144ff848a10f458144fb89fe0f0a20ec35f083913d62e580c1098a09c4210861d0a3637c226dc0b1039e0f0420744c9839e159c2b6855488b3098456c444d8596095435e433d8b92030419e86c6881b00540ab43e78b4a159a1ecc5450a7e136c239434d8b960d3208fc325023d0c66225831887ab32742ad8c9287032c6c5bb839d170d090e0f38adc83c7197c123824303c50bb660783cf1a3d081e0f481e717a5040e103810282ab172c21a8155084104ae29282ec80c70e7c0f581a10dba19cc349873300c604ac1c043cb853e34a21c6c3cf01090476257811c866f1204060804e8513048c08e8289066d0d9e1ea8e648633172c18c84cf0869)) (q (ReplayFast.packedGroup 6 0x40e00983bb0be103ce33d8178812303d40ab8013012232bc07d8bec81230dec03380f503ae0104048806701ea255c1e683691292118c0818157002604c412282230e921cd43bd812901e61c3c2d68ba8826316b45fd40f381ea055c4a48957079a118c033817f07ba09140098a510b8212dc07987e70262135c0af812d825a0a8a079cbbb19e6079c079417f848a004c1e684930222312c5d48c470bde074c0e88a510b82301c25b818f02460bbc02d864103ce03cc4e7840708060eac14b83070b3505f61cb857a82070064081415180321592081c67b0e8a1cd40a8409181ea019c0888103048a088c3a487350ef604a4249895703120f3458e870f012105e63a4873506d225244ab8463079a17d20a8c37f08723872094c43f02f2263a048c06706f60444249894912ae055c0eb8463079a004c02085c117322e5c58e84b703ce273c0798297080e100c1d58091028d03d607a82e10252019c152864d0d1232b46548bfb0b862334549836f0dde0e5c06e80d68253019c326810382222cfa07ac11116f60b846198531192103860f380a68097135c02540298b8600a419d407389aa13e40a04067802e353c07a806700e6038206ec0dd044d03ce4ab83cd1292147c1b485ef01e2070419f819d072e39b2039c073020616b4079410380321594049407380e6005c00983bd0e220d1421c81030252091433085ad180904a600b85ad17e9040e298810280e7005c0ab895700260f3424d85bb19422ebc03984a281c303d409480e082770ab419d4129820614c419680f28207005c65140e1802e038434481e90b763232070c0f5002e328429880e081f7079c2dd40f5822203a2033c06701ea0dec020801702222d740a885ad182d03d6033837b008203d429c81c1053e005c33981e706d20efc5f340f5892614e40e0829f002e062424d867281e7005c62140e9802e2e52033c37b0082044400b806716ba34e40748d4d02a20cb460b40e9853e0e6c07d89c30965019e1bd80410222019c34480d301d20dec020829f00ce034c4e083970a720704292867281d3005c5c788cd01c30b8461f40a78f0e0c4a049c01717cd02260f381e080eb007c4e389bd00021cd4377868f011101ce399870e80cf005c6ca402d805a1bfa026c281012d005e1708016809709cc0be8148808f07545b1402989f6165200bc1b70236011c0148017009630544a4827b08f60bec0bf80410206308a025c047009a01cc0338047002e012c6a44073808e019c0268047002e34c42a88029197e252417d84630a460102026c04700ce01340238017068e012c2a8807306d225245c582f108c60a4c64e82fb01d20102026c047009a019e1aa80f306b20d6c1ef80e0809b011c24985f7008e01d41b4804d05e2019c4a4809308e211ec213841f0b8a0b3402e8501067d01d62fb8047002e010412e807306d201d407a82f104b6029c03389490b861714009847108f6150409d84270302017419f83970a0204a40ed83e303e108067118332808f005c023811b1aed011e00b811b187a011c08d80171a95011e023811b002e08040888b8c840311ac08d8ce9067a36ba023c11b002e011c6a5836b0236005c6d88265003e046c00b8677118a091c2518daf0c2236b2023cac10236005c6a5811b0082046c00b822d040236446d8804707ee36b2116c017069a08b400f86770dfe046c319891d08c60d2c2e48dae845b007c33b86dd0236098413281bd038212ec64e420f8b961562106c31f0acd08062828245193d07be1fd80408053120431c802883c706cc30381b4809b172402640a58afe323a033c0f5124e0da42ce8356809b01d42a8804c8053390c17880c1090200a42a880670149029e07a80a71292171409d404d93de0132044c70f073e09f40448a3c802f005c0dbc1cf04f606ec09a836b036e269c721833d0c5a0f9a0dbc13500222b640e781bb05d209cc1858285051606bc0d4c0831c65062e14f84c70849060e05884c8806b006c01a417586520f820b8c36d09b501ee1d8807a82bb09ac246413b889209fa084c4d3045903a600c80e881ff15c42a940e789a6042206dc3af05a102f62e58472817735cc2e38d74809b030c02640938926012c17f80f500ea17244e9804d88c2132c1e3401786f6024c0268017008214e406084810696155c1a683590ac217f431c81830cae37dc0db85b080cf12040148551017a0cdc2938066809b024c1bd80ff0082152c12e80db198e307414f801f138e05a433b84250e6a1bbc37f820b022226444e981e113a202ec0f28d570fae013402580891aa6143c69d40db8a96036c08180e7180d040e13d825d00ea012c4a4836912ae03d44e9822704b6170c2d2859d04fe06fc493833f04c2109c280855f03b604a2073ccdd0d1233c40738019169605d41b881d5053617ec23f856b051636fa073c32702e2176467940db84ba039c0818075009625241b4895701ea274c1f580db043e170c220823a820730cc3448c470206006c0888b3282070c9c0b885d91895039e14f801f0cee05a425f84250dfe04ec357820b041e08344e8818b037606fc13086330cd6039c231849904820d640f18563120103fe04980ff020605745ff801902222d0a0aec01f003604445914103998e030c1a68d570532099405b8201118903fe04980ff020604440f78c068207) (ReplayFast.packedGroup 6 0x50c03587a1038205e441a83d103ae04b41168e15190a2db41af8e44845b31f46af82db0c221b742b641d79992314c5a282bd080a33443088cd282f3172c0bc8bcb057a0fdc5e941798b96359409fc13f0b6610e439a858e8287003c02580eb013e172c0c487a10c16070469b8cd50046108c089c11317a504a6007804b013e00ec698803b01d63334011842307ee35c204fc04b001e027c09480c3018219a43d0803b07ee09840e08041053e050c0bc812d195105e612282db0dfe08da0a1c59919e104a610c85fb001e012c04f80eb045a04a43d081c1064e04b46e382450356111c65441298cd2098433b86ff09462474678861119e503ae01f842c814b32a42e88be8813f012c10a800f04321e8401d8809038201ac06183f7008214bc14f80a11aa6027c6638409004605e45e4409f8252331c25f8c7b16c61a3401a406b843217ec025800f0b960c9c04f8d3b00d638546a9406b901204a4035860d001d027e025880902521e840e0866904c200ec00785cb0312182c6638c7b0cf61cd425f868d09821ac45b181d70cc60d24075406b8076352a032c0a5194d012e04f800f002e050c69782190cd21e8430185fb038235a40f48673052e0b1c560804b00ca01aa0a1c09f045102e61c1855b0171027e04f87a1038219a413081430496098c007409f813e1e840e0866904c208640a1837b0c0609ac020855f0496099a135c2190bf619a430187a1038209840a1800f1582012c0358065052e092c2cc82678ab6329a131c017192d050e00780170285093e6d8855b1b3d027e00780170076093c04f803b0f4207043348261001e005c12583d4849f08ac6b3409f8076003c00b83fd1a7900ee04f803a841335ec0ba8c83049e38fc15c85da83eb0434101881c838707a42c1418783d21e0a0bdc1e503ea07f42298784827f16cc131412d85b6128a07cc2070f0903de2ad8d8281a309140e18590811f061c1a78df4809f0e6c15f404b843205ec458400f85c2012c00780f71b4219a413080071afe023c40480d10dfe128c48e804f1b6903de6a7800f85c2003a07acd9101ea3592023cd371aae2d8c0db86cb14a231ea007c0f90096014400780471b1a012c028812d0cd203dc09280510a66032207bc0f71b2104b602580510cd2010405f8d6504c232440968cdc81db014469d400f801e011c6b687a1038219a413080898496325a007c04701f2012c09f800f011102e639984a31b050226334804b024a14cc114400f8cd2098414f823d0df21c8c35786ff0e8e03b4261855f011236b4674800f101202e209fc041017e04fc3d081c1000e335464584690a9a156c16d8d891b16128c2238d84827f1e840e0866904c204fa076c66904c211a401180ed105e059c21c8445008a0f34133413f8496317c01188c5026e156c11f81f708721af4657404781f2012c33487a104c234dc6a58d430986010405f804681f3012c04fc2190cd20b541f48573013e04fc29480f8838f36ac0338d7e81130a7c11e86fb1b820a7c0448be301ee2f7a0dbc41b1a6d067e2ad8d9a828704c46a141198ab635f2068cda105b633ba04bcd3717b219d46bb406b8432025c0bd806a812f06fc15882eb00d7027c04b82810375012e170804a809b006c086806a809701340258da0816b09140e3404b809a012c6a18809192e19a41308d6d19c609142c888c50dfe006c3558b830576363421e80d109fd012e0268da1009a00ec02580410cd2098405a8c7f0986324a05ac7a1038219a4130804d1a86092c6b6404b8aba012a026c03b0232013405a80411a9e19a44048261194635fc677824505b61bfc3354119816a013401d8041023219a44048261028603dc1c38cd4828735dc64f8ce9025b0fb42c841198082202469b8d4b198e11a43bc40b5811e00ec02681190169044e16d8112823319a43d0804104c2070408c822b0496327a08cc0f7045102e605c829f047a1bfc33b801d070903de1ca80d28173150c6ba819f16d102d6026803b0082352c104877908ce355a026c2190bf61e840e081190076012c404804d19de0b6c36e8ca3097635fa027c4471b6d01363348261043226d4026818904d6013c011846901ee059c04f8097079a02d40db8dd4809b19a413087a104320134027c22d18be02e466a404d804611a407b8167009a027a025c219136a19a401d804f0095023e2ad8db880af327c2e88be2809f05ec01d804f00ae135c047814302b604b20dbc4b7036d09ae5c68ce91b220d8c64f422d803a008c5a5411984d6353a025c22d04e604641f882eb009509ae33482610f4204c4404804798f6011c663846911a100ee01d842a84a70ffc6c542418f8e128a106c20d0ad108ee122822309d100ee1f4821900762112116c8b1013d026e12985f28077026c01d81ba836f0524188814280af06dc26a853f00ad023e0bd84d7058a050a027c53d0a8a122c02740738032023a025c0730095089e06184d302a9075e6a581d19aa61c3c5e441b78a2e13542a2848a83030ce4226417f8cf6041639287350e420d4a01fc48304e20edc0bf803f020905fe2e58483075904be153812e8167007425f80850d1a118c01bc271006e0eda03bc4830841003e190800f11e20ef405982ab00ed05e633c853a82bf030c26983da8263156c6ab4129803a008c5a1410b8ae6042c0aa831909dd)))) (q (q (ReplayFast.packedGroup 6 0x1442ad843d0ae60e4406983cd18ba02cc655406f804a01ec0388c4b188e01bc22a4071805e01c4012807b0196008404784550149023e010808e80e300940178071003a19dc36e807b011e091c29b81a503d203745f4408f9b7619dc36e81e908be06ac6e1407180f62ccc24b86dd1732091c0d281e9172d00be038802f004a01045a6808f0ae603d2047cc09004a008433d87211a1a023c68183a518c5023e0128c09004201042b980490aca2ef2017c071185a00bc0388025014203cc07b808f020218446c241019aca0b5c6bb40f788a2156c0c08d8a811f023c30880f6811f125c377808e8143009403880a101e700bc03880d504520092076c0631795023e2ad8252805f01c4012802f01da308c592801d011e309433d87210ab630ac2e580f31506307c42683f7184d03ce3388dc100021b5c6148a41148a04043058c2681db01c401280ed01e5040e1e7835f123d03ce221872116e635946c483a5191503b60768071004a125c36e8d890ab603cc6c2860f1b1503ce0f48e3f191503b60178071004a02862a385eb1aed00be038802f1859019e10f82dc805f01c4012806701da2dcc2218721014200bc6af8d81074a3212050c4970dba00846c480a103ca079c1038bcb0c320afa076c1230049019e012806700e2008424b86dd01da362407980a18142370a079c1e503ce03cc1d9810f046503ce2df8bd281db125c36e802103d20b746c480a19c7e06aa033c071004a019c0508b25185230945418c1f003a03ca050c07100ce00940508d5d01da2daa050c4430e42040c0918573027e050c0bb83b9096e117409680a08287008422187211b1202d45e584a1048504fe6af80b51b01048e010842282072dbc2858b6480cf01c40338c2c820307a416e81e103be068413c824d053a086c108406780e235fc0128b7300ce01ec6c240678042130435886770dde1b740f486850342082c0e08101006206e4130806719a904062ad857301f701240a88bd681eb0c942ad870b1a1d03ce48d8e6a80f7170c03d40ed81d6110c39040eb82ea066a038c07101d63042017c571077205dc2e1833b0b2607f401740eb804a01bc2d74071804a01c4056804081cf0c9435940d3857e056422e40b58876066a038c025015a01c4192802509be09142b9870b0ab631b2038c0ad00e2137a056c49701a5028e1228bfa812f2e441af8d92811b1004275408b971a0d7c6c84087803a2c7a03bc3251b321c2c0cf406f80420074599406d837e040414881230a7e12ac186406780420b4a023c12b037d00960128d43004a011c69b405f93a600a2023c11100be005c0128323183a353c5b180190236352c0db8d0118f619dc24784b5096e0a5c02380ed1a7600240a38a6700de01b419d8d52808f009400b8d4f036e34040c489ef008e040c31d847700b9017e0888017004a30746a78bc916c6006433b811b1a9606dc25a848f00820a5c02f81d90ede019c1ce8d3a80cf03cc033405f896e0064000868f097e1a5c051807301160df40b3805f02960512031c3b9067500960468d6d011a30dc0468c97011a0094043806315ce03ec5ef406380ee018a048c70f0d2a07b2012c087011a01dc64b82451b3e36845728ae1004a01646c6843d044602d43a48721097212f420b833506660e6424a8728810f023464b8531170501de04b84d9012101a62ef844b00ee0a9c20782cd03a6021c0ad825500d10246048808d015a16340688da100a23632056c091011a039c64b8da11b1a02b421e85730a25039e18a8da31706325c0f4873e812f023404b809081970ecc26980e7076a032c3ad40dd8026043c22d8df306e6040c71740d18ae6012204bcda5048e025c68d80d11b422b9c2698b8302ee006416e8da281a3091c0688d8d00a216342358b8281a30c540c38da2812f091c14f84571bb2368c37f86f705061c7c46686d71b1a2e0c0d281d50aed02460468bdf01220a6c13081e70f26325a048c08d17be2e0c00c85d1192d02360488c2d0122046c0468097002e07746b28d6f0d1235e40888b6b003223343b986ef072e034406bc17b0675034600b83231c2a170c06b85cd06de037204bc091011a07746b28097003219ec17a843d1915025e04880d0811b046c04880970122046c00b8d7f01a200646bb8bd91aca124c4ab83cd1baa37d4121808d096e161402040d182222dca048c0d1002e310c08d8111187a2ccc048818d180e006c07981431865034608d8111002e071c068864d027e0064466867b0dba1bfc17a81ad087208fc64f80910d7a07da068c017038e03ac00c88cd0cf61b7437f874901ea0da44a4895702ae118c1e68013082e10e419f83971182327c5f181e701a103ae0888017038e2e345bd8091031a0acc0b58b3f169603ac5cc416b856605aa0a1c64d17f504fe3268b3e825b269c2fe8117067504a600982248227004c013407d80260efc1de807d06ea13f41a240eb887e13ca050c48919a6161c664409f872e0b9a00fc01f00362ca2035c5cb027d018e2968040806b012c007806b0182030c04f821500c608643d083f70a5e07040508d3701d610241e88677097e128c3468cd1190a00d45b640eb977204b45e9406380aa012c007806b0182030c04f80eb06f601043d083f7038234dc031811319a903ae04f803b1aed01ae007804b01d6027c2e583270252) (q (ReplayFast.packedGroup 6 0x94018808c80a3356c08f80c8806f0094018803300c601a403b80371ade35cc20e81c51aea33341db81c1080a320201bc0250062018c2b7803702ee0ee425b817501d61c8438e86df1bd21b3420c8208806f0094018806300fe35fc1af856f004201440428bd50b8602d40e2871917721a3401b40858ade034c0f3851519a6064c05a407f864a173470a40778ade356c6ae855b1ac601dc664851503ca079c076407788ba12dc0bb839302fa2f2a034cb6516d20c94034844709d901a65b5850b16dd018e0198025004200c40178063079e01dc061807f00d205fc6af4069804a00bc018803300c601dc03f80c3079e00841a3810301222f2c04280c901fa01a2042c03300620094031807f020600842f28d6080ff00845b28b6d073603343978dcb0ec6156c5b8846f16de0d0c59b4077879e008403b807f1abe14d46bc407f8206359203bcb6516da2dac1cd855b019a2dc43978dcb0ec62804237843b16dd018e0198031004a00bc1a3806300ee030c2e480e716d2356c6b8835f03d208ac0338439089613d403f407780c6173c0198031004a008403b8b691ab635c46b7855b1aea02ec0f48515199a189416c88231b8501de03180330062009403b8573064a02142b983250e1602362ad850d19110216385811880ef15cc192870b0191018e018802f004a018c6bb80c30ae6134c0aa822880c7009401780310066018c6bb85731aca35fc03b850d190901de2ad835f00ee0214046816d1cd502361e98d86810b00842c38cd280ef07146c4406396d215cc031806f844e13b2031cb6500af2dac2868b3680670094018805700660c8422382288067009401983cf00ae00c40178063018611441ed84b700ce02e2031c025006600c41148d7f1b0a018c1e98cd48067015c0128031005e00cc228815f030208aa019c057064200cc2238025005e00c402b803304560ec408a80d908da13341eb80f100ba0dd419f403380ae00c4012834700de014c06a8d6f1ae207a428a8ccd02ba271c2268749006501be01280310456009401884ed0ae60094018855b01f501960b08bd680af0194018802500ae01bc1fb83cf00420a3c2b7855b00ee170c0b9407d87ee13b2037c0250062008402b806500de00bc1e78021010a0f1403e40858122076c29b407d83e20212037cb6d03d201ba03bc479191101be5b78479166d019602b80250062019403d83f704550196018802f00ae00945b9806500de35c4010807680df032c12d8203040e01ba03bc1e900ee032c2f1407783d2080c12d85e300df030c26985730d920e4c1f28317075e0ea421886450952153a032cd730196019202bc025004200c402b8d7b00ee01f45e881e700dd00f6109812b007901de6bd8025004235e40f4806f88f2320a02bc02500ae00c4017806f0c1617340318cd5017e062428a81e717b101be2ad80631b16335405f8271031203e2031c021098222446f4839700dd015e018802f024a009402b807b0c16173403185e7199a14540c481e7179d018e6b780771ae5015e0128021006200bc09280571af2360403185110312076c042c2071b85018e17e8c8480af00c4017806300ae35bc06e815117a1015e0318031004a015c6b981e900ee333428a822a80ef0bf46404057806200bc012857300ae07a449380dd0b9a14540a88bb880cb05445ea4057804236240f48057138e370c2eb852a80c700c45b94057938e11743b484b7024e070a018c031004a2ccc00e80a309b900c6031802f004a00c402b8077079e02dc2e480c3004219ec6ea84b70bbe10dc2258463010a156c1ae86590c22019423e805d0b8a02a203bc3cf0186008408983db096e0e0c32c87550c2207ea02bc063006200bc012802100ae136433d872100ed015e061815f0226015a033c6250b9217b416586148063009403180670062008432c8ca28063008433d855b079e23041cb87490cb20cac648806f195e317c2e38053006209c415b406f88d220bc325838c80cf0094031806f00ce36ac2b983250ab61c2c6dc4067804219ec390806700ef0d1c0458d91049e0ccc2e3857d09b9019e24b86ef0dba173c19280670ae21c2c2ad807700e31434657406f804a018c190849700420d1c0378447049e0a0c2ad85650cb22ed2037c6dd0dde019e31b8dad01aa156c6de406380de018c0128067048e0c9c2ad878303d231342e58e15188d019e1938b2f003a156c62485cb1c2a019c622406f804a138c01280210cb232b2031c02500c6312c037808d165501be625850b011a091c59380e10f062c440f4807d1659018e037802500c600841e7861b1baa19ec39a837f0e4236641cd8399065636cc04b8af915ea0f0c1c68333048a065a031c02500c601bc24b86ff0dba0874010867b0e42363c6d48b89093a066a037c02509c6009424b806f094601f46dd406f804215945f54063805e00940378063014230cc0388b328143138c010867b17321c846cc808f86be134c061819b066210e41cb836680e315cc7328397057d018e037802500c6312c6198c43011e2cca031c06f004a018c0384037806200dc17382f7029d018e12380210a6e370c0f281e900c6142c1e18db480c72f6c0318d96811f0d7c12380b50876071420e85a10e421c7423287010d9a376413b891c80e30094010806f0cf61c846cc8b99033636dc15f839706be) (ReplayFast.packedGroup 6 0x17240408031002e1844058801f016602c400b80cb058e097406180c91a09030e2e480c3002e031464b40cb8b92009c00b8cd7017a3382062c5c9004e005c0b48815021a2dd405e8b7e804300c406280b30042032c2d78d20819700842e480270c22032425080bd079503262608dd7098e1bc2062cd770062172401380170c2202c400f8d65017a3612018c013002e18443d0803503820b1c0188035002e16646d14093802e3082040c541052a024a005ca550101000e001800a804b000c01240578006015a037c00300dd030e001811c80d7000c03540678006019a060c003021502fe00184e4817b000c2c440bb800612ba05cc0030bbd02de001889e8143000c21540098006002204fc0030865026600184348127000c21b408780060522040c003028d01360018340808b000c2fc40298ade00a2020c0a1013d001e0c4800380060114003804d002e054a003c0450186066401a8047000e172c2ac8081010e010400b852d192d021e00b85711a36325c0b78da2810301140cc803500fd018e1e0800e803f007c043405d999e005c665404d826a00d2022c003026a003a00fc0810042007c00c8b46804f114402280270302011a022c04508a2005c06183c1006a010464b8d431ada091402640458b92114406d87f300c6000c02289c508160e2421784a700ba11f4041c3c1008d018e3f9815f01b6018c2e4845107b610cc0138389099e0e2c009833f08220262031c451018213140138046809b005c20982b50a06368c094809280170a5c0a381490296059c0678235009900260058063001100960a380250281018e19380b1001d00f62e98b9c807309bc0de40058026073c2b78013016e00f4031870b000a06c40d980390375018e0318013007a020c0f98518810706bc146825880c7004c2b781f900f2018c0d7403d816e15bc009831d007a020c06287b7063e039403c805a816f085c0dc826f0c0502d62dc82f28167005c12f85c9064e05c435983d8815b004409a404989a6030c01380d901960122054c0a9003a30d413e8ba281532cb413e8b10810f007c0438c02814b072c14681ae814700ec00940a190a617f402d82690141025e1348096814317f40e481bc813f004c404804680d30044128813900d1024e0498bde80db073c036409784da0392036c0830f6e01b2048cae70811015e02b8b7e811f02dc269808f017a0d941c7408f89a6030c05e812e811b17fc5db4085802e367a03fc0171ad901a6008806880970de42b3404981b60054269804b032a18040248146804f0054013407d83ca08fc0d7407b8e420cba03bc327041d01ce161823f026606d2037c71f0e660e7418485a280db031418f808280d303bc0d840638b86152202bc83517b9014617480e4809706d42d481e3045e051a024c015058100fe060803e803f008c00f4035806a004a023c04b002500de0cc8012801f003c009403387ca170c2b98083018a12c411885d509ee03fa018c0171a8500a608d8029074e063c09d402f8ab633d2012c51d0309004e0178d37005e307401780330062004c01280ad0082008469d8d4b079e00dc57381cd179100de061817f16c500ce012802f0ae600c40238227026100c6018802f004a00cc6a780511a9500ce012802f0062353c2b9832502621c2c2858d54806300bc69d801380b200cc0098037158200bc0248033002600dc0128041092e110c37f87351a9600c46aa82af18f5014e1e78414809315cc0248573006e014c060805709a6031c73287f507ca0c5c1d7847500b9015e0298037018200bc01284d90042125c37f806d04c2231411e829f03fd014e01b80470ae6030c26980c71cca0f9408483af059a06141818164808f00940178021092e1bfc0c58d00806f00dc0178d4e806f00cc068801306420094017804711e200dc6a540478026352c6638469071a04dc1ae8604806700cc01283cf004200bc0298bc916c601cc305820b008d014e33886eb03a100de1108040806700bc6a58025005e15cc2ad803300f6014c6ab4033892e1bfc3778bc91aae354c63d805304fa3554105880110e100be01b8c2d00ae00dc019802f00d230cc03181ef01862b9c2e58327187a0b940358e15174d01a602b806300cb172c0734063806e01940124057806e30b402b8037004a018c62140658ab63132031c23b17f5015e01b8033186500de0178057006e009401080331aca19ec390856f03aa0a6c2fd85c3018a020c24282e906ba0a2c4d58117013d015e01b8033005e009402b8021092e19ec377872103aa17ec324848480a30f3c0284057804219646484051804219ec1958890806f0144012802f006e3612028c0250246125c36e86ff035a0914654403783d2125c37784e703bd00ce02c802e806327141cb80cc805f00c46168031005e00940198063006e0f3c02880c30c22015c03e835f020a1b7c4ba839707ee156c6c3833b03ca38fc644405787ee0322028c025006e0f3c031803100a2015c1af897506360e5c2ad806517a2035c6be4065804a00c4028803700ae0f3c1af837680a300cc0188d64806f018c0198025006200bc01b805100d20fdc115856f09a6023c1138e6502ee1c6c1cb86910ab60192034c56f1ab6089c06440518ade01bc5b4403780c600cc0128031006e014403483f91add01a60318031004a047c08c8063023e))) (q (q (ReplayFast.packedGroup 6 0x760008a17001d006e000800f039e06ec1ab85a505e5000e0008003003a003c56c8261001a006c4388dd70002003c05889a51729006e00080151b6d000e0008015001e073c150800d000610f421f8d988007000400e800f15b20984006800310e20d443c78dd701be1302001c001003a005400781cf0376082c56c8261054202c400680210e920e8420c8b79096e006c21280c90006344a00ec001001a003c05881cf05422b64130818d002a0fbc00e8001001e073c0dd820b15b20984150800d0b560a5c14f80210e920e8420b8419196a118c25b835b012a021a010c67d0e02077c03e8238803b00045a48cd919da09240168870802f19741ce89c303be09f40f280790a0d0036000800f001a103400e8c9f001a044400b8c9105c2023459f801917f5007608d800d992e0026000800f039e1e84000800f0012003400e8023002a285c1058ad910a6114c1378261039e0edc33b867b0de21bbc390829703be07940d7823f0592231401280eb0041008e000800f0782008a005c0010016003a011c0010ab636e40cf855b00e1005e00080ad001d0056000800f039e053404e85b50e150036000855b001e02c400681cf167e2e6c1db8b4b0a1a04dc5bd8439087e39dc3958b990156041a006c001001e02c45ca40098002018a003c1eb07460cc451e8581005602ba000c031002e0c9c2098027002a00040038009043202dc10a8091006a34bc02e8d6904822d9a004c027002a001c00680130022073c2ba83c8800f00243d08007039e00d2003c0090f4219a41438027002a000400b8023000e3562011c017004e00540008bcd001200ec6b387a100d6073c69740098026009c00a8001005e00cc0048c1f004e00540008bcb0062357c2e580b101ce2d940298d90801300bc0198027002a000400980310b9600245e98c2701ce008c6b881a705d900260178013004e005400085cb00122e8405880e70072040c5e740338782004a017c027002a00040188017082601746b48093179a019403a8d66804f005c023802f039e02c43d08037004e01fc0dd8ad9041609840198da50492325a013c047039e009a01bc047039e00dc013c011004d00de01b8083033d00de2ad80368073002458a40278366009c02383c1008e04d402380b104c208fc018801700221f4c1058219007200cc5b38bcd1ab2024c1fa8d68806708e437d8dc10062005c4628033015100e62ad8d9b006f00245f6402795b2011a003c0150002104c02e85cb0062005c01380590782001c01b8b6704b604f463f82a903e9008e0588b6c8013156c0048015006236f41d18023057e2e6a011c0b1006900260008031006a33546c280230cee1d9c004403781760482018c32700620fcc023403380322e0a018c081000900be2e480e70061008625086f0802b00fc216400d81820082005c459118900260f583a30a1216041ae80b4800300bc000802305b61bbc01a81cf15b2098450b820b03be079417181ae8003005c0058bdf00020114004400180120f0400b8d8d000202c400440018002005c5c14001865200bc00b801b00021a9c01c8c970492022a004c00b006e00bc00b8013178600245ac8c73003619a4051826100420d846a0400b806e00bc00b804b1a8600340058d8d0092005416380728017005c017804b006e350c00686770dfe002c6d18033058e27440278da6806715c406381cf0065002e000868f002e07ac1d1858b15ba346c14b84d30015003600d8b83001a0282025c085006e00bc00b8d430096369c2e5801701620f045c18d8d00360132025c037002e350c01782650162073c5c1801b118a032433d823f058e1cd42d48c971b1a10a40014037806e0914131403780ee18440cc8069008e172c00b803709e206446c682c71b461b7403783a30e3e367c19a84d30872026201bc07700d2066402385cb006e005c02b8d8d058e2f7c04780090096367a02bc02f01c607a400b832700ae006c6e3874b0de101de00b807703ce1e1413087611b4901de00b8da500d200bc03b8261037a0704044800903461b74355808b802e2e0c6c6866d192d022600b8bde80ef00dc180825680d301dc0e0806880ef009c0cc8017027a001c013802f002e01644958b1703ce067436e87c7014e2e02034c7a1006d013e2b880768073005c0108da4805f00bc67480390ab6019467a402f80d202c4027802f0071013e044803907ee2d2c0278cf0811333741e08069806a00e600b8ce2806300842e487f30082073c50b80790416167c0f282cf05e6026c1ae8439007200c2033c6ef03bd00e610081de8063009c6c883270042073c01887a1142e082c05885c91c2a009c6cb802716f630cc1878bda806317f40344021804200e4018404b802e338c6d18089170500c60188017006a350c02580350b92004c30880470f4219a403581c104c2019c00b8327199635a405f8089803602f2033c0170111012e0138035002e363201cc6110b92009c00b8039009602e404f84d1030618ac248404b860a073c0588611004e005c225804b0f6e17a456c81b3035e09cc0088303040900e60e7817100ce12b444340318062005c01a8d9e8063009c00b80b10102007c6748d91193e009c0588611002e367c6d68b8d011630f408685090ab6121c5f18db1038200e40344021804200c4040c219142d008601080850042) (ReplayFast.packedGroup 4 0x2c4012843d0046174c0138b6d034e234c03d4027942e082c0e780b1000e008400c872107020cba011c0031636008c5e940038c6a000c5e74025942e082c01285d3175a008c589402596763214011c019000d007e56c800e802f02040074007839e001c56c401580063592007c001001d0036004800b800635b2003c1bb04c2082c01140038002003c0e787a1000e000c05883b7003e005400680091b4a092400540078002001c08d800f039e1e8409a80110542274c0dd8ad905d200746df8025004e30cc429805b0416310c5d480171879009e000800f039e0a840dd8ad904160984058802700562dea013c001004e0794003800f039e06ec56c801b06ba046c09a801104160984058802900570064011402980ce0004006871f05f20cc458c839d1709009e0008007001e073c0dd8ad905d20074429805b00f208342cf85cd02c500960728028803b000400781350022073c0dd830b014a1edc0d440078002003c0e787a10162007410583c1026a2b6400882610046007c0208007035e01e411f806d04721bfc37d871f1b82009400c80a8800f000400781cf0f4202c400482610046007c0f2809703be1bbc37486930e3e1d8c0128019185e2e8c0038c34804b0004006800916fa2dfc5ba8b17087a1a6a011c8c50cee08fc3778e11035d)) (q (ReplayFast.packedGroup 3 0xb84009400187820034000801f002e003c00a80b10006001409a801116322e9400c800717a100160008005000602c4074801b187e006400080071af1006e02a801c800b00141ae801a800b000c05880050046046c0104023800202c4001800500460e6c54980ad1631008e0008323016e2e92010c003000202b45f040058002174c02181eb0746082c2dc83310e361a4437580610236127c1e6850f0bb9000e08d8023000a09840e781350036285c008835d0416000c21e803d17ed000e0018c27094a008403d40038ba6000a011c023064602dc00ec11b0ade285c00e805100bd008e056811b04c2285c105801b06ba) (ReplayFast.packedGroup 0 0x4800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27013 : (runProg 6 (evenMask 217) (s27013,get4 s27013 0) p27013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h61 h67 h69 h74 h83 h85 h89 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s27013 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4903,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1143 u85 85),Z6004,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2050 48),(R Z7057 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3009⟩,⟨⟨Z300,Z5100,Z300,Z300⟩,⟨(R u32 Z1431 32),Z6274,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R (R Z7240 u74 74) u89 89),Z2230,Z2230⟩,Z3333⟩,⟨⟨(R Z559 u67 67),Z5265,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1642 32),Z6680,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R (R Z7410 u61 61) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3561⟩,⟨⟨Z773,Z5674,Z773,Z773⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6853,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7724 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4962,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1216 32),(R Z6058 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2113,(R Z7119 u89 89),Z2113,Z2113⟩,(R Z3077 u52 52)⟩,⟨⟨Z353,Z5138,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z6364,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z7273 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3395⟩,⟨⟨Z616,Z5342,Z616,Z616⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R (R Z7467 u61 61) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3641⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5745,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1936,(R Z6890 u89 89),Z1936,Z1936⟩,⟨(R u119 Z2821 119),(R (R Z7781 u61 61) u125 125),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3881⟩⟩,⟨⟨⟨Z182,Z5022,Z182,Z182⟩,⟨Z1309,(R Z6125 u89 89),Z1309,Z1309⟩,⟨Z2156,Z7156,Z2156,Z2156⟩,Z3202⟩,⟨⟨(R u65 Z447 65),Z5177,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1546 96),(R Z6524 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z7313,Z2310,Z2310⟩,Z3446⟩,⟨⟨(R Z665 u69 69),Z5480,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1761 u114 114),Z6764,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2475 112),Z7536,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3697⟩,⟨⟨Z989,Z5851,Z989,Z989⟩,⟨Z1971,(R Z6948 u89 89),Z1971,Z1971⟩,(R Z2866 u52 52),Z4741⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5064,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1360,(R Z6196 u74 74),Z1360,Z1360⟩,⟨(R Z2188 u74 74),(R Z7188 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z522,Z5221,Z522,Z522⟩,⟨(R u32 Z1582 32),(R (R Z6597 u61 61) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z7365,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3510⟩,⟨⟨(R Z720 u74 74),Z5601,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1843 u52 52),Z6804,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2673 116),(R Z7694 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3764⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5954,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u119 Z2015 119),Z7009,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2979,Z4804⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4911,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1147,Z6022,Z1147,Z1147⟩,⟨(R u112 Z2065 112),(R Z7071 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3032⟩,⟨⟨Z310,Z5110,Z310,Z310⟩,⟨(R u96 Z1445 96),(R (R Z6290 u61 61) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,(R (R Z7246 u74 74) u89 89),Z2235,Z2235⟩,Z3341⟩,⟨⟨(R Z564 u67 67),Z5279,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1647 96),(R (R Z6706 u61 61) u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R Z7437 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5696,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1905,Z6860,Z1905,Z1905⟩,⟨Z2770,(R (R (R Z7731 u61 61) u89 89) u125 125),Z2770,Z2770⟩,Z3863⟩⟩,⟨⟨⟨Z147,Z4981,Z147,Z147⟩,⟨(R u96 Z1229 96),Z6074,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2122,(R Z7125 u89 89),Z2122,Z2122⟩,(R u116 Z3087 116)⟩,⟨⟨Z366,Z5143,Z366,Z366⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z6384,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2274 112),(R (R (R Z7286 u61 61) u74 74) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3417⟩,⟨⟨Z622,Z5417,Z622,Z622⟩,⟨Z1712,Z6739,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R (R Z7482 u61 61) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3656⟩,⟨⟨Z921,Z5785,Z921,Z921⟩,⟨Z1951,(R (R Z6900 u61 61) u125 125),Z1951,Z1951⟩,⟨(R u119 Z2828 119),Z7800,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3886⟩⟩,⟨⟨⟨Z187,Z5046,Z187,Z187⟩,⟨Z1317,Z6142,Z1317,Z1317⟩,⟨Z2164,Z7170,Z2164,Z2164⟩,(R Z3207 u125 125)⟩,⟨⟨Z472,Z5184,Z472,Z472⟩,⟨(R u96 Z1557 96),Z6552,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z7343 u89 89),Z2326,Z2326⟩,Z3454⟩,⟨⟨(R Z670 u69 69),Z5498,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1770,Z6772,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z7544,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3706⟩,⟨⟨(R u83 Z1016 83),Z5862,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1975,(R (R Z6958 u61 61) u125 125),Z1975,Z1975⟩,(R u113 Z2927 113),Z4751⟩⟩,⟨⟨⟨Z288,Z5068,Z288,Z288⟩,⟨(R u83 Z1394 83),(R Z6216 u74 74),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2204,(R Z7197 u74 74),Z2204,Z2204⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z534 u9 9),Z5237,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1603 96),Z6602,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z7376 u61 61) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3517⟩,⟨⟨Z735,Z5621,Z735,Z735⟩,⟨(R u116 Z1847 116),(R Z6831 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7700 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3817⟩,⟨⟨(R u21 Z1102 21),(R Z5964 u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u119 Z2019 119),(R (R Z7030 u61 61) u125 125),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2988,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4920,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1173 u19 19) u55 55),(R Z6034 u74 74),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u112 Z2074 112),(R (R Z7081 u61 61) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3041⟩,⟨⟨Z335,Z5120,Z335,Z335⟩,⟨(R u96 Z1456 96),Z6314,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R (R (R Z7256 u61 61) u74 74) u125 125),Z2240,Z2240⟩,Z3375⟩,⟨⟨Z569,Z5293,Z569,Z569⟩,⟨(R u96 Z1651 96),Z6713,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7443 u61 61) u89 89) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5707,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1920 u69 69),Z6866,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2780,(R (R Z7747 u61 61) u125 125),Z2780,Z2780⟩,Z3873⟩⟩,⟨⟨⟨Z159,Z4992,Z159,Z159⟩,⟨(R u96 Z1241 96),Z6094,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2131,Z7132,Z2131,Z2131⟩,Z3175⟩,⟨⟨Z379,Z5147,Z379,Z379⟩,⟨(R u32 Z1522 32),(R (R Z6398 u61 61) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z7293,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3427⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5440,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6746,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z7514 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3665⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5805,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1956,(R Z6912 u74 74),Z1956,Z1956⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7817 u61 61) u125 125),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z4212⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5055,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1348,(R Z6172 u74 74),Z1348,Z1348⟩,⟨Z2170,(R Z7174 u74 74),Z2170,Z2170⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5191,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6568 u61 61) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R Z7348 u89 89),Z2334,Z2334⟩,Z3462⟩,⟨⟨Z679,Z5505,Z679,Z679⟩,⟨(R u51 Z1785 51),Z6786,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2484 112),Z7559,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3733⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5870,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1999,(R Z6985 u89 89),Z1999,Z1999⟩,Z2958,Z4763⟩⟩,⟨⟨⟨Z292,Z5072,Z292,Z292⟩,⟨(R u83 Z1406 83),(R (R (R Z6230 u61 61) u74 74) u125 125),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2217,(R (R Z7204 u74 74) u89 89),Z2217,Z2217⟩,Z3321⟩,⟨⟨Z541,Z5257,Z541,Z541⟩,⟨(R u96 Z1607 96),Z6634,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R (R Z7391 u61 61) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3525⟩,⟨⟨Z739,Z5634,Z739,Z739⟩,⟨(R u116 Z1854 116),(R Z6837 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2713 113),(R Z7707 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨Z1133,Z5974,Z1133,Z1133⟩,⟨(R u119 Z2023 119),(R (R Z7042 u74 74) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2996 u114 114),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4932,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u119 (R u83 Z1193 83) 119),Z6042,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7090,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5128,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1472,Z6344,Z1472,Z1472⟩,⟨(R u48 Z2249 48),(R Z7265 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3385⟩,⟨⟨Z590,Z5305,Z590,Z590⟩,⟨(R u96 Z1655 96),Z6724,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z7458,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3633⟩,⟨⟨Z883,Z5731,Z883,Z883⟩,⟨Z1925,(R (R Z6882 u61 61) u125 125),Z1925,Z1925⟩,⟨(R Z2785 u114 114),(R (R Z7767 u61 61) u125 125),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3877⟩⟩,⟨⟨⟨Z178,Z5007,Z178,Z178⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6104 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z7145,Z2136,Z2136⟩,(R Z3181 u61 61)⟩,⟨⟨Z403,Z5160,Z403,Z403⟩,⟨(R u32 Z1532 32),(R Z6498 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,Z7302,Z2300,Z2300⟩,Z3436⟩,⟨⟨Z647,Z5459,Z647,Z647⟩,⟨Z1751,(R Z6756 u74 74),Z1751,Z1751⟩,⟨(R u48 Z2468 48),Z7524,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3675⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5816,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1960,(R Z6921 u89 89),Z1960,Z1960⟩,⟨Z2840,(R (R Z7832 u61 61) u125 125),Z2840,Z2840⟩,Z4732⟩⟩,⟨⟨⟨Z262,Z5059,Z262,Z262⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6180 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2184 u74 74),(R Z7181 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3264⟩,⟨⟨Z518,Z5203,Z518,Z518⟩,⟨(R u32 Z1576 32),Z6584,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u125 125),Z7355,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3491⟩,⟨⟨Z697,Z5511,Z697,Z697⟩,⟨(R (R Z1815 u67 67) u115 115),Z6797,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7688 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3760⟩,⟨⟨(R u21 Z1044 21),Z5883,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2007,(R (R (R Z6991 u61 61) u89 89) u125 125),Z2007,Z2007⟩,(R (R Z2970 u50 50) u57 57),Z4774⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5091,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1424 32),(R Z6252 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2224,(R Z7210 u74 74),Z2224,Z2224⟩,Z3326⟩,⟨⟨Z550,Z5261,Z550,Z550⟩,⟨(R u32 Z1632 32),Z6643,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),Z7404,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3555⟩,⟨⟨Z749,Z5658,Z749,Z749⟩,⟨Z1866,Z6845,Z1866,Z1866⟩,⟨Z2749,(R Z7713 u89 89),Z2749,Z2749⟩,Z3847⟩,⟨⟨Z1139,Z5992,Z1139,Z1139⟩,⟨(R u48 Z2044 48),(R Z7050 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u51 Z3004 51),Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u85 85),Z6012,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2058 112),Z7059,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3028⟩,⟨⟨Z305,Z5101,Z305,Z305⟩,⟨(R u32 Z1432 32),Z6276,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R (R Z7241 u74 74) u89 89),Z2231,Z2231⟩,Z3335⟩,⟨⟨(R Z560 u67 67),Z5266,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1643 96),Z6684,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z7434 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3572⟩,⟨⟨Z774,Z5679,Z774,Z774⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6855 u61 61) u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7725 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4965,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1218 32),Z6062,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2116,(R Z7120 u89 89),Z2116,Z2116⟩,(R Z3078 u52 52)⟩,⟨⟨Z354,Z5139,Z354,Z354⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z6366,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2261 48),(R (R (R Z7277 u61 61) u74 74) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3397⟩,⟨⟨(R Z617 u74 74),Z5362,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6734,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),Z7469,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5746,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1943,Z6892,Z1943,Z1943⟩,⟨(R u119 Z2822 119),(R (R Z7790 u61 61) u125 125),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3883⟩⟩,⟨⟨⟨Z184,Z5023,Z184,Z184⟩,⟨Z1312,(R Z6126 u89 89),Z1312,Z1312⟩,⟨Z2158,(R (R Z7157 u61 61) u125 125),Z2158,Z2158⟩,Z3204⟩,⟨⟨(R u65 Z450 65),Z5178,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1547 96),(R Z6528 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z7315,Z2313,Z2313⟩,Z3447⟩,⟨⟨(R Z666 u69 69),Z5491,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1762 u114 114),Z6765,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2476 112),(R (R Z7538 u61 61) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3701⟩,⟨⟨Z1001,Z5852,Z1001,Z1001⟩,⟨Z1972,Z6950,Z1972,Z1972⟩,(R u119 (R u116 Z2867 116) 119),Z4742⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5065,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1373,(R Z6198 u74 74),Z1373,Z1373⟩,⟨Z2189,(R (R Z7191 u74 74) u89 89),Z2189,Z2189⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z529,Z5224,Z529,Z529⟩,⟨(R u96 Z1599 96),(R (R Z6598 u61 61) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R (R Z7369 u61 61) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3512⟩,⟨⟨Z721,Z5602,Z721,Z721⟩,⟨(R Z1844 u52 52),(R (R Z6805 u61 61) u125 125),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2674 116),(R Z7695 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3810⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5956,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2016,(R (R Z7015 u61 61) u125 125),Z2016,Z2016⟩,Z2982,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4912,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z6026 u61 61) u125 125),Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z7075,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3035⟩,⟨⟨(R Z321 u5 5),Z5116,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1446 96),(R (R Z6292 u61 61) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),Z2236,Z2236⟩,Z3351⟩,⟨⟨Z565,Z5280,Z565,Z565⟩,⟨(R u96 Z1648 96),(R (R Z6708 u61 61) u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R Z7439 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5697,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1911,Z6861,Z1911,Z1911⟩,⟨Z2774,(R (R (R Z7732 u61 61) u89 89) u125 125),Z2774,Z2774⟩,Z3864⟩⟩,⟨⟨⟨Z148,Z4982,Z148,Z148⟩,⟨(R u96 Z1232 96),Z6076,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2125,(R Z7126 u89 89),Z2125,Z2125⟩,(R u116 Z3092 116)⟩,⟨⟨Z374,Z5144,Z374,Z374⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z6390,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2275 112),(R Z7290 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3418⟩,⟨⟨Z628,Z5434,Z628,Z628⟩,⟨Z1723,Z6741,Z1723,Z1723⟩,⟨(R u48 Z2456 48),(R (R Z7487 u61 61) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3658⟩,⟨⟨Z923,Z5788,Z923,Z923⟩,⟨Z1953,(R Z6903 u74 74),Z1953,Z1953⟩,⟨(R u119 Z2829 119),(R (R Z7802 u61 61) u125 125),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z4124⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5051,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1324,Z6152,Z1324,Z1324⟩,⟨Z2165,(R (R Z7171 u61 61) u125 125),Z2165,Z2165⟩,(R Z3208 u125 125)⟩,⟨⟨Z475,Z5185,Z475,Z475⟩,⟨(R u96 Z1558 96),Z6558,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,(R Z7344 u89 89),Z2328,Z2328⟩,Z3455⟩,⟨⟨Z671,Z5499,Z671,Z671⟩,⟨(R u51 Z1773 51),(R (R Z6778 u61 61) u125 125),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2480 112),(R (R Z7545 u61 61) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3708⟩,⟨⟨(R u83 Z1017 83),Z5864,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1976,(R Z6982 u89 89),Z1976,Z1976⟩,(R u113 Z2933 113),Z4757⟩⟩,⟨⟨⟨Z289,Z5069,Z289,Z289⟩,⟨(R u83 Z1395 83),(R Z6222 u74 74),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2205,(R Z7199 u74 74),Z2205,Z2205⟩,Z3317⟩,⟨⟨(R Z536 u9 9),Z5242,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1604 96),Z6612,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z7378,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3521⟩,⟨⟨Z736,Z5623,Z736,Z736⟩,⟨Z1848,(R Z6832 u89 89),Z1848,Z1848⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7702 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3823⟩,⟨⟨(R u21 Z1105 21),Z5966,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u119 Z2020 119),(R (R Z7035 u61 61) u125 125),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2991,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4924,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 (R u83 Z1181 83) 119),(R Z6036 u74 74),(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z2083,(R Z7084 u89 89),Z2083,Z2083⟩,Z3044⟩,⟨⟨Z336,Z5122,Z336,Z336⟩,⟨(R u96 Z1457 96),Z6324,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z7257 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3378⟩,⟨⟨Z573,Z5298,Z573,Z573⟩,⟨(R u96 Z1652 96),(R Z6714 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z7450,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5712,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1922 u69 69),Z6867,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2781 u114 114),Z7751,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3874⟩⟩,⟨⟨⟨Z160,Z4996,Z160,Z160⟩,⟨(R u96 Z1244 96),(R (R Z6098 u61 61) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,(R (R Z7136 u61 61) u125 125),Z2133,Z2133⟩,Z3176⟩,⟨⟨Z380,Z5152,Z380,Z380⟩,⟨(R u32 Z1523 32),(R (R Z6400 u61 61) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R Z7296 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3432⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5441,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6747 u61 61) u125 125),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7515 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3668⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5807,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1957,(R Z6914 u74 74),Z1957,Z1957⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7824,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4512⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5056,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1351,(R Z6174 u74 74),Z1351,Z1351⟩,⟨Z2176,(R (R Z7177 u74 74) u89 89),Z2176,Z2176⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5192,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z6570,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R Z7350 u89 89),Z2339,Z2339⟩,Z3463⟩,⟨⟨Z680,Z5506,Z680,Z680⟩,⟨(R Z1787 u33 33),Z6791,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2485 112),(R (R Z7560 u61 61) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3756⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5871,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R Z2002 u55 55),(R Z6987 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2959,Z4767⟩⟩,⟨⟨⟨Z293,Z5077,Z293,Z293⟩,⟨(R Z1409 u89 89),(R (R (R Z6232 u61 61) u74 74) u125 125),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,(R Z7206 u74 74),Z2218,Z2218⟩,Z3322⟩,⟨⟨Z542,Z5258,Z542,Z542⟩,⟨(R u32 Z1627 32),Z6636,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),(R (R Z7396 u61 61) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3533⟩,⟨⟨Z740,Z5636,Z740,Z740⟩,⟨(R u116 Z1856 116),(R (R (R Z6838 u61 61) u89 89) u125 125),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7709 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3830⟩,⟨⟨Z1134,(R Z5986 u89 89),Z1134,Z1134⟩,⟨Z2025,(R Z7045 u74 74),Z2025,Z2025⟩,(R Z2997 u114 114),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4942,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1206 32),Z6044,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7093,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5132,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u21 Z1474 21),(R (R Z6346 u61 61) u125 125),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2254 48),(R Z7269 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3392⟩,⟨⟨Z591,Z5306,Z591,Z591⟩,⟨(R u96 Z1656 96),Z6726,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),(R (R Z7460 u61 61) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3635⟩,⟨⟨Z894,Z5733,Z894,Z894⟩,⟨Z1930,(R (R Z6883 u61 61) u125 125),Z1930,Z1930⟩,⟨(R Z2786 u114 114),(R (R Z7768 u61 61) u125 125),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3878⟩⟩,⟨⟨⟨Z179,Z5014,Z179,Z179⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6110,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z7147,Z2144,Z2144⟩,(R Z3182 u61 61)⟩,⟨⟨Z404,Z5163,Z404,Z404⟩,⟨(R u32 Z1533 32),(R Z6506 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R (R Z7306 u61 61) u125 125),Z2304,Z2304⟩,Z3437⟩,⟨⟨Z650,Z5463,Z650,Z650⟩,⟨Z1753,(R Z6759 u74 74),Z1753,Z1753⟩,⟨(R u48 Z2471 48),(R (R Z7530 u61 61) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3677⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5834,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1968,(R (R Z6931 u61 61) u125 125),Z1968,Z1968⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z7847 u61 61) u125 125),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z4733⟩⟩,⟨⟨⟨Z263,Z5060,Z263,Z263⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6190 u74 74) u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),(R Z7183 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z519,Z5211,Z519,Z519⟩,⟨(R u32 Z1578 32),Z6590,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2345 u125 125),Z7359,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3493⟩,⟨⟨Z705,Z5537,Z705,Z705⟩,⟨(R (R Z1817 u67 67) u115 115),Z6798,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7689 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3761⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z5887 u74 74),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u119 Z2009 119),(R (R Z7000 u61 61) u125 125),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R (R Z2971 u50 50) u57 57),Z4775⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5093,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1425 32),Z6254,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R (R (R Z7214 u61 61) u74 74) u125 125),Z2226,Z2226⟩,Z3327⟩,⟨⟨Z551,Z5262,Z551,Z551⟩,⟨(R u32 Z1633 32),Z6646,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z7406,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3557⟩,⟨⟨Z761,Z5659,Z761,Z761⟩,⟨Z1871,(R (R Z6847 u61 61) u125 125),Z1871,Z1871⟩,⟨Z2750,(R Z7715 u89 89),Z2750,Z2750⟩,Z3849⟩,⟨⟨Z1140,Z5994,Z1140,Z1140⟩,⟨(R u48 Z2045 48),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3005,Z4867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u85 85),Z6018,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2061 112),Z7061,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3029⟩,⟨⟨Z308,Z5104,Z308,Z308⟩,⟨(R u96 Z1440 96),Z6284,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z7243 u74 74) u89 89),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R Z562 u67 67),Z5267,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1645 96),(R (R Z6686 u61 61) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z7435 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3579⟩,⟨⟨Z775,Z5687,Z775,Z775⟩,⟨Z1899,Z6856,Z1899,Z1899⟩,⟨Z2763,(R (R (R Z7726 u61 61) u89 89) u125 125),Z2763,Z2763⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4969,Z141,Z141⟩,⟨(R u32 Z1219 32),Z6064,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2119,(R Z7121 u89 89),Z2119,Z2119⟩,(R u116 Z3080 116)⟩,⟨⟨Z356,Z5140,Z356,Z356⟩,⟨(R (R Z1515 u89 89) u125 125),Z6370,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2269 112),(R Z7284 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3399⟩,⟨⟨Z618,Z5368,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6737 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R (R Z7473 u61 61) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3651⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5749,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1946,Z6894,Z1946,Z1946⟩,⟨(R u119 Z2823 119),(R (R Z7795 u61 61) u125 125),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3884⟩⟩,⟨⟨⟨Z185,Z5025,Z185,Z185⟩,⟨Z1315,(R Z6127 u89 89),Z1315,Z1315⟩,⟨Z2159,Z7164,Z2159,Z2159⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5182,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1548 96),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2318 u61 61),Z7318,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3451⟩,⟨⟨(R Z668 u69 69),Z5492,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1763 u114 114),(R Z6768 u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2477 112),Z7539,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3703⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5859,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1973,Z6952,Z1973,Z1973⟩,(R u119 (R u116 Z2872 116) 119),Z4745⟩⟩,⟨⟨⟨Z284,Z5066,Z284,Z284⟩,⟨Z1376,(R Z6206 u74 74),Z1376,Z1376⟩,⟨Z2191,(R Z7194 u74 74),Z2191,Z2191⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z531,Z5230,Z531,Z531⟩,⟨(R u96 Z1600 96),(R (R Z6599 u61 61) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z7370,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3514⟩,⟨⟨(R Z723 u74 74),Z5603,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1845,(R Z6829 u89 89),Z1845,Z1845⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R (R Z7696 u61 61) u89 89) u125 125),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3813⟩,⟨⟨Z1095,Z5958,Z1095,Z1095⟩,⟨(R u119 Z2017 119),Z7017,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2984,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4915,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1151 21),(R (R Z6028 u61 61) u125 125),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2071 112),Z7077,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3037⟩,⟨⟨(R Z322 u5 5),Z5117,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1450 96),Z6294,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,(R Z7250 u74 74),Z2237,Z2237⟩,Z3352⟩,⟨⟨Z567,Z5281,Z567,Z567⟩,⟨(R u96 Z1649 96),(R (R Z6710 u61 61) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z7441 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5704,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1918,(R (R Z6862 u61 61) u125 125),Z1918,Z1918⟩,⟨Z2775,(R (R Z7740 u61 61) u125 125),Z2775,Z2775⟩,Z3866⟩⟩,⟨⟨⟨Z150,Z4984,Z150,Z150⟩,⟨(R u96 Z1235 96),Z6084,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2128,(R (R (R Z7127 u61 61) u89 89) u125 125),Z2128,Z2128⟩,Z3101⟩,⟨⟨Z377,Z5145,Z377,Z377⟩,⟨(R u32 Z1520 32),Z6392,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z7291 u61 61) u74 74) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3420⟩,⟨⟨Z634,Z5436,Z634,Z634⟩,⟨(R (R Z1733 u33 33) u50 50),Z6743,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z7488 u61 61) u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3660⟩,⟨⟨Z926,Z5800,Z926,Z926⟩,⟨Z1954,(R (R Z6906 u74 74) u89 89),Z1954,Z1954⟩,⟨(R u119 Z2833 119),(R (R Z7811 u61 61) u125 125),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4148⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5053,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1325,(R (R Z6166 u61 61) u125 125),Z1325,Z1325⟩,⟨Z2167,(R (R Z7172 u61 61) u125 125),Z2167,Z2167⟩,Z3210⟩,⟨⟨Z478,Z5186,Z478,Z478⟩,⟨(R u96 Z1559 96),Z6560,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R Z7345 u89 89),Z2330,Z2330⟩,Z3456⟩,⟨⟨Z676,Z5501,Z676,Z676⟩,⟨(R u51 Z1775 51),(R Z6782 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2482 112),Z7547,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3710⟩,⟨⟨(R u83 Z1018 83),Z5865,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1977,(R Z6983 u89 89),Z1977,Z1977⟩,(R (R Z2942 u89 89) u125 125),Z4758⟩⟩,⟨⟨⟨Z290,Z5070,Z290,Z290⟩,⟨(R u83 Z1403 83),(R Z6224 u74 74),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2208,(R Z7200 u74 74),Z2208,Z2208⟩,Z3318⟩,⟨⟨(R Z538 u9 9),Z5247,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z6626 u61 61) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z7380,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3522⟩,⟨⟨Z737,Z5624,Z737,Z737⟩,⟨(R u116 Z1850 116),(R Z6834 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7704 u61 61) u89 89) u125 125),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3827⟩,⟨⟨Z1114,Z5970,Z1114,Z1114⟩,⟨Z2021,(R (R Z7036 u61 61) u125 125),Z2021,Z2021⟩,(R Z2993 u114 114),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u83 Z1191 83),Z6038,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2084,Z7087,Z2084,Z2084⟩,(R Z3046 u115 115)⟩,⟨⟨Z346,Z5126,Z346,Z346⟩,⟨(R u96 Z1458 96),Z6330,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R Z7262 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3380⟩,⟨⟨Z586,Z5303,Z586,Z586⟩,⟨(R u96 Z1653 96),(R Z6720 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z7451,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5720,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1923 u69 69),(R (R Z6868 u61 61) u125 125),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2782 u114 114),(R (R Z7753 u61 61) u125 125),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5001,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1255,(R (R Z6100 u61 61) u125 125),Z1255,Z1255⟩,⟨Z2134,Z7140,Z2134,Z2134⟩,(R Z3179 u61 61)⟩,⟨⟨Z382,Z5158,Z382,Z382⟩,⟨(R u32 Z1530 32),(R Z6494 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z7297,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5453,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6750 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z7520 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3670⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5809,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1958,(R Z6915 u74 74),Z1958,Z1958⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7826 u61 61) u125 125),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4536⟩⟩,⟨⟨⟨Z247,Z5057,Z247,Z247⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6176 u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2179,(R Z7178 u74 74),Z2179,Z2179⟩,(R u119 Z3254 119)⟩,⟨⟨Z512,Z5197,Z512,Z512⟩,⟨(R u32 Z1574 32),Z6574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u125 125),(R (R (R Z7352 u61 61) u89 89) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3465⟩,⟨⟨Z694,Z5507,Z694,Z694⟩,⟨Z1796,(R (R Z6792 u61 61) u125 125),Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R (R Z7565 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3758⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z5872,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z2004,(R Z6989 u89 89),Z2004,Z2004⟩,Z2962,Z4769⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5078,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1419 32),Z6234,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,(R Z7207 u74 74),Z2219,Z2219⟩,Z3323⟩,⟨⟨Z545,Z5259,Z545,Z545⟩,⟨(R u32 Z1628 32),Z6641,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R (R Z7397 u61 61) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3540⟩,⟨⟨Z747,Z5649,Z747,Z747⟩,⟨(R u116 Z1858 116),Z6839,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2734,(R Z7710 u89 89),Z2734,Z2734⟩,Z3831⟩,⟨⟨Z1137,(R Z5988 u89 89),Z1137,Z1137⟩,⟨(R u48 Z2038 48),(R Z7046 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2998 u114 114),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4953,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1209 32),Z6046,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R (R Z7094 u61 61) u125 125),Z2110,Z2110⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z351 u67 67),Z5133,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u21 Z1480 21),(R (R Z6348 u61 61) u125 125),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2255 48),(R Z7270 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3393⟩,⟨⟨(R Z613 u74 74),Z5309,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1657 96),(R (R Z6730 u61 61) u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z7461,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3637⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5743,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1931,(R Z6884 u74 74),Z1931,Z1931⟩,⟨(R u119 Z2816 119),Z7774,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3879⟩⟩,⟨⟨⟨Z180,Z5015,Z180,Z180⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6112,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2145,(R (R Z7151 u61 61) u125 125),Z2145,Z2145⟩,Z3184⟩,⟨⟨Z405,Z5167,Z405,Z405⟩,⟨(R u32 Z1534 32),(R Z6514 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,(R Z7309 u89 89),Z2306,Z2306⟩,Z3439⟩,⟨⟨Z651,Z5475,Z651,Z651⟩,⟨Z1756,(R Z6761 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2472 112),Z7531,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3680⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5837,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1969,(R Z6935 u89 89),Z1969,Z1969⟩,⟨(R Z2864 u55 55),(R (R Z7848 u61 61) u125 125),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4736⟩⟩,⟨⟨⟨Z267,Z5062,Z267,Z267⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6192 u74 74) u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2186 u74 74),(R Z7185 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z520,Z5213,Z520,Z520⟩,⟨(R u32 Z1580 32),Z6592,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2346 u125 125),(R (R Z7361 u61 61) u125 125),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3495⟩,⟨⟨Z706,Z5586,Z706,Z706⟩,⟨Z1818,Z6799,Z1818,Z1818⟩,⟨(R u116 Z2671 116),(R Z7690 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3762⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5943,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2010,Z7004,Z2010,Z2010⟩,Z2976,Z4778⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5097,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1426 32),Z6266,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,(R (R Z7238 u74 74) u89 89),Z2227,Z2227⟩,Z3328⟩,⟨⟨Z554,Z5263,Z554,Z554⟩,⟨(R u32 Z1636 32),(R (R Z6650 u61 61) u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z7408,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3559⟩,⟨⟨Z764,Z5661,Z764,Z764⟩,⟨Z1873,Z6849,Z1873,Z1873⟩,⟨Z2754,(R Z7716 u89 89),Z2754,Z2754⟩,Z3854⟩,⟨⟨Z1141,Z5998,Z1141,Z1141⟩,⟨(R u48 Z2047 48),Z7053,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3006,Z4870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4910,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1146 u85 85),Z6020,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z7067 u61 61) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3031⟩,⟨⟨Z309,Z5105,Z309,Z309⟩,⟨(R u96 Z1444 96),Z6288,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R (R Z7245 u74 74) u89 89),Z2233,Z2233⟩,Z3339⟩,⟨⟨(R Z563 u67 67),Z5272,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1646 96),(R (R Z6688 u61 61) u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z7436 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩,⟨⟨Z777,Z5692,Z777,Z777⟩,⟨Z1900,Z6858,Z1900,Z1900⟩,⟨Z2769,(R Z7730 u89 89),Z2769,Z2769⟩,Z3862⟩⟩,⟨⟨⟨Z146,Z4980,Z146,Z146⟩,⟨(R u32 Z1221 32),Z6066,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2121,(R Z7123 u89 89),Z2121,Z2121⟩,(R u116 Z3086 116)⟩,⟨⟨Z359,Z5141,Z359,Z359⟩,⟨(R (R Z1516 u85 85) u125 125),Z6374,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2273 112),(R Z7285 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3412⟩,⟨⟨Z621,Z5414,Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),Z7481,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3654⟩,⟨⟨Z920,Z5752,Z920,Z920⟩,⟨Z1950,Z6896,Z1950,Z1950⟩,⟨(R u119 Z2827 119),(R (R Z7796 u61 61) u125 125),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3885⟩⟩,⟨⟨⟨Z186,Z5027,Z186,Z186⟩,⟨Z1316,Z6134,Z1316,Z1316⟩,⟨Z2162,(R (R Z7166 u61 61) u125 125),Z2162,Z2162⟩,(R Z3206 u125 125)⟩,⟨⟨Z471,Z5183,Z471,Z471⟩,⟨(R u96 Z1556 96),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2319 u61 61),(R (R Z7319 u61 61) u125 125),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3452⟩,⟨⟨(R Z669 u69 69),Z5493,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z7543,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3704⟩,⟨⟨(R Z1015 u52 52),Z5861,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1974,Z6956,Z1974,Z1974⟩,(R u113 Z2921 113),Z4750⟩⟩,⟨⟨⟨Z286,Z5067,Z286,Z286⟩,⟨(R Z1385 u19 19),(R Z6208 u74 74),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2203,(R Z7195 u74 74),Z2203,Z2203⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z533 u9 9),Z5236,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z6600 u61 61) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z7375,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3515⟩,⟨⟨Z724,Z5618,Z724,Z724⟩,⟨Z1846,(R Z6830 u89 89),Z1846,Z1846⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7697 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3816⟩,⟨⟨(R u21 Z1101 21),(R Z5962 u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2018,(R (R Z7021 u61 61) u125 125),Z2018,Z2018⟩,Z2985,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4916,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1162 21),Z6030,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2073 112),Z7080,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3038⟩,⟨⟨(R Z323 u5 5),Z5118,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1452 96),Z6310,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,(R Z7255 u74 74),Z2238,Z2238⟩,Z3372⟩,⟨⟨Z568,Z5287,Z568,Z568⟩,⟨(R u96 Z1650 96),(R (R Z6712 u61 61) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z7442 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5706,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1919 u69 69),Z6864,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2776,Z7745,Z2776,Z2776⟩,Z3868⟩⟩,⟨⟨⟨Z158,Z4989,Z158,Z158⟩,⟨(R u96 Z1238 96),Z6090,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2130,Z7128,Z2130,Z2130⟩,Z3158⟩,⟨⟨Z378,Z5146,Z378,Z378⟩,⟨(R u32 Z1521 32),Z6396,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7292 u61 61) u74 74) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3424⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5439,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6745,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2458 48),(R Z7513 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3661⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5803,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1955,(R Z6910 u74 74),Z1955,Z1955⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7816 u61 61) u125 125),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z4172⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5054,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1327,(R Z6170 u74 74),Z1327,Z1327⟩,⟨Z2168,(R Z7173 u74 74),Z2168,Z2168⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5189,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z6566 u61 61) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R Z7346 u89 89),Z2332,Z2332⟩,Z3460⟩,⟨⟨Z678,Z5502,Z678,Z678⟩,⟨(R u51 Z1782 51),Z6785,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2483 112),(R (R Z7551 u61 61) u125 125),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3715⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5868,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1990,(R Z6984 u89 89),Z1990,Z1990⟩,Z2946,Z4762⟩⟩,⟨⟨⟨Z291,Z5071,Z291,Z291⟩,⟨(R u83 Z1404 83),(R Z6228 u74 74),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2209,(R (R (R Z7201 u61 61) u74 74) u125 125),Z2209,Z2209⟩,Z3319⟩,⟨⟨Z539,Z5253,Z539,Z539⟩,⟨(R u96 Z1606 96),(R (R Z6628 u61 61) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R (R Z7382 u61 61) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3524⟩,⟨⟨Z738,Z5625,Z738,Z738⟩,⟨(R u116 Z1852 116),(R Z6836 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7705 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3828⟩,⟨⟨Z1121,Z5972,Z1121,Z1121⟩,⟨(R u119 Z2022 119),(R Z7039 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z2994 u114 114),Z4858⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4927,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u119 (R u83 Z1192 83) 119),Z6040,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7088,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3047 u115 115)⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5127,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1466,Z6338,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R (R (R Z7264 u61 61) u74 74) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3384⟩,⟨⟨Z588,Z5304,Z588,Z588⟩,⟨(R u96 Z1654 96),Z6722,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R (R Z7452 u61 61) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3632⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5727,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R (R Z6877 u61 61) u125 125),Z1924,Z1924⟩,⟨(R Z2783 u114 114),(R (R Z7762 u61 61) u125 125),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3876⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5002,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6102 u74 74),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2135,(R (R Z7144 u61 61) u125 125),Z2135,Z2135⟩,(R Z3180 u61 61)⟩,⟨⟨Z400,Z5159,Z400,Z400⟩,⟨(R u32 Z1531 32),(R Z6496 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z7299,Z2295,Z2295⟩,Z3434⟩,⟨⟨Z645,Z5455,Z645,Z645⟩,⟨Z1749,(R (R Z6753 u74 74) u89 89),Z1749,Z1749⟩,⟨(R u48 Z2466 48),(R (R (R Z7521 u61 61) u89 89) u125 125),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3672⟩,⟨⟨(R u83 Z967 83),Z5813,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1959,(R (R (R Z6916 u61 61) u74 74) u125 125),Z1959,Z1959⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7831 u61 61) u125 125),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z4720⟩⟩,⟨⟨⟨Z261,Z5058,Z261,Z261⟩,⟨(R Z1355 u89 89),(R Z6178 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2183,(R Z7180 u74 74),Z2183,Z2183⟩,(R Z3260 u125 125)⟩,⟨⟨Z517,Z5198,Z517,Z517⟩,⟨(R u32 Z1575 32),Z6576,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2343,Z7353,Z2343,Z2343⟩,Z3488⟩,⟨⟨Z695,Z5508,Z695,Z695⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6795 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2515 113),(R (R Z7566 u61 61) u125 125),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩,⟨⟨(R u116 Z1031 116),Z5875,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u119 Z2006 119),(R Z6990 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2965,Z4773⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5083,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1420 32),Z6238,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2223,(R Z7208 u74 74),Z2223,Z2223⟩,Z3325⟩,⟨⟨Z548,Z5260,Z548,Z548⟩,⟨(R u32 Z1629 32),Z6642,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z7403,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3553⟩,⟨⟨Z748,Z5652,Z748,Z748⟩,⟨(R u116 Z1860 116),Z6843,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2748,(R (R (R Z7711 u61 61) u89 89) u125 125),Z2748,Z2748⟩,Z3832⟩,⟨⟨Z1138,Z5990,Z1138,Z1138⟩,⟨(R u48 Z2039 48),(R Z7048 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2999,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4957,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1215 32),Z6048,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2112,(R Z7118 u89 89),Z2112,Z2112⟩,Z3075⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5137,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u21 Z1483 21),Z6362,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2259 48),(R (R (R Z7271 u61 61) u74 74) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3394⟩,⟨⟨(R Z614 u74 74),Z5312,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1658 96),Z6732,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z7466,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3639⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5744,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1934,Z6887,Z1934,Z1934⟩,⟨(R u119 Z2817 119),(R (R Z7775 u61 61) u125 125),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3880⟩⟩,⟨⟨⟨Z181,Z5016,Z181,Z181⟩,⟨Z1307,Z6114,Z1307,Z1307⟩,⟨Z2146,Z7153,Z2146,Z2146⟩,Z3201⟩,⟨⟨(R u65 Z443 65),Z5173,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1535 32),(R Z6516 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,Z7312,Z2308,Z2308⟩,Z3445⟩,⟨⟨Z657,Z5476,Z657,Z657⟩,⟨(R Z1759 u114 114),(R (R (R Z6763 u61 61) u74 74) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2473 112),Z7534,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3684⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5849,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1970,(R (R Z6945 u61 61) u125 125),Z1970,Z1970⟩,(R (R Z2865 u52 52) u55 55),Z4740⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5063,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1359 u74 74),(R Z6194 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2187 u74 74),(R (R (R Z7187 u61 61) u74 74) u125 125),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z521,Z5217,Z521,Z521⟩,⟨(R u32 Z1581 32),Z6594,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2347 u125 125),Z7362,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3496⟩,⟨⟨Z707,Z5597,Z707,Z707⟩,⟨Z1822,Z6803,Z1822,Z1822⟩,⟨(R u116 Z2672 116),(R Z7692 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3763⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z5951 u61 61) u125 125),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2014,(R (R Z7008 u61 61) u125 125),Z2014,Z2014⟩,Z2978,Z4779⟩⟩,⟨⟨⟨Z299,Z5098,Z299,Z299⟩,⟨(R u32 Z1430 32),Z6268,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R (R Z7239 u74 74) u89 89),Z2229,Z2229⟩,Z3331⟩,⟨⟨Z557,Z5264,Z557,Z557⟩,⟨(R u32 Z1638 32),(R (R Z6652 u61 61) u125 125),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),Z7409,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3560⟩,⟨⟨Z772,Z5671,Z772,Z772⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6851,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7717 u61 61) u89 89) u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3858⟩,⟨⟨(R Z1142 u85 85),Z6002,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2048 48),Z7054,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u51 Z3007 51),Z4900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27013 ok27013)
