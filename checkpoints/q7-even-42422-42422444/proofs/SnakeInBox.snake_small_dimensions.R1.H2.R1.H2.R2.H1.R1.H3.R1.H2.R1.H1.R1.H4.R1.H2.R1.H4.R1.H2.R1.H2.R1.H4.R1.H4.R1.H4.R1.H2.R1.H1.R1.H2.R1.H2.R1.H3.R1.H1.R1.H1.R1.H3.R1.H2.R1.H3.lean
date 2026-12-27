import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39542 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3522841) (lf 7748515298953851863062) (lf 2113542)) (node (lf 1319071) (lf 8855148807692109463576) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 9371873833230728282170) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853205) (lf 891787497707831304) (lf 14832853205) (lf 14832853205))) (node (node (lf 112709673787531) (lf 3490121) (lf 8707755005684329529380) (lf 112709673787531)) (node (lf 1062946280693858444) (lf 7379481341585722294300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 1098966828892192776) (lf 130305886871693) (lf 130305886871693)) (node (lf 16644964520) (lf 9076437672385918910476) (lf 16644964520) (lf 16644964520))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 7527109338470707314718) (lf 8120639543) (lf 8120639543)) (node (lf 120410819158163) (lf 135250735710228) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407238955171892) (lf 1098956382188765198) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064574955225115) (lf 6420241635954756255760) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325087) (lf 7600977387255553949740) (lf 12819325087) (lf 12819325087)) (node (lf 9076798002144061571270) (lf 141303753916466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792886373586534460) (lf 945840589646282772) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 7305649328194964455450) (lf 1543577607)) (node (lf 98967322140804) (lf 7822230218754297856024) (lf 98967322140804) (lf 98967322140804)) (node (lf 14564270279) (lf 9298276018015710412876) (lf 14564270279) (lf 14564270279)) (node (lf 8523604055) (lf 693629112761401352) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980775231620) (lf 3227987) (lf 1107993268392067122) (lf 7527046286980775231620)) (node (lf 3288703017) (lf 7527109337371195686940) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 891801246301208588) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091627) (lf 6051225687487578062860) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 47830836387863) (lf 3539327) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 8855392005370522796062) (lf 1531963) (lf 1531963)) (node (lf 64327135158293) (lf 1157554856673509398) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523817079) (lf 9002704740385986658318) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043618172539944263818) (lf 7822230214356251344912) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564861) (lf 9372026947921477763116) (lf 1564861) (lf 1564861)) (node (lf 8120901657) (lf 945864784204152902) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 129749620244500) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9740205152083657170950) (lf 3326251) (lf 8707745992987516633114) (lf 9740205152083657170950)) (node (lf 11879653513) (lf 7822347312344609701912) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 9372081016405773746266) (lf 129206509478091) (lf 129206509478091)) (node (lf 778333) (lf 909801896485994504) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3408225) (lf 7453376426261984362564) (lf 113809185431691)) (node (lf 168228903354419) (lf 8855419025868775440412) (lf 168228903354419) (lf 168228903354419)) (node (lf 8191291231262545068174) (lf 88520215904270) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175161519) (lf 882782497342373900) (lf 16175161519) (lf 16175161519))) (node (node (lf 118208171548823) (lf 7526956208386795044880) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 8855211866882985787432) (lf 4094124077) (lf 4094124077)) (node (lf 1098997070630109380) (lf 1157540563290570778) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310421719) (lf 7748515294555805351950) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121508719730829) (lf 9371846788543219826704) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 7896026217641687826484) (lf 1614019) (lf 1614019)) (node (lf 6376087635) (lf 1098993765584617505) (lf 6376087635) (lf 6376087635)) (node (lf 3416479) (lf 1098989367538040852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403029131) (lf 3408193) (lf 9076861018447473901594) (lf 10403029131)) (node (lf 4094009381) (lf 7600770212876601507868) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 74775447896072) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777873) (lf 8707773004689676255240) (lf 1777873) (lf 1777873))) (node (node (lf 26939175854089) (lf 3482023) (lf 9003074066341757288518) (lf 26939175854089)) (node (lf 134152768102564) (lf 8043564129339985739806) (lf 134152768102564) (lf 134152768102564)) (node (lf 14027432137) (lf 90170758299668) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132188794928) (lf 7748542315054057996300) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 48932092846101) (lf 7822122127965194256400) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 8043591158634331406380) (lf 12684992669) (lf 12684992669)) (node (lf 103367511432038939215151126) (lf 1098968479837356068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114393) (lf 9076861011850404134926) (lf 16712114393) (lf 16712114393))) (node (node (lf 86441664369572614550798358) (lf 6862891440528599253016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7822338331541218279556) (lf 9371846809433940754486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8191345281055680184474) (lf 639585915219591176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 9076491721079005593622) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 7748524306153106620438) (lf 1204363)) (node (lf 1351717) (lf 6641602569237720039448) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 9371909862027747311674) (lf 44535120453701) (lf 44535120453701)) (node (lf 14832804045) (lf 1098953083653881864) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321394720901) (lf 3244363) (lf 9002920925262728740900) (lf 86321394720901)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 88520081440780) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941739) (lf 882782497342128140) (lf 1941739) (lf 1941739))) (node (node (lf 115459056910483) (lf 3342715) (lf 115459056910483) (lf 115459056910483)) (node (lf 3825541145) (lf 8043618172535514284062) (lf 3825541145) (lf 3825541145)) (node (lf 133605092909203) (lf 738678859641421846) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576181) (lf 675618012786769934) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102815008792731) (lf 7379472327789397770256) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 8043708252224643252268) (lf 12819226783) (lf 12819226783)) (node (lf 9076798002144061472918) (lf 1157536168062566468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104127525053) (lf 90163309215764) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 9002749782979330211866) (lf 4764917767)) (node (lf 1425576) (lf 7896026202248525037592) (lf 1425576) (lf 1425576)) (node (lf 13490495625) (lf 9150566961834990714964) (lf 13490495625) (lf 13490495625)) (node (lf 8523603999) (lf 7748326140072920563720) (lf 8523603999) (lf 8523603999))) (node (node (lf 25839664226311) (lf 3391829) (lf 1098987168514752562) (lf 25839664226311)) (node (lf 7583703081) (lf 8043618171436002656284) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 1157540562351046668) (lf 14027448523) (lf 14027448523)) (node (lf 130307900154029) (lf 7453178237092054122508) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327047) (lf 981891931754414110) (lf 30238650327047) (lf 30238650327047)) (node (lf 516155) (lf 8855401012569777553438) (lf 516155) (lf 516155)) (node (lf 102762974726248130400632852) (lf 1157560354231730198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 7453223274187839537166) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 9371765723749927010320) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105535) (lf 7379508373079091216430) (lf 2105535) (lf 2105535)) (node (lf 14564384921) (lf 1157554859894734918) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 909834881834975252) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001325701) (lf 3457327) (lf 7748524308352129875994) (lf 92919001325701)) (node (lf 1384585) (lf 9371909843336049639448) (lf 1384585) (lf 1384585)) (node (lf 129206375243915) (lf 88519813898248) (lf 129206375243915) (lf 129206375243915)) (node (lf 761937) (lf 1107960283043086344) (lf 761937) (lf 761937))) (node (node (lf 96217938911371) (lf 3514795) (lf 8707773037675025088580) (lf 96217938911371)) (node (lf 33538661834789) (lf 9372026939125384740892) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 891801246435426318) (lf 7583965263) (lf 7583965263)) (node (lf 17114685647) (lf 1062926485121548300) (lf 17114685647) (lf 17114685647))) (node (node (lf 118209782145171) (lf 8043465042451602014224) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 9372026945722454507560) (lf 4094074909) (lf 4094074909)) (node (lf 48934106587207) (lf 1107974029354909722) (lf 48934106587207) (lf 48934106587207)) (node (lf 1144050661371822294) (lf 7453376396575170412558) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 990895282853224588) (lf 9150503874056812068880) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 8043618184630142189620) (lf 1613893) (lf 1613893)) (node (lf 6107586635) (lf 1157560358258262098) (lf 6107586635) (lf 6107586635)) (node (lf 3547567) (lf 1108000964973576212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624369291) (lf 3522881) (lf 909817289648783396) (lf 13624369291)) (node (lf 7315234829) (lf 9150296715071022415900) (lf 7315234829) (lf 7315234829)) (node (lf 51132458639373) (lf 1157509775756574728) (lf 51132458639373) (lf 51132458639373)) (node (lf 1712289) (lf 9002956938666584981512) (lf 1712289) (lf 1712289))) (node (node (lf 44533509398537) (lf 3277173) (lf 9003074072938827055186) (lf 44533509398537)) (node (lf 31339772796951) (lf 7379508364282998194206) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 107762944606228) (lf 14027399313) (lf 14027399313)) (node (lf 1974481) (lf 8707809035685718540300) (lf 1974481) (lf 1974481))) (node (node (lf 84628054252200188107194376) (lf 9371648630159615164432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 9371756731943835041836) (lf 4228341815) (lf 4228341815)) (node (lf 119311441748119) (lf 107762944606258) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523849787) (lf 82466727706644) (lf 8523849787) (lf 8523849787))) (node (node (lf 105014032031887) (lf 8043483061248158040088) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9371909859828724056118) (lf 1630279) (lf 1630279)) (node (lf 999919527894007962) (lf 639585917232857096) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 7453223278585886048278) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9463472261) (lf 3440925) (lf 7748542320551616135190) (lf 9463472261)) (node (lf 160532187643941) (lf 8043555118842196099096) (lf 160532187643941) (lf 160532187643941)) (node (lf 12101460473106039095304) (lf 9371927876426256826426) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14832738461) (lf 675614714251886600) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3391821) (lf 9076743930354720194596) (lf 95118293049477)) (node (lf 11879702671) (lf 9297969746852769595420) (lf 11879702671) (lf 11879702671)) (node (lf 8117504253868195217548) (lf 1157507577001721868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 1062926485121302540) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 9371783745845017919518) (lf 12416639145) (lf 12416639145)) (node (lf 8929188018558074372242) (lf 141297310908438) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 7748308128972945932302) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558603) (lf 8043555114444149587984) (lf 102814874558603) (lf 102814874558603)) (node (lf 516153) (lf 9150539918246993887276) (lf 516153) (lf 516153)) (node (lf 5973401673) (lf 1157554859760517188) (lf 5973401673) (lf 5973401673)) (node (lf 1153060608667254972) (lf 945846087204503572) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 40133852209159) (lf 3457321) (lf 909811792090644506) (lf 40133852209159)) (node (lf 26940786647049) (lf 8043618169236979400728) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 9372081013107238862932) (lf 1663051) (lf 1663051)) (node (lf 17114587355) (lf 738665109035188232) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863553039) (lf 3408215) (lf 1098989367538040882) (lf 43433863553039)) (node (lf 11879702673) (lf 9371783744745506291740) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 88520215658510) (lf 13893198023) (lf 13893198023)) (node (lf 139104127393965) (lf 9076491715581447454732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256632915856673923078) (lf 1144046259834699888) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 483355) (lf 9150566932148176764958) (lf 483355) (lf 483355)) (node (lf 121510330785989) (lf 141297579343898) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 882783596854001678) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85835946946058649289785356) (lf 8043618164838932889616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 8855274920576303972398) (lf 2105533) (lf 2105533)) (node (lf 16711885001) (lf 1157560357452955718) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 1107993268392067092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261177481) (lf 3227955) (lf 7748542322750639390746) (lf 110512261177481)) (node (lf 163831125229612) (lf 6198817663272125448220) (lf 163831125229612) (lf 163831125229612)) (node (lf 8043708269824413548682) (lf 88521021857818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1827033) (lf 8707745983091911983112) (lf 1827033) (lf 1827033))) (node (node (lf 783713206245908618) (lf 3244397) (lf 9003074065242245660740) (lf 783713206245908618)) (node (lf 33538661720085) (lf 7379454321087469649950) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 1157554856136638478) (lf 5436448785) (lf 5436448785)) (node (lf 139654084772046) (lf 7453367388276404027404) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 963870386017198226) (lf 6346382602065745772560) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 7600842279266732589100) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003847) (lf 1157532867380150308) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 7748542316153569624078) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 52228882915351) (lf 8043735258429244735504) (lf 52228882915351) (lf 52228882915351)) (node (lf 178125984563269) (lf 7896161325630509187124) (lf 178125984563269) (lf 178125984563269)) (node (lf 104575551798932480008470554) (lf 630578715964833800) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178765) (lf 6051225692985136201750) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42333143965709) (lf 3227973) (lf 1107975676205875236) (lf 42333143965709)) (node (lf 130304007577765) (lf 7379454319987958022172) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 882794046778015752) (lf 114912724082885) (lf 114912724082885)) (node (lf 16242262210) (lf 5534662810227242549260) (lf 16242262210) (lf 16242262210))) (node (node (lf 82209907429036952849072136) (lf 3375481) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639127) (lf 8043591150937750011934) (lf 12416639127) (lf 12416639127)) (node (lf 1522266157846528083) (lf 111061479538708) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 135256306770130) (lf 693632409685622798) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 7969822190145161576584) (lf 7379409277394614468624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 4228309039) (lf 4228309039)) (node (lf 135804653068499) (lf 111061479538738) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936700833850) (lf 1062931982679457812) (lf 1702429936700833850) (lf 1702429936700833850))) (node (node (lf 8191210140627843104918) (lf 6715326495137909162008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4899528711) (lf 8043681238323460374586) (lf 4899528711) (lf 4899528711)) (node (lf 8389369947) (lf 7748272096877392019464) (lf 8389369947) (lf 8389369947)) (node (lf 3162391) (lf 882787994900512790) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 13221601413) (lf 3359007) (lf 8707809041183276679190) (lf 13221601413)) (node (lf 99517145063557) (lf 6715425574329711493144) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 9372081006510169096264) (lf 13490512069) (lf 13490512069)) (node (lf 6376087631) (lf 7748308125674411048968) (lf 6376087631) (lf 6376087631))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 909834881834975282) (lf 6346382602072256233604)) (node (lf 1433743) (lf 7896026204447548293148) (lf 1433743) (lf 1433743)) (node (lf 8707854109071898083468) (lf 1157515273583230988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868428) (lf 675616913275142156) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1243039680132513813) (lf 3383707) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622837) (lf 8043708244528061857822) (lf 16711622837) (lf 16711622837)) (node (lf 48933972369477) (lf 909815645481811990) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004367540) (lf 7305604285601620901902) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120409073868947) (lf 9371720687753653223440) (lf 120409073868947) (lf 120409073868947)) (node (lf 466993) (lf 8855419034664868462636) (lf 466993) (lf 466993)) (node (lf 8120901717) (lf 1157560357318737988) (lf 8120901717) (lf 8120901717)) (node (lf 1153061708849987774) (lf 107756703334420) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 1107970178647736346) (lf 40134926082057)) (node (lf 11879653541) (lf 8043681219631762702360) (lf 11879653541) (lf 11879653541)) (node (lf 181424653697099) (lf 9298276023513268551766) (lf 181424653697099) (lf 181424653697099)) (node (lf 14967038111) (lf 9002749773083725561864) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593097067841052678) (lf 3211615) (lf 1108000964973576242) (lf 9961593097067841052678)) (node (lf 16174686381) (lf 7822347314543632957468) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 1157509776159227918) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930401964) (lf 7453223273088327909388) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87421443301523) (lf 6346364587667236257808) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466222637210) (lf 9372026940224896368670) (lf 104466222637210) (lf 104466222637210)) (node (lf 134705007206597) (lf 891797397272313882) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775538359) (lf 1062927584633176078) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736230924) (lf 7896107262643771342864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9371927869829187059758) (lf 1450145) (lf 1450145)) (node (lf 1794139) (lf 1107996569813041226) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 1098987168514752532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812294115631236) (lf 3359031) (lf 8707809043382299934746) (lf 900812294115631236)) (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 630578723279699976) (lf 1679437) (lf 1679437)) (node (lf 1810649) (lf 8707754990291166740488) (lf 1810649) (lf 1810649))) (node (node (lf 927837191354310794) (lf 3375473) (lf 8707773038774536716358) (lf 927837191354310794)) (node (lf 134702859460773) (lf 7527046288075924013086) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448525) (lf 141297310679060) (lf 14027448525) (lf 14027448525)) (node (lf 139653681889454) (lf 7453376395475658784780) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 7527082324569524437036) (lf 16980091067) (lf 16980091067)) (node (lf 65427317907479) (lf 1157536165915082788) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872528070710125068344) (lf 8707809036785230168078) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 34636696838159) (lf 9372062961325334003728) (lf 34636696838159) (lf 34636696838159)) (node (lf 112713432342661) (lf 9372080995515052818484) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610245066955) (lf 7453115184498247565320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7453178242589612261398) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1207006483456327693) (lf 3211591) (lf 9002893903664964468772) (lf 1207006483456327693)) (node (lf 130303739076749) (lf 8043555121041219354652) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1157536164036034568) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081577) (lf 7231763265011608305676) (lf 16712081577) (lf 16712081577))) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577388695) (lf 9150404802561591132190) (lf 16577388695) (lf 16577388695)) (node (lf 120410953392339) (lf 129753177489428) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 891790796242714638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859676187) (lf 7895918111459421437968) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 135804116164759) (lf 141303082745906) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566573) (lf 84665750994964) (lf 8389566573) (lf 8389566573))) (node (node (lf 270367) (lf 7600770210677578252312) (lf 270367) (lf 270367)) (node (lf 5839052807) (lf 9150503897146556252218) (lf 5839052807) (lf 5839052807)) (node (lf 6241820701) (lf 675614712372822024) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 1062931982679687190) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1138821) (lf 3162395) (lf 8707745990788493377558) (lf 1138821)) (node (lf 1319069) (lf 9150296712871999160344) (lf 1319069) (lf 1319069)) (node (lf 117661167575234) (lf 8043735281518988918842) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832853197) (lf 909801896485748744) (lf 14832853197) (lf 14832853197))) (node (node (lf 95118293049483) (lf 3539273) (lf 9002902910864219226148) (lf 95118293049483)) (node (lf 1062952877965025420) (lf 7527055294175667142684) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724033677) (lf 1157559253780561928) (lf 114912724033677) (lf 114912724033677)) (node (lf 16107765928) (lf 693631310173995020) (lf 16107765928) (lf 16107765928))) (node (node (lf 10403111059) (lf 3244411) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 7600896314765679738910) (lf 3825639465) (lf 3825639465)) (node (lf 133604958691475) (lf 141303753916436) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 1107963581577723918) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1270064576834273307) (lf 6641602564839673528336) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292335) (lf 8043699245025388494892) (lf 12819292335) (lf 12819292335)) (node (lf 8191327264458147414166) (lf 891820489163980868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527069) (lf 1062934181702746132) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 7453223280784909303834) (lf 4764803079)) (node (lf 98967590576260) (lf 7896017195049270280216) (lf 98967590576260) (lf 98967590576260)) (node (lf 13490512009) (lf 9372081008709192351820) (lf 13490512009) (lf 13490512009)) (node (lf 6376054815) (lf 7231817306008113594376) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3277139) (lf 909835981346619442) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 7600896313666168111132) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623686) (lf 909815644810723340) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 132507057873101) (lf 693631311784656908) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 30238247673863) (lf 878288799225069596) (lf 30238247673863) (lf 30238247673863)) (node (lf 499771) (lf 9150539910550412492830) (lf 499771) (lf 499771)) (node (lf 64327403610181) (lf 1098966829831716886) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511255) (lf 9076491716680959082510) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8043618171440365453450) (lf 8043591143241168617488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 9298276000423524368428) (lf 1564857) (lf 1564857)) (node (lf 14564384981) (lf 1157540566243360838) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 134148203626516) (lf 1056881) (lf 1056881)))) (node (node (node (lf 84122371432581) (lf 3457325) (lf 9002893898167406329882) (lf 84122371432581)) (node (lf 1450153) (lf 8043735262827291246616) (lf 1450153) (lf 1450153)) (node (lf 113813212455051) (lf 9372063014101892137072) (lf 113813212455051) (lf 113813212455051)) (node (lf 778329) (lf 945830694041829384) (lf 778329) (lf 778329))) (node (node (lf 96217938927759) (lf 3440993) (lf 8707755023276515573828) (lf 96217938927759)) (node (lf 168229171789875) (lf 9150566931048665137180) (lf 168229171789875) (lf 168229171789875)) (node (lf 1712209) (lf 78073983025166) (lf 1712209) (lf 1712209)) (node (lf 17114734799) (lf 891789696731332620) (lf 17114734799) (lf 17114734799))) (node (node (lf 118209782161559) (lf 7600743184681767469072) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124061) (lf 7379508369780556333096) (lf 4094124061) (lf 4094124061)) (node (lf 1098999269653364932) (lf 1062938033081122842) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 8707745986390446866446) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990879889489084556) (lf 7600977371862391160848) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 6376087627) (lf 1098993768604794962) (lf 6376087627) (lf 6376087627)) (node (lf 3449251) (lf 1107996566926999572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624254603) (lf 3440961) (lf 9076897047244492931098) (lf 13624254603)) (node (lf 3020201997) (lf 7895918118056491204636) (lf 3020201997) (lf 3020201997)) (node (lf 51132458688525) (lf 141296371138568) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105561) (lf 9002920909869565952008) (lf 2105561) (lf 2105561))) (node (node (lf 44531361898505) (lf 3506545) (lf 9002956974950468698186) (lf 44531361898505)) (node (lf 134153036538020) (lf 9297942726354516951070) (lf 134153036538020) (lf 134153036538020)) (node (lf 16174948557) (lf 141298250317844) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200477232) (lf 8707773006888699510796) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 84626873552489231146975240) (lf 7895909104260166680592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091053) (lf 8855247897879028072492) (lf 16980091053) (lf 16980091053)) (node (lf 103367511432038939215052822) (lf 1157559255659610148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114361) (lf 9076897040647423164430) (lf 16712114361) (lf 16712114361))) (node (node (lf 86441664369572614550798350) (lf 7379400274593406222360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 918844288368394372) (lf 9371864823832450269238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 999920078253867162) (lf 5534662808028219293704) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457297) (lf 738672805616582678) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3326235) (lf 8707754997987748134934) (lf 1597579)) (node (lf 29140078370853) (lf 6862963498122637312024) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 8855419042361449857082) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980353237) (lf 1107960283042840584) (lf 16980353237) (lf 16980353237))) (node (node (lf 112709673787525) (lf 3260747) (lf 9076707901557701165092) (lf 112709673787525)) (node (lf 3288719375) (lf 7600869292068403839004) (lf 3288719375) (lf 3288719375)) (node (lf 130305886822541) (lf 76974471151628) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 891789696731086860) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 8855274911780210950174) (lf 8120639529) (lf 8120639529)) (node (lf 133605361344659) (lf 82466727796758) (lf 133605361344659) (lf 133605361344659)) (node (lf 134706483601589) (lf 7231799294908138962958) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120407194837147) (lf 7527046280379342618640) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 9298086849239174463532) (lf 17114325167) (lf 17114325167)) (node (lf 9076798001593970114710) (lf 945863684692525124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256988) (lf 882795691481792532) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1122313) (lf 3309861) (lf 9076536759274302636058) (lf 1122313)) (node (lf 1491112) (lf 9371765728147973521432) (lf 1491112) (lf 1491112)) (node (lf 14027399305) (lf 9298140914424935563348) (lf 14027399305) (lf 14027399305)) (node (lf 105785658223678075989245982) (lf 8707556831907562078216) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 43431850270727) (lf 3424597) (lf 1107994367903711282) (lf 43431850270727)) (node (lf 7583703057) (lf 8855274910680699322396) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1157554856002420748) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 7748326142271943819276) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836371463) (lf 878300894926897196) (lf 47830836371463) (lf 47830836371463)) (node (lf 3959840795) (lf 9150548917749667250206) (lf 3959840795) (lf 3959840795)) (node (lf 102762974726248130400518164) (lf 738678859909857306) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440148023) (lf 7748371179367729233934) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069845) (lf 7527109330774125920272) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548473) (lf 7600896323561772761134) (lf 1548473) (lf 1548473)) (node (lf 14564368585) (lf 1098987171535028294) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 945863679390810132) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187370117) (lf 3522863) (lf 8707755000186771390490) (lf 110511187370117)) (node (lf 11342749833) (lf 9372026936926361485336) (lf 11342749833) (lf 11342749833)) (node (lf 129207314800843) (lf 88520082333708) (lf 129207314800843) (lf 129207314800843)) (node (lf 729169) (lf 7305793433487435923464) (lf 729169) (lf 729169))) (node (node (lf 113810124955787) (lf 3539297) (lf 9002920942854914785348) (lf 113810124955787)) (node (lf 29140480991253) (lf 9372062967922403770396) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 909815644944941070) (lf 5436465169) (lf 5436465169)) (node (lf 17114685615) (lf 1098955282677383180) (lf 17114685615) (lf 17114685615))) (node (node (lf 118209782210711) (lf 9371630615761105649680) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 9372080988917983051816) (lf 8389107765) (lf 8389107765)) (node (lf 48934106587159) (lf 1157560354500165658) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371822262) (lf 8707754993589701623822) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1302559) (lf 9298077826646756917264) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 7822338320538517733428) (lf 46734412161093) (lf 46734412161093)) (node (lf 50033349713947) (lf 1157559260491448428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 1099008059235991572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 909811796654784651) (lf 3547567) (lf 945846087204618276) (lf 909811796654784651)) (node (lf 59926403915789) (lf 9297870667660967264284) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 738678858701897736) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445732885817342951584) (lf 9076743914961557405704) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65425170161715) (lf 7600869293167915466782) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948497) (lf 108856349040660) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 9002956940865608237068) (lf 16577896691) (lf 16577896691))) (node (node (lf 828750302635278472) (lf 6346391609265000529936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341807) (lf 9371765739143089799212) (lf 4228341807) (lf 4228341807)) (node (lf 135804250415303) (lf 141300398063666) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389353531) (lf 891795194289242132) (lf 8389353531) (lf 8389353531))) (node (node (lf 122606218043535) (lf 9371648634557661675544) (lf 122606218043535) (lf 122606218043535)) (node (lf 47834058006599) (lf 9372026953419035902006) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810525) (lf 7231763262812585050120) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 7748371183765775745046) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 11074084997) (lf 3473693) (lf 8707773012386257649686) (lf 11074084997)) (node (lf 160532187676709) (lf 9371720692151699734552) (lf 160532187676709) (lf 160532187676709)) (node (lf 12101460473106039078920) (lf 9372026955618059157562) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16980353181) (lf 7231799291609604079624) (lf 16980353181) (lf 16980353181))) (node (node (lf 112710479093893) (lf 3457357) (lf 9003074047650059616292) (lf 112710479093893)) (node (lf 1450159) (lf 9371756723147742019612) (lf 1450159) (lf 1450159)) (node (lf 8707800064226900869260) (lf 725164211797442572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 1098955282677137420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243022086335823893) (lf 3506557) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639129) (lf 7600977379558972555294) (lf 12416639129) (lf 12416639129)) (node (lf 8929206032956583854226) (lf 882794047717539862) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664330421) (lf 6051225688587089690638) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194820755) (lf 8855211853688846254096) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 9298113870836938735660) (lf 516145) (lf 516145)) (node (lf 8120901719) (lf 1098986072023400516) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1062939679260966932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 945840589646479386) (lf 22541666230281)) (node (lf 31338833158153) (lf 9371783742546483036184) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081294923) (lf 9298140915524447191126) (lf 50033081294923) (lf 50033081294923)) (node (lf 14967070879) (lf 7305649318299359805448) (lf 14967070879) (lf 14967070879))) (node (node (lf 25840603750407) (lf 3424599) (lf 1107996566926999602) (lf 25840603750407)) (node (lf 16174686383) (lf 7600977378459460927516) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 141296773791758) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416012) (lf 738667308058443788) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10256777031044749778950) (lf 1144052856904466556) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 104466222637210) (lf 9298140884738121613342) (lf 104466222637210) (lf 104466222637210)) (node (lf 134705007206611) (lf 882794047985975322) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 891790796242960398) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 9297996761853464100880) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515697) (lf 9150422825756193669166) (lf 1515697) (lf 1515697)) (node (lf 14564270233) (lf 945866983227408458) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 909835981346619412) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261243017) (lf 3277107) (lf 8707773014585280905242) (lf 110512261243017)) (node (lf 19998818348) (lf 6346391615862070296604) (lf 19998818348) (lf 19998818348)) (node (lf 8634004080183119200394) (lf 108862456733766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1827025) (lf 9076680864566774104072) (lf 1827025) (lf 1827025))) (node (node (lf 927828394321764490) (lf 3309933) (lf 9076861041537218084932) (lf 927828394321764490)) (node (lf 64325524299813) (lf 6420241643651337650206) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965257) (lf 1098966829294845966) (lf 7583965257) (lf 7583965257)) (node (lf 139654084772014) (lf 7748515293456293724172) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 963870386419859607) (lf 6420169578360718196752) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 6715425585324827770924) (lf 12685107381) (lf 12685107381)) (node (lf 47834326425623) (lf 891802896977936420) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 8707773007988211138574) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 9298140877041540218896) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521434181) (lf 9150539922645040398388) (lf 178126521434181) (lf 178126521434181)) (node (lf 121510733439179) (lf 5534653800828964536328) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 693636809342795798) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42334217707533) (lf 3260741) (lf 7305793448880598712356) (lf 42334217707533)) (node (lf 130304007577741) (lf 6641602571436743295004) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 1157532865501102088) (lf 130306155323595) (lf 130306155323595)) (node (lf 974919) (lf 5682236762817187397644) (lf 974919) (lf 974919))) (node (node (lf 82209907429036952849055752) (lf 3408249) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577405111) (lf 6863008537417445982238) (lf 16577405111) (lf 16577405111)) (node (lf 185823237144659) (lf 115459526115348) (lf 185823237144659) (lf 185823237144659)) (node (lf 2007157) (lf 738668406630416398) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454280) (lf 7526983229984559317008) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 8855274919476792344620) (lf 4228309023) (lf 4228309023)) (node (lf 122609976631447) (lf 115459526115378) (lf 122609976631447) (lf 122609976631447)) (node (lf 207816019886138) (lf 1098960780235292692) (lf 207816019886138) (lf 207816019886138))) (node (node (lf 8191210140627843104910) (lf 6862900447727854010392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5839118407) (lf 7822338323837052616762) (lf 5839118407) (lf 5839118407)) (node (lf 6241869853) (lf 8707502788712033533960) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 891795194289471510) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 13221798021) (lf 3408159) (lf 9002956946363166375958) (lf 13221798021)) (node (lf 99517413499013) (lf 6862999526919656341528) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 8855419052257054507084) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523604059) (lf 8707538817509052563464) (lf 8523604059) (lf 8523604059))) (node (node (lf 7526974222789667537028) (lf 3457359) (lf 945863679390810162) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 8043600157037493141532) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 88520081686540) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 7305586270103599759372) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 9298086841542593069086) (lf 12416524441) (lf 12416524441)) (node (lf 51132995625029) (lf 945844442500841494) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513849524) (lf 7453178238191565750286) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6862900449933387776138) (lf 7527055287578597376016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1056825) (lf 9298140892434703007788) (lf 1056825) (lf 1056825)) (node (lf 5973385241) (lf 909835987185123398) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 108856349179924) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061028098951421958) (lf 3244331) (lf 7305793443383040573466) (lf 9740061028098951421958)) (node (lf 12416524453) (lf 9298059816646293913624) (lf 12416524453) (lf 12416524453)) (node (lf 181425459003467) (lf 9372062999808240975958) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114587343) (lf 9076536749378697986056) (lf 17114587343) (lf 17114587343))) (node (node (lf 9961593105863934074886) (lf 3318163) (lf 1099008059235991602) (lf 9961593105863934074886)) (node (lf 11879653521) (lf 9371900838335818137628) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 738678859104550926) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063399170220) (lf 7748371178268217606156) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 100615582834835) (lf 6641512492847125954576) (lf 100615582834835) (lf 100615582834835)) (node (lf 12617998490) (lf 9298275992726942973982) (lf 12617998490) (lf 12617998490)) (node (lf 9003002018649834406084) (lf 909815645750247450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 1098956382189010958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103914386186381) (lf 8043681215233716191248) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 9372026949020989390894) (lf 2105521) (lf 2105521)) (node (lf 6241869899) (lf 1157560357721391178) (lf 6241869899) (lf 6241869899)) (node (lf 3318163) (lf 1107994367903711252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 3522871) (lf 9002956948562189631514) (lf 900812294652502148)) (node (lf 3288703013) (lf 6862900449926877265948) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 1157502079175065608) (lf 44535388921925) (lf 44535388921925)) (node (lf 1810641) (lf 9002902895471056437256) (lf 1810641) (lf 1810641))) (node (node (lf 1187857) (lf 3408241) (lf 9076707920249398837318) (lf 1187857)) (node (lf 103366442524836) (lf 7600833264370896437278) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448521) (lf 88521021014036) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 8707754992490189996044) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 7379400270195359711248) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 7600869300864496861228) (lf 12685058221) (lf 12685058221)) (node (lf 65426780905495) (lf 945846092506480676) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130805) (lf 9002956941965119864846) (lf 16712130805) (lf 16712130805))) (node (node (lf 52228882882575) (lf 9372080975723843518480) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111478853765) (lf 8043618185729653817398) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245066907) (lf 7748263089678137262088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 7748326147769501958166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1207006484530069517) (lf 3342663) (lf 9076680879959936892964) (lf 1207006484530069517)) (node (lf 130304812884109) (lf 9297933718055750565916) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 945844441561317384) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174882985) (lf 7453124193896525578252) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287310998) (lf 9297978755151535980574) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 133605092925651) (lf 141303082745876) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 909805195020632078) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 8043492064049366286352) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 8043681230626878980140) (lf 8523341855) (lf 8523341855)) (node (lf 135804653068487) (lf 134151224066098) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566557) (lf 882790193923571732) (lf 8389566557) (lf 8389566557))) (node (node (lf 270365) (lf 7822131139562495524888) (lf 270365) (lf 270365)) (node (lf 12027664488512367419398) (lf 7896134307331279798330) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8389369933) (lf 693629111150739464) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 1098960780235522070) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 9002893895968383074326) (lf 1204357)) (node (lf 1319065) (lf 9297870665461944008728) (lf 1319065) (lf 1319065)) (node (lf 117661570228418) (lf 8043744288718243676218) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353243) (lf 945830694041583624) (lf 16980353243) (lf 16980353243))) (node (node (lf 112710479093899) (lf 3162443) (lf 9076689887159191650340) (lf 112710479093899)) (node (lf 1062952877763625100) (lf 7600842270470639566876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 1107974028146950152) (lf 130306155323533) (lf 130306155323533)) (node (lf 16644636840) (lf 738667307118788620) (lf 16644636840) (lf 16644636840))) (node (node (lf 14161207443) (lf 3277179) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 7822257243650597011486) (lf 3825639449) (lf 3825639449)) (node (lf 133605361377491) (lf 725164212468531222) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 5682272792713718054926) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1270064576834289691) (lf 6715389541134645952528) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292319) (lf 9298077842039919706156) (lf 12819292319) (lf 12819292319)) (node (lf 9076798002144061571222) (lf 891820487016497220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527037) (lf 1098962979258581012) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 7748371185964799000602) (lf 1543626759)) (node (lf 12282355881) (lf 9297969744653746339864) (lf 12282355881) (lf 12282355881)) (node (lf 14027399365) (lf 9372026966613175435342) (lf 14027399365) (lf 14027399365)) (node (lf 8523604047) (lf 7305604282303086018568) (lf 8523604047) (lf 8523604047))) (node (node (lf 1171471) (lf 3293523) (lf 945864778902454322) (lf 1171471)) (node (lf 7583703085) (lf 7822257242551085383708) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 1157536164304470028) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127639757) (lf 7231817308207136849932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830433718279) (lf 878304192388087836) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228341811) (lf 9298113863140357341214) (lf 4228341811) (lf 4228341811)) (node (lf 64327135043605) (lf 1157559254720086038) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511223) (lf 738668407570071566) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8043618172539877081226) (lf 6863008529720864587792) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564849) (lf 9372062976718496792620) (lf 1564849) (lf 1564849)) (node (lf 14564384969) (lf 1062958370958917665) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 135247849472020) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92918464454789) (lf 3506477) (lf 9076680874462378754074) (lf 92918464454789)) (node (lf 12416524425) (lf 9298113859841822457880) (lf 12416524425) (lf 12416524425)) (node (lf 129207314784459) (lf 9372081028500401651824) (lf 129207314784459) (lf 129207314784459)) (node (lf 1056863) (lf 1062924286098292744) (lf 1056863) (lf 1056863))) (node (node (lf 113810124972175) (lf 3473761) (lf 9002902928456405270596) (lf 113810124972175)) (node (lf 168229171806259) (lf 9298140883638609985564) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465229) (lf 882794047180668942) (lf 5436465229) (lf 5436465229)) (node (lf 17114734767) (lf 909804095509250060) (lf 17114734767) (lf 17114734767))) (node (node (lf 100615985488019) (lf 7822104113566684741648) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107771) (lf 9371765736944066543656) (lf 8389107771) (lf 8389107771)) (node (lf 1098999269854716100) (lf 1157554856941944858) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 135805995245751) (lf 9002893891570336563214) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282853224602) (lf 7896125277042280857616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663171) (lf 7822257255745224917044) (lf 1663171) (lf 1663171)) (node (lf 52232909840411) (lf 1098993766457311314) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 1062964968028782612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403045515) (lf 3473729) (lf 882795691481907236) (lf 10403045515)) (node (lf 7315234853) (lf 8043492070646436053020) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 725162012505718792) (lf 59928551710733) (lf 59928551710733)) (node (lf 1777825) (lf 9076707886164538376200) (lf 1777825) (lf 1777825))) (node (node (lf 26939175837705) (lf 3539313) (lf 9076743951245441122378) (lf 26939175837705)) (node (lf 1098981675520925860) (lf 6715425577628246376478) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432081) (lf 10804936724) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188794928) (lf 9002920912068589207564) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84628054252200188107210772) (lf 8043483056850111528976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 9150395803058917769260) (lf 16980091037) (lf 16980091037)) (node (lf 119311441748167) (lf 1107975679092113444) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 693636807732150292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 7526974227183351070744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 954873085387358340) (lf 7896161326730020814902) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 999920078253801626) (lf 5682236760618164142088) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490065) (lf 7231862349700968775702) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 9002902903167637831702) (lf 1597587)) (node (lf 1315079681447624741) (lf 7527046284777389129752) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 9150566947541339553850) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832803997) (lf 5682272789415183171592) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479126669) (lf 3293515) (lf 8707809048879858073636) (lf 112710479126669)) (node (lf 4228243471) (lf 7822230220953321111580) (lf 4228243471) (lf 4228243471)) (node (lf 130306960629901) (lf 141296639574028) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925323) (lf 909804095509004300) (lf 1925323) (lf 1925323))) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 9150422816960100646942) (lf 8120639513) (lf 8120639513)) (node (lf 8929206034056162730178) (lf 88520752775190) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 7305586271203111387150) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558611) (lf 7600833256674315042832) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325151) (lf 9371873825534146887724) (lf 17114325151) (lf 17114325151)) (node (lf 1777753) (lf 1157540566109143108) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256956) (lf 891802890870751252) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13745036271623) (lf 3326245) (lf 882790193923768346) (lf 13745036271623)) (node (lf 1491118) (lf 7379535382582227583000) (lf 1491118) (lf 1491118)) (node (lf 14564270217) (lf 9372026969911710318676) (lf 14564270217) (lf 14564270217)) (node (lf 14967070935) (lf 9002704737087451774984) (lf 14967070935) (lf 14967070935))) (node (node (lf 25840603766799) (lf 3539285) (lf 945866977925742642) (lf 25840603766799)) (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 1098966829160628236) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091565) (lf 8707556834106585333772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 1144021519950659638) (lf 47832447049751) (lf 47832447049751)) (node (lf 483379) (lf 9298122870339612098590) (lf 483379) (lf 483379)) (node (lf 119311307530437) (lf 1157515274522755098) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 8707601871202370748430) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025421) (lf 7822257235954015617040) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 7896044228741662457902) (lf 1548465) (lf 1548465)) (node (lf 16711885013) (lf 1157559257941311558) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 1062957271447273492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001391241) (lf 3162419) (lf 9002902905366661087258) (lf 92919001391241)) (node (lf 3959808045) (lf 9372062965723380514840) (lf 3959808045) (lf 3959808045)) (node (lf 129207314768011) (lf 88520216551438) (lf 129207314768011) (lf 129207314768011)) (node (lf 106390194915959185433296928) (lf 7453367386077380771848) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198697611) (lf 3359079) (lf 8707809066472044118084) (lf 113811198697611)) (node (lf 64324987412517) (lf 9372080982320913285148) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 945844441963970574) (lf 5436448841) (lf 5436448841)) (node (lf 15772278959) (lf 1107962482066341900) (lf 15772278959) (lf 15772278959))) (node (node (lf 819742003801809042) (lf 5829873768000938803216) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094009373) (lf 6641611587432091074604) (lf 4094009373) (lf 4094009373)) (node (lf 52232641470535) (lf 141298250432548) (lf 52232641470535) (lf 52232641470535)) (node (lf 1117028513516011702) (lf 9002902898769591320590) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 17044242358287) (lf 9371864802941729341456) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 9371864822732938641460) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6107586587) (lf 1157560360003092588) (lf 6107586587) (lf 6107586587)) (node (lf 3178761) (lf 1108015258624950292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3178821) (lf 1062939679261081636) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 9371657643955939688476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 88519813251080) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990891) (lf 9003074032256896827400) (lf 1990891) (lf 1990891))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258007) (lf 7822230222052832739358) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 108862456250388) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9076743917160580661260) (lf 16443662547) (lf 16443662547))) (node (node (lf 972865490711134344) (lf 6641539514444890226704) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341791) (lf 7379535393577343860780) (lf 4228341791) (lf 4228341791)) (node (lf 119311441649815) (lf 108862456250418) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523571259) (lf 909809593067159572) (lf 8523571259) (lf 8523571259))) (node (node (lf 7010483411371519295630) (lf 6420178589958019465240) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5302198343) (lf 9372062982216054931510) (lf 5302198343) (lf 5302198343)) (node (lf 6241869909) (lf 7305550239107557474312) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 8707601875600417259542) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 13221568645) (lf 3490077) (lf 9002920917566147346454) (lf 13221568645)) (node (lf 99517413531813) (lf 6862972505321892069400) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 9372080998813587701818) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 3490125) (lf 9076861023945032040484) (lf 112711552835717)) (node (lf 12819226767) (lf 6863008536317934354460) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132620) (lf 1157509776025010188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 5682272791614206427148) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039678521868309) (lf 3539325) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622839) (lf 7896125284738862252062) (lf 16711622839) (lf 16711622839)) (node (lf 8929206034056095482002) (lf 891801246972297238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 693632411296284686) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 102815008776331) (lf 9150359758868735950864) (lf 102815008776331) (lf 102815008776331)) (node (lf 499769) (lf 9371900847131911159852) (lf 499769) (lf 499769)) (node (lf 5973401625) (lf 1157559257807093828) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893308837950) (lf 1098968476816801812) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 1062934181702942746) (lf 40133852274697)) (node (lf 1333096279248805896) (lf 7822320290746845429784) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1486237360290627659) (lf 9371927891819419615318) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 14967038159) (lf 7453223270889304653832) (lf 14967038159) (lf 14967038159))) (node (node (lf 43432789794823) (lf 3539287) (lf 1062964968028782642) (lf 43432789794823)) (node (lf 11879686313) (lf 7822338307344378200092) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 725162012908371982) (lf 14966972619) (lf 14966972619)) (node (lf 1135039063399415980) (lf 7231862344203410636812) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10256777044238889312262) (lf 5756068777307456864272) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12752224443) (lf 9371927861033094037534) (lf 12752224443) (lf 12752224443)) (node (lf 134704470319301) (lf 882790198017556506) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672243) (lf 909805195020877838) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663781805736280084) (lf 9371783738148436525072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 16711884953) (lf 1157540566511796298) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 945864778902454292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 756688309946753156) (lf 3309875) (lf 9002920919765170602010) (lf 756688309946753156)) (node (lf 19998916652) (lf 6420178592157042720796) (lf 19998916652) (lf 19998916652)) (node (lf 8634058123378647646346) (lf 134151224172660) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))) (node (node (lf 927837190414786698) (lf 3342701) (lf 9076897070334237114436) (lf 927837190414786698)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 1107974028549603342) (lf 5436416017) (lf 5436416017)) (node (lf 131957100495022) (lf 8707745985290935238668) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 963870386419851410) (lf 6641530507245635469328) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107373) (lf 6862999537914772619308) (lf 12685107373) (lf 12685107373)) (node (lf 65426781003799) (lf 1157533966891794468) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 9002920913168100835342) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 9371927853336512643088) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521466949) (lf 9298113875234985246772) (lf 178126521466949) (lf 178126521466949)) (node (lf 121510733439131) (lf 630578717978099720) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 7231817313704694988822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217805837) (lf 3293509) (lf 7453367401470543560740) (lf 42334217805837)) (node (lf 103915460010125) (lf 6862963500321660567580) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 891801246032773128) (lf 114912724082829) (lf 114912724082829)) (node (lf 24025940038) (lf 6051171644292049518604) (lf 24025940038) (lf 24025940038))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292311) (lf 8043600158137004769310) (lf 12819292311) (lf 12819292311)) (node (lf 185823505580115) (lf 115457378631700) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867093) (lf 78068681179150) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 7600770206279531741200) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 9297996777246626889772) (lf 8523341879) (lf 8523341879)) (node (lf 135804116164807) (lf 115457378631730) (lf 135804116164807) (lf 135804116164807)) (node (lf 207816154103866) (lf 1107967979624251412) (lf 207816154103866) (lf 207816154103866))) (node (node (lf 8191210140627843072142) (lf 7379409281792660979736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 47834057990151) (lf 7896125300132025040954) (lf 47834057990151) (lf 47834057990151)) (node (lf 6241820749) (lf 9002650693891923230728) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 909809593067388950) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 882795696314450053) (lf 3440927) (lf 738675004639838234) (lf 882795696314450053)) (node (lf 98967590600869) (lf 7379508360984463310872) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399367) (lf 9298140910026889052236) (lf 14027399367) (lf 14027399367)) (node (lf 6376087583) (lf 9076473698983914684424) (lf 6376087583) (lf 6376087583))) (node (node (lf 7527046280383705464964) (lf 3162451) (lf 1062957271447273522) (lf 7527046280383705464964)) (node (lf 3288719377) (lf 9371765730346996776988) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139599) (lf 882794047046451212) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639371844329504812) (lf 7453160222693544607756) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 17044108140551) (lf 3473791) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622825) (lf 7896161313535881281566) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158341) (lf 1157540563022135318) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 7748326143371455447054) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8043492070650799079562) (lf 6862999522521609830416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1056817) (lf 9371927868729675431980) (lf 1056817) (lf 1056817)) (node (lf 8120901705) (lf 909835985037639750) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 111055640870932) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9740205143287027277830) (lf 3260715) (lf 7453367395972985421850) (lf 9740205143287027277830)) (node (lf 11342749833) (lf 7822338305145354944536) (lf 11342749833) (lf 11342749833)) (node (lf 181425459019851) (lf 9372081014206750490710) (lf 181425459019851) (lf 181425459019851)) (node (lf 14966972575) (lf 882780298319118344) (lf 14966972575) (lf 14966972575))) (node (node (lf 9961593105864873598982) (lf 3342687) (lf 1108015258624950322) (lf 9961593105864873598982)) (node (lf 16174686353) (lf 8043744272225569259548) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 1157515273717448718) (lf 13893165199) (lf 13893165199)) (node (lf 17114734827) (lf 9002749775282748817420) (lf 17114734827) (lf 17114734827))) (node (node (lf 118207768879251) (lf 6862873421732043227152) (lf 118207768879251) (lf 118207768879251)) (node (lf 12752216218) (lf 9372080983420424912926) (lf 12752216218) (lf 12752216218)) (node (lf 990910679573217476) (lf 1157536165243994138) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672183) (lf 1107963581577969678) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 9150485859658302554128) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9372080992216517935150) (lf 2105505) (lf 2105505)) (node (lf 6241869851) (lf 1062964971585765458) (lf 6241869851) (lf 6241869851)) (node (lf 3326211) (lf 945866977925742612) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652559497) (lf 3350935) (lf 9076743924857162055706) (lf 900812294652559497)) (node (lf 3288702989) (lf 7379409283991684235292) (lf 3288702989) (lf 3288702989)) (node (lf 59928820162635) (lf 725157614459142152) (lf 59928820162635) (lf 59928820162635)) (node (lf 2105565) (lf 9076689871766028861448) (lf 2105565) (lf 2105565))) (node (node (lf 9346855575561) (lf 3441009) (lf 8707809067571555745862) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 8043555122140730982430) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948559) (lf 84671052595220) (lf 16174948559) (lf 16174948559)) (node (lf 1657395039200706640) (lf 9002902897670079692812) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 48929945346069) (lf 7526974222785304559632) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 103367511432038939215151174) (lf 1157540563961659428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130777) (lf 9076743918260092289038) (lf 16712130777) (lf 16712130777))) (node (node (lf 86440483642843358226989070) (lf 5829873772398985314328) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117111747289221) (lf 8855274924974350483510) (lf 117111747289221) (lf 117111747289221)) (node (lf 120410684874907) (lf 8707493781512778776584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375377) (lf 8707556839604143472662) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1207006484530167821) (lf 3424585) (lf 7453376408669798318116) (lf 1207006484530167821)) (node (lf 846773498580074636) (lf 9371720694350722990108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629963) (lf 1157540562082611208) (lf 130306960629963) (lf 130306960629963)) (node (lf 16711753897) (lf 7748272099076415275020) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9371765731446508404766) (lf 3825655861) (lf 3825655861)) (node (lf 118211795902611) (lf 134151224066068) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407239156768852) (lf 945833992576466958) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50031738740763) (lf 9297870661063897497616) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 8855337969871575646252) (lf 12819325111) (lf 12819325111)) (node (lf 122609976533143) (lf 141303619682354) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566525) (lf 891797393312530452) (lf 8389566525) (lf 8389566525))) (node (node (lf 270361) (lf 7895918115857467949080) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 8043708259921224646714) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241755165) (lf 74770146295816) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 7305793441184017317910) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1597573) (lf 3277083) (lf 7453376400973216923670) (lf 1597573)) (node (lf 1319057) (lf 7379454317788934766616) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9298122885732774887482) (lf 1646665) (lf 1646665)) (node (lf 14832853149) (lf 1062924286098046984) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552835723) (lf 3195211) (lf 7748542328248197529636) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 6862999529118679597084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 725157614727577612) (lf 130306960629957) (lf 130306960629957)) (node (lf 136355549610152) (lf 76969169551372) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14161240211) (lf 3309947) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 7896044219945569435678) (lf 8120639541) (lf 8120639541)) (node (lf 120410953375891) (lf 1157509776696098838) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 6051207674188580175886) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421711769747) (lf 6862963493724590800912) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325175) (lf 9371864818334892130348) (lf 17114325175) (lf 17114325175)) (node (lf 9076770979996205891734) (lf 909834887673495620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 1107970178647539732) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 8707601877799440515098) (lf 4764852231)) (node (lf 12215238824) (lf 7379517368183718068248) (lf 12215238824) (lf 12215238824)) (node (lf 14564270277) (lf 9372081009808703979598) (lf 14564270277) (lf 14564270277)) (node (lf 6375989279) (lf 7453178234893030866952) (lf 6375989279) (lf 6375989279))) (node (node (lf 17043571204103) (lf 3342675) (lf 1062958370958917682) (lf 17043571204103)) (node (lf 3288670225) (lf 7896044218846057807900) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 945844441829752844) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639725) (lf 7305604284502109274124) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447000599) (lf 878304192522305566) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 8043744273325080887326) (lf 4228341787) (lf 4228341787)) (node (lf 102762089264516544363790356) (lf 1107974029086474262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147479) (lf 7305649321597894688782) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 7527091316375616405520) (lf 1286173) (lf 1286173)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 16711885015) (lf 1062958374515998790) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 891820483057057812) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110510650499205) (lf 3359023) (lf 7453376403172240179226) (lf 110510650499205)) (node (lf 1515689) (lf 8043744270026546003992) (lf 1515689) (lf 1515689)) (node (lf 120410282221707) (lf 9372081032898448162936) (lf 120410282221707) (lf 120410282221707)) (node (lf 761945) (lf 1098953083654127624) (lf 761945) (lf 761945))) (node (node (lf 113811198713999) (lf 3490145) (lf 7748542345840383574084) (lf 113811198713999)) (node (lf 1482805) (lf 9371927859933582409756) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 891790796242821134) (lf 5436465225) (lf 5436465225)) (node (lf 16174932143) (lf 945832893065084940) (lf 16174932143) (lf 16174932143))) (node (node (lf 118208171532435) (lf 7895891089861657165840) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 8043618178033072422952) (lf 4094074925) (lf 4094074925)) (node (lf 1761367) (lf 1098966830100152346) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 9076680867865308987406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414157133615939724) (lf 8043699229632225706000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 7896044232040197341236) (lf 1728707) (lf 1728707)) (node (lf 6376087579) (lf 1108000967859552338) (lf 6376087579) (lf 6376087579)) (node (lf 3514795) (lf 1098993765584617492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 3506497) (lf 891802890870865956) (lf 13624270987)) (node (lf 4094009357) (lf 8855148809891132719132) (lf 4094009357) (lf 4094009357)) (node (lf 59928820162629) (lf 725164211529007112) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105553) (lf 8707809033486695284744) (lf 2105553) (lf 2105553))) (node (node (lf 44531361882121) (lf 3178869) (lf 9003074068540780544074) (lf 44531361882121)) (node (lf 1499191) (lf 6862999530218191224862) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 17247387668) (lf 16174948553) (lf 16174948553)) (node (lf 1974509) (lf 9076707888363561631756) (lf 1974509) (lf 1974509))) (node (node (lf 84628054252200188107210760) (lf 9150287701274697891856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9298010295745849426076) (lf 9297969755648862617644) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804250415315) (lf 1157560355171254308) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523849819) (lf 738672804676943892) (lf 8523849819) (lf 8523849819))) (node (node (lf 87421577519247) (lf 7895909108658213191704) (lf 87421577519247) (lf 87421577519247)) (node (lf 954875284410613892) (lf 9371900852629469298742) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 990912328639266970) (lf 6051171642093026263048) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522833) (lf 7305649325995941199894) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 106662426919044) (lf 3391773) (lf 9076689879462610255894) (lf 106662426919044)) (node (lf 160531650773029) (lf 7822194189957278826520) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135164195684672269221896) (lf 9298140900131284402234) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980353229) (lf 6051207670890045292552) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552868493) (lf 3342667) (lf 9002956954059747770404) (lf 112711552868493)) (node (lf 1360121175547961358) (lf 8043591149838238384156) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8707854109071898132676) (lf 725162012774154252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 945832893064839180) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 9297996769550045495326) (lf 12416639157) (lf 12416639157)) (node (lf 8043744303020015894674) (lf 82472029536278) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028021) (lf 7453160223793056235534) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407060603027) (lf 7895981161854204739600) (lf 120407060603027) (lf 120407060603027)) (node (lf 516157) (lf 8855392013067104190508) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 1062957275004371012) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609204125884) (lf 909817289648668692) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 22541129293831) (lf 3424553) (lf 891797393312727066) (lf 22541129293831)) (node (lf 1384489) (lf 7527109335172172431384) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 9372062998708729348180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14967070927) (lf 9076491713382424199176) (lf 14967070927) (lf 14967070927))) (node (node (lf 43432789811215) (lf 3359063) (lf 1062960569982206002) (lf 43432789811215)) (node (lf 11879702697) (lf 9297996768450533867548) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 1107974028415385612) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 9002704739286475030540) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984199) (lf 981891933633462330) (lf 47832446984199) (lf 47832446984199)) (node (lf 3959840795) (lf 8855419026968287068190) (lf 3959840795) (lf 3959840795)) (node (lf 134704738771155) (lf 88521021210650) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523800631) (lf 9076536752677232869390) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237069837) (lf 7896044212248988041232) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 8043618181331607306286) (lf 1548449) (lf 1548449)) (node (lf 14564368537) (lf 1107994370789785670) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 1098986069003108372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 3195187) (lf 9076689881661633511450) (lf 110511187435657)) (node (lf 163831125229612) (lf 9372080980121890029592) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058124478226456770) (lf 10805583892) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1827037) (lf 7748515291257270468616) (lf 1827037) (lf 1827037))) (node (node (lf 113811198828687) (lf 3178861) (lf 9002956971651933814852) (lf 113811198828687)) (node (lf 64324987412501) (lf 6862945487022662680606) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 1062938032275816462) (lf 7583965261) (lf 7583965261)) (node (lf 17114456239) (lf 7305793435686459179020) (lf 17114456239) (lf 17114456239))) (node (node (lf 963857191877664914) (lf 6198808649475800924176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 52232641470487) (lf 882795697723179044) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371592886) (lf 9076689875064563744782) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 34636696870935) (lf 9298086833846011674640) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857270853) (lf 7822347327737772490804) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6107521051) (lf 5239505895649074839560) (lf 6107521051) (lf 6107521051)) (node (lf 3211529) (lf 1108019656671526932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 1098968476816916516) (lf 24740957921293)) (node (lf 97318390243469) (lf 6862945485923151052828) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 141296371384328) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990851) (lf 639588114242846732) (lf 1990851) (lf 1990851))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437512784544570728470) (lf 7896017198347805163550) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 50033618231379) (lf 108860308766740) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 675618010907705358) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878685320454294) (lf 6862900443329807499280) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341883) (lf 7527109346167288709164) (lf 8523341883) (lf 8523341883)) (node (lf 122609976631495) (lf 111055640870945) (lf 122609976631495) (lf 122609976631495)) (node (lf 207816154382394) (lf 945838390622994452) (lf 207816154382394) (lf 207816154382394))) (node (node (lf 8191075032088930599054) (lf 6641539518842936737816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5839069255) (lf 9372080996614564446262) (lf 5839069255) (lf 5839069255)) (node (lf 6241869901) (lf 7453124191697502322696) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 9076536757075279380502) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 11074117765) (lf 3522845) (lf 9076707893861119770646) (lf 11074117765)) (node (lf 95119098552453) (lf 7379481339386699038744) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 9372026963314640552008) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376087639) (lf 7453160220494521352200) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552966797) (lf 3539277) (lf 891820483057057842) (lf 112711552966797)) (node (lf 1564847) (lf 7379517370382741323804) (lf 1564847) (lf 1564847)) (node (lf 8707854107422429315212) (lf 738678858970333196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 6051207673089068548108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243039680132481045) (lf 3359103) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622761) (lf 8043699237328807100446) (lf 12416622761) (lf 12416622761)) (node (lf 1744981) (lf 1157533965952270358) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 7231817309306648477710) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120407194820747) (lf 9297933711458680799248) (lf 120407194820747) (lf 120407194820747)) (node (lf 499761) (lf 9371909854331165917228) (lf 499761) (lf 499761)) (node (lf 5973385289) (lf 1107993271278157892) (lf 5973385289) (lf 5973385289)) (node (lf 17114783967) (lf 1107975676205760532) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 1098962979258777626) (lf 40134926016521)) (node (lf 10920724719606218129416) (lf 7896107267041817853976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1486237360290627659) (lf 9372026971011221946454) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114587351) (lf 7748371176069194350600) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863667727) (lf 3359067) (lf 1098993765584617522) (lf 43433863667727)) (node (lf 11879686289) (lf 8043699236229295472668) (lf 11879686289) (lf 11879686289)) (node (lf 13893197967) (lf 725164211931660302) (lf 13893197967) (lf 13893197967)) (node (lf 1080994218401956012) (lf 7305649320498383061004) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10256777044239291965446) (lf 5829855753602429288464) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466222637210) (lf 9298239963929923944478) (lf 104466222637210) (lf 104466222637210)) (node (lf 134704738771141) (lf 891801247240732698) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775538391) (lf 945833992576712718) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736280076) (lf 7822320286348798918672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 9150562459341049888920) (lf 1157554860163170378) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3260675) (lf 1062958370958917652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900803498022609028) (lf 3326259) (lf 9076707896060143026202) (lf 900803498022609028)) (node (lf 19998916654) (lf 6641539521041959993372) (lf 19998916654) (lf 19998916654)) (node (lf 8634058124478159274122) (lf 725156514947497992) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1826977) (lf 7748524298456525225992) (lf 1826977) (lf 1826977))) (node (node (lf 927837191354318991) (lf 3285391) (lf 7748542346939895201862) (lf 927837191354318991)) (node (lf 134702591025317) (lf 6862963501421172195358) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965201) (lf 88520752545812) (lf 7583965201) (lf 7583965201)) (node (lf 139654084542638) (lf 9002893890470824935436) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1253401) (lf 6715317483540607893520) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 7379508371979579588652) (lf 12685107357) (lf 12685107357)) (node (lf 65427317907527) (lf 909817295487451172) (lf 65427317907527) (lf 65427317907527)) (node (lf 13872528070710259286072) (lf 9076707889463073259534) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 52231030431771) (lf 9372026932528314974224) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 9372026952319524274228) (lf 117111747322053) (lf 117111747322053)) (node (lf 121510733373595) (lf 7305541231908302716936) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 7305604289999667413014) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1206988891270283277) (lf 3342661) (lf 7748515306650433257508) (lf 1206988891270283277)) (node (lf 130304812884133) (lf 7600833263271384809500) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849541) (lf 909815644542287880) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081609) (lf 639588116256112652) (lf 16712081609) (lf 16712081609))) (node (node (lf 97316511015053) (lf 3449251) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577454263) (lf 8855256897381701435422) (lf 16577454263) (lf 16577454263)) (node (lf 185823505596499) (lf 141301337702420) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867061) (lf 882783596853755918) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673631771) (lf 7822131135164449013776) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 9371783753541599313964) (lf 4228243487) (lf 4228243487)) (node (lf 118211661586583) (lf 129753177489458) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 738675003700232212) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 7526983234382605828120) (lf 1318945) (lf 1318945)) (node (lf 5302181895) (lf 8043699252721969889338) (lf 5302181895) (lf 5302181895)) (node (lf 8389369941) (lf 9076437670186895654920) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 945838390623223830) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1006706695) (lf 3473695) (lf 7231862351899992031258) (lf 1006706695)) (node (lf 94569275629700) (lf 7600869289869380583448) (lf 94569275629700) (lf 94569275629700)) (node (lf 114912455614601) (lf 9372026965513663807564) (lf 114912455614601) (lf 114912455614601)) (node (lf 6376054863) (lf 6051225685288554807304) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980976582794) (lf 3195219) (lf 1098986069003108402) (lf 7527046286980976582794)) (node (lf 7583703087) (lf 7379535384781250838556) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534087) (lf 882782501436162060) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441399271468) (lf 9002686724887965515788) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 30238650343447) (lf 3506559) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 8043735266125826129950) (lf 16711622809) (lf 16711622809)) (node (lf 46734814781461) (lf 1062938032812687382) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 8707556835206096961550) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539944263826) (lf 7379508356586416799760) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 96718788214909369626001440) (lf 9150666019036560490540) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 5973286937) (lf 1157536168196784198) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 115454224252948) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740205152083120300038) (lf 3309867) (lf 7748515301152875118618) (lf 9740205152083120300038)) (node (lf 1384613) (lf 7896125281440327368728) (lf 1384613) (lf 1384613)) (node (lf 120410416455883) (lf 9372026973210245202010) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114587295) (lf 891787497708077064) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387275) (lf 3375457) (lf 1108019656671526962) (lf 96216999387275)) (node (lf 1378133375436881971) (lf 9371909845535072895004) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14966972559) (lf 78068681285646) (lf 14966972559) (lf 14966972559)) (node (lf 16175161551) (lf 9076536751577721241612) (lf 16175161551) (lf 16175161551))) (node (node (lf 100615985504407) (lf 7379382255796850196496) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 6641602578033813061672) (lf 1548349) (lf 1548349)) (node (lf 1098999269854716114) (lf 945844442769276954) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 7453367389375915655182) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121508719730843) (lf 9298059812248247402512) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445588753034933305504) (lf 7822239241346715402292) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 52232909905995) (lf 1157554860700041298) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 1062960569982205972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3375425) (lf 9003074042152501477402) (lf 9597722763)) (node (lf 7315267629) (lf 7526983236581629083676) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710789) (lf 88519813005320) (lf 59928551710789) (lf 59928551710789)) (node (lf 1810593) (lf 7748542312855034740744) (lf 1810593) (lf 1810593))) (node (node (lf 26939175854093) (lf 3457393) (lf 9002956972751445442630) (lf 26939175854093)) (node (lf 134153036562613) (lf 6862972508620426952734) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448465) (lf 141297579147284) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200706608) (lf 9076689873965052117004) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 31337759301641) (lf 7600761199080276983824) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 7896017206044386557996) (lf 16980091061) (lf 16980091061)) (node (lf 103366625961301253300994070) (lf 1157554857613033508) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130745) (lf 9003074035555431710734) (lf 16712130745) (lf 16712130745))) (node (node (lf 86441664234464075638292494) (lf 6346382606463792283672) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 954875284611965122) (lf 9371783759039157452854) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 999920078253867210) (lf 9002641686692668473352) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408145) (lf 9002704744784033169430) (lf 3408145) (lf 3408145)))) (node (node (node (lf 95117487743115) (lf 3457353) (lf 7748524313849688014884) (lf 95117487743115)) (node (lf 1062952877965025444) (lf 6862972507520915324956) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849485) (lf 1157554855733985288) (lf 121509793849485) (lf 121509793849485)) (node (lf 16644964552) (lf 8707502790911056789516) (lf 16644964552) (lf 16644964552))) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 7379535385880762466334) (lf 3825655833) (lf 3825655833)) (node (lf 133605361361107) (lf 141303619682324) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675405039931916340) (lf 1062927584632930318) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270046982769180699) (lf 7527028265980833103888) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325103) (lf 9150485875051465343020) (lf 12819325103) (lf 12819325103)) (node (lf 135804116066455) (lf 135250735710258) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389500989) (lf 909811792090447892) (lf 8389500989) (lf 8389500989))) (node (node (lf 270353) (lf 8043492068447412797464) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 9298086856935755857978) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8389369885) (lf 882780298318872584) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 7453367393773962166294) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p39542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e4900853d0b2616845f48a2b09fa4514902520f8f4a1ea45f68663077a0edc186920f241b05cc51552078f4a1ea45f68be70b321e9c5f786f50f562fac36f869117c61a4c5b58bdf0f360eec1d8875911ea1f0c3f0920723de320c4d482ab0e3a2f8414382150d01481e3d287a917da2f9c2cc87a717de1bd43cd875911ea1f0c3f087ab17d61b7c3488be30d262dac5ef86670cba481c5f0842909312f86036808f135207fc5f046df97be1e943d48bed0f562fac3d38bef0f3631fc90386df11ba1f0c47a920f241a2f9c37a85990eb148363d287a917da2f7c63f920f0f562fac90386df11ba1f0c417920d0b4228ac02982351689483e185830d168a014c515520d97be31fc21487a50f562fac90386df11ba1f0c47a87a917da1e6c331865d24171d64904c6f30a891b7e3d287ab17d61e6c36f520785520aac5a280511351481633183bd076e05ca901cbdf0f4a1eac5f587a717de0f5c5f18691085231fa900c17517be1e943d48bed0f562fac3d38bef0f36199c331865d077a0ec42a281c50de62a743ac91f5035223d434986910f862dac5f187e10932023c4d491f785562f8626b80f297bf1a243d287a917da1eac3d386630cba1acc5ef91f70b3216745f38be123ff0f5c29e4db58b9e36d28fec2ab09ae1b928fcc34b0f0147de5ef87ab0f4e1a2435986b50f4a19741de83b123ee47e48fdca9d012e07228fcc68f0f4a1ea45f687ab17d61e9c5f7879b0cc60ef41db85ff06a21e048fa890d07320c2c18687c1168a28ac46d81730dca014c2698be0a3ef1e943d48bed0f4e2fbc331865d0de61bd429f8be6a3eb0d442ff87590f0247ce47991f1921e24328f7c667077a0eec0478100a3db1bd42cc85f70eb214a48c688f297bf2f7c8f451eba3ce0f528f4c7a90f561a028f3c877105a084a8f2c82b10eb22ec43a4bdf8f561e9c34486b50f4a1ea45f68bef125a0edc1d883a923c60b745e186f723be2f7a8f1c6ed0ce147863e4880097bf0cd45ef51df865a35f28eed15311e5476e65582631abd476632e83bd076207228ebc3b107520cda8eac32d223d474e03281a4a3a31eac3d386890d65473e27b88a38002228c46b87b6a39b079c0ce51cb82b2000402087cd0f594726230826301ba262a3e6c8ff0f99471e2bb88a4a38b041c8e1c065001d470616a8212a37f172427a51bd865a0b0a8ddc7a50c7619aa53dc381032a07ca1a2c5f30c2e46da1a0d1bb068a0d0453d51bb94ea0d3c55751b98f42164c30b864ca35b13848d651b7a2ea06e28cac6550f4a46520c8c3a90caa07ca0c6c191031a003a8dac203038946ce3269155230e22fa48bc7cb122e45528c4d1890f2946c6101835706fa0efa8cfd19f0bc146be1568282a35b0f5c21751ab80c2003a0d0c5ab0a7d067e0d08009033d46a61e084db0c5e46948cb866b087e16ac1f351a787ae182424851a58c02180c1f34ce399c633841df51a3887e13028d0c861073d465e26d91970cd5467e2f2850ea33b10fc24a519b87820f928c4d189073d4666375874aa32f105c260519589821a34369519380c202628c8c32d0589446e2c9917486eb1f2446542fd86ea0bf23f9d11b0fe5463e3e188f4a2eb1934407890f118106c68ba81b0a31b243c45448c78f8e231c3264895869e1cc62fd869704da11bc42288c911290bf617e873123170e7c8aa918990be461e48c8916a30b24043f9518389ea46060c288a1100b23bc402517f866227ca15ac2b506b6085464bcc99192e0efa8bec2b506b6085413e517b840a459c33183bea2f319f438a5177810e003a16ec21506b60b720b5c20502d507b610081eca2eb20541cf91738f8e219a8b8c18522da09528b7c4f7226744cc3f9516d900e45ae46b883ca2d3116421c5105a20a09520b8c2050b6605c28b3c20502e145961e0800ea2c713d48b0c43b22bf2224450515d9176241a3edc8ef0fb5456e219846c87ff0f0c1ff515988b210ea3cac79d0c4a1e528abd1510d3545563ce8794a2a7243c40751518f461b8c8a7c39f11be2384432514d9142240e4778902880b002c20248af923222ba44cc919113122961e184048f77229438087bb11d5452e34d9149906e233e47f88ce8feb235c3fa51478cba19541de83a90326178c08281f0a28b199c32e800f002a004424c5143a282095a884d1091009446602f91188f7f1efc4205141907e1ee600087bb0f7144fe21e913da20a095a3ecc9010fb144ee2bb8154a273172c89bd10b08791ece3d98000a26b005400751339202227a444c8ef111120ee43688ff10991ed641d820f0f6a209a416c7bf105944c61e2801908f60f9a897c7ab0f4e0eec1d88063003211ec359827f014144b64128836a25743fc44e50f5800243d410948038352060c08c88030fd323fc3f451298352060a893c2c3223a13d2892c8bb1149448e46b88a2a243106433f511f89ee0b1488ec8a51176215288dc901109d446600c800ea22f06a408c5115821e33fa889c84d104b23fc4125111859a0b0a3e8c8ff0fa1443e46b8852a21b10ec885c0011112442647787b2a20f44041e85105907e440e45d888ca203221487fc8ff10d943f63d487a50aea1d2287dc05f01ea035287cc21121ef000487ac82511fe1eb2879c1a900f943c602f800e90f3240443c50ef91de20ea876c5770a2943ae26982a90dc5) (ReplayFast.packedGroup 6 0x5920c4c11b0f4e1e943d58c45076221644988147001e0edc00b82db17ae0d2c3e580110f52310c6a58a4b061a16840fe879b0cce0ef41dd81e701fe275c0c4816519ce32cc63187fb05d603843e1818b90c60e7a0c4c7ab0f4a21644988147001e0ec41db801705b62f5c6a58a4b0f4e31140858ac90312062c92242efa4023494641815919fd051e3d287a90f56310c3318655077a0ea4177872b186e051c2c2810703e121661de805f24290bbe3d287ab1a96292c331865505de040c0838d290b0a4942177c655077a0ea417781f0830f19741de83b1030e07123e5cd810f561e941db83b1002e0b6c6b38d0305962f5a177c11b0f4a1ea43d58c431a96292c18685a10f360ec41d48a2b0de61d5447887cb10b20bbc1b49246a4a71f04479875894571e9c3d287ab188a1ea462186630cba0ef41db83b1020a040c16f853f038a2f5c6168a2b0dee33fa928c127186d49361db83b105c949262a282e5222b30b488a8bd6a48b304c921c76b187d47ee37982dea32b1eac3d28667232a1b5a6a5d24123f61eac3d287a9188604e4921813d0276040c59c8ac9186e025c3a7872b2496352a42dc8fd05de1f2442d51fba48a490408d806d0f561e9449883bd07620ea4007805f00c2018c8fd819115922ce49268097028630dc31192490f4e1e943d58c4506a217fc0fd83b1075206dc40687cb103207841b69246a49b1e9c3d287ab188a0d442ff81fb0cba19541b9924d036e20343e5881903c21874927c5e5187d49363d287ab24970ec41d4924982ee491e1998c12a48b198c1de83b7002205ca921c65d077a0ec49208103038947ee32e83bd076247ea920c3bd076e198c0b7523f83f605e430e9175a2ea06da91ec7ab0f4a199c32e83bd07760ec4248844700ce01a42218c3f01fa071c0c88c2513ae2b2459c80af02f232e291dc8c90ffd3656641840d1b2948e634486b4a46f019c00752358f561e9414c86d2a4671a24368523186a206e28fcc6f723f148be91588bea45b19343f1c7fb11ee230a3e2c7c50fc548ae48c8818832f065c00752298d121b4a913c16917ce06e2912c23d0441488e3d487a70f4a1bac3a4874b0e2e151c17382c7244313cc88e82c0a43f34846bc83b707520bec6e682ed012d48560308190979b1eac3d387a5179a4854622521d8b92475290dca4d0e56292290cc5830e91485e3d487a70f4a311c3958c3ca42b1a545d352138f561e9c1dd83b104fa1aea5e6c7ab0f4a2f32908c30d23e9307e3d587a90d0d2f36348869717412f0e3d587a90cce198c217867e970f45148e887a50f56307c3d38c23179a1a4c5e18b86a22b1bdc88a4d7d9ac635f41658cfe979b47446bc91451abe1e949088bcd059633ea908c3b707620b6a907c42907c548361ea9209a3ca0842903c7ab0f52092434052058f921f9a901c3bb228a1e948e887a718461eac60f83b1050e2e1c34991daa4031ea43d386630cba1c5c38e86ed0a7947ee03081c4a3df199c1de83bb00a204028a2c7a90f5608fc3404bed87a22fae8f2820e97d31eac3d487a70e2e19b43594be7901e243c3fc4be38f8a237a5efc5a123e901fe1dd83b100fe086c008828680ff0eec1d8800f1786085402c807f05052f0e1dd83b104fd2dae3d587a90d02014c33f4b45820e003a549c8f910ff238443f4a2b821e0434549492d802e003a488c4130792151241ac7c91069025e04b85fb8f561ea433f409797be1e943d48bed0f562fac3d38bef125a025c5f186910bf62f9c37a8dcb0dbe364438a86ed1b7e147c67d46df8f521e9c1db83b10e3a0f9c00d82da8bf728ac1e487a50f562fac04b8be3099e1e9c5f786910bf61ea45f6879b076e0ec436f806d08de224444987c10f8a236c48886e5072e0a94154878116d62d1437986f7178626a610a82e48dbf1e9404b8be30dbe00ac33383bd077604048a289a894571b7c01586630cce10bc3d287ab17d61e9c5f7809717c61a445ef865d077a0edc67d81730a7a28ac0ac8d21020a15dc0a84afd8206003a04bc09717be2bf46e5845923de101c5ef87a50f521e9c33186550e3a1c5416386eb0dda37346df8d79058221343d7886d07a2364420c8da90b0215445f451ef97be025c57e8dcb0dbe00ac3d2892d0cce198c32e83bd076e0f5c8d6848f19f605cc29e8a2b0dda05643388d210882471a57ec7a50f522fb43d38bef0cc6197437986f517ce0f5c2a24a9d80c6003a04bc6df00562f7c3d287ab17d61e9c5f786670cc61974349920f16d647bc4d491fb093201b404b8a9d24022f9c901920915f9480e36f802b0f4a1ea45f68663077a0edc2d0920c95fb1e9c3d28bef06a217fc3d58beb09ae0aac0ff87a917da1e6c1de8afca4031e9c3d28bef06a217fc3d58beb09ae0aac0ff87a917da1e6c1de86f50b322bf63ac88f311ea1f043e1880f0fc2230c0db80ef0c9a05d40ea80a503222bf28fdc7a50f562fac3d38bef0d262dac90786df00561ea45f6879b0cc619741de83b707620f241eb8be70dea16642fb875911e61f04454852b02e628ac08691faa28b1e943d58beb0f4e2fbc3488bdf195601c48ec8a9c97c301a400746df97be1e943d48bed0f562fac3d38bef125a199c331865d0dbe1a4c3488b6b17c6483c9039203091e1264031806d011e025c4d48a9d03fe0aac2ff835117c21f7c3e0880f036e)) (q (ReplayFast.packedGroup 6 0x47c0908097186e0bec3a286710d16112c2228283184a034c5c38bcd032f02bc66840e18f561e940cb80e11859065e3d287a90f56310c1dd83a907620edc064811b22f6292c18685a10f4e31143cd86f524a6065a070c7a50f562eec0348931001e145c3d287ab07760ea41d883b70192046c8bd8a4b0cce0ef40a3810113ae2eec6098c3f0bba466460b803518b631f403884f52406227407087af18e621b41ea51b98cc619542008582a333198c32e83db0a79304e3d387a50f5631146ca876b182536561d883a90669352e1808371073d337e385867097771eac3d28bbb187e1e9c3d287ab188a0ec41d4876b248d2eee064811b0f4a1eac33183bd076e2d245dd87a50f560ea432a80c902360ef40f88b390cba048461b8cdf185a13e42f14cdf821a337a648c0c9023649025ddc7a50f560ea432a80c902360ef40f8924b16712d260b78a4a95fb47cc3aa42eb89f214f2070c7ab0f4a00541ec83dd182e30b407082ea94f70ec41dd827d0f561e9c5c386bb179a476a454c7450ce103263d387a50f5631141a885ff0f52310c3cd83b7076203243e0890d228a22a434791f90f022f5c37982e4915345140a387ab0f4a0eec1db83b107520a1c5d088a914f6099464b4a7b91521e943d5814707620eec8a2828704d22e82454c7a50f56451406487c1121a1e9c62283510bfe1ea4621879b23f21e045eb86f3249921863ff87c711f61d623fcc68f0cce19741dd83b100d20a0c24a8bcd170d1cc60328afc85d71e943d5866707760ef40a3810113ae198c1db817318c600d452541978f4a1eac33383bb077a051c08089d7121a22a440787a7188a0d442ff81fb0f52310c3cd865d0dea16643c0868f01c248c429580710792126490140e18f561e9433183bd076e04340b98a4a81931e9c3d287ab188a0d440fd81470f52310c3cd86670cc619741de83bb0ff223cc0708bd70192292c2d0830d02ce0594015810d020230b44eb8033006a2d2460b8197041208545d0806f24160a8c1e483d7170e134439841978f360edc1d882ea8193198c1de83b702de051c3d287a90f56199c1de83bb0192275c080804d009e1a1a064c7a50f521eac6218c91186e03845eb8d4b01920c2c0cb8b4881931e943d580e117ae324461b886103f61e9c3d287ab188a0d443cd88f30f52310c2c98d4b073e230433183bd076e0ec40b981970192004c175c2e50de61d62064c3bd076e198c0b980db0f4a1ea43d58c430b2624c43cd83b100b2032400782eb05be1bcc3aa40c98f4a1ea43d58c430b261e9c62285ff03f6051c3cd86670caa032459c862306ee19345dd84d10996480c612923d019a110c20d84c081931eac3d28655077a04fc04b836906e2304c5dd80c914f5065e1de83b70cc605cc01587a50f521eac621859311821f7c3d38c450bfe07ec498879b00a6012460b84d50c9a46e40788623187e029459c8139032e0642648c7a50f5621843d38c4506a207ec3d48c430f3605040a18b39012e0c041b9839f0f4a1eac0708bd70f52198c1de83b702e632446a589d7009a1a1a6a5c1470f561e9415382a3169245f45d04c918f561e94027805313ae0a9c5a440e190c2206c3fc87a70f4a1eac622835103f6051c3d48c430f36199c1de83bb060e06245258d4b0c86164c2ce8c37182e49040a081431672025c1b9839f03ca029407e89d701c21eac3d28663076e0e4c15380df169207940298b390282459a070c7a50f561ea46218d4b0b3a305c2c98c370c861fe40c48a4b060e218440d87a7188a0d440fd81470f3632440a081431672025c1b9839f03ca0a9c0708b4900a6316a6a5c7a50f561ea462183070f4e311437b88f305df1e6c3ac42eb8f4a1ea43d58c43027a04ec61b872b012d062618381fb0b42042c0b241478f4e1e943d58c450f52310c0368d4b149607f42d0830d1b2a2f5c0a382eb0cba0ef41d881c50f4e1e943d58c4505de24c4030818d001e304c0c79242828f1e9c3d287ab188a1ea46218d9517ae1bdc17781471672352c525830d0b4201b4498879b076e0ea408d8121023e30dc04b82fb0e3e1d143aa88f30f82203c8ee8ac92332018400781070e2e06228eec1fd0bfe042c91851998cba0ef41d881c490632384418511583fa489a6d6c57505f536561db83b1228a0b6a6c0c7a90f4a46626bec7a90f4e14d4515c6ed0e29218e08191aa8ff70e7c0b388630f8723dc3fd42ef8f4a1eac6a58a4b076e0ec400b801905de0b6c90042ef8f4e1e943d58c450f52310c331865d076e0ec4924414790b21eac3d287a7188a24c43d48c43076e0ec41d4814705de0bec0a2800f002e006416d8bd70dee48046be42ef828e21643d287ab1a96292c4988655077a0edc1d883a905f207d4177800f2232005c00882db0f861bbc87e8bc28f9736546d647c38f521e9c331865d031214f438e42ef8f4a1eac1d48655077a051c17c81f102ea1c7c3d48c431a96292c18685a103fa01b43d38c450f36061c0838ac9031217fc1a886f3036e47743aa41478f4a1eac6a58a4b0f52051c3a586eb0dde06263d387a50f5631143d48c430cc619741db83b105be14fc88a4147812e21643d287a90f56310c6a58a4b061a16840fe806d0f4e3114498865d077a0edc1d88147001e005c008801905b62f5c37b82ef023606240e282eb959217fc085923117ce) (q (ReplayFast.packedGroup 6 0x2052519c30d17bd276637586709333106c02d49698f521e9490d482387861ea43d3871d0ff30f5c201421b8436006c90042ef824e34a2060d1d7018109361268ac7156205f4536424d97722c440bc8c1083230f0c33840c18cba0ec41de81c700d60f0c3d487a70cce19541dd80c10bca178c06586ed03221c5c38a8501001e004c10d824d0202236a126c6670cba11142248d7d093106461d883bb04fa03243d387a5182a2ddc3498a7b23b6111422440c18cba0ec41de81c707861e9433383bb0182032c608824d01fa06444da8b1102f2325465c806f00e203740578a7d240631a4600828304fa1aa400992250962337c177424d8f4a032c608865d07620ef40e380c100d6198c32a83b7075209343e48d3d0b9235040a1816f03e2341c5198b11023e048404b8dad18111f261e187a90f4e199c32e84b308a2115c336868b08021c543d7c3d7093109363d28c110caa0ef41d48179162207c40a185cd195206a467b41438786041437690ec81970cc40a140c18f4e1e94411406b8de619741de83bb07621ebc0e3806b00ce030414180cb1671033614486d681970ec41d4833300ce1f2405287a70f4a032c06687f9049a208e5668ac70ed62ac23e4c65d0caa1792126c3b107520ccc347824d03f61e9c3d2879b182a304458885ff06a21e0430e837702f224540f186e58f92208a126c7a51772050e1968d30818301ac03380a50cba0ec41de87af038e000c37983c30f561ea43d387a50cce19541d489690cda1c544cc868f0d7612448d385e5067235f42008403018203343fc86e514fa050c6528c95195209342e58c1082871ea43d387a50f36198c1de83b7028605cc03789d913b627044a5859d242129f63d387a5174e2e743b58b76828707ec064829f0f521e9c3d2879b0cc60ef41db802b00ae05bc0a1809714fa135c03780f1174e2e943f2835122e6352a53ec7a90f4e1e943cd89d913b62704180859d23e9266603383c30cce19741de83bb092a2e1c46d8bcd020203046db8cab0802118420d8d9092d3019c32e83b1077a071c3338449092a236c06089d688931eac3d386b480d719741d883bd0f5e071c33383bb01fa2b2403588db088611244eb48db8f561e9c5c386bb179a2662372c0c90f4e1e943cd8acd12d229f41a084d705561a4c5dd890d0f82236c3724bbb8f4e1e94566879b0cba19543c085f10bca2b1a5dcc17b02ee2cd259cc3c30f561ea4340840108322ce25d0c32f223d2ce6333865d09222ce410a920096730eec1d89213050d2b263d787ab0f4e0eec1d8806b05061a2c359844313ad292e198825493af1eac3d286d08ff31e9c3d28bbd17721dac5db47af8cce19741de83bb07621fe403280fd03921ebc5c391d113331e941dd83b119560a0c498c80f12d201d44cc480f80e201cc53e47af80d2199c00187ab0f520bbc8d3867e85df19743338491028f0f0c20c83e481931eac3d2865d077a0ec40a380c903922b22070c41b00ad03260a387a50f56199c1de83bb076e0ec41d480c902360bbc080917b13ae292c0708b8700e2316c0ac8c8c8ab31aec5e68caa81c31e943d487ab18860eec1d483b1076e032408d82ef22f6292c33383bd028e04044eb80e10f4e31142ac87af0dea1bdc6168bd7234e305c60f803518b601bc4d48ba08f5f199c0a380e10cba125434787a50f521eac62183bb07520ec41db80c902360bbc8bd8a4b061a16843d38c450f3647d22acc667028e038432e8491092a1a3c3d287a90f56310c1dd83a907620edc064811b05de45ec525830d0b420ef408089d70f4e31141a885ff03f61e6c33186550de635f43c0890d0f82230447987550e3e161461b85550ab232a463e80e70c990bbe07080c902361e9c3d287ab188a0d442ff814712621ea4621879b0cce198c32e865500561ebc6168c9114961684186880f0de60bbc90191a7092a124434785350f0224343e088f30eaa1c7c2c28c370aaa156c2018da285df07ec3d387a50f5631142ff835116720bbc0db814707760ec403a8ba10506051c3d287ab03f61e9c62285ff06a200ac59c82ef036e01d45d084591922292c3d48c430b420c34436810b17ae203c37980c902361e6c1db83a90d1e484c3c08215121a1f0447987550e3e0bec115480f8f4e1e943d58c450bfe0d440158b391922292c3d48c430b420c34436810b17ae0edc1d882de85df1e943d5802b1922292c3d38c450bfe0d4459c87a918861684186886d02162f5c1db83b123f6203c3e088f30f4a1eac6488a4b0f52310c2d0830d05dd2d2669e8465192921b60fd886c96730384064811b0f561e9432e8655077a0ea459c47af81c2032408d87a50f56197432a83bd07521ebc59cc17503e22ce40bc924e8f5f1e943d487ab18861e9c62280c902360d442ff8663077a0edc5a440e18192046c3d387a50f5631141a885ff0f52310c33183bd076e2eec0ba80e100561ebc6168b499692304e2cc81fb061a0434436c16917ce06d23d7c0e117761eac3d28c13187e177403480c90cc619743d7853d0f561e9449891348f5f177408d87ab0f4a24c4331865d0caa0ef41db83a9000a451c0b7853d1672292c08f8121012e30dc17d85830e8a19c420d844507c503865dd87ab0f4a304c61f80690192046c0a389310cce0ef41dd83b707620ea4080917b13ae292c07091471672) (ReplayFast.packedGroup 6 0x1e6c2678b4b00a6092c52785a10b8a1d62395c0c90f361b8a267c22f23d10a963d287a7184601ac06487ab04b21a5435d8dcb1b221b7c67d408f821a17e488a408d805601ac3d387a50f52311c06483bd0cce198c32e83bb0c96192426b84cf13b6308c07e8051009e023c046806d1696293c5d38acd06160d3488a810d05490aa606487a70f4a0aa41558b4b00a2276a36fc06b0f4e1e94331865d0792149415245c580d61e9c3d287a9188e198c32e83b707620b942a285bf97b21be461842ef9b96357c16a8cfa854b1514618428791c6062646487e480ff0aac26b80ee80d71bcc3d387a50f52311c3d5879b077a19741d8806b00fe17ec14381c9159a0a94527830d0b421d6447a88f70fc223740c491ef0d0106260fd802b01921e9c3d2879b07760ec44ed80550556135c8fe824b031203ca152cb6b00d50a1e03587a70f4a0a1c5b58a4e850f01b4035802b0de61e9c3d287a9188e03243cd81fd061a16843ac88f511ee1f8414391f713b50a1e3d4806b0bf61eac028868080ff01ac01586f30f4e1e943d48c47126603243d5879b077a19741d88005002a004490081c9159a07ec1438c190d0e134c2ce8049008a293c4ed830d05561d6447a88f70fc2237407991fd00de1a3c03f8ba6850f1e9c3d283b10cba0ef400881c9159a07ec009802b0de61ea462380c90f360eec0258047149e276c18685a10556135c3ac88f511ee1f8446e80f323fa0626037868f050e2e9a035c6f30f4e1e943d48c470f360ef43338663076e0ec40b98a4f0bf60a9408d886103124804217806b05de005c16d42ef8f4a1e9c5278933077a198c32e83b110c60714566810d186214f40828577001e21640a741898f4e1e943d48c47077a0edc3318173149e168418686f30f361d6447d88c90ffe07f4152811b02ce17ec47a88f7118623cc48788911266199c32e83bb07620f246be83d905de0f5c61185bf0392040456689db031200cc0388bd9169645f41a745bf8192133c3d387a512661e6c1de865d0caa0ec40368863038a2b342fe864d08da10c42f08c410b7e17146a042ef8f4e1e9449985fb07b21e6c37983bd076e198c0b98a4f0f52311c152811b10c219741d88c3107ce043456681c50392021408182ee87b30f641ed86de854b17ec3d387a50f52311c37983bd076e198c0b98a4f061a1e6c2d0875911ea23dc46e87c7083247a439583fd184e032426492010f4e1e943cd83b707620b6c10a8ba7054a1b8a395c7a50f4e0ef41db866302e6293c3d4872a8f8f17ec3d387a5077a0edc3318173149e199c2178d7d0f8d1f263d487a50e911f1e33186550b061ea43d2872b81821bac3a440c18f4e1e941db83a9018115662f7915a88830c2c1868b4b00a6293a060c2fb0181086e0308b4481831f1c5f740978bfe48c453d878080d7086c060806b07861eac3d387a50cce19741de83bb0762072404b810308822e1c35d834f126203f408081e7001e1e94498801500861cac224c577029d11061778448869f1eac3d38559170d0bbe3d487a7076e0ec400783dd00360b6c38e40978cba199c10d83b1077a07241a787c907860bbc04b83b70752112417d86eb0ce21ea43d287490f4e1c541eb91b908821a2424a47c9877a0edc331816f076219740e487ab0f4e1e9433383bb170e1aec5e68cfb1a4232ac407872b0f82040463f815912951f061e1801508360f8a395cbcd1b7e33ec3d286630cba14f46c8851f157601d45ca434f8436030403587ab0f4e19541de83a9020e35f42248b870d762f346558d9108c236dc2ee819d0f9207d2177c21b05ce36041778d7d08922e1c5e687a70f560d3c224c6670cba124424c868b08910d3e35d921e85df0b9c6c083bd076e198c0b783b10cba072410d86f301921ea43d286550b0a0d3c3e3872b0d261f0456582ef157d1cae3d487a5174a2e5c177c72b05dd1f061738d810cc619542c286f304360ec432e83bd03920edc0b7834f0f8e07f4060817507861eac3d487a70f4a1e6c3e08a7d187604340938c2f1a4214f43fc86ba8f8f1e9c3d2921705de30f23e0c79b14650d3e06487a90f4e1e943cd8a1313d629345278a4912d20d3c2ff83010d26164c57e87808437030403586f307861ea43d387a50f36198c32e8655077a0eec1db83b1050609f434781c90436003c0818107104605bc56389eb149a293c2ff83510f0224343e088f30f8e025c6c083010b0a29244b485930ea91f1e3d283bd076e0f0c03580c107620eec13e86630436003c081816f0cba07244118ac713d607ec3d38a4f0bfe0d440ba82830d1e1bcc3cd878112261f1c40a81b7020e199c1d482fb13321bac015867102021aa44a58071170d208e060806b07860ec41dd827d0436003c08381030f521e9c1db83a91a22347456483b107760a0c331865505ce36042c2822b22fa2fa44119200958f055c1d883bb04fa0f0c03580c10436003c0818107158e19741de81c905061a3c37987a90f4e1e943cd86630caa05644cc80971b02049c2c28c3d187628cc55f499987620eec13e821b0f521e9c331865d076e0ea417d86eb0e2e1c548be85170a7a266463e922318dd2b1e3d487a7076e0ea46738cd919ee2b1c564c09705f61bac91185170e292b1e17382ed1b02340a430c1fd061a1684430816494fb17fc1a88781036a29ee4898a6d9192)))) (q (q (ReplayFast.packedGroup 6 0x2232482cb0717f602bc4d747b78f6e00023d8c7b1000123d62ee845691bf235c48248dd92121dd2448c8911b6a3502448c5cd0b9234f2430c65d0caa179408385de90031e9c3d288010ffe30243b38c0690b3173c21e48018f4e1e944008c04908321044308db09083216442048619b46155468b48598aa2156c68e40cd89360332420cdc90aa634a2411c775229a13da40cc10303ce055240ac8410eea2174484480f8ed21d9c89f480198661da461a47ff8eda1dac03547f996de29d403889868fef1d9c5ba47e58862173c3f247e796de1db45c147e5969235123f1cb710ed22e6a3eec99b138602dc4b947cb815e02c45704693983a306c3498b828f9307ec086830902d1024e0b48411012620023e3c7070ce11e6e27582bd01fd1cae1b287908dc713648d146df89c2180c33546958f461b8a2fbc205028207d22e2c4e901f916fe389860b0f1d072610181c88a0748ac3fb44cf802a483a220c5a50c6a136c33543db8d121b621dec3cb099a11ba1a7c64d245e079215ac1fb068605ec0da42a58b2a04840b2424b83fe01c42fe81b8838b07ec1a6806f037106363cf85f70df61e020c3c2cd05aa3e6a060c001221205fa046c30d0b4219343f18164810716a40b7406b854a0234041805f014a1e9c3d2893301920ef432e83b100d600ac07a800f13b6092c0ff82ab09ae03c456687dd038a06340c3818f123205d460a8b3d188220641b6861d03c501ae03583b707621e943d38663018219742a28c310f52311c15a87a50f4e0ef41db866302e6293c03580c10cba1514618808d12660ec46418cff021a05645668d2510c60712046c0c10022005c04642a58f4e1e948ec8acd0497030403587a70f4a198c32e83b707621514618824b02220a92125c7a70f4a01ac33180c10cba151461887a9188e0edc1d882b519fd030604180a50f4e1e9406487ab0f521e6c1de86670cc619741dd83b70762065c12580c100be019403381c7159a07ec1ed810113b60aac26b84410d1e47f447188c90fca03c403f807118460d3c0b98a4f006a043460c91ad18611106333865d07760ec4141849511b50f6e214867e869f020c12580c100be32340358cff0f4e1e9432e806507620ef40e38acd032e1ea462386670cc60eec1db810102e6318c4ed8a4f006600d4038806f169630646118ba7235a45f42df424b80d61e9c3d287a9188e0ef433386630cba0eec1db83b1002a006400d81c902020b940b98acd13b62f64527810b19fe318c37c803518620f6c60c40c18f4e1e94499800f049601ac3d387a50f52311c1de8663076e0ec42fd8cff085205cc52780c1069d092e3d387a5077a198c32e83b7076217ec2148173149e0304618810d159a11040e440c180d6198c32e853f0a0613f408287c90181065e3d587a9224102165f583d28107021404185fb08461064046c06b0f4e1e941de86630cba0edc1d882e502e617142a28bd9149e33fc0878c30810b020c3d387a50f521eac1de8667077602144ed80ff084619fa042c083010a108c042801301b6092c02c4085810601ac3d387a50f52311c331865d076e0ec4042806d002e023460c819719fe10642a2834f98620ad637c82a485531bbc87e41978f4e1e94036808d18320ef41db866302e6293c041806b0cba1104566810d186210642a2408d8f4a1e9c1de83b70cc605cc527806b0f52311c0648035032e320c36f8c62810b1e943d383bd076e198c0b98a4f041201ac32e83b103920214566810d021630c45ec8545011a01bc5d3821523d102361e487a70f4a1ea462380c9076e0ea462d8197006630645a583d7056a0d3a041c06b0f4e1e941de86670cc619741dd83b70762023407f89db010605cc0e48a4f159a021408582a585be2f62042cc8d18c603746594083811a1e9c3d28933077a19541d48083167a07d40f9808510c5024623d80630135020e3d387a501062b34036866707760ef404680ff13b61ea462380c90cc619541db8173149e021404883c9032e3064152803316960aa465980ad015e2ef461384c10d9a451489742a5811a1e943d3866707760ef407f89db01062b34048866301921ea4623806d076e05cc52783c9032e306404287ab18c60aa434041978b42135c15581ff006a03cc20987e7012721ac44140918f4a1e9c1de83b70cc605cc527806b0cce19742178545183230c401a810d18c5021603587a70f4a199c3318019002e10bc2e287cb1831020e3d387a5126602140498b3d0106024400740938f4e1e9449983bd0caa0ea40fa81f310c6024600c809301220a945d340858f4e1e942678c190cce0eec1de808d01fe276c002806b0f4e1e9449983bd0cc6197432a83b7076205cc0e28a4f10c6041c0c780350a7e160c6208c7d186213bc61e40838f4a1e9c33383bb077a023407f89db01921eac32a8063010602142608ba70d76308c6138695032d133e04686630cce10bc00c84410f4a1e9c1dd83bd01fe276c499865d0caa0edc1d883a902e6318c0e28a4f0066218c5a581f519b2465459e811f044a2fba220c06b0f4e1e9449983bd0cc619741db83b102e607145278061001e041c0d082df1862043c5ec42a980d61e9c3d283b707622b34086810b18622f641eb82e5042a028a046c7a70f4a1ea462385fb088217ec1548429011a1e943d3872b11be238447c87a9188e) (q (ReplayFast.packedGroup 6 0x48f62148d3ca4630f5428b8512a45f10ec44290ff07a945ce0119172a44f117c1ea522580422fbe3d9919911122fba911c2c51077443c3db40a390760f5204fc0a30006027a90fc4ad1b01486e87b820ea43317b41ea46878d8e1a1a90bc3150ec94856256841d0801484e17682c4a42308a433d86d49a0f126c6838400a41f209c8778254a4170954901c853058547f620d8402a3f7026c156836104fd47e666f83d4a3ef00943de51f58a6a0f9a8f9c83f23db21d488183d117df2fbc21c51e9a36e144a8ecc0250f71475e00c83e2a3a714d48dcc511236f00141f351ad848e08a25b5cb6b1465469e87f83d0a34b13cc450889d111243fc21c8bef079945868b084f6a34709a4759519999be0f428cac0210f6545f612382f1045545ee01087b6a2e7007c793516b880e0f7a1d9c43d22be13d21d2c3a507660a4c12182fb044d459688782c4a2bb0a4c8adc2430451451e00f8f0aa25f067410181bd0cd5446629084f29863172c6185109a2be10f287ec2ed19ed43b645184f2a1d7145c27a4dc98fae21da6dac8a50806126c2038db1a20e10e26d6c7bf04a5368e18683749b0310542004d4b8832100269ec015233524ce499828e9a63126c694c1cb01b134968c7891a9137226c45f4d218832100a68ec01923360f8c2d186090cd5345e2d387649a0f101c6214d03878219c267fc45f1886440421c4cf7859a0b0266fd0ff00013366132821299a30b9c65cc22f045532ce00f87bc995705640108ca5826a1fd43db4c95803e1ee2648c2ed191b1ee442a82c099071ef4447843898ff08b411481e918fb0c4417d4c738376026216bc2d704760882634c8bf10fe1042631c2cf0581316e14982390451311e460884c988b12241f34c4388be0f42620c0dd00f530fe28b82c70e3130f6173822c986f238461ac43d0a8e126c4524c338b961004201849b0a8e30c621e915f11c124662e58918985f126c444843c985b00843dc4c27a24a20aa612c7d5107d308e14c8228983f12f42004c1b85962ef260cc521059e488260bc2e7182b08b41158be9851208bc5f44c13977a084c1738827045a43bc604c28904a5301e2e588e10656228488f90ef05ce300612b8bfb851208b25f7c40717d7126c2004be98f6a094a5efc51f12012f6600f80dd0f661f4c03d4bd78f722f36415883f172d2f0e1668bbd85822eee88982129773117c5ce8438974f0cac4344ba590e2230c34f4b9d910a223c4128b9b8f7e2e5e1078b9584a62dd61178b6b851208a25a5c061003245925a4c32b168b0b0c12a82c7167309641114afd918e247a34cc7770db61a62566c28f10921eb2565c01b07cd2b2613484650d3d2b1e24d8438957f006c1114919a2c22382480c4f322560f5247fc2c10fe604d247bc3c310c523d6232843891df172c19588e9887a0b14473c857111d23862e584f691af440c21e48d18dc22f8c45f40938b3e024a466c1fb236d06c60fd81b0868b07ec1a2408d83fa023204bc1fb012d232e2f9923e811f166c04748c98bf2304a45dc79f23d9220603488f48f93166c3e442a583fa0a921dec5f5077921ae3d091f88eb31e843ac47578f421d5a0dbc1fb036d06d60fd81b4836707ec0d941b983f606e2075c1ff01d503b60ff80ec8eab1e843aa40f383fe03ca077c1ff01dd1b763d186dc82d307f40b4416583fa05920b1c1fd02c5059e0fe81668f031e7c3c046e18f461b82425c86b1095205e435881690bb23244404821919220823dec85d0f79215e42e88569017217440547ef90ba1fba3ebc85d0fad202645d88088fdb22ec3f647d591761f5244dc8e11135224e470889290932384424484391c2210a459c8f7116522ae47b88aa90fb23dc43e4675923219d245bc919116d231646b88e8900f235c40347eb91ae1faa461c8ef11a11f4e47787d290cb240443247cf92021f3a460c8ff11cd19d646686748c9b232c32648bf918a193245ec8c30c9922e6460864c90cf22fc326462b917a18aa432c8b90c550e7e433839e8f5b21941cf40018f5a00023dec7bd00011cae1e0911883bf07e40ef41e183f207820f1c1f903c507760fc81dc81e307fc07841e583f207922fbc6390bed1b8e31786e28b7f1e9c2df45c58f4e1caa1f2c2070b89024600c80908107081404143d980360f921a5c3c107b106361a5818c80ff07fc03f42b58be60ad255dc7a323f929f61e091a4949f16ac8d642dd862e0b72080c207020103ee10380fa81f3081c07c40ff840e03fa1f1c3c107c503f610380fc8387080c0e141c78406071a229c3c508a507d610081f483e308040f843e187820f821f3c3c107cd14461e385108a1f0f1c287450d878e1432526c7a321d50f7e1e083de88070f0c201440187861002289c3c70a2514561e38514889f0f142274457878a115a0b9c20502e505b6102816c82df08140b74451878a114222ac3c508a91d963d4876483df08040f741f3840207ca3ccc7a50f311e463d387908f1f1e9c3c7478d8f4e1e323c5c7a70f151e6e103879a899f0f04267482f91ee20ba434c2c510a609521bac39f0c9a0dd4434485f90be0e7a524c39f10d621a2519c2c51427095c429d16b10a527ae25e88a49337017c07a809c9333040c0f391d292d303d4068494ba40e2f0a499c8d9108f2464423490f85ce0b12486c74b05f24862446c77522ba) (ReplayFast.packedGroup 6 0x1ea43d5868101964514177822f032e01ac1a58d5104ca083c4138b9d21de03321a5c7a901960bbc333865d0bf6065c247806b0f4e117c5c3834b0d2745143d487ab077619fc065806b05de117c3bc87ff0cce19742fd8197091e2e1c3b384070f4e19541d8827f0d26177c37687150a2e4b1c1e788a510e2126c94147ff8f561ea433f84070d0208bc6b192dd17d91fde2e48c1c8cc70c342d087570d2a2f8c47c42ef85de451403585fb1b7e172432e86550bbe032c0cb8d910f561ea4340822f0f4e198c6af87f71056084416387ff1b9614ec28e8c2b0dee30a23ffc0cb032e48023fbc06b0bf61ea43d5867f0196065c6c885c9080e1e9c43a9103256a0f4c21e8dcb0a2e126c38a866d13ad0bbe2fd80cb032e36443d587a90cfe101c340822f0f4e45146af82ef058e0844415887507a6145c515924c85df032c0cb9201228a17ec6af80cb032e1eac3d4867f1b22101c340822f1b960bbc108882b10ea0f4c2928cfa85df17ec17747e78042472a3f2c43d09361ffc45247e3920643bc12a86970ee50ede008821a86971c8461041c78662095a065c0cb076e1eac3d4867f0d02199c32a880f0982126c03585fb0cba0eec1d89145129647bc13f83c10e56071c032800f069607241d883a9066a068c2dc843d110a223c41287bf04aa0cb48ef8d4d2382339a0e3c5fb0cce197424a806b0f4e19541d883a9067217940e388db0fce1f943f140cb8cce195440784c1246a3654430866d07620eec2fd914504fe00141db87a70f4a224440091c501962dc43fb8b769003198c32a8583121a2002448cd9510c200340028731020a22440658b70876f203c5c59207228a0edc4a5484182b228c2400c84110010ede2fd8c990cce19542609235053208b46ca8b8d05ce19b4002849b00d61ea43d283b707520bec3a4890d0a8e47146be84fd1a5a0f9c22c843918de222c177910f04ca4a925c6c861001a00143d487a510c604140a482f9112234b44008ba118221c8c6064b8b8cce195440784c10bf645144a5872b1931203e3d587a90d021e948a286d713ae0a2414c82250cda1d2c2fd880f17422e2c13286731b512e2e3398d54901f0ec41dd85fb04fe01ac63c87a70f4a2e344078b8a98f301ac60a8d55094232f25d0c5fb174101ae0358d9f240e31e401191451ab21eac3d48681045e17ec6db8265243530e643a83d280d717ec6db87ab0f521e9c3d292e904521b4c36b822f0cda19fc8a28197080e0ff46ac8d890e9209946dd8bed041e01ac41390ef04aa1c84396876918714ba62fd8db70f561ea43409145044a3564973c265182947be333866300a247bc395842e958b303c0bb8ac4a5cb0cb451952e38aee1452970c5cf066244fa349c7ab0f4e1a4a4cdc01113354b7e4128210a5bb17ec1328dcaa5b7172c27a52d9a31e22f296bc51d07a54b5688782c0a20b441421d490d8f521e94331865512192e866e682651acd1a462e68ba08193230c34e406b81921a4403552d380ce0362968c0690bba1152967cb0715e6049c4f94d458ece2c42696c5fb066235141328d2ca3b7018c23d84529a2309fc04c4c6f8872222c88782bf19ce34446558c6e9933476c132826919314b36009823d00b5474600991d0a2eb07ec1a6807522e948e60f086e50c991ffe2a384f6819b1ffc3d587a504a6033421e513da27a10e28e8c23d043d17ee8e884070bf547463d587a707760ec48e886890d6a1acc245914504f948a616a8210a3a3474422c87a90f561a049148225228a1e9c9668d5124723052966c7ab0f4e4b3491cc25924714b36914828904a64b2e1e892c9a1fe20da963c65d0caa13e42ef4dad9b5a10e2962c45907bd4b0e3448670a58343fc1e952bf865a450a8f3d1e707a14af63d587a509621b4295dc6b5045e09641074815902a095a95cc8df10794ade12c8252a56b449443a92b489e3147427852b58a3a0f4c92284f0a56705140f852b18f6a0952957d1f111714ab655d828700fd0226032819b01120342955c8d7107d4aa6173854724394a9e2e484f68fff1ffc12a52a5858a3532951c49b08694a862e49160a53f08f4114529d8d16018c2408452a5370cb443452298f561e9491452998d16114a94bc1ff117e22f43e287c301e20e640b452958cb219442d785a9233d4a4e30085e4a523006c1f1528f871207ca946c053063605ca945c4070d054a261588100a50f0a2461e5285847e490c1158221061e0e0c17d5283911210e2940c21f04420964163920aa4ff1f5c447527d8aaa13ca93dd0ef232949e622f83d50876145c2dc8512a4ef0b9c1155275a2820952939c23f045549c6144926f85ce28ca936c5170a1949ae59c825484370f1c10d51c5878e47120c0c7b7100e0602934c35b055a0efa933c0dd2491350600f8bee995332a465383be9a7f350469f83bea4af495c1295265a282094a931c51d0e014696232845f1d810f361e68871111210e424d91a511494986110821f058e0964160885304a5497e2d7816ea4bb0b1c110525b9e6210346f45259a31e1d6292bc259043d4956444843aa4a716e427a4b49907e21545a45251802e43c2927c4012497101c8cc43cd879a101c20191a58a8e4692924c26900f5491e2799245880e151c2015243847e08a2920c45907cd36b66d6888e921f243c116523f865628ca5f5c41917d5))) (q (ReplayFast.packedGroup 6 0x289c64492f3193a0ed410383af07720e9c10292ff18ae347402e8c97260a4be297fcc89142e4bec091883b194a326a8b2d0ff104a0f4c0878210994b042c15f4a27840e0814117803300ba315a50bd2f3193a001410382010406081449f89e313ea048c97f8c9b144e285c112805d140e315c0178dbf26020be46478ca50a8e100c6508553194e1bbc288851722ca21cc1e95301840a080c4f1820113ea36fc0918a2719364c042dc8005076a0e9c65782fb029e151c88f8ca70aee19cc6504dbf800a000c1008203064205dc0cd8c9282470014100820505ce05346478123197236fa091c201040a04a409189f49b7f0014102820105ce0534647930325e63274983823d0432315c6448159008228743e781111b7d4c1e002820504020b9c0a68c8f25e632741da83af07720e9c64b8c89260a27d4980812d146e0bac51a811121f14c16086810b0cb94c0e100820515a2047c50352ff8006081c10092fe85d7199432f82eaa603081410089f5000a000c101819d147205e464952ff851202b40688c86a5fb043427952fb840e080c102895b13c600cc53892f9a5ee0894102820313c6080452e8005029a2a5c08f8c8ea5ef080c1008a5d040e256c00192f6a5e7001400182070402080c10280150032322462b92f312b629744f181590066323c538814d044a4bde06892f915014bce00a801918ae4bdc11792f2a5ef005400c8c571912006c0028003076a081c10083af040a4bdc0ac810b191e053416d899f15d22d0c11280d117524be60568c86a5ef006400d92f6a5eb1f3c3d852f38032006c97992f525ef32241d383b9076a0ebc64b820505b6326c1658a1ca5eb32241da8207075e042c01982db133d4bce64483b5075e0814503810b05b62d0a8cbc4df232d0c5e18b830f045500c63f688750f72045c01883d2a5e3005c13c8222a5df173427b52ed80ca079c4cc81030336181c0e447058846100218cc68106320a1638282de85030a041d68284a5d7009c2508c828cdf0aac26b86948b1719bc38a871906be0c5c19d45878b1619442c352e9861a1d5296ec5cd09e94b362d585a308054b1e2f385e50c5e15bc452427584ee09c419d426f84de09d419d52bd89e64ad689583d2a54b017c14a80d1070a08b294cc0670966114a36bc8a5176e1b5a941c68d24df12dc229526985ea08b2926c55309e548d63f78876a437316c07c51df802608f48e8929f18b6088414b91df00d548260ac8112a40f08f4009924304424744900c22b07060c3c03551df8026477c8f7c3130455477e02a83e52599475e3028790a363086411451a9847e0c5411551978562031c07e515f8c760e1e1c38798a28b006c1f38455252216ac317860109b60cf2897c401114a35e63168d789b9b17241d94dcb8c2207226dfc86f07a51f5e3eb88d49017202c4474dbb802608f424b4db7853208b26d4c6090679125e10f835b0441124e24b865b0925367e20683d09b330c6c0a64d9582b201026b5c5c91ad5364631887989b1b15446184d898a224a4c28a4d7d849208a26bcc5a50dbd35ae21e915f09ed359e23b84170679358e17c8fe29abf0e140a5863903e9357631e863f0db1356624d8d5581b603526a8c52507a5353611f86849a5b34246328d1d840e0814009823d00a933ee1ea8ce7a25613d266fc335033532f635a86b706be183c3c74c998c7207ba63cc635067931be22f84389857017c07a80111336026c1b091b498531cfc90b4c258b4613e42c24c21820a15e43778510983b17fc8a98331036d04fe09f816e97cf0c1c37b8754976f18dc5db4bd581ae035431c814b070a01940f84bb7870e1d1c3cc4bb588f24a6203cc02d00f12e861b186b10f212e362da831f02e52e2e15e8100970f16942d9815096ef16d40b74ac58d8219c255bc16f02e6133c2a08545020a15e437786010a292a462bf88a494572f9c0b24a2584d24924612825293af122c8eb494b8dce1b5215bc0a101360adc07f490f8d121234486c6e70d6d236e12382f3045501ae0359268900301ac68e47b580d644ba36fc06b0dbd110603584408f5701ac8d4466b80d646c21dfc06b232d0cf6035866a867701ac1df42e386760e8419e42e185c60eac17047a999be0f4a3d2c82d041d17ee20383fa80d7200433687ab0f4a1b4c3d48681044a4514035832d0bf64b9c6a645fb80d617ec1968d7880d7200433687ab0f4a1b4c144806b257a17ec3da8da90ce6373412b86eb11b620f46e58d79221e44423dac8010cda1eac3d286d305121ea4340822f11b609943da825091b71eac3d4867f080e01ac400866d0f4a1b4c3408225228a0a244eb84b709364af465e8d55004e19cc12b8d6710721d3c43c854707f522465628b3290c32f54512810d1521203e0bc8aae900301ac3ffc3c50fef1a3433847a7865a49ba349cbb5176e1d9c5d7466790ea23aa32ed20907a519561348252877745ec3fa81308763147448043a9956e2c5c0bb8bf68697294c56e817b15ad0bbe05780ad1b590aa607a8056832f06dc066c07f0f8a204a065c289121d01ae03582ef0696117c06691450cce19742fd80cb032e123c3d3865507760ec413f8693170a09945d082a90bbe1fdc6ae434b819a0eec065914505de065c03585fb0cba19541d883a91b32354415485df1b1a35ac19a827f0b920cb41328b70819b) (q (ReplayFast.packedGroup 6 0x2dda688c3b9075e080c1038d109f2b100445284070a8e4af27c5cf8b1f2a147c83c4f8b8a3a14847c5514d84c6083a3aac5990dea1d52896c14b0c7207c229cc5910c3e193229bc5370a720cf26dfc47908a93646132825499c70be46db4c978806136c4524c4fa25a084a622c35b05b530e61b182ad04f92eee97785cd23012ea622a84d908ad0f8600a83e0874717dc2d48141074605ba5a1c26908ca4412574c3c723c52b46447843c822b001400191cc80f301e408a4a978c7e1e62540c3c5020e22042ee8a718cda145251dc019188928de23d8450946b14b48cd4a2d8a3e13d2515c5751149285e346845687b30f041ec4a07802243c24fac4f5229a1dca4f1cbb50c5e11524e0c4190d0526fe11f8682937b081c10183af0cd2197c1dc848f013e26e413f49bb800a026a4dcc2070406005c04d44f18a3a4ad427849b78ce635b24cfc6731a2925c62aa911e92b7147c67d493f840e0804069439387263682417c4b701ad1c5e10382010e2712cc0694449999a177465b43958ef2149416a87008727177469b4391876a0ebc1dc83a719521774649438f9a6e103463342eb887e034a127cbbb058508c6206802e84330b2c161420b84020814082844882bf1d6c38b4123836a0784915880c81c708041028061029e3412017c665040e0804101865f040a00149798123002e00bc4ad893f12e2038c086810b136e267c2a287110e261bcc4de89bf061a16841a885ff02be0bac4dd8179036e4964408415f840e08044b88205127e080c4ad814f137204846848d13260a08bc34240e3840e08040178205127e080c4ad81230022005c979800500060ed41d783b9074e317c6278ce919c6038c10582eb02be26dc66b85f90b3605341278391040e08044b88205127e080c4ad81f7074e0e3c4e0862903ca007c10c8a17061208c41a4816503171f0c0c54391903620748a987c303720e540b2438f8e8e3642127c38f072228ac0dc420b840e08044b8820312b606744dd817919b5057e1da8123075e0e9c1dc801719c6004462f802f25e633a41c9822f04520a241188207040225c4102893f023a057c00280e3189e080c4ad81f705d626dc2fc87b3142e43bc1a4820b037229b41cf836d049d192e314837b03c50e4e103820112e2081449f811d0725038e103820112e2081449f814f1372048466b402f824600440178c5f01c600cc01683af076a005c1dc83a719c64bcc10c8ce887270ebc1da83b9074e338c10cc207040600048cc882508b220bc10740e3840a080c4f1820113ea038c0ba8177145a06ce1d783a70671038e102820313c600bc97980050006080466d819d036617e407141b3840a08044fa8ce9146a0f4c17590ff029e28dc66b812b0001038e0918017076a0ebc32f820501c61bcc172878f143a1bec51d40e3805e081410189e30366204c3e288111156203491580e309da336c10089f5000a000c29486430c9608640f1839301dd08661008203033a177467885b9040a27d405380af226d038e0018005040608040178cdb033a195c32f85df005e081410189e325e6048c332865f0a7a28d42fc81b322a633cc6748519000600141008cdb03360c840ce85b913ea313c0088c5f03ee086405680e3102a18a445c42198402000c0178207196203ae25b80d2805f048c97980eb040a08044fa820313c6004400b80050006081c10c8a39033628b40bb8c671a5629c40178021014e281c6828cb718720532538ca17000204449604a39875e0e9c19a4a178002209410382032332084c22c882f84b2027a10ccc711a9e08644178321142e344c616802110aa00043e68041045e08ac1738d6905960afa50bc2050406278c1da8201075e053c1758a3502220b6c50e482f840a08044fa820313c6066c51681771a650866102820113ea080c4f1819d147205e469940eb8246004400b92f3000a000c10c80eb18e200b40ac8d13105e0b2c6b4482f840a08040a682e7191a35a2075c003000a048c00b8011043229c450b810b150208040918017076a0ebc07580a7152d03ae01982a7061203ac3f0882f04692a5e16d8ae895131d6c3424a17800600140918017002229c40198219076a080c1d78a1718d92a0610382030f7a00048cc8877104a11641e9809f021e09641094a71843208041018205260a459452e8a71150208940a68a97023e319401680009503080c1008a5d04320ed410383af01a22a040568cc1142f0b6c1658a888433081c1008203040a31ac0ac80331a12053410c8a5d14e208940688a1715010866102820118d60564684814d0066081c085821916862ba411280d11752285e0568cba84330ed41d782da82474bcc1da82070402080c1d783b9074e327450b812312e229745138ad11912042c9828ae90432325a62bc36b073d048e0918c88987308940684123800a285c091811d191e080c1038c5712b6326c1028201029a0b9c61c82c510aa21d49798c9d021a0f4a62bc005040a080450b8123023a323c0a68003040e029c0168c8718ae0344112805c987300141028201142e048c08e8c8f029a081c1018dbf12b64bdc513822514e1048e50b92f3193a0ed41038203075e0ee41d38c89024636fc4ad92fb144e315c00992ff0001048e6448a1725e63274103820325f2256c091810d1936329461c8854a5ff459464b52f9942e) (ReplayFast.packedGroup 6 0x2e0e6a28b6d01d20804101819f0cbe0ebc3c880e31a86195c1d38799170a2e0a6a2c6690cbe0f141e0848e970b081c3758b849707038c07482010406067c6a1820717062e166a38779166a26ca5c1c3b5075e19a432f83b9074e19c43468d3b091e172469f85350e2a4c042864b6d81d20804101819f01c6081c4d88b35865a34ba192c0e3064928161008203033e03a407183b9075e0a0c6a18c9304d20c9610389871322081c1d7865f0f221dac4cb40e381d20804101819f064a350c502845901c634ec5b68063166a324c633846b099e34ca5b6c4590d1a115259ac06300ce324c06e8cb681c711646a1820704060ebc1dc843108be4604699809f0032096413f809b00be0f8c65b80ad04a620e443c8d2f00be32dc05780a7015a101c0048019083234dc1fd854701c608fc0969260940b0804101819f01d2350c502825904ca09a46958c93002e2c4611f821e940b03a41008203033e0c9410386690cbe2c4459a8d3b092a0bbc5028cb6966b0804101819f01d22cd41924b3d806a2db259ac93f16692cde01687b8927f019c25b893e966b32dc05680a724c900be69986650cd20e3c217802e965b019c103820126292c4607482010406067c19283af07722c441418b8316de0ebc32f87910ed62e12588c20704060ebc1dc809f04fe26e402f8063196e0bbc69d49cb840e0ebc32f876b0f22272a581c5c91a7d062e184818a95f71d6c33f4ae38eb61a02502c05f127e126c98a8dac92fb08041028a0515f6049c596492992521dac3b48b349253351458443258402080c0cf80e91a860c943bc8d470cae0e9c4be89291612249c56f876715c62c42494c65704020e9c3b5876912522b8459a8ae38f321b2c4ec497d8402080c0cf80e91a860c943bc8d470cae081c1d38ae30ed61da4494897b166a2c6c3cc897d16312b8e1008203033e03a46a183250ef2351c32b8207074e2c24493896f0ece2c6c5888b030f3225f636489d8864b0804101819f01d2197c1d7879115c64c445998b0f0eda0d0c59e8b3712fa0c946974b3b9a7e172469d497d8402081c986897c966f08141008a0505fe0c3457d873d16752c6e14482070402126c9894ae381d20804101819f040e0ebc32f8791166e4c745998b0f12fa1db459e86c50d862c6c9898ae2a63b080432f83af0f2203a4101819f166e350c32b83a70ef2351c98f8b09124e1d9c98e8b10a63f195c10083a70ed61da44948b35263b1e6435e89d8966f2c2c597876b166d4c6e0868cda96370804361856116354c4e06b9312a633042c66d531780be24fa98ac28901a14c461018201262215845355313816232da988c201040629943b58a5aa61f080c100820513ba16542d08a63260229a2986c4d7055607dc8a8530b8d86298254dd1e1240a2a6a97cc4d709aa2c2c33b8afe83af0dec1bb824d0d8a2eba0e8cbfd0d8e2eba0d5c1d109ae0aac1ba839f035606bc0c4923b00fe07340b241d1855607420e7c2ab0b420c341a881cf03a3075c0ea81d1073e062491d92f8839f0d442ff84d70556168418683750c9a074c0e7920500fe06a4046530984022c24101837b06e6093439e8bda954f48ec0c4859f154d4c0632b83a70e761e6292cc73d04991dfe18482a700660e7c0c581890efd1cf632b83a70e7a1e6255ecbe30cdd2a9e01a84d5153705a43bfc1a901e51a4e2a984f6831700cc153818b02d1158632f83af0f2103a632b820104060e9c10286930f32496439e873b02a603a42b0832f25e61dfc0bb8abd153604b4686477f840208140a98af5164e049c6864561840208140a9865f075e1e445848c0f180a2f6c0968d1f0ef21d6c69140e98cae0e9c3cc871f0cbe0ebc3c8820103ee08142de85cd0b8e4bec97f880f0f3e03a40bc9301259e2c1c2ca88bd11661582074c79f040208140a9820703ee080c52d8959152a2a9c08f82ff06e616542b08d1f116a22bc3bf91e110be219c0748166a5f708041019308a4b31a4c32f83af0f220804101925925f64c260be817b0ed629aa97dc657074e1e6438f820704064c0c97d930102f2256426b84cb15561b0c55152fba5f64bfa983c207040225bc1558b0aa60708041018b0d02f22ab2407c2010406203a980c207040225bc26b84cb16161b0c58152ff8402080c10289e102f227ca97dc5c70b7a07dc96052f980fe06a40b252598cae0e9c34987990e3e197c1d7879106624962561cac302ee2cc297bc1770bfe2cca979c201040608144ff817713d14b063d0830d0b424b643ab5259840e08040fb8203040a2c244d88c0f155228c4606879f0bfe0c342d0875711f223ec5f1866f18161b0c5fe86270996231a349c65f075e1e44103820103ee080c102824d0f3a478c8e68b091362303c5548a310c5217fc92c82ab054e0a746058b470d2619e433d86c7181a2fc45fe85a1006a135405788bf252e1f140d480eca4b3080c554865f075e1e4460785ff06a20804584862906f60814518820713621e740fb9259149224848aa92c118161c84606867717e213542cf8374a58307dc52488e5040e19bc4d8525984022c2431482051462081c4d8879d03ee0c241868b47181a19e460584d70cfa1a545f888e30b3e231a8f1c20104061db43b48890a39b08041018767101f203c58751819a76324c2328d42a2cb04140029079849208ac02d86850626))))) (q (q (q (ReplayFast.packedGroup 6 0x6b410389b1040a28c41008b090146038c34781f70406073c26b8a1526122aec47188e517c606245248ab105fe2d1c509867d0e7a2fc4126859f0c5222fa106c1ad040e26c41028a3101c61ab43588c0b17ee01c42fe820d102606e410a810b179108561da83af05bd083610389b109ae0aac071868f17c61b820d6c0a3040e26c41028a3101c60e5c1a681ad06920d445b88bc9181e1ab46058215006608345a386f305b9085610389b109ae038c34780f30312238c370420d96e2038c3538bc9040e26c41028a31125e00cc0168b470f720854415820d0ce21c246b04adf8f0213449574ac38d5647322ddc2010406028c0718ac3115a05e44938a95049a186c3ce820712de17cc97f86f303ee1c343878b0515ce166c08683050b7522b60518ac325fe038c3798207040207dc101892512b2296c54a861d049a1e748e6870d0e1e2a9454385ed0b360c1408785bb8b9e173467885290d1616ec456918d1912478445c80e702d12b0e07180a30402080c0bd817d12462a543b6824c958308041018ac102ee2cba558c033061203cc0d68a48952b195c1d38799151f1a244ec4a1581462854606489181460804101889094f71fa40004a7982ee2a3a50ac20104062b0a509c0a30402080c5ed8af302f22a523ddc2cd0f7613ca502c201040a00140a749d580c611524d9c6e70cfd234614480d68247081c101899100e229e2051c1230146038c34488d113aa0804101819f040e1e4c697832d16121dd44d880ad120e2c6c65b910317fa12dc21e8d3a91a30804101819f166a2eba091c2010406067c4d980e30d12195c10383a7040a234409187991a5e0cb44b786710e821d0c0a989af134a04b468248d181460804101819f01c6195c1da8207075e0ee41d38a050f32284c4688cb701ae12dc5588d3b0dde2c0a468cc510d1e29ec39a8d2f065a08040fb8203040a2b7c50a8a7f0c3a02bc2f98bab0d862342509c2010406067c5098ab18402080c0cf80e314f726cc9614a13876a08041d783b9074e081437787410e8634fc69781530b920cb46828d3b259e2cb40568cb6940b038c4edc68913ab1b9c36949d38dde15d428a49cb8556135c8a789ce92cb1b9c0714905896e285a051c2010406067c697832d120a028c1008203033e34bc6a3828914260b0c1678cda920b0a241008203033e195c1da8207075e0ee41d382050f261e6436586cf053232dc697832d102a26cc33886ef0e821d0c69f88a502a6241469b85531a09028e09182010406067c071868f040a1bcc05189cb0cda34bc1968b09146230444b2837b0c52302c26b89cf0da62364144922b03c2047c51949cf85561b824b2c2031552038c347896516e21ab43578c0f17ee17fc1a88071139d25961018aa901c61a3c100819f12ca0d3403786ab181e17fc4e7c78114f606da4e5c0a313960804101819f1669272e07189b5925e4b0a4d9c3b5075e0ee41d383c5078e2cea468cbb117661684192c2ab09ae2342051c2010406067c0518d2e81d316846d140a38402080c0cf8123064a038c1da83af07720e9c19680a304aa20fc87789a31a7603a42e48d2b1a7e1ecc68e8c67185a008c68281431a6d267634585bb80c6120422a40e9865a095441e910f0432336a051c2010406067c196812301c61a3c1da83af040a0964151896508b226746498481091634ec69985bb19b603a41a681b71026210c136820905960b6c50d82c3021a028a074c2010406067c66d83b5075e2ac43b38aaf01d234ac16d82cb150d26761008203033e259419280e300de2ac44928767155e1a94338496584b2081c101809f192601cc2dfc06f15410c9607182010406067c1da8207075e0ee41d3866d0dd61bb46978d3f065a172469d832504b216fc04f86b908aa324c00182631a561c2411145bf874e0ebc1da83b91a7e1994101865f090211e46498d3300de14f466d851f15490c961008203033e0cb46a486650cae0814192845725360b9c1768d0502a612c42c0432584020814004886905ce0bb40a68d0482470804101819f12ca0c942df8d2f040e08041018205065a25bc49e8959136a267430e85f306f6042c1a48123023e21a22dfc3af0402080c0cf820712ca26cc10285bf1a5e0cb449e8959263626b24d1c3c50d1619c24b2c2010406067c10383af040a25944a489b113aa1da44e989a30b7e4c6c4e849a3840a081c4a4820312ca08040cf931913450c961008203033e0ed410383af064a34ac66d8d2f05b60cb4165899c864b0ebc32f82010406067c10389b30f1e09640748c93064a272c03a89310eda25624e5c9ab0eda2732192c2010406067c66d82071366038c1da83af07720e9c35283251a7611e469989c70e0e1bb46978d3f065a147c4d649c7878a19c2192c2010406067c1da83af07720e9c2e48ae91a7d03a607183af0cbe1e3c1008203033e0ed410383b9074e027c9788017090216fc38480991a7600242e485131a7d038e1018207075e197c0718a0501d209644ed809e81d32db44e38459075e0ee4192827f01d20804101819f1a8628144dc80631a76117c6998acb0016038c32b83b5040e197c1d384330b921e4469f89b30a6a1e646a38b850ef219c436489ce938f038c1038b831356272c4e34b83875e038c103865f13b71e445b68b83136726cc3b58767136926ce4d9876d13b5) (ReplayFast.packedGroup 6 0x81c4b7816301464bfc2d087a101c61a3c0fb81cf0dce07461928b0a839f028c2e380ee83131e3c407416381de028c071868f040e08040fb8203040a058c0bc85f302f625bc4f98b0d031219f433c8aff25f22c2c983859f0f462aec4718aa7118e0bfc30d92591425062607780a302c605e4100817b161a249c0718203159e062454a85bb239a09320c4c0a301de058c0bd8205040205e44f9820712de00cc1538b0d124e038c3478665076a080c3b292f9031203cc037807106962c0435886a90ce2203c39a892883130804103896f0cca4be410289f300660a9c32f87e103121f0c43e88e30f921b845828b0b0cee2bfc2cf891082c703bc05180e30d1e081c10181d1115a073c0ea92ff12b2058c0e984d709aa2aac33b8a9e83a7081c101895914de00cc15381d701e1058e103820312b229bc01982a70612080452d83b50d1e07dc1d781cd03a61b9c55587a31576272c47188e5247620d40b1823704120b441728a86841b15fc20141d7840e080c4ac8a6f00660a9c1008a5b0c3a19940fb865f040a1f840c4920510fa238c3708aab0cee017454f8c490b3e104c32683c90bda151455241d581de028c0718201040605f452881d50dce299a0eac201040a080c05180ef02fa2774103894d00660a9c18480e30d1e2aec47288350469073e05180ef03a2038c34781cf0cfa0754103820103ee080c97f895914b62aac54f861d0f460aac26b8abb0b3e00d4471818910ba231c07884130bde17b405391f883ab03bc05180e30d1e081c10081f7040608140be894d13ba299c52e87a30556135c55d859f006a238c5f1818910ba03c42088413004e1ef443b81d5117e17bc90c41d581de028c10082030c36185c126930114c507461008203260605f453441cf8406073c33c8aac839f03bc0518201040605f433c8a68838b07340ea922d02cd06be2d0830d0ff503be10180ef15520cc405141ad8e6a19c20d5c6c3049903be05181ab035a06bc19380ee835f081c10080a3035605dc4bd80e304061e8c3cf8ac116661aac3568b17013e01c462541ad840e080405181ab02ee25ec14e82ab15c22b0436282070402028c0d5817712f60aac56080e304060a8c1a586ad12522242077c201014606ac0bb92f304060ebc32f80ef0b2a166c2d08b27163e2854980824d23c61c343c740ef8402028c0d5817725e6080c07782ff061a0c1457a8a1515e21cf412691e3075e197c387878e81df081c10080a3035605dc4bd834325e6038c34781f704061eb48d0839f1086224c5f19153154e06b43bf80ef035e0dd497b85fd07521aac4e58ac0835f028c0d581770402081c4bd80e30d1e19043708ac1035e224449486c30d8a1f2c58c41af840e080405181ab02ee25ec1a192f301c61a3c10186ad0d560d2c58b806f04da0714982846e81df07dc0d58343234206b43d68be30f8a081c10080a302ee25ec071868f040603bc037807106960ea435789cf158106b61038201014606ac0bb897b0686038c10184d109ae0ea456086ab0d5e22441a5806f183906ae05180e3040e08040fb8203040a24bc5848a31136206b410a8399142a1e842d081cf152a09341bd81ab181606bc5fe86c7175e0a740568acc835f07dc05182011612081c4d8820514620e6450a87a10b4208540d6820301c6073c4978a95049a0dec0d58c0b0c520b7434784cb015e06bc1518b710d5a22442ff88c712261e020d7c7ad06ea1f140d780ee839f08145188399142a1e8410389b104022c2405181f7075e197c0e88c0b039e1a9a0e8c2011612028c10181d7073228543d0821505ba06b410389b101c61a3c0fb8203041a29240e8891516e201bc656809f0d562244384c5ff0f0108361028a31073228542d087a105ba06b410389b104022c2405180e30d1e07dc10182a3053a2dc45d7820d0d5e1b144488bf7049a17fc3c084d10c524aba1ccc21505ba06b410389b1040a28c405180e30d1e07dc984839918aa272c60586790cee2d1c02e803319010e660519309042a0b740d68207136208145188201161224bc071868f03ee080c54a824d0f3a259460582ab03562924323859b122a300c3c0870d181d085616e81ad040e26c41028a3104022c2405180e30d1e07dc101839b05fe0c341828a13142a2f2439e824d0c52085438787111122300c2ff859b021a1e0404b891300de01c44638b710752135c3578c0a842b0814518830d142a0c245a38399075e197c33c8c0b0f1e085444842dd875e197c37982dd0d4f1e3c60742dd8e12285437a8c030dee2f241028a31061a1a9c10389b105ba2dc403782a30de606b405180e30d1e19941da83af0cbe0b942a2820907ae09b45f88aa710891c2610389b105ba2dc4151821518161e7c0d682051462028c0fb93090cf219dc5a38bf106122a9c1cf46a7840e26c416e8b7105460854605806f040a28c41018bf7013e1a9c50a86790cee289c5a346a7840e26c426882dd16e201bc15186f30cca0ed41d7865f0dee1bd45e48c0305ca151410483c911290b76379820713620ed41d7820d1122074415382ab168e302c33c8a150dee26a45e441d1841a224410389b104022c24071821518161abc5fb84d100e20b743e280ef015a02bc0e842dd840e26c4071820d1122085460586af17ee01c41028a31076a0ebc40991dd05be2f2210ac5ff0f3e)) (q (ReplayFast.packedGroup 6 0x173489347fb9dfa14947ad47e1905647023e5c4b10e091ed628e851f1e011eb63de88a725b91e062dc87168eff12c43b3c4530eab44bc22b473d89623e52390c0290aa643b238bc45908a91c4e08c91c1034e0964050470f88b2492a17ec8a309e903a60fe80e883ff1e7417e41af83fa06ba0c5c1ff03151c2e1be82fa8d6316bc55b46ad8bfa45d2353c0610f69024e0fe80928d4707f49604539898e14e230dd21b1a3a477a309c4151acd17fe8a28452811b1e84046409786a2025a11bc4d9046d085637682148be311e44f142a980220aa22acc4c50ab1058e2d081628bd31a2c6df45e7884e28d22e3c0670e25171608292e28b7b018c51b45bb8d12252a09fc313027d11be3168c2487530f1c4404399870a44b21cbc0670e2d0dc61c68a968687347490343418b4e30a2192c4eb17150c1e18f8b7685ff183c5d042e58b664a3216ec6130b890b4618d816e84db1b9c340424d85b2087211bc4db07c5085629a851103af00148cd41d58bd2193c2f341d3852608b20e8c2f90459073e2ce8756838b18143c741ab802e09e410f4189853e1a5206bc0d70cca195c1d7865f074e1e6437586ef0e821d0c39a878f0a7e06ac0e281cf0bfe06220e7c65f0cca14fc10081cf163e185c58e41cf8402081437a8dc319fa170408689fe838b0804102815314062cac57c8b311646049c2778d1a8357197c332853f040208140a9897d164a346c691852119ad06263d08657074e028c3cc83af076a1bac19b820105be197c37786650a7e05d43a187410e3e035c10381f7040a06240e881ab12f627fc26585a125b207120c4c3510f42081c10081f7040a1b0c3678189039e24dc4fe89ef13da27c415584d70b260c1c1b8837483a3080410289f915d6042c37b8cfc839f0d443d08207040207dc2d081c511e623ec8a988c7036a135c085896c8357195c1d38799075e0ed437582df0cbe1bbc332853f0e821c7c0d580d6838b0c342d0875517ce2bb20d5c201040a07144fe89ef13f60c1c08881aa838b081c10081f725820c34265896d12ee25e408581ab89de22ea0c4c201040a054c5908a0116522bdc37a81271a45035e32b8207040207dc10183a7040a29944a689dd261e035c2b08a6b0be206243cf8a610996186432691e1035629a43cc871f258106ae9878201040a080c4ee8207129a1cf49808a5914c60bfc0938167006600d4528867d14b90626100820314ca248c3618a670d9219c43d182010406035c2b08a6b0be24c3c10289dd040e253432b81f7074e1e6437587410e86298c52c81530c2e049c69187790649058e186875681af08041018207129a035c26b84cb2616299a06bc2010406248c0e28a6b0be21e7c347930f040e253432b81f7074e035c3618a67064a185c53187990402080c49180ef8d12038e3a0867081af08041018923038a29ac2f8879f0d1e4c3c103894d03ee298430c81ab040608045308689040a2774103894d1246195c0fb83a70d8a295406b829d016231343388799038a2a543a1873514d6334c3be877b14b229a41b880e88147080410180e3014603bc0b18189039e09320e2c3af0cbe07120e7c201040605ec0be8923075e197c97d81c5952a1e3a0d5c32514cd0626077876d02c7058c3d080ef0146038c3478207040207dc10192ff0b420c340c486f3035605e42f9896f124e2a54126861b038a00d426a81d503a2231c1cb82a312261e041a586ad101d071607782010406028c0718189035605e44938a95049a186c103896f0be61bcc0b192ff0b421e840fb81cf09a2231c47d81c4839f03bc05181ab02f2080410180e30312249c54a824d0c36081c4b785f302c64bfc18685a10f421a3c58081cf03a21abc351834b069a01bc88a810b15ce023c338870b16090746100820712de07dc585930709ae074a0e7c20115fe081c4b785a10f4200cc0e88ace8357028c07785bd01de028c100820314b6081c4ac92ff01c606244928a95049a0dec30e86f302c60c342d087a103ee06ac0e788fb11fa231c52484d109ae2a8455586af0d560d020e7c5a1038b1c8497441ab8406081c4ac80a301de4bfc0d58035153e00cc53782ab0cf62aaa0d5c2010406028c0718189124a2a5412680ef14b6187410389590de6058c97f830d0b421e8434781f70356073c55581c5072e0a8c53a86af0d5a2a8456f880e838b080c0fb92ff040e25641008a5b0c3a073c55581c509a22b0c55041cf8556135c0e241ab814616f4077418981de028c1d7865f035617c40c441ab840e080c07780a3039e05e44ac81ab155618740b192ff0b421e84071868f03ee0c920d5c207040603bc05181cf02f2256430e816325fe0c342d087a101c608040fb8237035629bc0eb864d118e4814489826d14ea0a8c10a8aa10d56203c1a0876706ea09341bb86c514fd09b611b82030d1e0ed41d786ad101e21ac4d48a86842b081c1018959054601cc07980350cf62a7a0ebc0ef0146073c0bc8203040e256410084cb15461b0c0eb41ab81c6028c0778179046e081c10189590c3a058c97f830d0b421e8410081f7042a13442658aa115461aac4078767035508de10185f10bde203c3558aa0842b00cc15381c5838a193490280f083af09341d7865f0f1e47320e8c201040e25bc0fb867b03a1075601a84d503a72a6c32641cf81de08041018a5b0be6) (q (ReplayFast.packedGroup 6 0x4c961e4868f1a214c8e0129198a64347dc98848499092204a5eac9eb097a0a646db8c2317aa0144200531f830a4c7609682c4a637201c0c251a792da30cc4428407234d29fe5ef83d510ee1fbc42b8a7ea6330b9c91f5315839a460a4f1c9e31c651d561cb8754a6271ef4988c8a710ee2bc2987c51f15e94c360048875224a4c2e1ea878109e94c260ba8108913700244f582991b6e12f41cc80d88947226c2514d11800a0024258877f08a6197c3348d1109314c1e1328bd7804a2f5a2b5c4210ad6100a94cc26b17b11d5694c84b30ea930ae32c8661091e30aa982cd5d03e14c0e83581051fc5228e4519180a603148427a4ad189422fdc56852ff9fea040c81852fb9fe2040c81651e3a3c6041c0828fd2a28b14748a252f99f3e04147b452f795ca0b547cc52f3a1ea0b547ce52e9a15a041c81852e3a5c6041c0828fd0a5c740940818fea955b0b3c556499b88b2266a7f2cfe50206407a96fcfe90206408a96dc8e107e610f296ccc171835334666882be9a630a2469852d586562f1c429c85322214b3e84381051fd14b06843810720454abe1968256a51b4a3408381051fb14a368288103202138ae7568e2b13363c7a93bcfbd020a3db2938cfbd020e3dfa7b3cf67020a3e427b8cfc5020a3dc292cc1071f2149567e281071f05481e9038107020a3f724b2d12512c9477e28f87209ecb494c8ef81051ec9494e0ba810723bd14a64558528a48f3dfc0818f6ca46b147496d522d8492308a90dc26900f9486613482549b93372403e5207a032040c82c51fb84c643d28f1cff7020640ca8efcf6f02063e028eec63d03e147564128c50a39b0b5485d51b584c647028d0c51f0a3a3e8a8c6c2f91829460628e924ca2eb40d40818ff8a29f147c8a2c929223b44743de512d8fd2213288ec3f907e24af2780c51f0a3a3f2a749d1f90f7a1164453925308a936fe166832b1b47098c1274d99a2260b0a6b3c2cb1d252e565ca914c924f14744934d3f8a3e24a205cc7d9017134ee1448d7c99cf0614404885499b300a45564cd390aa0b0a63ec2e71b6d31e61668c55804e1ee44b24713a3f21edc41584590fd61c4a628c2cb04212aee3bb8aba968f008c5a34c4f907e2154065c0cb04ad2f361328bcc989b20fc12a4c4785962b92617c28903a130a61658964984b009c3dc4c1d85aa43d2608c2cb19b1300e2a98029239d2ff6195911110a636425fbc0270f792fc64518a2c97cf3da40818f7897b709945e3c32b04a92f061248b3297670cac5d8c249175708ac938822897533d9c0818f7697433dcc0818f8497170be49734b85865a09525c1c2f304592dde7c181031ee12db62a991d49557008c5554b478052384234bc51d0d2d25ee28e897a9677015c02a8407045e2fb259ac553239d2cce17c822a96630b3c08b4b2f801210fc0c980d2965b215c4844b2b984e48a253dc15900420b542928a7b022d2ca62068d50964b00a42a989129647103428e87ba9643103428f87bb8f760f4a154c0f5000a0aa217ec5cb05f90b461fd87bd10f50aa615482d100b12c7607a8005001247ec4cd4b1b85aa149408b923507a92c6629291f8819303244384b17804600a470c4b0d845e308a389c00500120b543894b0b8a3a147c7dc4b058a421c82581c5a30a79027604c809d0c2246d2580c48d06792bfe317929295f330bc4524af7a3da20aa343c705049208a411583410d0d2bd643a912515e3491c1e94aef8aee100a575c45f17dd2b9e22b84530c5a180c2f1405b800a108c02d4ae584ca43d2570c203040e02622a1c22f0a85199e42a9110872b199c1ca4adf80521ee2567c5cb22c52b0e926840d25692b063bc87729577084c55bc69f1186209a558d11d09e52ab641d82c2955710348cc4aa985ee2a9e14b822c95470cac550c265153f3054173886888ff0e2c3a5447588ea11fa53cc22d18fa08a23fdc24904551ed63da87fa94af0df41bf417d953e05f452b817b15e105f60be8a78953f2a1c5e4817915cd2a6e19582c2952f115c5d48c78952b0bc46cc822a86ff0dfc1164a7f8582049c08b4a6f8c9e19442a24a6b8cb619842a24a69848a08aa50ccbc115ca048450c4a67978e2b9c0908a1a94bb18cc0f74a5b94aa2bbc08f8a2294b30c4c0b74a55825a049c4f7436181360d8404e4a51856203fa4d4c9a91e020b2c79d468787fa1a1a51bc5650842100a1aac355013d28d643b83d494630fc43dc4a278ce63d5a50ac6731e79284e1088a03a5aa20a2500c6050f1527f60cd85e493f70b2c44049f184f609cc19d49ed8f261d2a4f1c16b02b228824e7c877139720b442b895893530b3416a8ef492fb0b344ac497b99ce0f4a4bbcc470e0125b62e5843a92cb20ac42a895992b208423ddc8732246493234bc2cd09e61eec44e882521fe084c34b83d4924f21d4892892692b308bc93b82c09297092402d4929914e21dc493c4f307de0f4a492c40d07a5248e210856d08052456300860908a9244e3de88a711c1055e03184a908ea114a020c1570081211642288a492230b341088825109a444247ec423080523962e5910c9177223c21d4543a5be21322a0c5430cb21502456c8c5105122562e4922708be49544384881865a2202448c83b222122061328c4f1b2121ae173874c908b1b3c3a8447f88fe0cf2421c5e3014520d6166880f865e) (ReplayFast.packedGroup 6 0x4dce1049372a70b0094387538385120942573c3c90d1e02741048ae6a7030b3444044358b9210d29bbd37926ed4dfe2e6937d865e4dee01281cd26361eda9bccaa3013910d622f912b093610d4442888b21fe448c1e8924509ed44ae20088a5080e151c89553779fde4dda55dc2c715754dde04e868d248e4dd69838efb254712f461193630cf610027f7d34d01393e2e7c381031ee922a63fa8136813b3e2c04e873d1f1622a49514f2fa0563cbc08191f71fdd4dce1e4868f15cf1a3468848a9813a3e2c57388a8a4c30b9c4f6509180124c0a454c73d11510c66900823f075e0c6411048a9a122046c0068005240208fc1d383b504560bec258868d11522292848d243047e08ac173828917ce00149304f8ba1223e2a9b8cdf9020637ea9b7c0250aaa473a94fc5551562484a8d3c337014508f668e823c8a13147c2844f8b813a3e2c94f8f8f234e2ea294fc09d0a3e4ca47c5809d25be41a4652832b22c31efc065c85701953e2e04e83c926de4dc422f8f89079a172494f916105ce0bb47c58f970a8e08b43758844a6e33e3c9b7c09d0a3e4ca4990d35d097a4c8479453698dd61c62573c68d02ea13b400484b115cd4d9e8aa81e50dca24829aec51f1f294c0e258868d15cd4b3e0de82b68e331d6c38c52a388624da2573cae711494a7e2e4832d058a447c42a854722064a8c452486b8dd61d6c3a44509859e29fa04ec09d0a1221ac580c005253d21ae435809d26cd21ae04e800510d6142404e800516024a7e67992009603142404e8f67160238dc92cc705084609241148db58d8e1a0a575d2592049202e2e7843a8a130274004850910164d9c258877f047e229468d81490455202e284868f07922bac0028009101521ae435908695d702740ba8109000a2bac435845f253e0cbc2e7843b245e222c403910f030604441614aeb82ea027428492cf1b6a2bac44d81491e5608ac00f92c1849238da94fcd732401142604e850921224746004877f0e1e0e5c0128ccc8e1f0024258868d08021c3c22950918d1e3bce002800907922a4a6ddc7b910aa46425eacc2d189d21ae6d992008a13046c04e9367210e117c5f78a9100422f5471b42ad884641e204ec0c1013908f66dd929f047a47441158221055a0e0c18b833a813b027408280050a123d9c66b92008a130274083868f000a00241e48a931f1e117c5f7802511363bca04ec09d01830034284409d800a041c34780090792030404e8a932039027600280c10d1e00241e4809d10172a4c971409d800a1a3c00483c915260414060880b020e1a3c1e492c12122117c176832d17de21a4012802104b209a47898e1f013a3a82405c00d0dde15d43388403114a04c636686c90e9219f411440c18d1e001400483c9018204c4549930282630304347800500120f24549810720d2117c5f7889b004a3c92060c68f000a00241e48a930182041408392cf08be47cc5f7889b1e0e173c197880b0166095a060c68f000a00241e48a9310d6041c19581312426215443a91031a0e226c0608f28826304c4845486b801a0014377857526ba19c420188a511fa21ac36487490ebe19f43ad936d84424dae24b82de90d715d437783e91c6a0084195886aa403490c11f82212402087a92bd243047e0a2492b5361830a04a4162406b862e01aa549c23f26c104c60828107026121ae54987b72112443c3ad886b058904c622f8bef02624d740108e3b084645929b4c00919c21dfc7c753678012356c3bf4d958042365270cce29020638629b2cf1d02063c429b1c4bd05321b5c6db53618442087c24b822b04520c5c1568283070626f41374d079a0e31ba9aac46b07a92a467f580251e55054e0a981d126aa2a4431e928e8eff1a343bf45098fee142499f4db588be36d29aec45f26b94d7e3bb82c70e354d760ba8db50afe15d40845091a122041c8154131821204c47f7535b9ed604147da5009a012040c0829048a0133f5c0839008a6b30b3c8415357905a1efc5cb53559522054c06781d08e2714943895353904a30429a8c32b0b96301c2a388a5093623bc943913e94d30bc4534473d8a3e1cf2106c32b0195054e17c857f02a60832895c4f722560f420a9c22b05ca054a652c51f262104c62ba8db48183073401287b70fea1ee442a883f0656095c0608289045a0b9c6528130a69f01c45464a93859e14948fc87b70f7a119c3f5910f118a21dc08b82c10dfe0f4c0ad815d02b20bb43ab8a9308212c060108aea890b1214580534da68a2f32389c7b90e254d260ac934922f54d2e1328252985731bc8809226963b098c23091ed105620fc5ca441f905a215c4be42a9845e2eaa0e0c159022d02760028009163a03d4615809d01320aa40e0841f091d4d263f58116a68f0cac8eac2cb05862eac426822f23a94d1622f91eca68711641e853418f7230a299fc4b1114915ee2bd84bb8976229299ec89b1eb14c3e2038c32a54b0a2436a480b8876202c0c24a9f84b22a7a673cce7058943ee9878c289c5711647154b1d801203d458e92a501a2477487d533b8376028299cc259181130de2e58c36a66f172c3de8c37914e223c61b53358b964cce8848a2ca66312e445253138a3a4c4a5cbc265172d4cbe28f9312a643147c990532d81920f52995c0090ea94ca622f83cca34f117c8d3532781ea026a343c68711f9)))) (q (q (ReplayFast.packedGroup 6 0x4a2a575cc2d1cd52ac66168e66855b016c18c88ed18520f3404e9347240e38647df8c9526c9016e002805b05590c6618c811b079a15ac0029285055a423a18ccab1079a027457581750212016c1e6800d2586226c18c8f2b1c6e3cbe64a916095d700146de920121192ac61e6809d240e4dcc9714a9f89021ae2476c8ed153e2ac4195921310aa1ee40128c2d02ea0f3404e933d0f7200945d58fbf049237c2558ca9f079a15ac0ba91610f72009444d8f5c91db23b41e68cf3013a495454f80090efe1a247df92711fda3bf2476cab1153e0f344768aeb0656484c42a8bab185a4b02778cc2d10a92c0608d928495630f342b58fc8953f0f344768f6700122a7c93b8cf30efd2a7e04e8f711eca1a24195916123da11643738a9f0d6d23b61e68b008e7b215c8c8470f8aaa147455890fc879b23b42b583cd02361c3c08481750a3e1cf42aa938e8e7b027487d90951f7e3cbc652470f879a15ac04e8ef11f2a1c3c2aa82ed013a1cf47df912b1df64dc61968d06a2571554176921c9fdb00945eb8bef04b21164486470f813a3f347df8f03004a1c3c89f8fc29f7f1b9c9b14ef18d121a347e682ed0aaa1cf690e8fbe80b7092402d88fc879b3bc439e8ef111da15ac1e6851f25d10f3687d92df013a43ec7f686890a3e4d7465284b90f7e0f3422c86e70d6e0964604822d070e276a7f6cfed0206409a778cef12123002434684b1142e114c2dc845922553bc604e90911de205d444d935106562eac77d916104921ee400f8e029de3491c37393631de20cb489f8bab003e09249b853938a3a107c988539188b2096435b50919f7e4d445bb4ef3895e2292476c8ed023615ac94248ed9de623b47799091013a00243bf8d1f0206350a848c175212123b6006868b11d94e3e27988a710ae0cb4909413d8042056409a405b827a016a942c00525094c862f080a2a3a3001492b48ed863219c23b3c2cb139515ae476876723a215ac39e8766a11f38dc548c32d17a91d9e9c78ef3264215ac476811b001a2a3c9618767065a4e348478a9115594e3e2b5809d1de64c84846938d8596150e1968bab0a860b0a3f9c7f305814c869c68ef30ad623b487d9320a71b10d42b547678d121d9a935c51f0b920cb4516912711420b1c877926a9de74dcc7795379a48608fc3608ae2a6e700349618319800a1b9c18c5309990248022b5c8ed02364c242b55357839a0612615c5cf013a1ee43d98bef120e2014615532b88c22fba981c85726c124463dc91608ad715ac1968bab045e4c0c7e38b0112222baa98fc00524014c0e2b5809d24aa003454752e9a2c2449496e43b38a3a0eca8b0c855107e083280dc32f20231734780496da20e25b2780c021232a1edc8e78805221e4c7a2b5d01111da15ac7808f95a6564582780c00d0ce21bac08d800520360ecc28e82ad1c110ece1d98f948ecf12f44f586e70e821b422b5c56b11da046c084800d202219c437580212606027400487bd262214747808cfd25d21d9a981c8ed0042404400686710dd644fc3de8fc10a3a4c428b0c00922c14ba625384af067a11f42eb8454a2c31c3c3bf8025196144fe2e48c358f7a30d280dce03084623f4124868504561d6c1a04c35a39e223c61a5011a02223b4344811b013a00141568e06a02b11841319104a0231a248084af980422be2808c8ed0d1a008404e8fbf0b922be68e791950a8e2be2578c51d15e125962e4832d227d239e473885891db4ba44b29161013a003400490190d12276480d82cd11da05d4197911110aa213442888251206084c12c90152606404280ac5cf23da1dcc22c8ae78eee1ae2476c9651eca259404e9019001a458434489d9203614941668671139621dc47683d507a61c0422c84070eee100c35c874504b230524b2d2e912ca05d40068ae70ce21bac8b08009106a4c0c80a5333915e158a41ac51d106940569a8901492cb003457386710dd625948b0530f865a449a4b2c96521f62e84931c51d059a4c344e5885511d6229c16192630ed613d24b2d0fb248e2e842e4851d059a259427a4ae7a5d24584987868d013a1a24573530f8d12027487d8b76a56b4c3c95a497b8b9a25ea997c01f265d4c1e2e49332a56b147495a9234a2c34ba4984916090870e9c32f83af066e210a974c10302a54586002916125c6346c9005161a5d232941969160a5d3335c002920117514a36167880e98571dcc230809703052b9e9a89012886b147c9ae83b38b92126c1d9409d95ce0272060c8751799027661580c102ea10d404e889b251a329460890ad020a3fd49838f34a51b4d5c04e526d85f20422688c32f1a0f484c012883a982321dc4478d06818330440608d109fdf49b41e94c11982213b404e8c2b269a4ba2688c09d26e630466088c2b1fde42b2501ca0318a130ae21a89fb013930466088435194a4d7424d8d11097a147c61591e3a3ee3cd2608d379251a478c21a809d18224d144155379886a147c688932925fd344604e90fb086b4de404e82090d1e0f249a68d1108694de604e934d0d1a10d29bbc5cd06624bbc992c12b030910d67ce9379086a3fbc9389377013a0824992538b896622929c4cfc9020a3dd29bac025039a22a645487b6974f09945d34435a6f210d2778ceef02063bc221ad389086a02745739374a71302749a68ae7248d4e1e21087610cfd) (q (ReplayFast.packedGroup 6 0xfb612c86b884bf19cc85f423d8ce641c2092c7b91799025e877910f1689016e092823d04be016c04b914f04a340bc0818ff2847b0cb411e812504be025c0028d3f08121efc42b82c3058a0b1c16582e707da4b7c111825917f609421f6c68d07d908f61f6812504be147c04b805b065a1a3411e85c90a12449c16583f88a13001493544099a7e4c1c1fb87bc87db0fb48a7825e87f340840818fe687db025c12f8125065a0fb402d800507f2040c69b920120410fe60028fe71a2a48021f6c51f00b60b2c161912710aa1724986823da00e040c823412584be147c390823d024a097c28f805b0d12429c44a868d214508f612f851f0e42049412f851f00b608f41f6889508121a341fc442d8442088c11d826e852b0bdc14a822c88131a3483e43ed80b600141f6868d24d60fe60028d9b24010fb602d8689210108f612f851f012e0b2c53f832d0586449c42a884d10a217043f68875104a240c08b811907a6084c3b788a2824b04948ef825e824b049411e805b20ce016c6b6931e824b08f412f91df0412147c02d800d024a42ac2aa8bdf09e6116444e88a7104a43fc46091f707a63ccc2038c23156208bc853812f84ca083a092c05b0412003427683c913b219c4854854105c204bc16a851f00b6236c09283ec825f0b5402d91fb0e263b0a092c11b004204bc0928e3f177e2884124873902de10b434243ed85aa147c02d83ed17a200843a287fb1c7d0fb628f90ec847b046c12f851f001a00142848b21249a227445390ff10ae0f4c203867307da0cb416182cb0ce208f4375928520f238ea11ec3f9047a4c221fcd0791c710fb628f924d113a43fc1e98409114e215c46087e9113e154c16783f90e021bfc16181170ed61da43bd86a3023e0fb443245098236097c28f809700b60cb44808509253e4a14842450989da0f2400689d90a821c7c28f805b000a142416783f905ce1c3a480c51f00b60b2c53f82c3224e215442685c90b821fb443a930d104a045c08c83d31b3a084c451c15d099a1ab2387c22b047e046c17088db0492278a284cb9d21050fe628f82cf18321424631854f10aa21343f688751182046408b83d30dfe17f426686a284bf097c04b870f17ce0cb400686731f160fe45d089d9151e4de43468b771752240492343f997ce001449383f910aa2ea4161823f24b91c3e12f855311461c3c344868d1f4225ec7ce476f8f3a1e7c3b7497b88be4a82480c26512f5228e12f870f0052003433986711f4a1bac4518fa28e1f097c20fc32d05910fe6493866685932b7c627425f80b6001400483c905923e3412f86890d1a2a4a12fc05b012e3e6c19682c91f1a1c3c1fc800d0012107c7db86710dd63ee428e877913ea16e42e485c11f66285c22a84b708b224041ea887110ee230c481885723ee1a7c3b782c3058a331c1a3825f03fd1c3e58083f8883f016c16493731f190b2602d80971f360cb4164870f1f6e099420f897b8b92117c882470f812e1a24164441f8d1a3eca164c05b1f360cb41fc841f1f6e09941648fbb24262134428882521de083c5ba8250883f016c7cd832d07f2003400482c91f761c3c1768555242625c47dc921d10aa21342dc8fb310ea209422a92c30dce11641e884070cfe1a0c38192ba87f33df40818f6a8593016c00689d91f72147420f9263114e13d42e48fb2812f0b2461585cd1866025c19885cd001a3e241fc8005114243bc92b40978b9a30cc19885cd001a025c1fcc4f525de46842a88fa513b20fbc1fc91990f661a243f18fa0812f0cc42e688a1114e201487789030f7a060c525877307e20994131879f12f6025a615c2c918564582619c51f145a44744534c2ba24a1ee445ac3f925dd22c634589d89137173460142c980b6226c1648f9a90930a642dd42c980b60cc444d8005059233b49008f8c8a37449440493770f71146642481b8859317342a18bab15464584164822f101244943dc8183030a13d497793770c46146c28c83cd0ac622d4458881723e206e40c6914d0ee6237c41443cd8e661cb41e682c498171bac3ad871497af1bac575d10f11be2bac1614b9d9b564802575d35f0ee525c617689709137173451688a100b6227487f851f000a00241ea85cd11352ac696186e70d0619fc35b86b3045e1d4c12c87770e06083c37e908293630cbc894496d8dce1aca476c68d13b1226e22c90ef100a0cc44fa9129030609543f18777034e09640508edb0d121ae202dc4ed00b502ae15d80fe80b70274156805b156202ac373936311364d7465284b123c5226e7ce93851de9016e15680ab11364d7465284bd0f7a47dc010805b1bd1226e44d86890dce4d8c77a80250f722fbc41f845923a21adc7c4825917ad226e04e8fa126ba329425e91f71e7110d614481c681570ab4055935d194a12c425e84351e6a1ef400f805b1c8102ae4768689055a02745f3817515d63e248488f9d0b9630cc95a840712da116423082e303aa0cc444d92150dce457421186b7181603fc12c87a313622e7461592ad01562162575d37311db0ab404e88ed156300246bb877f215d23b604e8fa108624d7424d90af1f423fe40819335206915ae3738682879b2cb43ba43198b7244a2156c319055a23b402d8c2911da21d416583cd0ad6027455886890dce2bac1768c1b0582096442686b7104a116462883d1045e) (ReplayFast.packedGroup 6 0x1abe9558252806300c44154457812a0ee41d7827d08ae1aa6030827e88af081c101809b000a27f213fc6570cbe179427f409583660ee41d7827f04fa122c04a8207040a115c63880558492015222bc4570366096422c83af077209fc13e848b1a26361c01087bd0f72223c41f901a88af195c1d7865f07720e9c13f827d012a120422b844310c60414199932088af199432b8201040a0f0c00683c7029a053c17c8580888702548bb4391a38214948f283d4842f0bec3fd41b38792096422c820104060ebc334865f074e021c2488745042e10fc22180a317d2028c19083b5040e08041d783b9074e016c0d98103020e346c63d8ca900422f643dc8ccd107e4e0c06841b38366028a10bc745075e0ee404382830d52197c33483c90922096422c82070402085c004805b08ae034c1c885b90cae197c2f181050d5e317465b8cb5137b49ec52546af8d062f646338c6526fa31b2341cc9b191e4df4649439182ea041c224839117b231ea10bc3af0772021c14186a90cbe19a41e484910cae080410183a7042e35140018457138e1bb419a89bc842f420c1dc83af010e09f410b87450cbe19a41e48491078a0a0c35786a90cca0ed433886830d0210bc3b287371149420e32f86690792021c2488d45878a0ebc1d3800f17c2111c8d34be9833a0cca4dec19b0bc51d1604383b9075e347413e4057840e081402b44ff9472028a142c4ff0ce1021e5f4808704f202541e489bd1a8a36cc68e86650cd208fc3388285085e4cfc007822b02921d149424285847e088433883b5075e0a146a6450b8a1619c26d9c3af074e11145f6c33501452fa6043809517d211641d783b904fe120435486af17d92fa61e4825908b2195c334865f0862123c24882790d521abc04a80871b662fa46a990791976130425092a51b5941e6103820120f12fa66d9820704022cec5f49079853203425f4c6690792199421784310cae130436a8be90d05406e21d8255202316e419080a293fb195c1008203075e197c1d39011066a27f2808c6650cae08041d78669074e028c35383329b670f0c0c8800f00b6142c1568d728a170ebc1d3850a97db09646ab8b3b1aae0ebc1d38bed07860644007805b1b66142e083850b234d2fb663b83c90cca19a42178d9b081a2fb411786829677081c1028b3a8fcb449488187e490b7216c3ab4fed8c1214fa7e0c461245d3e563f481c09f173d3c0b74f718b62485a7b3c78d23ae30cc3c84f4f8b5216bc2884f4d85760402793c331065a4072780c5a30c160cf276fc06100c6179271dc38502a207ba71cc6250f3a0aac8c54e198e9a1e626d4c3e30a7935de6bb90470b9a435a6bbc5c90b9e41225f0c3c517c112961f584a4857b13ac15e4cc78276003a306c60d0a7d30ce2998b9698574c748e74c198a424a325fdc29724d1286652d8a18915b48a445686fe97bf1804318833c978f2f1c5e8c5cd0b9e431a5e3d03f0b9240f25dfcbbf204a17248114bbf8b9e17348434b018036088248ac91516012ece301843f0bc92ea630185e4974345bc09b45858b0e16142d28400973b03448ee80d49097212c49042bd857a03f25cbc6ed0a250ace1c182b306752dde3609242968b15b40b9814c965b1b9c35b86b306c6182c3c74b218dda14d42884b018b462a5a558c6010b4618b419e4a7f94fe466a549c461087529fe1f38d790a2527d628e92bc8f2f466c1f185a31b511d2e3cb874a93db11ec1f141ff8c4207fa216c01708590226002808893c713240c445f18d1617c2070c01501c125ee37691d282af1a340ab49278b720692480c51f1ef9228e1e190f09137101c9a14037806e01ea432c067053212dc98280d88f970e5c033877e8d4719cc845442186560b0c42890ef178d063644d818c883b139c2d2842e831b2194451818d023613b420e85c7203610822e3c70511fa108c12486350d0a169c2c2441d831a046c451805b09da0f243e5841d26fe2402210d3511cc91076351938b0e1e019c259868b0802107421085850c9e18b431c84510b8e022c24c4901a03637da451c865031a0cac45190db0b963c045d98e5c91470634195805b11461ee442a82c505ce1fec8088e5c91470f1401280211e9e39741a18249140e42141158edf1f760b9c1318c1a913f126c2dd48658aaa0bb4348477180c61dfa38cc229045615061449318831b06349a8818d0b96150438c87708a83172c28e923505fa2284453880510ae15023b8c32f1e02396c124822b05ce1a44162885510124c943dc47198ee2145c1978718906b001c900477b84c621a23b7c8a710ee4c2a390c405142d063619785cd031a1c843b787718eb61bac19785cd25ba203c45088a7058e240c42b815f058a1ddc17389ed0ee11dbe28b87188e434ba433ac51f0a3a3f020c6c18d0a370f14476418d8d1a06342588191080222943a28741045619ec368418d865e173438f818d068608fc611851b0a3a3c0472d451b901e1c847a682cf1df1063619785cd0ede1474841851b105620fc42a89070cea0b0c3b9890b172e06323b7c32f25ba1c844538857058a0b9c6db8f27106a3d323aad3610f791c8619785cd26291c66375871918160b1c3bb82c30e272cb43b9470f878a48da351c0670ea91506197936082bf1bac0af45098aa24af2204d14f1f390fb63bb83ec87f3229c43b851d2615))) (q (ReplayFast.packedGroup 6 0x15146898525128a017c1038203040a288422b8561013e005c00884591a123194019920c805b01541038203134232d40168c8f0122006402f822301360254570402d80aa268465a802d0a2e077468d8cd7148613cc05185b90a022a2c6828a8d10052a2e1008203157113ce02a8cd7134232d40ee84f31a35290602a8203150e0cbc68649d1820e177450249a180aa335c4d0805513a234324f7d1b504c6483a4e8ca1b12771ee442a91bc8447006410182070122115c111402d80aa077468d8cd7005a34344f782cf196a286c4e8923d18ca2ab45458a41040e080c102893b021a2552556c055040e080c04885dd191e44146824a8b80aa345465a8657040619a41028d190982128450f810d1515286e02a8207040a007c0138c6501c234524f7c02d00aa077468d8cd70402080c1028d0d059e13cc556810d13de2cdc50d4aad84062a1c546c0551a1a20ec1958d0489e7015468682cf06420b0c4268825155a006c00c8d09236a323a016c05503ba346c66b8205128a13cc65a8a43144234345468321058621543dc8aad005a00546324a8d84022bb41018a8d00aa2f1459bc1771a0a041c55cc06503352ab61d783a7238a0cca521c05519ae26861678d0c89e7015466b8945040e081427989a101c23194520c0dd191e00640a349d180aa028c1908aad1a1913ce02a8207040602442798c8e8a071774034819c89e7015466b894501ba140a0eec05519ae1bcc332865f09da148429f81dd128a13cc28143d9880e0f624d0c0551a2a029432b82030cd2081468c84c10942290455c810b179d13ce2908055040e080c06e8c8f012200642798d0512c3115c8c94945840e080c10289a112c2042c4a241dd80aa077468648ad914e008c3de44f382ea13b402a8657040e197c1028d190bc2172c17e89d1005a290a0eec0550cbe1bcc33284ed0a7e335c2908207040208141678aed1342288488e84f31a12077445680330a0748f463244f380aa335c290865f0de61994276853f040a0b3c510911d040e26841008aed16020f6433e81dd17a5077e048845683bb168418682cf0a42077c45388570f7a318c161802d06d2059c28181dc83bf168418684f309ea185c2dc81df0146207419087c30586059c59b885499bf0b545764bad80aa34cc662937b1a252d3e1658d5a807f4bd401f4b0780b635ca541c2070406004404d4a058402080c848405580aa13fa02bc0150852015a4e2cd37137733b40d48ca0935f1edc403912892c7081c1008bad160e02b44d7483992c6263c03a89c48fbb081c100820312a61f7441c8b4f00de2a0a41cc0ad01622c4a1c9c5b9087610f424d895280ab08041028393020620e402a814e90730e4c08189c704171774878405580aa082c2bc88391ad926c61008203075e0e9c0308cde8463199433483e9046115861038203010f2b84043809a87270e4c32b865f0bc508c62178230889b11648cc439380aa082c6b68105040208140a785791071015622690ed0416158468e8d53020a0814100814d05ce13b41038203075e0e9c19a832d014601541c98ba710d2369c12c82631942120404f40558ac232dc00180548ac31134876820b020a0804102814d029e158428284fe8ac30b9c2b0483b80ca26ea2b0c3c7040e08049618da70ac220ec6648c23053208fc0688d5300ca2e9c69b483b98ea007c41d82c505820c8416380a309f233b4631871b1b55113627f90ed089a000c50285051aca32da224c5b90892321c4d88cb09acb0f1c3fb444d89fe43b408283c70cae08041d7865f074e081402a814f029a15e428282e7001e3b7c19a844d22de2c446b2516f8cae0ebc32f92ed0e1e1792226c457089a19c202ac207040a0152501c2cb1405420e23c83e287bb0f742894d2b865e34aa6b2d16f0f7221541609083059619cc6b2516f8046009c62e512b99d20b2c6a7511d8402080c5468aed02f205dc8935105840e080c06e81a912a943b687690f19086080410183af074e271c19a8069033543b608188438cae210a6a2c039022d26064c08cb6950b1194641498188ae000c5884953840e08045428d4512a601d44b580b71301254e10382010406254c05b894c9a8b08041018073015e01c45294a85931a01c4542498d840e080c4c6807512bd115e22b90d71a8a32da86bc6ef138d115e22b827f20f3019483c509180ca0672842c6731909420e3398d009aff154c2ad8dc699ab31dc0ac8cf0936f4b0c141445788ae32da41cc6731afd115e22b92431072420c4db8d9b210a34624dbc839051226dc841800904b20804102825319aa332465a820b029a053c9548ccc99ab20fc84180090006115c66a822504420ed41d782df1a8a1bb44e34cd584120804102814d192a34b241cc457076a0e9c41c82fb24e520e6144800908ae347412c8201040a053c2a386731b72321466a84a1003e094c6d6883908b221e41fd8407081a4a446cb49b7a10634346bf89b7210b082c4e35083876a0e9c08d82fb24e6115a80dc459220935160058657075e197c1dc92c305063b7c27f4cb784fe26ec4e34be98b72473a542c20104062a140568a60938f195c1d7865f074e0cd42ef80a2897b081c10084bd01a526ee1008203075e0e9c0838cde8e8b081c101800913751aa604a83b9075e09f410382030e8a1aa404d474587720ebc13e800313f9) (q (ReplayFast.packedGroup 6 0xcb413cc52502470b3c5e240eb875e0e9c19a83b50772048c87889c70e8a077c0758ca900b63272075c65f0cca14f40048207040203ac016827904b20e4c02d82ad1b420cb456f8c4c872700b4662832d004a49d213cc0a30b7200b413c8cc51b160cb401289710f6e2f5c6cb4279814616e4016805b199a00948fb832d0f6e24243b9827915d61ddc6de866d0d71077e5838d6882470ebc1d38335014616e401686570402080c32f812303be066c03c883b1dbe24fc0ff8d691ae20e4c66041ff88ae07fa1c9c46123ee22ea0ffc20704060cb40ff8cc5199611845b785bf135507fe196802d014616e432b81f70cd200943dc87b3107e2154483888904aa095c8c8921305861dd412e8267051207fc1c987dd12c636e42ba84c0927f00b46438c9b004a20be19688038f72313a354d2872321077e1d783a7066a09fc0ef8337005a081c101832d0d52324c6998063013e0bbc12c8c67185a3132354c0a3040e080c3718259013e1aa412b82891006215461e9190900716e40168207040220249ab882f190d1aa601680a30b721aa2371c02d014616e452586a9907e20f4404910f0dc50cde13f802d040e080c6b48c9b1a5e018c04f82ef04b226f463641df84fe048c1d783a7066a028c2dc802d03be34bc198937b19820e5c6b68029135e33920efc02d04fe1bb405185b9075e0cb40ef8d33066e1ddc7b387730d16241c0c88adf1a6d0cde03686ed078e0ebc1dc89b704f2350c34586b883bf0cb413f80a30b7200b419b86a9091e077c3b9868b15cd1b8e9b087b88d530964525883f19d215864049128866f09fc19683370d162ba2285c773091f241c484880926061ee219bc0a30b7200b49bd806d075e0ee41418279199e0e5c6d38029135e33e213cc46b04d22dba0efc02d040208146c7826910d22b5c08f8a0a8247002465b80a78dda3592043c207040626b40388aa4805b01540438459024600343a28c8f005a344c230805b08d6346468d8d1f0d16142a016c055005a348c0438459024600148fa8d1b07ce145c1d783a7014e13d42dc8bec814f0154043845902461d146478009040e080445088a721de1ef450d8cb5066e03441cb828909e6029a091c055005a348c13c81df010e1164103820308ae027c647812304c634245658535138d048e02a802d1a46021c22c827903be115c68c82070406027c64786570cbe123c00183e70a6a346c2ef85c90245123e0ef8cb684f301540ef8d19010e116410382031a26118422f8c8f1a3e027c13c86a8866f01540168d23078234640438459040e080c22b809f191e119468f89c704471bb496141df844601540ef8c8f010e11640168d23076a0ebc1d38d0d091e14d40188cd71596341419b8d0905b606a41658a408a07145c8b5448f80f2210a111c055005a348c11186ed21e1088e02a81df191e021c689846b1346347a0efc08708b20154103820300da018c04d89b91506027c0488d0918ca09641118cd71a2a0e5c65a801f21ea0b2c686408780aa021c68c868d00aa077c6898055005a348c57490f100b6346a018c1070061077e2818055091e32d40168d2303be323c0438d19078a081c10289d91a4e098c5ec85608a070154684801b0a060964588450380aa00b469180871a320f144ec8d27091e32d410382050a06158663280e1133d140e02a81df17b2323a279c26304a5123e02a8087127e3462177c01109e62a0a0efc055010e346410182070122344c031806d03be00441118c651a2a0e5c65a801f0962493a043c3af074e2fb4218827f00aa115c32b82070402080c32f82050b72177c21d8107110a223c3e887bf1472066c54580031dbe32d4647808704c6094c620807b18ca0bbc0588b3b15b22b6c68980e10dc5021e04387bc841717948d341df80aa081c101856115c2077c68940a780aa34540118d2c812b006c22b821e810f015400f8d2c805b1bcc1d7802d076a0b7a03cc201040601a4105819c806308041018502805b1bcc02a802d012a01e465a8031191e021c10480a701ba34b2053c0550cca197c66b85451289021e02a8d0900aa00c46478087012a00b437986650406197c66b854505aa4d3c4a24031805a021c053845900aa025468982070406018c04f8cd703ba2a0c12c8d0918ca0b5401891c0814f116402a8d13040e080c68c846108be323c68f809f0e8a4bc4354408780aa01e465a8095005a344c3798665040219a432f808719ae15144a28a0507aa123c248887725e2342416a8aed014e1ef2043c09500aa00b468986f30cca197c1028cd70a8a251450283d5036621dc4168087191e018c57081dd0022342463282d5245200cc510408780aa335c04a86f30cca197c0168545128a01e465a820101ba1ef40538cdf1a5901e604a8055005a1bcc33286690cbe021c0368cd70a8a200c502849100f227444d04a05840608145e58ab5021628f24d0c803005a015468980951a36016c67d85b9140901e602a802d1a260254043880307aa21dc3f788710fa6335c682911703522c6416a80791a59200e02a802d1a26021c22c846108d6346468f80670d1649ba04ac055005a344c2928cd6810f01540168d13040e080c647805f19ae077468482d5012a0e5c68a8223010d13ce0d98ae0844701546478d13002208c463241dd802e158204ac0550de600b466b86650cbe) (ReplayFast.packedGroup 6 0x4c034802f0402080c01b819d087e100420385bf072e00bc1008203002601a40ce843f0e0a10dc22680d2806f16fc009803101a60ab40ef4013806e004c2df802f075e0e9c1998401087e028a01bc5bf005e004c1cb80d308b2101c21184372331004e2df83c5005e034c0d98459005a015433286570cd2197c009849900da018c1778ae103ba001402e8029046247e462f85170a3e149463d80371901017600280d30b7e0f140178459005a0154332865719da31d46a980210efa47e428b851f1b4200de3768b970a2211144ec8588802700b41c785bf005e034c0d9848100ba00dc468821f043a004c1638c7519da26ec0ac917b0fd6044a468c23f006f017401b8d52842f20ac8a64037871e01744b0802d0b7e00bc24088d101a6328422c8263042e31d4010919523321f4c01b421780aa0ed41d3821691a332840178459229a098c41587d5137601f202ec02d040e081401487bd10ee23444a08407049201724a0c0d3268600ba468c5bf0d160f1446889d91282034a468c945005a00a406987b910aa2584468840d190a320463590fd18d925862df868b078a258a4a2c5bf0d160f144a2896112c719c4377884292c319a4332842f076a1d946a6494581a616fc1e289d9128323442069084871f034c017802d1a6e00a422c8207040a0e3c124924b00b90e3e0698d37071e2346016802901a61134017477d81a600bc22c802d02b208c458d8daa8b7f09fc32f8669005e1244030896113f9123e2e4895a886f16fc01640d381a60bae2dc84fe81a700b42478c9d01a6331402f802f05d6115c570801118e2008498b849b1b0e116421b42eb89fe034c662848f193a017c017820704020baa069c77d01a6362c0188d33014a2eb41978d688efb00b4012802f08b244346c3448f81a6362c2478d830cbe19a4017806d092200c469983970ef9123e32f8669005e01b4248802d00521ee441f80d31b1600c4699802f040e08041d783a71ad20ccc19680a3175a10fc46881c681a7197c334802f01a601b4248848f198a034c32f8669005e01b42488941005a009427680a3064225c44b58d688efb1df466245e184c62f62247c02d072e300c6c140d38cca195c1008669193a25142f0896308ae123c00280d30d4e34ca247c02d040e080c8c98ae11a66017c24740d3993a00b42f08963039a331402f89451b0e00bc22c8207040200440698c710936008421bd10b086d178632f802f128a361c64e84ed08b2195c10082030bc201846b4896103360c8422b843b15c2222c00b910f22560b0a4b0c207040600144b0496389da25c24a2cc9d128a13b44b1897184060804532820513fe199432f8ce90a7a043458f49639ad200b44b18cc5004a2514051832112d71ee442a8c2a92c72514051832109da00b402a86650cae080410283971b06160c2a98a47164e047c88f8d68928b00bc21f8945262e33124a2c02f128310fc0168025239e151c2a988a51b0524fe45d893500e224de03a8938926b081c10182051176277c03989348efb1d140d48ce88e8b00b401287b7100e1df21fcc74507f122ee101820513ca081c1028a0d00de25023bec1cd02fe40440914745840e0804101874514be01bc4b94745840e0804101807500e62532371cb191b851a0e2dc8a928b7f00840128c5c8a77173c9bd450b80ce4a0a283c9f7126e01c44ee448f839a33121fcc2070402080c56c8a5300e225aa1c9c0b722850cde103820313862e040378ab285d3098c907914c84f3080c10289df00e228320ffcda1006234da0c0c2070402081405b80b1126d048e01281cd030104763de83f881d716e489b408785ce488a017c665076a0ebc32f83a7066a03ac04382df0a8a048c01781ff04060814196811d1a8e33f40d48aa513c2043c543411d865a047413c8cda83ff080c6c98d3319d20b3c19681a9150d00be091827f010e03ac1038203005e364c64e8d3300c6027c4dc825925aa353a017c12304fe03ac332865f0a8a0ebc1da82df010e0e9c19a82e903fe019c1cb802f072632b2017c2070406027c177809b04b20cdc01742e9840e080c66d8c89013e0cb412c86e283ff09fc1d783b505be00b41d38335014616e4103820303fe018c04f81dd05de09641748c2d18ce0cde19686e285d320ac41f82e91496351a174c2cf0a4a47046958bc483ff01543418c86824703ac332865f0a8a0ebc1da82df010e048c87883a7066a028c32b82010406066c03c883b1dbe07fc6448cad0726327208ec02d014616e4102850b0dc6123c9bd879f0efa09743ba82e910121ee40c18185023a01d451742e9805a07dc41f885504ae46441bc82e91599021e6b480eb1af6048c1d78665076a197c16f854519ca1494502808700f226c46b884611935021e07586650cbe15141d783b505be33946b48d7b0a4a28141d383351a5e0cdc1988086824703ac1d783a7066a028c1da80050e8a048c08385070a020b7c29d85bf1af6326c6978ce50a4a0cc40438bf28b7f00b41008205065a16fc5338cfd19b60b343718b3919c116fe05185b9005a0804102832d14ce0b3c1658d47195a35848948809169114ee1d783b502460b7c1d383350146141c0168201040a35a46c98ce9065a0b3c5334123875e0e9c19a8665076a197c29d81df05be16fc6c98d8b19d20cb429081228b7f016c6e18cf30727)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0588181129a056c0ac815d0be60dd462980e118910156009865f006e19a4089803100d2125403281ff08b20f04100820319e232c43de87b9111e20fc21d84390b72126c0cf86890642095c3388289016e035c36c4031996e00b413c8029022600c402a8321014616e4196807280af0f044ec405584f2015451c8113006200b413c80290f66201402e8037040e080410182050146066c2dc8b2f00f201cc2248c7b00ae037449e405580aa195c1f48665022600c42c1802d00520ed410083af074e081468e82db09fe0cd42dc8a6700f201cc5a78cf280bb09e405e8ca7005a154c014805c817b044c0188ca3006e116441d81ff0f7a223c175843a80f32cd40164075845e00ea039c02d1ae6154c2374037802601e413f8037190e01cc10584cf18b901ce66481ff005a33342a984ff0b7206ca01bc27f00f200dc05e80731942312c0ff8113005a195c1038201040619a410280310982328c64484a103321ee43de85b9107e223c0cf84390642450c12a80ad1286257c03a815d069a133446540bd84fe00dc6508c4b00f207fc0898175005a195c103820103ee080c3348205021e00c422b84c1194632242508b1315b606644ba8a610f660a8c1a685ef0fb606dc05e89f914da0a340ad839e821f00dc039cca704fe3284016855300f207fc02ecbe909fd00de13f807903fe044c00980550cca195c103820104060ebc1dc805d00d200c427f85830b7200dc0398259050609f45da849b021e076408f8b1514c601c44bc411f805a154c093811e83b3081c1008203040a141a087c0132522101c103820500ea0764087894683b300b42a9812d023f4a6c6b9410f840608144f38071147d01d6016812105a101ce009802d07f20cdc06e80730242133c18c405d805a01543328657040e07dc101866908ae13041fc810f0fba076c0ec80af05fe047c19b85890e3e435c02e8075131625444c284c50bfa1cfc3a3899512621e842d08afd0f2901d638f833707f200b417f811f040e07dc101807512ba269c1a682250e7e1d1c4bf89c9139a0c2415087a1231101d638f83b5040e07dc10183af00ea255c112873f0e8e253c4b3893105b60c2415087a10f2a2554490834714910cde01683f905fe0484103820310710bfe1038205117624dc49a427f87d209e617580368417044c0168207040a00c422b8cb102b224fa0ffc013005a081c102802907b101ce45d807304f1043e1018337131a01cc0388a7680f3044c41d850b138d015e0898107005a33cc0ac8c7a806f015c03c820b0f7a35b4453801300f2082c67681ff006e0b1c1658d5308ae2afa01bc07900ae082c0878ced0a8e09fc01b8da10a4236ac01685551b5e1bac1da8201075e08146468a5500ba0b6a01bcced0226004c0168055076a08041d783a7040a041c2888b210dde36ac16f82fb006d043e03c8057041633b43db87eb021e151c0898013166213d46d58da1020e2c8213fc07900ae082c67687b70fd6043c0098517166213d46d585351b4107fe03c820b022605d40ff84f50a2e01e402b820b005a044c0ba81ff0aaa36bc087801307820ed410083af040a33b42908dab04fe32340968a5513fe0b6c4ec8445159509fe03c820b005a044c0ba81ff0aaa36bc2908dab0dd6004c28b82c705961c6c6a98abf05fe2b2a087c07900ae082c0898175005a049c6b6827f03fe1ef464688a709ea043c676427f80f2015c105802d1ada049c0098d9b0f7a1ee467688a7111e21540ac8c6318ea36ac00a915900260f9c8fa851709ea36820ccd10b0331082e00985471a41066621e8ca280af044c0098207040a015c070820b086d01e603c8057022605d413f8079239e07fa03cc27f00f2004c1038397040a038421b8113006211ba03cc0130406081c0488397040a038421b8113006200b48e78079063233346538cf301ba05644a48199065a24f2237d1cf1ae50f66012843701c233221c9c85524250e3e3de888f072610f218cd1cf18f509fe0168657040e080c334827f0632366c2608cc9004a1ef4447843b08b2115c04f8ca112a60a2495f8d6c8633115c1028013040e038421b8113138e041c01686570cbe0c646658cd5071e0f6465180191dbe2b821ecc2050026081c0708c77005a335402a80dd128e24e43d8857508de098c3e78d5707b200f21c7c1130cca195c1038201040619a410286a713d22524508806f19450c661028013040e038421b87bd111e10f424d8d4b002509fe83c81128417019425e41b3a39e3332089c657075e197c1d3820b04fe06cc009802d040e080c1d783a70122044c6a48daf195e00a43d988051a020ce405183310631044e0098203040e024402a83a70ce61a34432838e80af004c02b811287bb128421c438f84fe34dc4e28745199109fe009827f066712c46a542ef851200848a14231a41200b20efc4790d161aca0eec00507b906ce00983c110861bbc338868d04fd044e0168029004231d2069c5751a41017600983c10ce21a344c04037859e2862017c5172499004e00985bf1b6600ba009c05d00aa195c2df80130062199401b858302ea034c01683b50406197c1d3820500b6077c0ff8cf30a7a044c17d8d7f1b8e0bb454c8a29021a2f92089c02d0b7e00dc009817501a6016c0ff8029006233cc1e2802f08b22764371405d8b7e01e400940378b7e) (ReplayFast.packedGroup 6 0xfac208887f117e17e492f8b5c8e8f0d8c1ac835f16aa0db41b28a7302ee18b43188b5f16d21c8c3ca891f1042078408d812d02422d4c52c8a088e8b18ec39dc62f0e632da42f7c76d16c10c1e3868764857b046c1b1835906be2d541b681e11036454c372922b0cc2130c32d836514e607ec19f85fd036e01c44c184eb09d2137c5b18b5716b61e8c29c886716be16742cf8b6514121c3418f85790a7d04460bb817b15aa2d84086c63303e5010e19f881b22a606dc03686e524560d8c1af81111256145c08583ab075a0c1c0b78173009e010c5ab85970dc619343d18b6309d60af4398810d0c1e1aac2f784988dc70d8c1af84c3099a134c5ac8b6306eb183c355923d09310c1e33085b50b6616a40808b6516ae2d7c02687a1167e14e41858b5b10be465c14d8b4c81bf2d541b6817703f20eac19f83ad03c2078c08d80a502de05ac18380830cc216342d98b6516be2d5c3d0812d16a6037c4c1804d01fa2cfc036830b036e20445368817231e0e7c29c875705362d6c3918b4d0d9e2da206fc7a116aa0db40bb81f9067e02b426a8b4d1172454c0db80df06ea0c2c1128b3e821b042c0888b59103648ac8a981b700da040402783e116ae13341e585971a6a219a085c10b141204345ae410b8222042c507434d869a3a8413490268dbf02b414e80f08d4f07e426580af0c4e0d3a1c0c38103e905c631f81f08097012c0b8467d8272497a08ac1150e6119a6304866589c2028a32fc609149e0f5c27080a30ade2c0a1aac35706a90c7e2da831f0ec9129630f84a483fb07f42d088c68caf1cec31b8798872f135c1cb46138bfe42041348eb68bff09941318eda8bdf145c2038d3c8b8b13648ce45bf8242059a2c5c6ef0ae214522add10f2246237c16184f50df61dca2abc6e72465155690a8a37014615bc9984537976a17a407090828a5309a456485078ed60952093c68d08f6049a27fc4df1e9912f63ba82570f260a241ed44ad8b62136c051449d8c6e1b42242c4f90e3511d625680a288df098c93244579c7607ca224c2cf20d911067c982691d090ae615c86d4886f0b54743442d88c22b3a1fccf85059640da1ecc83f1012060a1dfc3bf059647321dfcfa1059a3f2a1dcc85304a90ed684e8461215d0ebe198832d1d450e9e1cf8a6d03690e6e82a85c920b50d3613182651d590d2e30b84ef0b1e14a445e434581fe0d1406280c715a50d1656d80c316a10c1614f8c5681271634328866103fa151c049810b021a2d845aa8b5d16ae2d8c30b817b0b5a1e8c32688bd16ca205c8f0918f10fa0c340db81cf00da0d340b3855b0821024e2c6866101260c14015834517320e9c3d180ff020201b446686230c3e2b740628b88868b00ac2c6866103fa185c1a583450c9a01b440b8101056a2cf44c3434b805619843d18b73173e2df40bd85ad007200d45c78b41132633742778f4d00c233d408381a2860b16340fe834b0c2e0c1432687a307362dcc0bd886c860b205c8f082b502d20c145aa434b8b1a19440fe8b7116c22dec5cc83050f4621b40b4817502ee1ff48f0834b0f8a14e40f98b89014a03144c88397855603c2049c58d03fa1e84186839702d248ec3e188fb117a185c5bd81cf0aae024a1cbc7a10ea6151c2c686510cc200ac1a6806d119a0d14311861f15ba0e9c5c480c501fd0d360fe802b02020d341cb83a70be6185c1d787a11172454c1da810b16ae00d44c143b5811a046c09081b502ea07c41a543af96fe00d44ca43a796f600d44c84397872e2df426b8988872f00d42698992869b2de401a898e868f21dc416887121de098c5ca41238352048a01bc14f02aa16bc01b4319a38e17142bb89230c5e0c6464b85d50145091617c857f114a100c116822b0cfa1b3c3a742418482091404a433d9c4e398471a8e6317fa390219dc33b1c8e0b546fe433b859a0b2c7044337884a0f8a13fc63507c6136413f43198a222bfc28a42ff84c63102175c6ed0a6a004a08fc3e30906047a159c32d20650a8e2508d6a802714440098a7e80d7004c035427f80261e5a13ec0131e0109e600982b284eb004c48a426f80262a5a133c01317bd09760098ab08463004c41a420b802610b2103c0130909081600992008407004c23a420180261dc20ffc0130efd07de00989f083b7004c29b41d9802644ba0d9c01304dd0666009858a8303004c13a415d802635e209dc0130c25049e00985fe823f004c400411380261b7a087c0130881038600987aa81af004c8dd40bd80260efa051c01306790256009833a812314748b140798ff6252c09d831324bd01ce033890480df00448d5405d83ce206402ac14f006f0c4c0b9402d88362bba009c1130026080c103802d0122018400c8457013100c622c8ac6805b044c018806503fe01a422b805d002600b4103820500aa01bc66580371b36038463b8cd501ba24e43d882630f9e355c01d822f012900de089803100d2004c32f80370cd212541e0807321ae4b0a039c113006201a402a806f0ce636e2037c113006201940ff87bd111e1ee441f8013006e01a422b805d08b20804101843b087216e40cf832104aa095c133826304ba01cc65d8abf012a0b1c117806f1a3a3172037c113006201940ff87b10f9e1edc3f5805d005a0564118806f007501ce30c8013005a081c10081f70406081424e84a1051a)) (q (ReplayFast.packedGroup 6 0x11c4c180330146059c088861502ca2da431f80d715aa2d6c1b681e30996207c3e283970dbe2d8c3628b4c82cb0d7c1b1835916aa0d94539804f008e260c01980a302ce044430a81650c6618bc56a8b5b0c960dd440f8b650f8a0e5c33b8b6282cb0d7c1b183590bde2d52088c111014502365aa80a3011a04460378ad5015e039e5ad80d70e750236406922b16aa29cc0b3861509662b54037c6330c7e1cc2019c35f06c6011c4c1804f06ca29cc1ac8b55067e0e84328858d0b6216942d9843f16ca2d7c504830d00de0294019911502d201b403887fd16b21f141cb8b630d56109c24c406f80a606d440887c302ca0a9408d81f515a9014e0ba811080670d7c1b185b3141216c45b2830d0f4216945af836514e610fc2c6865103f60d645aa833f07420294019807101ca039c5ac8053036a0ad40ba817716c22b540f8811b011a187c5d98b5a80a7204453691530f860e7c45c82a506d6187c56a8b4d019e2d6a019c5b3141200cc59f843f0372204c3e2807f0cf62d8a023c36506c60d7c53981fb06b22d5419f83ad0742014c50480470ca216342d885a5087e2d945af87a1061a01bc015810101fe01b40dc881114da1f0c1528ad501862d341b58305073e2d8c14d867b167d01be18687a110da44540ba817700da044456a8101018607c40288b4d02362cfc1b5829b035d011e1af836300a62824027836514e60d6419f83ad0146011c1f28101014a00ac0288b3f06120784037810a83c32d54539816710da06d42ca880d16be48ac268416782ee05ec56a863316c101be1b1835f075a011c0808051167e0f9402780531412059c0f0806f0a8907861af8309009e028c30a836506c629cc0fd86f30f0a1c3429a8b6509321e842d08b590eb223ec46384c5097e2d6a0b3c04f0a7a01be1eb84ce808f013c051835f06c624ac0298a0906ca29cc19f806d057a00ac023805101ea2cfc184808f16ba059c0378061020e47fc050416786c60d7c19f836514e6023c5ae835916aa0e8408881b7101a204491587c303c22b5431c81ed16be046c2ca816683c318541b1835906be2d541b681e10242132215ec04f06be0d8c029836506b20eac19f83ad01fe0af402f80a5014629cc495800f0e56022c21784bb16b218e4316856f09a205f429e881b22a6125215ec04f0146017c052806d06be0d8c504836514e60d6419f800501420af45ae810b0b3606e44068811245622ac26884bb0792122c29586f30f1512ee25d842e89a318545aa86390c5a2b540be84b386da078a15ec65f0976293a029c3ab0b660af2027c36506c60d7c539835916aa0eac19f83ad0cb2183c30587890c0a2d645b0817b092a204440991530f861f140278053057a2d545398b6102f62d745ac8a0909a2040407f805f0142001400c81a31ef610bc7c1845f1efe12cc22844d1805601443e48b3e80a729cc5ac804f16aa2d840bd8b5d03f6027c4c1807109a2014c5048e831916166c45c85c10b863a3c746868d25a1014e0b9802b00a603cc1538b3e809f042c0b982e50056013c59f898300e2134415380f2892b06dc0da80710216260c15ec04f02e5010e0fe836306be056c1ba8b5b06b22d541b6836514e605dc0fd833f1036454c0db81b50e8a0af45ab843f0146183c3058b5916ba01c40218982887f16ac2d9810a857b0cfc0fe836306b20d7c5aa836514e605dc40d9153036e01b4372815b06ea2d6c3d081fb075a167432684d5099a134c4c18b5916c603f430786ab096e12520fec36306be056c1ba8b5b06b22d541b6836514e605dc49583ad0bd6191c2fc85fd0be62d745ac8b610c5e10fc12e80a316be16bc2d58a0916ae048418681e1103a1f0c2df802b006a260c080808b0102003c28085de82b70d8c1ac835f16aa0db41b28a7302ee056c2fe8b5909ca138c26c898316c62d6c05781e3157a207a0adc4c306c60d641af8b5506ca29cc0bb87a103f60eac3bb856302b648ac433859d0b2616845ab8b5f1412138404182bd16b1056e261865b16aa0db40bb87a103f6078c0ad9153117216742c98b5716be043c2748b5b015e260a0adcb5506da05dc0f181e1004a130c2b185170f420cfc0da80df0f72282447585a102b607f447d87010eb1158e5aa81770f4207ec19f8b5d0b3222e432691530dca06d406f810a86eb0d8c1ac835f16aa0db41b28a7302ee1e840fd833f075a0dd45af86a70ac620348a9922b03c60294057898301fe00ac3b88b5d0b32232445c8a09098e013c5ab477186c60d641af8b5504ba09f43a7cb610c6e1d1e3b68b688d4f0d7c1b1837516be0d9453985f90e8e168c5ae456386be0d8c1ba8b5f06b22d541b6836514e605dc3d081fb07560cfc0da856316ba042c2cc808301be046c02186a71305158e1af836306ea13265af825d04fa2d8431b8b6906c60d641af876d16a90dd61b1835906be2d541b6836514e605dc3d081fb07560cfc1d685930e9e206c91586e522a6158c0db853910ce01b45ab84cb099213144c18b6316b204041ba86ab0c1e1eba2b1c3ad07560d7c1b1836514e60d645aa817706da1d3c40e88b30b260e842fc8b5d0e8e19442d785ab14122d5c09083eb0ac61d4e38f87230f322da23a3c36306be0d9453985f316c217ac3a380a28e9f164c3d081fb03c6078405280af023604844c18a0901fe00ac0278b57098e) (q (ReplayFast.packedGroup 6 0x24ac19f83a116be02345b48e190f32276436486cb16b62d3430f836b053e056c0748ad5027e2822046c5930f4600cc261836506c60d7c53981fb06b2023c5aa406f86c61b6c019865b00de1e2a026c6db0066196c1af836312561c343c5804d00df1a2435b404d8ca6196c23986a5050a177a019c35f06c60d94539835916aa0eac01986410c9217e42fe85f316ba2d645b0804d16d20dbc0378b650b5a1c34183871f011a2d8c8aa891d17c61b743478a00811b1aac500406f86c60d641af804d16d20d9453980330be62d842fc8b5d04ba19042f581fd15aa18cc05185ab0b5e2824027c30d16ae2d7c3918b5506de073c48b88f0809b0d8c1af836514e600cc2f98b610bfa2d642fc8b5d12560e8431882670b5616b42d78b5716ca28240218b630d561af40734043861a0e841b1835f06ca29cc2f98b610c621e6438f85f916ba192449581cf0cc623e414f8be3169a1b74365868f0f8e2802019c36306be00cc0218b63009e02340268605014601bc2c6836306be2d5c269836514e607ec1d0868f13661b743ae85a711c61e645af88c70c422da2037c033009e010c037804c811f0dbc310872323650136026836306be2d84047836306be00cc5ab804316c6134c027836514e60d645aa83ab0146183c3058b5916ba0f2c2cb876d16d21b3c5a6818911c629b442e82b50826042c0158172811f0d8c1ac835f06ca013424d80330086013c046833f075a0e8404780930b6a19fa049cb5d0b1a2d545398b6102f62d5c5b184d303f628240858093056a2d7c40991530b4e2f8c45c8b650cde062430e88c9130600ac1a2408f86c60d7c0198b5700862d8c269804f06ca29cc1ac833f075a0e8413e80c4809b0d8c1af803316ae010c5b184d3009e02341b28a7306b22d54495833f075a0e845ad808f00de2d84026860b04fa028c062cb5f0b5e024c504406f8c0a01bc051408f8742155c96189b30e6a1e62037c6050cfe1d843c5404d96ba165c26981fb02f61864463864d11c6205c526866f056a06dc59f8983021601b40268f4c8087013c046836306be00cc5ab836514e607ec1ac8b5512560eac1d0806f16ca16740218b690d7a1b143618b4d16b6131c04780c501ae2d7c0738b610c32158c3268ad5102e0ad408580838282020a073c6050f3227643c540d7898e0fac30f88bd10ce21f444c8411094a00ac05280b1022103161b1835f16ba2d6c5ab835916aa24ac1d086ab0f322d641ef867107961d045af83ff07d60cb484b408f86c60d7c0218b690c160d8c1af892b0d7a1b1436185bb0f8e1e2a021c36306be01bc5b2804f06b22d541b780d70146010c13e85af16be2824310872322aa34940b14043875a0d8c1af80c516b2013c06b80a3011e0d645aa836f00662d5c0378b650b3a02341b28a7303f624ac1d583a100862d7c2db86210e4646cc8aa84c709aa246c5ad8983231e1d5c180830b16a62cfc02684ff01fe0bec02f808b198d010e1b1835f16ba1aac1ac8b5506de0d9453983ab067e0e842d48a090216039c3928b5301e22b540bb8629008623240f1802b006a0294088c79b130503c60a582fa81cf0dbc0b188f111e6461c8a98795056a06e45ad8b6100da1712062c04f01ae028c047836306be01bc5b2803316ae0d94539833f08b2039c31486250c422b545ad8b5f04fa16a45ae8a0902160f2c0628b530e4a0f7c7d840c59abe0e640628175130600d446440e786c60d7c0198b57099a013c06b80a306b22d541b7806f16ca1674046836514e607ec19f864d10ce205c8c391550e461c945af8b5304fa16a42b1810b15aa06d40ba839881af0d8c1ac835f01ae2d52047c36306be013c1ac8b5501ce1e4c037804f00660d7c04793690dd609f43a4408f8cb226cc3c5406f809e02341b1835f00662d5c4958679167e01bc5b480f10ce21a84088808f0f0e1d84051411186c60d641af8b550eb628042f740f186c60d7c495804f00de2da433c8b3f011a00cc5ab835916aa1c0c047875d01cf028c06bc6050bdd023e1b1835906be2d541b7836514e607ec1d5833f1a2e1d9418f8b5f0b1a16b4504810b0c422d7401c83090316023c0b4898300da1f0c19286e3117902361af836312561e8c3ce87a116c62da45b2806f87421e6435e81ac809f0d7c1b1835916aa0d9453981670ca21854327803316ae07ec027898300de2b5404680f101ae193426380e681af0d7c1b1835916aa0d9453981670ca2193c5ab879d16d2035c318863716b6067c5af83eb07fe34e2078c36306b20d7c5aa859116be18b43a7408d867e0eb440b86e5036e12cc03680a501f9013e1af836306b22d541b28a7302ce18540198b5703f60eac26a804f011a28242cf80f115aa18fc31e863916d22d6c5af879d07d631a2078c6510c2a193c1b680f1015e2d6c06b863516d22d7c3ce8121247103c60f1881f24561f14433839d01e102361b2836306be29cc1ac8b5500662d5c1d5804f09aa18540378ad501be023440f80430f8a2d941cb80f116c60a9c33c8b3e811b135432886150c9e07ec05780df16b648ac06b863516d22d7c3ce859110cd013e3288047805600d40b98a0880670d941b1835f14e60d645aa83ab067e013c02389830066028c0b3808d036a06dc036807116b20444015817302160f5c5378785093104461af836306b22d541b28a73009e) (ReplayFast.packedGroup 6 0x29cc0fd8033098619840218b5d0bf2013c01a898309d613a426f84e516c62d5c5ad8b590f460f2c023810b02de05cc041802b117e21fc209404786c60d7c0198035130613a45ab804316ba13945ac83cb09d62d8c3d1833f07560d645aa836514e6013c2fc86530986196c0fd80470c9a22f440b88ab036a0ad4293817516c213b42f1404786c60d7c01980351306137c5ad84e916ae13ac5b1836514e6010c5ae85f90ca6130c0fd835916aa0cfc1d086250c3e189c5b48b5f15aa195c5db879916ca2d4c38f830106d2073c8a888f3053e454c5a681b50186014a01ac04300660d7c1b1836514e60d645aa83ab067e0e8402680350c8a011c5ab84e109b6139c5ac8b5b16c601c412586250c3e0aac4098b6916be1f1432b807f176e2d940528b530602014c1b481b0808f0e8419f836506be0d8c1ac8b550066010c0268a7316ba17e4261804700a606d44098be300962d8c155869480970cfc1b2836306be29cc0218b5d0bf20d64019804d07422d540238053036a204c449881111560eac01a804f09ba138c5ad8b590c3201c41e58b61077a14ac34786f31401011e1d0833f07560d941af836306b22d540198043009a00d432286530986196c53981fb014a011c5ad86250c3e18645b48b5f16c2195c5db8b6516a60c041b4804b16c6138c3628b590a162d3403885e5053a05d40d8404b85564542023c4d909ba2d645b18071019a092a01aca73009e2d742fc8661009605cc50480470f4631845b1803509ce2d5a023c661098607ec466864d00e2205c5ac81b509c2014c5ab80a5008e4a5a025ca7316ba17e426181fb005601bc5b187a3117e19343e28817072e012c0da406f81b62d7453984e709c62d5c1f08b59013e0f2c0388e88809b036c1d0833f07562d54539804f16ba17e433084c303f6042c0b78173005601bc5b184e709ba138c5ab83e116b62d6404f83cb010601c464f804d0c9901be08583ab0cc205cc015816f02360e8419f8b55009e2d742fc84c303f61e8c037807116b2138426c8b5716b6020c43388bf245622bc43f80df15aa05045af83eb081e147c2af40838c3e189c5af814115a901be15587a316ba17e432984c30cb607ec495804d01e619343ef9153036e05d40bb817b00a62b545b0814102722d7c8cf861f09562d6a027cb5d0bf219842cb859b0b1e2d5c5048b5f09c213a42738b5913062d8c027849502ee020c56a404f957a204a021c0330cc20d8c1af83ab00862d8c27384e316ae013c2ce859f16ca282438686b1060d013e1b2836306be29cc019804316c6138c5ac85fd09d6260c03884dd16b6027c2738b570cc2130c32d81fb06b22d541d5833f0742011c0268897009e220c1e4840f0ab211b41f58b61093e2d7c32684f918b200546d4404f87420cfc1af836306b22d541b28a730066130c0218b6309d6260c2718b5900e217f41d5866109ce2d5c023804d09ba2d6c32d81fb14d614f43868b650f42193429c861916be13e45b0404d902e48140db80ed00970294029404380661984261836506c60d7c53981fb07561e8c0218b610be6012c27284e109b2260c5ab8b5b0c3201345af859107d622f443e8047082101361b1835f00862d84019804b09b22d6c30c84e116ae13944c1836514e617cc3d184c303f601345b2859d118e238c337404d86c60d641af8b5506ca29cc0218b61009a0ad4019804b09b22d6c30c84e5130617cc3d186610986196c0fd83ab067e0e8438683070cae14fc38f873716d213f42bc836f1f1638e48d98161141101361b1835f00862d84019804b09b22d6c30c84e116ae0d9453985f30f46130c0fd835916aa0e848a988b90b3a2d9432b874680970d8c1ac835f16aa0d94539804316c205ec2f9803309860cfc1d08b590096185c30c861d16be2d6c56a84df09b6260c5ab8071055606dc0cb8813014a1f142fb80f3006a2822025c36306be2d641ac8b5506ca29cc0218b6102f617cc3d18033098607ec19f804d16ca056c56a804b130601c402781b722362d7a025c35f06c60d645aa836514e600cc26186610f46010c5b0804b16d205ec2f9865b03f624ac27484df16ae2d6c2ce8433118e219c47188b713c617445a684ed0d961f1c29f404f8f4607ec03881b7032e454c05288b907461684504404d86c60d7c0258b69008600cc33083ab07421c3418386570e6a198432d853f0a8a1454212800507c5012e1b1835906be2d542f7804386c60d7c0268b650066194c261865b0742012c27284e109b2260c5ab8b5b05561674021878b0d1e11cc37085df11b213b427c88af16be0fac30f87530ab9010e1b1835f0066012c26c8b5b09c22d5c272804d16ca1984329865b06b20d941d587850e0e01bc2ef85e50a6a13e42498b5f011a464c008861f02e62824021804f16d101be1b1835f009624ac22287c680970d8c1af804d16ca00cc329865b06ca29cc49583ab07422d642fe806f0e0e023427c85df0bc601a40478b690126190c2ce85a102b62d5c5048ad50cfa0504025800e812710c427c836506c60d7c5398b590bfa1e8c01986610ca6130c0fd80930b020fa42538b5b0c4a128a049c36306b20d7c5aa836f06ca29cc5ac85fd0f4600cc26181fb0e3e024c2258b5b0c4a46ca049c36306be24ac3e3408f91da1e62046c36306be2d943d180330cc2194c261835916aa)))) (q (q (ReplayFast.packedGroup 6 0x479a088d08d1e56044471b40ef896216ec2ab86e70896024c2588557078a03bc99f444b89621a3422586310e41174616591fa857346bc15c8282847308e411d8094841708e411d820b05b202522e2d0f70b21170e131882d1735170620c8c1e8b7f0d0418a80c3080516de9b48abb18150f362e4832d079a0cb42e4921d0e5e208a18fc765063e169c0a845b5a3363fb41f145b384ca4ac2284c51d0a1116c6115822f21f10aa615482108b5f14cc05145ada44e117c5d245a98c6221ac5374369976e457c45241378aa604da180c6ff06d20c0442d45238a46102c1e943cb83120f2c49444f396ea13ca2d0c6830a25167e2308af722991676008819e8387070c3038c328b371ecc3de88890b3321dc93c459780ca03622cac32d1e71160e336917d048e1d7c3a6874b0d0a16942c1459385e649ca018c5bb00620906344890c8137090411440998132026c12c901a8b2311bc5ba914c8b1b3fac812937b1e5515fe422822c8ac711940d4921a8abf14bc2b3850c8abb105c2b28402826707340ac813322f505ae18d816a8ab317243f2883f10aa1aa4957403380661e322a2c5450ab22e4437d8ba28ab31be437b8b928a8b2d9c5b286f516b914fe9148c27223114e664c81ef0c7a229218dc31b23dd14ae2e685cf215914a600f93408a4f0094790450185da4dd227ecc1d1f3113be1cf822a89d70b2c6cc8c5089d34abc196920289c7126c24e44df9b6e308c173822f1405136e595930089b34424980413f827e08aa26ac5c9226d134e1738c8c89a300240ff44cf8ba6028a1ecc45f244e0f4428b840707b1132e5a2815489930e1495944c785f20552261c75b15c6130634284e7085d03161bc80c4807b008401e44378de610da0cbc30f032d0176081805c86f71a24596414d820e053218cc105063107961bd81e4813f14d404f44bb801a19c225cc01913d912ce3178bb286b30d648eb41778dde05da255c5ab0cd112963ad86eb0e2a0d7c9b444a3848e1d8c34040ab8ce21c0c359405189d20144055403d82b200f224fc00504f903ee27480fa893b002414c80d8892b00141024475873e08b2238c4650b9244321cbc39704c6099473f446d881a010a22ec32b2285114606e846b1449079631481e4889718d424e443786161484292909a8727098c6ea4187882242a40c39066860b0e4c18284371d6511167a98f4308c239fa220c2651d7510fe220826304ca3a42214d16d0309104e1928f688823104416582cd1f7110469ac8f8c881f0b2c7e143ff88ba45421fdd33310cd0f9679f805b1ea10d2e2f6834a87c3180c31680a287b3302c34c8afa877b25dc16143ad853a0e8e2ed80a283131ef443d888f031224a21cfc2f705e602521cec01111450e5e73a82691e590e4e18282cf059a3a121c6c875224a2bc21c5c6ef0a290e26525833107b10e0647a846501ba22143e8924886eb017c07a8b9c86df2ca48f2922886db106433f93870eba013a13ec41904f90d961e383518dde4b0a1a2c26b08ca310219fd03d207640b481f8f170942259218ec62106390c9616582d51ff50c763ce91b2819b0ddc066430d8f0a0252185cf9f1f4614747cc43079f223f1c1668f9e860b3af46b38eca857b183c3528790856b16942d389b2856311c405142a7800a0be40f140c781fe031c15d822884bb113c12e88a4854b14d45cb429f894e360214ec5150a260a1e2b782858a62028a0d6c779035909fe445888f100e443c3aa427d880609fc200411f8032047a0eec5350dda0f7c0ee919a84cf103401183fb087a151c2dc83d30a2e143a099c7f50265092e08a899903930d5c0e441fd859a32320f6c01b0409049e031812683c705445c6874c83c312e423a41cf800607fa0dcc06903fd031e26f80c6807b4bd401e41b78f9a1fc20dac57f267d06c62e59103224a4b6a0d7c6731cc906b60e68b0e833f0f1454e419785f60e8416f4059849201620c5c633251d02e600f80dd01721ec20c4c3fb09de10f20bbc00502e315d40b7c51502cf14444528c970c5e180496680a2818716c43b24015802a23f491e87c10e0a168c3048635046e028a05fc2310ce102064e78d5080f30b0489681c080b308a41e08429002a48f4267807900b2139400780bf0102030a0b2c4611b61058e23582690d3d0586616839282b71bbc28985110ba6159c051414d8bba11ec238847700d214b4051814d0c7218f4540414d834a06741ab8dca818f031c528414b933a4a7431784810032420c11b83e70b5629f40514141859a098c5de413f85e60bdc0d9413988f24002090c0dd08ca2892088c0dd144903f606884ff01b103ce93482f507120532078c82b042103b60ce8381034503a636a80930da1039e2dc923081bf037c80b857721b5037e2ba8579200d035e1c68170819b18a405b9366818b4554425828e81870ac407e409f8dda47a2049c38b0f31023e16582cf205101c629883df00de196c32c864f07fa28ec1f391e90006005433686ef08aa162403884c0811b1acc61c86b68107412c4fd902e80ff40dc1fc888120bd01c68ae8db7053204040a580d080df46dc287405388a2000c1f3404fa242270418e8d171a41013613482131056209c88190ef118614a421d404b8d121e0c4b640478b4a028a021c66f050e0e5a01ac3510e1100ce1b1835f06b20d941d5833f16aa) (q (ReplayFast.packedGroup 6 0x144a142c5a30509014e029856f0aca06e425383fd050e0f7a029cd810ade15940dc82870956014a199c29f0956113a15cc2b91dd2098c84642b984d21102158c10f0971067e00b819e84df1844076425d83fe028a100c0190a6a47d40ff8665233507fe2988a3a836f04f40db8d9483b310640ee41cf827a0b2c3f941b988ee0ac20dac68b08fa11cc1f0826e8273397c06e8f5081df01c405140e9911e1662064c3310271024e34684b1019222942a380e30d1a12c40e780e9040203bc20081b5012619ec452857d09ce0ae40ff8069078a1f2c26880c90ada028c12e86770ce20d342768bfb045608a40f982e7051217dc37887870e3a0b1c1298837107a20948878213058240720bcc01f0b8903a610080e8822313dc899813c81d303bc064868d096203a40888a1700d24cfc2a38333089e11643e580e31e2e3a94820826917b21c1471141398b9a208a088c111267d048e7ea80251e2d04460dc80c909621a3420085470b7203a40e787cb066613dc07782052422228414490ef0bd6400c76a8fad1e86048c82040fb8e860e1a074c1b90d1a12c406484ed267e03a420084070a8e1f2c1e2811109e2473c07d844f0c5a16144ec85271fbd0446258868d0b72113c07dc4b10d1a032427683c9267e1004270845901d2151c3e583c5076203ec07787050932193c2c289d91d5e38b48148f212532417a07dc1cf0409038e2e680e281d303242e684b10d1a032499f854701c70cc4977882311421e4c87784350db10326258868d01d20f2409c80e3089e100499f85a50192182429e40c98962038c50b8401267e1694346844f080e1164034806301d204e40e780fb036a15f42f6809303b2183c36d8677040a0444064871d058e17ba07dc4b101c6285c20084070d1a113c22c806301d204e40e787cb01de08140bc83d110ea0d1c5e68ee881c703bc07d81ff0962100403181cf0d1a038c33d82b9843e125c15c420d84d2080a071d33f09621a341e286d101c6024a0bfc46b0c290446064811104c6080c82c90e9066227bc7e240c9a11a3aec0bf82690191080e23580c882233bac7748eab0ef209948a58a4a81f7044407481390d1a0f1407d81b50de219c207dc1ff00d20b8c03180ef050204440748139267e18b42f186070962100422385b90f96080c38280fb041a3b1c77593811dd1083613187f906620aca101d06b065a1632088c1ff00d203a409c933f0c5a178c30286010962100420380630d1a1f2c1e280ef0e0a276404986770cf61c741638229051217cc08882031eb24164733801f08b9080e0bf846b1d8e11ac13284211d5505fe846846b1d75044608885ef1d75032606483d082f33fac9918f2a812712c434686d50da2112c0494139827207fc25884050802159410184aa827304e40bf84b1238e1a341d484d10f96143c50b844f13a62e5c2b785651932018c22c81d90802101c10180a30c1e05e410683af26463c7a1d7c2e3087e0ebc9918f22887f3a8c1348779174a0f421d7c2ed0ef20cb45ff8b0f146621a405b82691ce50836831905f1d5e40dc1768269253505e63e5868d09620ea409c817f09a22e5c8e3850f1932285c031844f08b215942b781d90802101c10180a30c1e05e41e881ad90e221dc8778857041905e61718179075e3b2473b81ad1d9505e61e8887110ee43bc8fb8a4b04d23ce209cc17f0962471c34683a909a2073c3e581ff00c6101420085390ade159420382030956028c2278b9708fa183c22c813907a221c443b887521de230c42b8179099e0cbc1618b49149610fc30c44cf9d3e0ebc5a491111d2d05e67fc8e991ff61de40b1413985c63f747828e951fa63f7c19687790c2a2ffc05b8b0e81d303a409c817f066612c40bc84010407194c258868d09c2139c22986d50da210142ba809282f3080c25891c70d1a0ea47ea84d10f96143c2278b970ade159464c82e30c3e076480280a320061de4308860f161e2abc0bc8c0e895717642674203896217642e980a30aca229209cc0ef09621a3409c844f08a616e4034806306664334769903f04d20cc412a883f101244a47d541398272116425887cb03fe08041998069219a3d04769903f04d20cc412a883f0faa499c3828e4e827303a4258868f08fa04e4452856d0bd903a607780e883b311f423980a282ff12c43468401267e15bc27c84ab089d03a60bf833309621a340ec8453089e018c2ec85d308024cfc2d285750c3a139c07441d9a67e12c4200856f0aca080c2ba811b0f961a3425883a91932116426884e102ba12ac24c8b970c1e076430fc331065a40b20ecc1d91e86434c683909c83b3187c0ec8e788c3f0b8c30f81d984d2076230fcea5035a3b5a0ecc255107e20f43ea910f03b2187c81690f31d81187e1619213059e43520eccfb124263e620bfc4b10f96187c0ec8a1700c601a4199903f1e823b4c0e6833104d2095441f880902fe06a47d541d98962076430f84b10d1a1f2c229844f00c601a42dc8333207e3d0476981cd066209a48b8461f8666433209cc1392031187605184990c5a113a224cdc907a110fe21f826904c6112230cc26904c6424a30ad2cb0ca917de1498a95012917ce76390b508d604422f7d1e704ca098c77445ed880222942be86648bd7094c13482651d690976258868d066603bc90a825d0c121262088c11104c6) (ReplayFast.packedGroup 6 0x90435a84590eee0ec439386fc84f3096412040f18a3a0b3457a80f08403414c82b82011c4e092413c4201a0ae414c339904720ae3efc78d9031003e0804150822506d2276a150c22d05124afa11ad05320ae08bc11a82a0859f15ac7b8826c854315ac1368f71045508d611782351c4e09e66118f1b0ad608042118027208d08d61178c231e36007c100c56b080e09b437386890ce6411c1e1844d015507f6165851f244105b6989807882d301e409ac51f1efd04c6307849081031034284407980f20d0c03c81ed1c4e40f482881350402035c7ec903100f2020411f84e520aa13e41678f7e81af1bbc0828c2105f20e2c3a88631252501e603c813120a2035c818902324e20b2c03c816920aa45944e584070a2505a606b905104021bbc25d8079026a21ac3658d7c81af01e406b813180b240f206bd051026a08041c586ef0a220f242d4929280f3408c713903120a2080437781350102411c03c800524e2041425d82cb1fb2056406b903d0bce05b408982e114460fcc1f78a1f02622872089c3af042a25ec43586310225035e8189023059608040409047046a145c29288db02d101e61008e27206241443779023026a020482385110a2e3dfc1658235207a2c8429682e103fa3f640b6807905ce296c06b875083fb45f417c81fc846b1034492865d10ee08bc3f78b3309a107f608283c7045605440b982e5252a0ea209ac1fd040204d4040823f0686164c939834102ce006c9b58b0083fb414410080810ace04d40e7c343047e07b42614167847e1a0420e8d4c826b408c0b3854720a2073c100857905e63f648188135207a01647138f7f059604f43f891850fd2213c0e08c630a2e05a62869054826b073c81890510af23f64040904700520bcc39f85710ace1c7c0b3854703fa00ac1248d7d04f241541668bc30582284c150884f10aa21348c28875118204d42918309046a20cc418923b11f205a43ab85250dfd09e6571868504f210ac2d784a483fb0f2481890510af23f6404090470052059c713840d09ce07f482a44e79c4e41442bc8fd90ace059c2a38081098608bc0db8f7e840302042739046839f059c81881cf20aa0b3465c8a12839f1fec7138081208e008c0b3854720a2073c81e822d1efe08046558fd882cf059c27cc2e724e5059e811903109f240f4040904720a20164713802302ce415c2b385711efe1744754811f084a0972293cdb7251d143625282db26d1080614485730ad208042378ea889f3408c1739031039e41541668081208e1fec71380230b61073e3fd83c92062020482390510ce6415c2b384c3045e073c1658f7e839f1fec713802321f1059e04084a682871bb408281670285020681880812046073c81e84f1803609f20e7c081204641441e381cf1fb20d0c11f92732486081471382e7070605dc17d8f7f062a1a0456286ed20aa0b3e167850c839f15dc18c8923114a1bbc376823f24e6490c90b80cf8d8e1a02040d0510102151c2bb85751fb2415c17680cf207a005471381cf1efd033e2b2857520ae15dc7ec82ed0ade033c3769055059a43f45098851045e43bc1148289255d033e1e392152586028c82980cf2702027461990548103414427882cd1a4240f427c9057080605c4203808124e1144e43b8d5089f3414427c84f08a1b149403c44f991fa389c16689eb1e36007c27c8c911fb113e699889eb146e23f45fd81f3070d13c6828905509e240f424f8b2089e3414482a86ed078e05bc04e92c320a5139e339905689cb1bb426184d38cb219442f2855e89a307047ec44cf80423242067c1d5013a4b1c300817120ae134c2678e2709a227ac78d801f019d134e08681d482e31bbc0b844d1813a13442ba84cf20ad134628886ed20aa0b3c7bf44cf9c4e15dc7ec82ed06373bc48c8410d8e0a23f46be85050d9a0642067c673208e075451b80cf063604348b3857713d5033e7138673208e4b1c30081d5013a3dfc06786ed063214447ec854705da056447f40cf9efe389c96386050c0e180432781d5146e41543bc84cf02b221847ec82e117f60e1c8e39243019e07ca267ca450a4a3dfa086c673208e075418d916717f6043426983a28963145c2dc8378894f19cc8234499878a22c224bc02900463f445e08e1e88fb12846718f1282b714bc0ad43798aee0414287431d865a172495383cd04ae10ec3ba8379098a0c72239cfc30ce63eca023c62d008d11766ee8e5108c2398222bc26324e9113e131929a88973c8c2509056888f09941318ec8888317242e79032829f115c0a7443f8dde144c13a838a81f718ec07d417b88ca09a4107882b25621f54881807d02f610ea21ac32d066240d2210c4a105a1105e6908d4b082b151c24d8d6a87af3d3c0b643878aee041402a431382e605b418983a2821f0e1c968406f821e01ba0adc6ef02b6176428941df820e29c4968410f821e0f7a0aac68b03be17a435b8363038903be0aa80ee8747041489d433385ce1dea14fc01900c614da0aac52d082e0f7a077c155053e0ccc25584af01dd0556029866d237214b42988403082a3bcc051405580aa055215dc107011613841eb84170746143a080ced909164362045c6030c12143a022c2bb09ca022c0228100880b3edc3bc8fb887fb0cc4196902e87c306a41c443af8a6a1bb428643a98a5a075c28743878cda))) (q (ReplayFast.packedGroup 6 0x8470f431f815e01e406b831f06d21bbc1e383330052166c1c692c3086a200a1c6d2c320690cce1e38fd306660afc2cd92c31fb90cce19680a51006008c706833307190da60b880790dde0f1c961844c86670ccc3fd431f82e201e43779021092e0f1c2cd92c3204d0afe01480271e09035e2bc80d6821b3f5c1fe9212815f02bc2b480af021a15b4822410d815e043415f831f20c240e44fd8f86863f01e482783c720720cb411190630632199c8818adf08723f8422c846122fa2fec12081f71d610c6624d884908950bbe415885519a2084215fc2bf010719cc04142bf878e0afc111859925850afe1e3822b0ff63054123825904461b9c6db8241057e19cc8178fd71e3241340128200857f041418f867f09c22e1c21740af821a01e4057903f057e4d3482c42bfa0ba40cc15982bf1fb6171c9098ef11c510afe81982b3057e0da42a182cd20b6248c373868913b61b44144849b03c244f422c804a857f08b460a828904b24abc2d291f282d307842f640af821a02bc0b4906320720a86166854282d31bb418c8fe120720cb40b482e7146636ec14480211afa38ba0b4c7fb045a0bbc71740af821a02bc0b490410542410c9c0902c85431bb418c8fd5205a0bb430f826510d105a62b99043205a187c1508fbf1c463c5c00f8890815f043405780790b0a06442aa864f09664d3482f8435059a05a415f91c715de215424d8407096112ce17384b3045a149c1d1458580f21bb418c819109664d340b4cfdd086a484c4348dbb10aa09641318021004a05a2259c2e705da12cc60a4191a69a40d207fc6ed032102be08683c300f215cc171858d0b0a168c1d282a1258648547df80ff0a720cb42cc86e70d1e08b460a8bdd15e62694144825904c64ab405785a9a27a169622c82408b4714cc2aa44b190ea440c1e984b1087916161e192c30b0a30542ccc2cf044a02aa2c2c25904c616122c6ca3705ce08ac1168c15048e096413187650b0a0bb4399872f0e5216342be8e948b1b15dc8e386cf18751616751857d921e15522b9c3c3044515b6339903a8ad304d482e4567a08a4d34830410da03e40ac812810d046a407c2b386871c3e01e4813845f205615542b492251fa115a604e845f146e45f42bb82e31e4e1d940458bf90e4e2fd22b3d02b05423efc70f85551e26407400f85331fa20bb46dd4533a2ba1a24373917d17f604142bb809501161e24359410da04a40ac0868234899f223421e410d8dda40ac18c8fd10abe1bb4813809d02de15bc51b9215014614cc61986050e36043480e82c7099e387a2afc3c7044514fe12a92b9158114f6377842a89a71bbc269453787821bac96180828a6327ec7be45238b922cd2041c0831ef90af67c28f7927023e0a089c6ef1a0614d40ee84a51816109c21282bd022647a430280468a270b3428e91268a133c9c21d888b224643ac57544f985960b02273c26b156e083a226d04b205e09949c0844d209913962068d9489a31ef489b88770b723fba259c2651fb9129e132844c88ff4e44641444d88be16dc28b85ad23d61ddc163815e8843009c2104215800609f20eec53503ba08541ef862d1751076620c853503b2352c25983de88570f049614423802a38ba20ec5bb22be276a1d8c22f04b20ebe2b5889b04810ea622f83dc871b3c1474a8a071c1908d6339902080630964018416d8aee050a0b4d1ed268a38aa09ac673209103ee7108f15140e3a8a078c2650f4a03a2055c9db01f616ea03cc07903da02aa03cc0ab00f240f4078813520aa05a48238343047e389c5998b231fb105a681e813520aa03c40558343048a389c7ec802102d904d681e80f1015605a409a904682d340f4078812f015501060a8822f008104d61a18e27081a01e411f816916661eec7ec412f847e08d2078c0ab00f2415c3399047068608fc7138c231e364cbc7bf40aba04603c4055812f20aa40c402c8e27026a411c172c02304030cb4448413580b2389c03c8d21048a151c7ec8f7f05aa44642908f95113904be81180f1015604bc829903113f63dfa097c3c1151d02ae81180ab20ae03c4253905500f2348420c85471efe14fc117822b0b7e1a12055d057094e03c4811827d1efe006475480ab20a609ac97382e7183640c2055cd4b083234841e086890dce26cc15a80ab090e0782078d023207a08040789053025e415409a8b8b1fb104d6172904700f2154c34b9030825f40f41d79047071a1bac078905300f21d6c09a8247048604bc41689290a2e12941d443afa07a0e3437580790eb6236c818823504860ea4252851715ea20ac6288f7e87530e7c04a847f04590e36117838d208e04d65998fd900f21d6c3428407026a1eea1c6c22f046b08a43758ae30d820642078c235045e0e3482a80f1208e0924713836f1efd03c603c80f120610e3611a83410eb609241238243151e1a2437389b31552066404a8a4f0f0a1aca1a0c6eb06130f0c961423580f22ccc7ec823520aa147417290470f76101c2b542e580f20e34415885512fa40c211ac6e715c50806811820120ae08d4253812f105601e409a8af500f108d611782351c4e08a43399047084636d43824235845e308c78d8c951799080682b902320a6080411a8e27094e0a8612484230ad508d603c90550a3a08d482990570102411c34486e7071a20ac475820f04b2) (q (ReplayFast.packedGroup 6 0x5046fa42af884a0ada151c1cb124d095e1e09134846b145c0eb4037806e14420f8cfb91f762a3c7db41eb88c228d20eec59b214d064633990b282c3172c568415d803209f20a9c2fd0a2e0f9c22c88e4826b11844ad4113884e12e2070c01901c212e2086c05b1fc903ee33990a0815f006423d91db13aa03841f14091905a1dba047c1eb1b1101fe79186731e31011e0488079008e02bc04780fb021a01fc08985c918060cb402c8e250042224429b904c82273f5c0ae80591c1901fe09a8059065a054c014807f1c5230b442a82c305963e0203fc32d02260d94448807e82a7412471281130042224482641359fb63f5c1968059022638347ef80231121043607d8079015e04342768fd3205e1104601410d81f6023c057804701223f4c81790330dde00a41e081131ef240dc60e8265071903ee03c80af008e024408680fa82470cb418f410d80b2034c6908d4b0a8e126c6b581dc81f73f4c02c80d31c42110457c9032816f0b341fc408f815e011c04880791fa240740479025177e02dc810810d01f6387a086c0b715f2408205bc553243a0a8c1738db71e25023e196809100b2044c70f8f77011e30b466940af808e024403c81d101ae0a240a980af016e04340ae805903a20a244b284a119c63792086c3fd0b924abc41f883d224a156c8df904d0a2e2f5a05bd04902ba016471440af815e40cc17c92e7206a17240a9902f03a20a246718f1509421abc12c82630482122c75140af82a6074414490252042407423e8964808f024403c82e3008e02dc81590391fc202bc27681d5021a161c82785530245043654880fb1c5d02be81c810d015e413a086d0391fc20cb40f89063222221546168422816f01e405b810d0269048e19685c9180904360c880b78246011c0488059016e19cc7eb810d1de23892091c0470246058404841f183b200540ee416180b2348420c827d1a96006431a816103ba07642ae804f09ba0a1c05183df090e0af4259834d183507767ed82b317aa38a20b0d0331ef23f4c7108ea303b230b413187e1206d048e048901d1e4e3f4402c81611c3d011e0488123008e413c81c80af82ba02ba023c12300f204d40488123008e08d408d805903ba19cc817900907fa061c7be8e2513de0b0c7538855192a1cac78c41dda09a40dc716815d865a0572023c12300f2011c09ac673092d020e0118551239d011e0918135024607c4023868f010505760118802808f45f4048805905c61bb40828b210a6a07745cb8013084a011c0ae86050c0e006438a871b22f219dc62282290d764a241a68ead086a1fe20f8c2350247048c0c8c079082e0242091c0910322095c0f890330de2416c9c0812284af024481281f18aee34820c8c1d9002a0acc8198e291006007c2e08f1c825300a429141238856416207dc41b23fa105420040b78ce640ba057c0591c5d02460488191015e01e481680b7207603ec7ea85530546487463e8f1681f713b417c81d1051236dc19f40b7815e02448168079032213b40ea8bc705c6187c12280b7024630d205bc2451faa0a542bd81f1161204a461a4091812202bc0c880fb19c60a6405b8d7d0052113207dc0fb057e02de46d915d016e0e7c553809481f72ccc0e8917d17f60abc1248095016e008c0138de4816f1ef449485170a3a12944179036812302bc03c80fb0122110c825409180f203ec0578191016e024207dc0af0322024427681d500f203ec2e482e3205e0ff44978513151e413207dc07900b613b412280fb27260d047ef839b065a30d480a802500423abc790839d1c5904a6094812b243903ee1e1805b1fa6172461a8025004203ec2e1888f152502de12284912546112c01287bd17de329422f8f82812302bc0c884ed00f2408412281d5177e407405b902708be024481486eb0a1102de80e83c305c63c9c7df8f130a722c2454790290a3a156c6e6883d016e095a0c8c0af03220da418c867320890c6603c83190ce6418422f8aab1c5e09245e68c23184a3c8a148c29122b50c663398079063213447178249184615ac791840709c3009c0c444d1804612c62068188832302bc03c83690322413c24bc3cd205d110e4808894832302bc03c81910885123600f8c34888741141e6902c82d312340b44191815e110c03c81910ace0f3403c4491a69a3f72225d34d1e3d110e22190390a860b2c7c3444380f202bc7df84430b920f3478a936f1fa5110e03c84ed00b60f0c8be86e7242a457434492c317f61bc404a87850d661ad422c8259088647cc248864f0f3230244ed4369815e40ac03c83cd20390c7e00f8802815f02bc18f903f204a01e481982b306d2412424b844b20b1125e9c084a720b5112e22582c91fb5112e17c81d119c630541448f1d04b212842d44369a0660f0c9a6854320b20b34547905a863f0c7c05780d71faa0da481d902d0c3e407c7bd82cb19b10da62ba88fd205a187c5ea8e228667367c88083dc863f02bc06b8079063e1bbc1e3833306d2112c24b8adf105621545e6895905964b0c92a4497865a2eac4018249089b008c706444b9fa600a43dc8bcd07190da61b4844b089a0ff4401802117623892226c6ef0aea28ac20188fd0936101c2688021271a37ea225d38d1ec90da63778fd3205e15d4515840311fa126c2038e2100421342199cfd1203a3c9c5d582491006) (ReplayFast.packedGroup 6 0x382a016c461220e2a4a00ec1310d6900560678093003a00b405e80151e52348451b856f04de07bc02382071e69013e5018fc2802b007400a804f00a6007405e80d32115013e00e8053002a007405e90690aba00b47f48d2104de151c2808046802b0074029804f003a02f41f480d30aba005420c8d211cca2bbc2a380df1f8609bc0998046809f0074027805380a603bc20188a5095e04ea027c01d093e1c7c00e804f0832022c5778147018e34840df80030aca15bc28284fb0dd203b4051861107bd013e38f801d017a011c1718015083207640278aef05c2051c0638d210dce1ba400c85650ade32641438505067a028c1ef84590c2205f41df92990609027696483d2803b02a400e80bd0126027479a80a920d23fd40128555037a02ce2e28ec4815302f4049809d1e6a011c0a180931fea41a401287b9107e17145e68a4b1d8a42bc12c857c813b02cc00e80bd012602a404e8f5701663ca478782ed232221540ca87b88167024c02380bd01523ca405991c702da07cc7aa83a3065e0b341738a13045e2daa059c0bd012602a404e8f571e523c3c1978313016639ea04ec093017a1bbc0b88309013902ce04980bd05da21a45d382590afa3d4a054c093017a05dc0548fe9003a024c05e8047065e15dc0b690890806101c8e3907503e60e8c17382c510aa21d46a88f8e815302a405e8177003a0cb410d40a98126011c1978177017a0b8c10d8577238e100c0f983a305ce4644519885505121ee411480b3015201444b7421b8126496470b8c9506163db20bbc0bd06aa086c1b380bd02ee0094049832d26e21ee420782ee84370d5405e821b06cf041c049817126e2422a10dc355020e05c405e809304364dc41898ee686ab024c05e804706aa024c012832f0f72344442a908b058a15d437782e70afd0d5605e8093008e009419787b910aa0b1417383550aea1bbc2bf4355804a1ee4415809305ce0bb4115822f18a23f0a1a7c2cb15350c9619891428627098c60a82e725350c2e16582ee813b3cfc04e8f5281f30cbc2e78ce6805b15dc998802c81171bb404540c7809e340c20c86bf0801022e0ec855d01f100b68e38aef020a15dc016855d0116031a0a3c04f028e3484374828681370254149809a81f3487c07c41f38c7a2fec0f942f391ea119432a80b1249102f605e80cf847e28dc114820502ee0bcc8be91c702da1d9406742f3840a005c939823f04520e0c17d83ab061e0c5410e82bb84da46ba15bc49b10b10a8600f820082cf0d0c0b3403b804200ea0e7c3c9061504be09781ce853b1894062415588f20552086c2f30b050136232804c80e30434971406f80e201ba143c52d050d04ce00f813283bf17740ef4225a1621bac859422383f60e9a0fcc1f9069d03e608380f8837f127c069836d009e0764376921501f105be5f5885881f30eb42ea829c817b10c405e80f9003a011c38c81050aee05bc3368171080619ec5fd933103e61e6489d82250da5022e2bb802d0aba0aec1c3863d0115053e64a885481f302f421880f9008e053c0df8f07105e1c6400f82491c1d06fe0df882f0e3200841248de6837f0cac29d414f8a72053c10381bf0a860b2c7774207946e0b8c0ec80d31a4210646a5804f242a078417086e70d8e1afc143822d1a060f7c17385050c222e9c1df817c837f28dc19585cf105e048c38c822f049206fc2aa934d202a193c9588e1b1ba6081c13c414f87c62a4438c82490a860b2c6f040f9817a03e4417814f1e0e007c92c8e0e829f009401092591bcd03e605e882f032a155407c938d029d06fe8a38e12832b041c0b88025004249642aa8df7037a03e417682b6829f0a847b940f9820e175461940bd81f202f40a1c57711fa28dc0829331018f2fec0a781f3062502f607c801d8aee23f42bb8143192e471c063801c811702f42ea8070803b45f42bb8d21146e04141e3915d03c22fec2ea8533011602541bc82e1070e06fc3058223003a0a04007819506cd088e0308355034503e607c8f251fc60f8c80e81071e4a3f8c0128a3704de41942aa85d5037a30cc759906f08c22c647c440f9886203e402383b1044628ac24d85cf226d088e11187bd0b9e0cc43dc87b3111e242489b883f1016126c3f184bd1e71088e51b8223064a076469084191a96013c24d84dd19060a1c96243258b9e0cc41f18e99202a3fc2111c15d07c60f1c7f8934d1ff23da4111832506310f8e198853a81f3041c0b880f9076349641cec39d1bd20094708439d803e008478440f9a4b203e451b826fa43e041c20c8d211a9609f42b7828703c2000c1ef85d504dd03e608385550baa06f461980f91baa38f4131859f269a305411782cf1c8903e607c84190f7a223c6908a3708024854143849b22d20f7a07fc107169503e608380f90aaa17540de8c331d82427c13184fc81f30e743d987d301f20c6434480ff060a26a4131846118810e760de855481f310c42498281269a457479c8ec901f247220dec061020e193c0de85d501d908d611a924c8077056401d439b9d86281c71f438d8b960cac91f88ef1a62339a1b4d229213d095e0328256869b42940828ff2846b101c11a430b861610dc28f90b6868308bc261433f8ce6392218fc5bb1ff10c663de887721ea0ec487c42bf9f4e1cac74542bd8b764ce412042af93ae122c15742b79b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b406a82170662173c0df867303d1085e3398e6b004620bc85c41e99f920d5c77641bf940e017c07a8011125e026452b82a282db011406781d5177e3e446db82e703d2409419882e320d624bc8c88a0710aa158475d404f808a033c027816c835f2b7c10b404f83aa0b8c6db8c23008e0b9c11781af009e172c0d88673037d013e0c8832b058a2154892804f0aa24bba0d7cdb705ce06bc2e581b10ce63e94724835700463b3417e872b0a3e42820d7c08306560b1442a87b9004606ba0dfcfa506620d5c4978a071d9906c60d891608107173485980831c8105b606780451b6e0b9c0b641119f1e3fa41988111005238d44d783751d7105b602380f7047a04f61c6805f11de301c1fa8551037d03de834908b0aa21a42067c2991afa308c1178db705ce04f4022805519c6033c58b80f702da1ec43e78dbb1f3e390c272909a83933ef450190ac81ef338c611822f1b6e0b9c1e0816d15be20ac5e68dbb1f3e42d49148a8f216d033e611822f1b6e0b9c14c91ad00ca033c395837f033a00a42a988a90396165c068849b01ee0de489b419d870e0e8a067cdb705ce308c14c8065019e06742e48387168e3a6489b847109360c7a0cec30b1fe9035633990e4819f00a42a988a90396033c2cb40a9a26e473c24d83eb0aa2035470e80db007d015614c91ad1b6e01940228055015105b64178ff680cf019c7fa405583ce01940228055057226640e4819d037605b21d1cff1229e3da21c5c32d09d50e1e2e49191105e487442a83f511ad0dfe173837f1fea3e7472090990aa610340db437f85ce0c2a1bcc5b90349019e7ff80671ed90c2e8c888550f722b7c0118e16827b0a6409e8d7d03d338dc0118169905e41aa088c553022102a618582fb0e1612fc1c280a8827b36dc17382991afa05a467181e90f6e36ec3fa8f891c6204f47f14169853236dc1738c23047a05a439591910ce6215c7cb8d3f20f505a66be806502d235f41b6c1e9105d0116022870e86cf14c482543378bfe0cda09ec55302790d5e13183e086ab147c96e433d84c6292a19ccc2d17990cde7db8edb209606a42e6838880cf0b2c4e58d3e808b019c25b8299008a142a19ac88121850c368528fb513f64372185cc7f0b2d0b6616c871a861300a42a98ba0808b03540228228834b0694335819c85730ae42ef865100b907260f38065133207240ce40558c9e19642c0805485eb1f8c45041538042054a0f1c10503c509e6065908681e7008423840a981e602a212ec5cf15a1047e1e38105246d004e3778019020e004c296811f0716176c12e8483066d047e2b88279023d0bbe08385dd087d0bb63ad866d10aa241c16292610ee90b4632c86510bbd0ae631685df0cb21602153c8db0a190a163de826790f6223c43b8266809315e417c8b3300920a1208ac3c7133204541ab833505ea0dfa0c5c3310f7a23720a8c57903a209bc0c584c6809301240a8427584ea1452151c35706710a1e2dc8b96850b1bbc2bc82a684ff008c3d882d10f9e151c020c2f900822cca13cc425050909be2bc838a83c71bbc17c857903c5086e01380231bcd081e08385dd054907ce3bc826901ba265a0f7d1410ca907a601180291c1d078656f8269189906fe7cb902b1d7e06fc0ecc5cd135d06fe198902a82b71a340318157087e056c25541bd8032018424492ce832b37840128df882ef0cec1614173a48210ea0b6ca57066903f622c85e080a7014c20b80ca80a705b407e80cb079a014a07ec0cb21f649641e68e0a80a7032c87d8015055a10c492c9351008e014c0918f751e06248c8be81e701fa01720b6d259019605b49518123079a3d1a0b8c5c9091905b61e68e528267098c0a04131861a04c207ed2a9099502a6032899901510076373801d048103ce2ef86070335032e07980150266496471b80cb02da127c13e8003105e007c0108f2b1fd6079c8be80fd099605be14487a681fb03f4114416d802a04cc0798ebb20ee118492c8e3717de007c7958fbf02dd03ce0ae8015026641dc15692591c6e05bc0b88feb22fa248c0b980f303ee05b400f817682e3005492c8133211d05be00a813320ee496471b908d08be2fbc00f92a31e5505b62d28bee826705b4065813302dd012e02581e0826704cc00a81230626170473e41338266005400c848b11ee0f9c28b812302e20b2c9a485c11e2105c600a85c11df904ce00a827d1a96006424d82b925b23f147478133179905be0b6816f271a0054091817082df00540b7934d04ca4b647d5417da5463d020b8cfbf1df905be0b680151f8a14a40b8416da4b200549c68e048173007c05c82a3226d032e0658431008e4584881816e819710c40239259002a05b471b90770196423479781779f7e3caa065c32b08be30448f980ca82db10c4023925902da4d348b081770862011c195816d22c247b422c8719045e09e49584177802a399c64a8171a5463d620b6c431008e005455190cd02da3efc7a0416d802a49640918e4e82d3079c07e4147865a48620a0cc170281050e1318254805b1724230802d248a4a8209dc02523ee4764000888f107e1f441794133a20623d2098c1f702d21ae2077c5cf06622d0a06fc5cf066244a2069c2651495033e27f80d0818f0a2497240bd8b9e1f8c4054015a5460052054c2fb03d20692045c27f1525014e54885430596) (q (ReplayFast.packedGroup 6 0x2f32071c4471829035633990bc8123008c038c91307e644e201ac2990069013e165851f0122084a01ac1e718fd00c69518c23045e013c01a80710062429419680e28063308c1178db705ce01cc14c80d519c603dc8568ff700521ee43de882b179a223c1078031216903de8c888551406440c3dc8adf07ee49dc92988591fb50356611822f1b6e0b9c095919110aa280c3398adf271101c6027807300e2035402340e389d63ed206ac035009e41ac84380c99b6e0b9c8c880f910aa072c88180a9856e1272038c04f02ea00d483f92e3005205a201ad2a30326013c02d8009014a02a403880351b0a425c19690c10b9203240239161071a4ba44049103224a06140c1843b087a238431183730bf2131407b40c980b643042e4832d02063e9c165920b0586368c12c88551d9e440c06a80c5933610ea01ac04f00b603140ba8bd103aa0b8c30f82991b6e2ebc173803502ea016c93680fa806b00d40ce40c5809e016c6db8c23045e031484c812925f50316173838707163ea2038c0a90326013c02d800920ea41948398db705ce0e3490e855300e102a60c980a91b6e0b9c071804f001203140ba85cd03aa04041c680c91fe604f408c40c99b6e0b9c004838d02ea0ff41718c23045e0a640028ce3028a3e6c06490ab093a0d5c26d849b046e12fc76190a9099e076c51d872303ae12b460641018b9a040485140c5808e040c06281091f3609442e480cf0233016471f40cf9b6e0b9c06780210396138c89b41099b6e0b9c0069191065a172490e885110d204b4481826505960b343ba872d03e1031608c90a2815336dc0718193009e02a40ba81d505c603142958331026e05d46db8299021249b40a2849d0ce6126c42c841d0293440c5e690bc826f042493681492166154460240c59b6e0b9c052832b058a214487789030b9a1a4452581c70eea15442a6825b018902a6611822f1b6e0b9c0238103026e06dc2e480a90aa635ac0b9830881532f9c02c8c03184608bc26d8ffb053200340048b4701521ee45478bcd1ff106de7ce92ff037e154c4568235036d06fe02c8e40826f36dc17383871b6e0b9c8c8884f10f2461442a9125026e137c92341379b6e0b9c2a98029026e49340e58517093a075c24d85fa82e7072c271415383ee4cea09ec00502a5040600292e922c2145c88183e708b2202c7d989fb06ae0402096c0050586449c42a8517220605ca08cc32d000a00247d9900713f60b2c86c8da305863b6442a848b0fda0f9c28b81c1023239540d3932681ef04b42c781f881c7064c6db82e701c6419c83e85c900cd038e0278193037e05d479381930b9a36dc173804f24da03dc09e80e320e106fe6db82e7008e040c0df919110aa2b7c1c392de837f3f8c7c48553195606c602c8e308327013c039c2991b6e01cc25b868d25a6064c6ae84c882870cb40a1419d86621734052916119ce21a42278809224a0ddc130825b03064b7414785f90a3106363398ecc81c736342a8849b11c2246417a8c0701c61a2483640f781ee41f20b6cb1d1d8d05ae13c906a826b0cb45d8412b8ce642e2088c29901e703cc0f380d081e708b453c838501a103567fe8a911c950346032859701a213fc114404fa546013a067c02102b20eea02acff713f64062027c04f022201140278055019e1c7c079804703aa35dc17183fd025603547cd8cef19d645846038809220644940c1818510b2202c8df85fd0c4e13142c783fb031a04b422782be81ab24bc1ab80351d860e6c39590970a3e035417e82f900423fca095cfb3006a428a079c045009e0154067829502ea019467182991b6e2e0c173812b01e63e6c7b5832d1522113c4348e011d16096404d801101ea31ca079cc23045e36dc17382990e3e02942e484db02da05ac85486eb01e63b0c39590970a3e22546e6889f214d03ce2e4813504ae10ac71f80f3214d05ae2e482cb065a05ac27c921d241621442a7825b120603143ba416d94063fca095c12b1f6505ae16584e8826b04d484b412b9b3a428c80382cb09f2215442687ed10ea4494412844f1db21cac860851f03fa084c1ea83d30232152c26686ad0c2e28b202ac04f00aa044683f8fb509be4292064c331254e246461880c9177622843f1849b0f26072c1ed80d900be0cda02ac04f008a01540238db705ce033c1fe81111f363ecc1c6886900be098c7454111809e01541fe82e3008a011c6bb81d50532033c1ab80351d86428c02f872b212e4cd428f849b1a52460a02ad22d00a903561988a2d114243bc6004035814a0b2c4fd916118320d3c5e48809224a1ee4428831705b60d7c0c1818509ee240c607803502561dd4485922b03c9033e83e85c91b6e0b9c066d06700cf0cb48c8885510a2440c8778903087a10ec24d87e3097a4202027c04500ce033c02780470e3e07540b68db71846338c173822f066207242e780cd1f3e3dbc54888691c0a098c0df8e8e819b173c19882e3019a0d5c7638ff7037e05ac4208e42819b173c198882f069e458401488511012440c8778903030a21640e380cd0ee9019e02780cf008a011c06a8db719c60b9c03381b102222c947b441118b9a0d5c5928e990e560672033c5cd00ce3e745b68f6c80cf17341ab8c0300ce1cac74e40d5808e0a545df82991b6e338c1738111164a0e1c7f1404f808a033c027804703aa) (ReplayFast.packedGroup 6 0x14741968039859a44441de8855080a1de43f6887509d6354408b80391cb102ce059814b01e6044408040f39cb6007c07941118032044c2da9131084a06f40d04101a702412a079d0e101970cb413292748173012c19584111536213441282a881671674004c68d0011023e389911080eb023c86f4053826a012c18981231bad012e00a805300963cdc04992591e6a01d473b913f073a105c491917d1e624d341d98f3901723cea03ac0151e6e2c7420b8f308097014c0498075019600540ae80b3215a4d3485a92591c86007c64a8bef107e116402580db82020902025c01507864b0c37382bd0de24e1c02540cb80a6024c03a815d0166032c00f913f0f7a4c4428f8f9c8197014c049807502ba02cc92c8e41269a391489f83b3073a391c491917d017345745fd8689026102ce92c80151c7a426c00f80f280eb024c029801500ea02cc0b690ac81670f2405c801f227e02ca05cd25901b6390203ac0530126496400a8075215a390c7638137093e08546a5849b003e115c190833101720aca03ac0cb003e44fc3d880010f7a3b1484c87cf0fa2229c13180dd08de348403b82891f3a151c97e80750451032e92c80cb1c7903ce89f90988197496420b8e4080a7005407980530196024c7a8405381e6024c92c811102ba045487d8de11522014c1228eee80a7014c77d41159e7e37ac0298a91048a3c2a088c3131cf6373c0298a91048a39c2079c0150126496407980cb0246397a085c6e7011903ce091809324b203cc87d810b00a620bc12281948217496470140f38ab20cb4726827d01e600641658da31bb103ce20b8e02807f007c01f40f182f23b0a070c25904c61ae42458ec281b7496471e8b1d1ba9036612482cf0ff5034600c82ea819f006403089d709160abc213860d07cd03261328bcd182a32548ec8e5d05f2385201fc0dd007d02f679b805b1e6102a622c808c801300248ed847b01c21152047c05b2189022601280211bd901ce37780d0809b3ecc9a38046806f00d4018804d020a041c0048037052a01cc14c8c2306ca2e7411780db0112023c1ba8b470f721ec45e687cf1ff23e8401d8e44811f3a6407b8ec8811300c40838045008e0a640828035052a3f8c7c490691d66173c1ba80cf1c6101ce0368035006201340828107006e13b40398431008e0a646118365045e023c0bd80bd25f2173c1ab407380da00d4018804d020e00dc611804506ca08bc83480f3008d0136018803500e600dc37783c7011201340648c23045e02a45038b4701b203dc07892c31f42391420691ca81e33e6484e8adf0abe20ac1b440d99fe23da470880f106de3fe42af8ffa81531bbc0548ec101e20d9476440a98dde034437783c701524b0c84e40d181f2170c28b888f0b4103260268089006200d4039803720ca3f8c01486ef078e166c961906c809b0224018803500e600dc377872b0532308c2158b83045e0a047c5808f009a00a409280bd835e3b22054cbcd0b66119488184e70ed610ea026c4471d323fe47b48bcd009a11943ea82c7082601f429a810a811f3acc7f1906d005211941348a85000249d424d87d11e4e01ec0328d54811300c401a8037008a41a402280731fea00a40928365215d00de01a8031052a00dc0448107020a0a646db804506ca0b9c02380c9089e2e9c0948ee306ea3982044c2991afa00d401b8c23045e36dc173832d059246444268825006201cc6dd802318a237e2039c049023e035c02491c4806f0a646be803519c60db201ac073086200c401a8107008e04140048037002a13b40449067069a3e6c2e783571d860a646db80cf14f238fc1c28968811348b40398431006200d40838047020a00dc5a387bd111e02a201ac037006200540479067053236dc611841d1afa08bc853826525620c841fe91c5006a0224088408f80e610c401b8031053236dc611841d045e02f406880470b9e03cc02f80cd093603641b8838507321b6453c866d011d03ce1988447256103466db8299083a02f48d6829100e600dc0328035034a165c2dc849b019b10f43398148817b08f401bc073086200c4066803681530a646db8a79070a02a201bc0d100e6308c1178db705ce0a6405e84310062005420e8a03006e011c5d38fb6806f0a646db841d017a00c400a80371f724e047db40d180e6308c1178db705ce0a6405e8431083a03cc0238ba714060342079c2991afa36dc20e8c23045e0b9c05e8031238a00d408880890642280c2d980d18ce63f3205ec11500e610c401880bd019b041c0828047053236dc53c82e7070a127424d832b11ce0b1205ec073086200c400a8db705ce02f401880731b6e0b9c14c91ad1afa0a4403291c5006a036406881a50112126c2dc832111d102f6023832b058a21544289103017a19cc06640bd817a4252066c5cf019900de0188299235a35f46db829100ca47140798035011206941ac837d0e1600dc04a4115853210746db403780620f1c503805f0dda079c08a81bb028a00dc1a98484828b079c0cd407380620054022814500e60114611822f1b6e0b9c0188015140611ca0a2c191214501ce0228031002a1a8c83e404580e6011209ed0b7039e3e7c16a91c107da1c0209bd0c70196426a096c15905022822094d161154630b4809410984ca1a7a080c25904e609ec1cf8c1481f3170c0f540f795be))) (q (ReplayFast.packedGroup 6 0x96433990bd01363b32031c09b1d810096025800900c6009479a8de9004601c479b87bd10ee19cc79e86ef0232496c7988c4306ca3ce208cc7b321de00044128f3b197e330c08c842b1e710096031804b0012053c0128128826f12842068cfe804b2fdc447802502a2309441f882b17ee235443b888f004e35bc85890991556249409b90af0ce60d940a5415197ee223c0128e40829f04a4031804b00122fdc612888f107e19cc06981490a7a052e01290b282930094857412980c6012c0048bf7184a229c41f852b15a242b40418693038e30bc7fa4117a15e058485a4063809600240318de9022e3cc479d8023197e330c00087b31556209487784591496046412c82411e71045e01187b321de04a4078c9a915c9018e025800900c6052408b8bf710ee052c078909d21762ca47d0414b984a20fc525825904c6111c76085a5155505260988008822f045c7228c25107e292c12c8263013637520a2c26304ca375414f8e44826f0994572934b08ce083c18182d30df60a2c14691568263009c09241299e720a7c19e8e7682330994572825504a6083c18182d3064e0a6c56640638096002401387b9107e04640018063025211e41bd83e68253111c52541198012038401387b9107e1a3452580af088d045e01387b9107e034a08ac0af02f23b32089c3c50ce6276481c41018942009c07d840d031204aa07cc1611c85038637381548167073c492404b801202cc025804701c2011c79082cd2702014c78f8e7301e31a2c240899d0dce0904359827b038903861e2867311da3c8a05ac29d0315012e0598009009602cc0048911004637c48b091251169012e48880290046378c0828151009502ce00480b50166011a05ccaab0f02300a05bc51d124902d600480b3016a0f140048c5505961a344ec86731f0d02d605980b718a902ce6129160811f39a420690ce80eb2b7c01c404b8ce637da01cc0231bc500962508858801300240128039026a419a01fc0ab045900e6004802520ce38cc8b9882e804b002400a80251e4a41ac049925920d205c4718401da42a0072012d259002a0024049816b004a048c2ac8f28804b156471a400980ea012c01c802521463ccc0048f9b007e041c1db8e3f003e32543de87b7105621dc3f5808f212e02cc85481871aa214946a2922881671bb42af81dc811f03fc004403fa14640bc1fe85cf007e007c71f8d7d05124b840e380b5085101d601c804b1d86098c01290a300123ccc7cd808f020e01d471f8c9517b220ac23291b5214e157c85440759f36098c02c909708c2170c07c8391111e145c85482871525009602580391e6600242768f9b00ea018c01287b9105620fc34680b31496470481780b9215102ce12c8265214e026e2408240804b009400f834d0b3a38fa03ac04b00723e6c0048f331d86098c346808f020e177403492d100ea11648548bd90722040471f408f9d86098c7cd84ed205e0ff417181a908ae27bc01290a9069a157c0e1828114e900fe81783fd011d006600f80010fa2325441580dd04c611bc22b91fb229a2f6403b828b051a0c8c1818469044500260258039214a3ccc7cd80090166428c2e480191c7e00fc84b851f1f8228b444a8cfb1d86229c853845900c200448fb8ff317f629a40a9809a807f046400cc5c9003e32543de883f114e223c8df8a2d0876145c84b845907ce0f7c00c84071d8613cc01f40b3a14a02cc71f806900b2425c02d851f0b3a3b0c34685c30edd02ce0348f33214a007c3de80e1212e147c05940e19e6603c434680ae8013012c01c8f9b214a3ccc81785cd07fa0024851808f003e38fc070810180b2425a070c51f266a02d48c1408f8f6e0e3c98d40098b9a0d5c7618f33011e38fc2ce805b0012425a047c5cd003e32543d69275120e147c13287730d1a425c853877701c100e60258039271a3be201cc1350072012c9c68e0105423ee42af808e819323d493f8344807304d402580390246395a01cc04b007204042e480c9003e32543de87b3226e473c41f8907114e223c24d91bf0876163c2fa832d097a0c743f18da481930f3472e832d0b9220bc06480251cb238540e8828912ca205424d87930aad04060918e5480a70cb46d140398072029c02940ed972e14bc137858b098603b412382dd03760b6c0af40b98bba041c03ac6ed04ea2e5a029c13500a6012c03a80b901e7048c70040b9859602e44ce85b901e6040472b801f12750406165851f261d03ce165832d1c96053c16140b985960c3419a87670a3e018c059c68d0edd01d60a58075011f3edc700832d04ca007c93a40758296006423d83e7061a145c165880f06ce00245f040398096014c05c807500721a2c240899d25a216e41fe904d059a482c04782590eee2a7a01cc039076e02ca01cc10101e60b3419a832d222200e4428852521de36447db4101853e0284059c1012099028623d85dd03be07fc15885bc80eb02e4025805300c60f1405981130b3a004403a81150d16120494e899d0b72045c2eb818f014209ec139878f0d664b0c36384750de1045e1fe903b0a26412208ac2cd022a0cd2089c04b00a602e405981130d1626742dc811702520cb41668513224e14847d341298542395a08bc06321be431472d8b0b003e3a4a089c04b00a602e4059811301e5045602d830c8227012c1668335061a) (q (ReplayFast.packedGroup 6 0x9ac019404f8012009c0058025009e42dc03b80cf1d8e098c03a40a7852602ac0e94077a16e002401390b504ca01d660e8f9e809f002402784a1004e002c01280e108561bc4053807500ee040c5a5918d04c63b2c2e484d91d0d01de0ba8ffb1a1e172406784d9087a3a64443888501ba098c3ec87d1104a02ec6208077041e084c145828d08c60d241198222814f029c081918d16960e4a070c4a10ce6038403a80f101f2040c17c8b4b01c503e67fc8ffb1a161de42e48265087a14fc357888506460ca41458825119e083c084869b04660ffa078c5c9019903867228e491716029a03ac0270f6e4bac891845900e9029e70885531ad5013e005802502ea0024027808f08561bc405392ff1fea46345a582631d89029e85680a72161023e03480e0809f0024013800b004a05d402790b52176023c8ba8b4b077e034622390f4811f2c147d0404f80160094027808f215a04440bc8ec6811f013c0058009011e42c413280a71fea46340c840a7960a3e72047c00b004a0024346808f04ca340c08886f1231a05e474c409182f23b2a047c06900a3009c132804b24ea1dac601404f801600940048e471c8639043bc80690d1a051468186f100964634708404ba3ee300c46a85b90e2e0422005c04f0136012c0128009011e002c083809100a219cc2af80230dda2aac3dc87bd0b36099c2ca8f6108660bb4574405180461bb41e392c300a102466f586731bee157c05340519dee311c7a1400b87d2034433980911e823d7419684a70dd61d6c7ac92c30dce26cc136800b000e2aa4251822f048601440cc809505d2293c1b08e7c81a337c46f5914f1bc1029e2538df2811f026c0258025011e041c29a80d1001219cc2af839725b20a9c781408f8782013c04d804b004a002405380230ce6023c7ae8a8f0201029e6f885c9180603c2027c04b009e026c053855f0225013e04d804b004a002407c804f1bde3d4479f83e5022e147c77d4117881a008c56183d3257a3c3c43785470aa21f3c0208f56809f0f14027867311da3d72027c069078a19cc08c868b13b2045c1898e81090209047818259009d04663468673078a27647b089fb1e05045e4ec8f4681f3012c04d800901f2289c02b868902273d4c4fd8efa82033d644fd8efc81f3012c04d80090ce61a3428d80af06263a02078cde30626040c5a58dce81a71d6c3768715094a3d9a065c0270942135203ac553249a140c210404b8136012c00480cb0ce6034c0f1832d2222215403a87b881a70b946fb40cb878e37d401186731ec61bbc96180f11ebd026e0048083804e20ba029c3951651012e00480250096014c041809b01960b946f840cb8106026c8a282e5059a37ac0998c131b9e09940678df2813737d47ad80918046023e3db91230b924a9c1f99136810737bc7aa8f5100460b340948f3f23f639ec06793811ea5014e02980090106009c2508201226e1ef4447843910ee3094089845f08b60f2c874808f1b8a370418c842107a60b2c1a540838012012c0298c2510aa20ac4be80270f7a21dc86590e31cc619d44924053801231e40048027184a012c01280530106128489b8bcd019e17248744083984a20fc067811921cd014e02984a1004e44dc2e483131dd5014e612883f02863b92025c0250012024404d85dd0096032c029899d01a603e404140d3a7023d0a029c2cd01a603e40298dce81a7014c73c40cb80d219cc7b1868d05dd012e0698c790bba267401380cb004e1ef40258877021d032e2ee899d01964342069cc79004e1ef4612810110ee20fc069810f881a1774083892507a2145c22c810e81f31a3496884591555026e04880250012045c07c814b029e0cb49c0831307723d6404d8e7c829f1474196911110ae24a20a5c32d27020c4c1dc8f43013639e207ccdf51e8a008c4d48f5b00d203e43de868b0f6a1dba08bc00918f2045a04dc259013502360e88041011a0ad40da4129881a0b3405b851d164602044fa887710e6152442b88c522220c0467b41178012009c04880250f7a309443b88550226045c4928129065a0b0c10c830682532aac22c840d00d2016c339851f0d1a114c05c849b1ee609fc7e7411984ca2e1208bcc2510aa0cb40bb411390aa0cb410c8fae82030c4c6ef40d382863b5a048c02500d2024405080e101a626a407c938100a639fa07cc8811ebd00ce019877916cd02460698009004a0244011806901c203e416691fb1102044473f40f99ebe26a444040d380120094048802300d2038415087b910aa032c19682191f95024603480e1009637d4041d3811be5012e0138c2510aa012c038c32d2221012e0658e6c804b012c0128009008e3884038868d022501c678a8009004e1ef443b903700e240b45948f7880e3002478a8027008e1a3405785c51d4500960258009004a01c46f480831e6a024479b80230f6643bc0698f311556117c2af8f3881a71bb40694091812237a2069c42b01a63ce2041c04b00e200940048de900461ecc8778a4b0ce6099479e84991e7101c6012804b0012020c0388bf7184a223c41f80d30abe0522041c009004a012c038808301f2040409881170dd60b8c0ea852b066226d2080c101032103e607c8e408107309441f83c10a562b44856808314961bac13292c3022d01c6012804b0a360024612883f004e034c1988a4b08ae) (ReplayFast.packedGroup 6 0xcc0278f37017a014479a85c90ce6300c0258f3c80a3167477a8e770b8634fa027c1350015012e5e08f088067009400c800b026a3cc2012c04b078e0094019800a8097002c012809b0012009c00c804b009e426a025c00b0136009400480270032012c02780270f7a223c84c84a10b9210f2025c027009e0f14025404f8f7a21dc34482490ff635f4373856b04da0ebc1c18407062a46640fb80a8809719cc8508a8f005d010625080270f7a0f2c97540338abe00be96182490ff6036439c826c804b026c0128009004e006400580330f7a223c01790af0942320c1da8ec9076e05240234033804e04c4612882b0d1a00cc2ce84bb0dde0352019c5911d91009604d8019001600240208025213642d4856826509422ee2012c0410066009c3de888f024a00948574041804e010409290b4808300cc02d859d004e04c42e28ec880674274017c265184a20fc69d8252804b12841e583dc80330164005c009001600640198041004a496c798802f1e72117c621887121de222446182650876141c084402f86ca2852012c00b003200240128de90082008c3398f3d002600ba020c0190016002479b80411e62453c77a40418016006479b8033001200942e4804b0d1219cc79e8057019e39dc131804080973ce400486731e7a172413280419806463478440338012002c00c80251e6a01a4346803305de2852019c00b00323cd434683c5001237a401183e91e6e00cc05e925b1e62012c3398f3d13b24b0c79d80b7164621bc43b8f090f9e170c0208e770e6e0ad40ab842f1365012e1e28f390ce63cf44ec8f3b00a63bd2019c00b00323cd40048de900461a34057802f8b8a39da00cc00b004a0024017804b0032128401981070abe013c047840d04ce20b46d8845906ca19cc85f824104b247047d2404f86ca03ea019c00900321284025800b009e00cc2068db102ca116433980511d8e036c85c40518012002c02780190066128420684e0809f002400c84a1005e009c00584d521350066025802f0012002c012801900a201541b281910d1201a42ee810f05de4b444ce887108b21f4c339804e80ab1a2484c806905de03ea028c6891c8201a403a4019809600bc004800b0032014402a840921590156025800b00121264095804b09320024005807680a3426424c80fa80330024012800b005e012c0288055003242b48588081164642cc7fa8b33045e0dbc7ce40198012002c02586890032267424085b9039e02cc43b8873105a448c46284f50279006600480250016012c034806302ea02146ba90b71d8e098c8c68ff714f60062042c40d0d12009c02d80851d961b9c05b8b2310de3a643e7808c810b1a2405c8263231a3fec1a380b680c70f1437892c280ab1a2484c909b00d219cc85080551fe2463412c826300c5015660185b9133a115407e8ec080a338f472083c500a22a3c19f40519c864514723404b805e0024013800b004a012c2508051020e01540428285213902160048025001600bc025805100aa041c250802707d204dc0648ec100c2021407d80eb01d90216017800b0012012c02a8137004e4bdc84f4055804e38f4722845f07ba221487f88cf0ce639241ec8e47163237f2028c4a1004e014402a909d096242d202ac4a1026e426c2e4843d22062f32028ce3d1c8a390c22f867307ba392444290ff119e489c1ec851d1c8d012e017800b001200941f4804b00a2041c37687ff1c824264857840d04ca064406985170a5e0d04042405180961bcc017800b0012009c0288e41213242bc856867321660894132918d1fea1d6c5618c3f21e90146025802f00160024028868d078a015434683c513b201de339914f1f4901564ec812a80a31a341e289d901f5012e017800b004a002402a804b00a2041c034868d0bba10fc07d8673217e42f40298fa480970024012800b005e01540258051a162426485780531f39012e346804b00a242dc85a80531f3d0146028914f1f4101460348673081a014403b809101824b5a048cb8b217d01de0348027023a3fea025c68d00d2427484f909b0ef209940258ff1231a03ea02ace4100d21a3402a807585de0cfa02ace3d0067390c8a78dfc805f00240058033005e01542af83c1151e032c0954055801200bc25080330016009402a81070a6a0a942dc80d301990156004802f001601d40658f9f216a09948c680f700a901d609584a101e100be0198009001600940178535040e0a9c0c8402f80660f040178a8f001200940058033005e064403484790be217a45da85d70952076c051842707bd00be019800b00120fa403a80570a3642b48578265231a3fd408691f70a1a229c01740758012002c0c8800900160cfc3468009001619cc08a404f85fe3b32019c03300160024027807506ca1284013825f0d1219cc03b86e708fd023e1b2833e80eb00240058027009e00cc03a80250942009c04880ff011d024606483bf23f5023e18280d080eb3914132807480ef30747d240759c8e30746fe4033804a013c004800b0066023c1b281908067002c012804f001200cc03a8077215e009c048407781420b84140844700ed0246132809101424bca048c26505020b849798077820e01a42ee868d142e115425a814d08ee06e4287878b0b4e151203ad0b101420242019c0251c8e3904050808f05c20cec1408dd51c8a)))) (q (q (ReplayFast.packedGroup 6 0x3eca03fc0470dda016c00880150abe0d0c013807f0686005407283fd05c60384401902e81c31bb4068801501c60382072c6ed016e00547fe80c52015038e37680b7002a07344f981591c96031472c40e187c63daa041c15913e5011e0088047010601fa023c011008e01e405b855f068601fc81a902d026e3882023c6ed00b60044023834305c63904068807f1fea3e740ac81cd22fd011e008825d00fd00460048047016e0054052855f1b6e308c01b82e7045e0ff400880e1212e2e9c86140e1806a00dc00a80e101ba16cc86c40e1802a16cc85340dd802a0f1c03985b300960c6c8054011802a419c008907c81b70054799405b9932297402d40d990e20f4406ac3f10f65034e1e0801b001d001600291c280c30014030400b800a002a025c0050095015e002805681a300141eb4073800a01ca067c00501a50336002815a819700141cd40c5800a166a05fc00501d102ee0028f4e815300145cb409f800a2f8204cc00524a10236002870e810f0014043408b800a49e2033c0050a21016e0028514801f0014007404d800a067a01ec0a9001100ee04f8098807302940194029881a037401e4025800a1caa006c0451e6500160028029001a02e400a8025092a419a012c107002a12540049021014236dc83e82e70023173c033400d841200a40838039001a10c4023803b268e173c0128209006e041c00a83fd011600247459161002230b4700403b80720824004803700520054012803b1f4e458405b8c2d1f7238046df80111d15003601c800d0052082401a86ef0ce200dc083801500b61a2c026405b841200dc083801507fa016c5508fb680b7082401b8107002a0ff48ea403ba71a00e601c803b041200dc00a8209018a429a01dc0bf020e0054104800918460ff411785b2807308240184025804a04140144025892a00dc01c80cb011a00dc05d805b007600949a3935a811b00dc05d80cd00760232066c039006e032e7fe80c1802a00c205dc0391fe2016c05d80bc807300a42768039017a07b401b4039818200a408380b709da00e424a804701922f6c5fe883726a63dca064c0370049030601480150192001410280c08193001410280c5806a0d940184039807200141028034818707b4018403980a200a2013c0270071030601b900a817f082401b40bd9fee00547f940bb800a02e61028036805300141028030804f02940138029003e385205bc1ed0a6a0a9c01a40b583da00d2057c3f10f79029e28f87a8812b09a499683d510e21f4c87792491882094c90c80e50cde0dac4994087810e281a005c1a30016066a043c3c700d70d0c018404f82fe39ba003c009047e1a240048087012a013c4ec8007043e08840358228809f013c0048095014e09c427740a7843a0c5c16f404f80121a2413b824d009e087204ac0870d12002405f80a704da15ac8d480c30302093404a4087852e089c17b841c80c7005c031407f815e02d405b8087002a01fa05bc6ed078e04bc3fb84d2810f00541a18039065e021c93940b5802a02bc1a180391e2a490c1448324815f02bc00a8f3301522852057c0a9002a01fc921854124e502ae00b820481530d0c0f14039805200e478640a384760c5c10e40a1808a0022030c0611259027e62d8bfb012a0bc45fd8239045502660048ce30069014e00b82d70416014a02fc3b706e9004607a801100be173c19880988097012c72c40998132069c0c18389100e096444580c48123172404840898f721ef43d9883f111e1f4c044409ba12e496471e402f8ef200ba029c01700a5025e125865900b902462e68078811f1304340408d80b64022044c0030caa119447a82891ab24922042c461091d020612c82c7043901de43b83ce805f00bc0a34075802a403c1b2900a80df1a3408e40638f6e1ecc196809680af21d4881846101ce2a4a02ac0932131014e0d9821e809f1b9c65e404b9e96281c76d404987060602020c105009100fe30d8008805300a40444037806e002201ac035001100ee00a82ac80670824004403180620022017d149159100967f580151fcd004e14481ee801718cc0fa4009801600cc0129069002600ec7928009005e157c83683a9110a43fc467867307b241c2017c4a1078e00fc7188d7d005e0a2483692e108be40746d683b7234500fe09b867320da0d9483840258066002c004803b0ce601448384013801600cc01280091e4a00ec83484a120ca009c3dc91370f66320c2dc87d3111211642e7901d107e00fc83682f31d6619cc0099070807f027c15e837b00dd00960058033004a419201dc033001600fc834803b20ca3c94004804120d500fe005803320d600ec8328f25001200fc34683c5004e1ef4453867320e22f044ec8fe3230241ba01fd06b1c62103434683c5004e1ef443b867325ae41c44ec906e8077002c0198f25001200ec83480cb20d500ee019800b004b00243468f25015e06c401387b10f9e309441f8eb301ba00ec836842b08f2009201dc655051208a411686731f1208bc838803b1ac500ce09a800b0012086c41740258d12042c01f401989420e02005c00b001200640128033009e3cc40298f350096015408383b700e639da02ac71f1e6a3c5406b85cf06623c240149275064a44dc12d80b480970094027804a80a72854028c6ef0ffd012e50a80088067009400c800b0012) (q (ReplayFast.packedGroup 6 0xb9c1448018806f00140354035800a00ce00a90a4805f005484b402d800a00c400d808c805300140188205002e08fc11483ab014646a415d40258a3e4d5200ccc8d0f720b1c41f92b7043900460028031047e08a420086c7137d002e3df885704a602041604009800a00c400484f10012496400592a30022380c0918efa8023001400492a324b20f0c01880111c0a3bf400c8e8f00c23cbc7c04019800a002492c80111c0a4a8c77e801f26563eaa008c0092546496401280111bfe05c477b4011a54644fc008801f005a39ba008c02d1ba1002600280030062002402d8ef88017000c04980451df20026002800300620d0c0794003800a00c411f8c23000a00c40048011004600a400c80b924860a249398c5b073e0bdc1738003047e2ccc3dc87bd228620fc43b832104a6096410e82c706ba323400580b3006500a6002803103da001401886730052011c85c4029800a00a40188673229e011c7d24029800a014c0184025800a02ac0184019800a00c411f823115c62ddc4ec4011802200560028047006100460028031068637f4721914f1c7a00260618005807a00541e384ed00520014017801900120a6404c829500be00dc83380bd214e0ce471f40098052001400c80110012005c11f859326d9006600c8c23004a08fc01b4027804e4262012c019184636dc1888029000a00bc00a8035004a425a01ac015005200140178ec3003201148518c2300e608fc8334019801200a4002802f006a00fc0208f31005200140178ec1007a4274377801506861ffc71e801900f1010601a803f005200140178009007a1bbc0208ec91e721ffc02b90af076a0cca020c035001200a4002802f0dde010c73b83430ffe012c09b8ec4807f07b4004403580520014017803d002a13b405e90a701b63b0c028813b214500a601a8029047e0d0c6118041007e02d402c822902de49ca02cc03d002a3b0c71f90a9214e036c84b846b0ef2499c3eb8162807f00d411f803e808300d411f8041007f005c01f4041806a010405a8053808e03ea020c053031a0f243398040809700f46ea80431c89010601e90bd0086428201fc221008200d40f68035040a00d40148343061e0b7c1af835b032e046c173803d002a005c8d88289053200fc9728e3f1d86425c06d8451214d00fe029803f006a00a41a180590096010c0c6404b8ce6012a02cc03d1c7a4274760909f03e63cc2020d27300690096002802f09da02f4377803d002a02dc02c81ed004a010471f82e1030e3e6c309812c80af0d0c722404b807a42f40028ff8808711ac1348043089201f43e980d48087010c235804b02c6234c43a8a3107a1012e134846b00ae492402582030d3a02bc46a405788d61f4c06c404b88d6012c1e8805700c6486202bc46b00960f4402b8063946220fa02bc7690ed611ac02583d10816195423684d70f3e17e40fd80b1015a19bc47188c717ee0fbc315404b855621c443b90ef0caa48641b5866f11b2211c5fb828e808709a423583d5265a21c443b87d3249202545fb8042808302ec8b34025804a002201ec3c700720d4401a403b808a001a01cc05b000d0016002803c80531bb43ff80288067187c8a14005878e0104002803a80230334008402f805e107c019802f002a0cb40238bb1152238ca019c3130412028401c82cd002a00cc0088edc806700e41658033005e00540438a911c0100e602b855f06260cb4017824f04ca00e400a83c70096008487c8b752285015e1898015006600bc02b8edd010e2a4472d405780ae0b9c115822f042220a4887807080af00cc5868a12805f00bc0238036805f00540179007008e0282017c047006e00bc38f8053806a011e939816f248500be00a84ed008e03247b58c2909da011c0648015005e3c3480780531d3600947fe86ef10ea440c045807480a7005413180731ffa02dc0a0900c808f00540178f0d201e011c4048015078e026474d86ef1ed6037c7eb806501a6015c7fe4047802a00bc78683c701323a6c41f814700e900be00a8431014a01d4008900d005e0cb474d8009002e08fc940403b81ae047c01e402980221bb4574803b047e490c12682890d8209641b189bf05b2101c28b8029013a094a014d27305ce490c14480b700524b9484c4029878e004411f8029184649cc173924305120d0c37692c3016e011c972909c808f02dc9728e3d1e620484760402997f6014a013c047205900460088029004e1bb405b8015006e018c004906720e6157c6db908105ce1cf405f406380c600dc37680090abe00d46118db700e608bc1738067002a0f1c7f990a701960084062406780720cb406e4063816e00dc00a90971f4e27ec2af90c28053157c37680b7002a00a403180a900ce176c0b387610b11018e1d2823f0686157c05b80150a5e023c8d4871124e6088410e82fb002e0e841414029847e04bc06785ab1511009e0138009184608bc6db82e70abe005401b907d21b2428c132820f22264642013c0b7002a157c1a1805b004e01fc014909900c601e2014c029105e3e72014c343002a20bc8518e411e6a00a420687e70ce63b1411790b3002e04fc10f407f905e3fd203cd0c121323ffc76890c9065a0782023d09d01de3b02008c0470022016e14c9242808f0044376801500b6011c03f80791e92401c0e6833106860b8c72a80d10106) (ReplayFast.packedGroup 4 0x3c001800102fa001401790cd0006000492c8e4f0786426c00f8c950f7a1ecc41f888f22c21f4c81f82f300c23b4a007c00f00123e62007c025005a004c0074019847e00649394013802a004c001809a802700bc218802b0026008c00f80011e620f0c04c8031004e006c950401380264272007c025005a00bc0198015213a3fc401087b30fa6000c00083c3006a003c01b8f3100ca026481685631d8100de1e1802102763b040309337205900d684e801700623b0493380891e6100ce01b80151c7900c68d2909c805f003400a80548027081400b924300263b02016c0390049006e2a3801a804b0014018401b800a01741688096801b000c000c005006202ac00080151d85000600a800503da000485290a3212e02147cd400180760054016801b205e00fc01a83c5001a0004761801710c63fcc3de88a7024e425c28f80a724fa101c855823f1511000600a90a7005a40bc034803f006a000487f802501a6425a006c015006e38fc00f800c80370014019802f003600b400a809f205d00be0168015205e01a401b8015215238fc84b80451e66007c037402d800a00cc0ba8037005e00b400a8e3f1e66007c7cd83fd03b20134761402f805e00dc01e80151c7d00f601e88a7002a0d547cd403f802a3e6a01ec7bd003e005400640198452))) (q (ReplayFast.packedGroup 3 0x4e2003c0930012001c173823f040a00449218017080e0a24005851f009e3bfa005c01d1e7211140058076803b05fc0134009804200241e18061002b024c34492430052012400e4009868600540048dfd1ef2007c3de8c3701263e7200ac0210686147c00a8093047e06ac011801f1c8238842168dd4804702445f840218156024c17392430512004420383430046147c010817f005639141da8cb300ed00ae9218289047e0d0c00c800b003e21dc22e83ce8043009c6ee80211d91009e99480151d89008e9218289004605fc74380211ba1008e7038fa10043007c00c401ba4e60092009c05b0049003e0028025005a) (q (ReplayFast.packedGroup 2 0x42d2008c06d0029002e17380052486031c72140098012101c0084009800e0d0c004801d0126002a00ec0050686001c004801d08be35040558dda803b00141e18f371cfa01340308f511e3a06b4621400b800e00140558ee0801300140bf820d04d211ac14486db07a221c43e9888900f6024c36b849b18de) (ReplayFast.packedGroup 1 0x18001018207b400680050036004c012800f0686001c0048205002e376c73e801f00323b1a004c0050012001c1a1800b00223d6400f80050032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39542 : (runProg 6 (evenMask 217) (s39542,get4 s39542 0) p39542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h61 h67 h74 h83 h85 h89 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s39542 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3439,Z7355,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4933,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5731,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2375 112),(R Z6755 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z277,Z3658,Z7534,Z277⟩,⟨(R Z1144 u85 85),Z5105,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1960,Z6018,Z1960,Z1960⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6899,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,⟨(R u32 Z1420 32),Z5259,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2116,(R Z6226 u74 74),Z2116,Z2116⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7050 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4799,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5473,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2236,(R Z6528 u89 89),Z2236,Z2236⟩,⟨Z3184,(R Z7195 u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,Z7402,(R u1 Z90 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z4984,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u116 Z1852 116),Z5814,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2407 48),(R Z6782 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z298,Z3701,(R Z7695 u89 89),Z298⟩,⟨(R u32 Z1212 32),Z5139,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,Z6066,Z1990,Z1990⟩,⟨Z2762,Z6932,Z2762,Z2762⟩⟩,⟨⟨Z519,Z3886,Z519,Z519⟩,⟨Z1466,Z5294,Z1466,Z1466⟩,⟨Z2146,Z6276,Z2146,Z2146⟩,⟨(R u51 Z3004 51),Z7079,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z668,Z4831,Z668,Z668⟩,⟨(R u96 Z1643 96),Z5505,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2261 48),Z6574,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7243 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3525,Z7448,(R Z165 u2 2)⟩,⟨(R u83 Z1021 83),Z5029,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1900,Z5868,Z1900,Z1900⟩,⟨(R u48 Z2456 48),(R Z6831 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z330,Z3759,Z7733,Z330⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5183,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2025,(R Z6126 u89 89),Z2025,Z2025⟩,⟨(R u119 Z2817 119),(R Z6982 u89 89),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z545,Z4742,Z545,Z545⟩,⟨(R u32 Z1521 32),Z5323,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2186 u74 74),Z6324,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3037,Z7130,Z3037,Z3037⟩⟩,⟨⟨Z717,Z4867,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5592,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u61 Z2307 61),Z6641,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨Z3331,(R Z7269 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3615,Z7481,(R u65 Z225 65)⟩,⟨(R u21 Z1100 21),Z5065,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1931,(R Z5963 u74 74),Z1931,Z1931⟩,⟨(R u112 Z2481 112),Z6858,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z359,Z3830,Z7788,Z359⟩,⟨(R (R Z1357 u74 74) u89 89),Z5230,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2067 112),(R Z6178 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2864 u55 55),Z7009,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z581,Z4761,Z581,Z581⟩,⟨(R u96 Z1559 96),Z5438,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2212,Z6390,Z2212,Z2212⟩,⟨(R u116 Z3092 116),Z7165,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨Z1760,Z5671,Z1760,Z1760⟩,⟨Z2343,(R Z6731 u74 74),Z2343,Z2343⟩,⟨Z3394,Z7305,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,Z7363,(R u65 Z28 65)⟩,⟨Z883,Z4953,Z883,Z883⟩,⟨Z1819,Z5742,Z1819,Z1819⟩,⟨(R u112 Z2385 112),(R Z6761 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z284,Z3665,Z7543,Z284⟩,⟨Z1148,Z5117,Z1148,Z1148⟩,⟨Z1968,(R Z6034 u74 74),Z1968,Z1968⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6907 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3872,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1430 32),Z5263,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2125,Z6238,Z2125,Z2125⟩,⟨Z2979,(R Z7057 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z647,Z4803,Z647,Z647⟩,⟨(R u96 Z1606 96),Z5483,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2240,Z6540,Z2240,Z2240⟩,⟨Z3204,(R (R Z7204 u74 74) u89 89),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z7408,(R u1 Z103 1)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4996,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u116 Z1860 116),Z5844,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2411 48),Z6786,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z306,Z3708,(R Z7702 u89 89),Z306⟩,⟨(R u32 Z1219 32),Z5143,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z6076,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2770,Z6938,Z2770,Z2770⟩⟩,⟨⟨Z529,Z4236,Z529,Z529⟩,⟨(R u61 (R u21 Z1481 21) 61),Z5299,(R u61 (R u21 Z1481 21) 61),(R u61 (R u21 Z1481 21) 61)⟩,⟨Z2159,Z6288,Z2159,Z2159⟩,⟨(R u51 Z3008 51),Z7087,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z676,Z4848,Z676,Z676⟩,⟨(R u96 Z1647 96),Z5511,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2275 112),Z6584,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7249 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z181,Z3540,Z7454,Z181⟩,⟨(R u116 (R u83 Z1025 83) 116),Z5046,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1907,Z5875,Z1907,Z1907⟩,⟨(R u48 Z2462 48),(R Z6837 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z340,Z3763,Z7743,Z340⟩,⟨Z1312,Z5189,Z1312,Z1312⟩,⟨(R u48 Z2038 48),Z6134,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2827 119),(R Z6987 u89 89),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z554,Z4746,Z554,Z554⟩,⟨(R u32 Z1531 32),Z5414,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2191,Z6342,Z2191,Z2191⟩,⟨(R Z3046 u115 115),Z7137,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z723 u74 74),Z4873,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u61 Z2312 61),Z6648,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3339,(R Z7276 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3619,(R Z7514 u89 89),(R u65 Z238 65)⟩,⟨(R u21 Z1105 21),Z5070,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1942,Z5972,Z1942,Z1942⟩,⟨(R u112 Z2485 112),Z6866,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z372,Z3847,Z7824,Z372⟩,⟨Z1363,Z5237,Z1363,Z1363⟩,⟨(R u112 Z2074 112),(R Z6194 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7017,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z591,Z4767,Z591,Z591⟩,⟨(R u32 Z1573 32),Z5442,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2219,(R Z6494 u89 89),Z2219,Z2219⟩,⟨(R u61 Z3109 61),(R (R Z7177 u74 74) u89 89),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z764,Z4916,Z764,Z764⟩,⟨Z1765,Z5697,Z1765,Z1765⟩,⟨(R Z2347 u125 125),(R Z6737 u89 89),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,Z7312,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3454,Z7370,(R u65 Z62 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4961,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1843 u52 52),Z5746,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2389 112),(R Z6768 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z290,Z3672,Z7550,Z290⟩,⟨(R u83 Z1180 83),Z5125,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1972,Z6040,Z1972,Z1972⟩,⟨Z2748,(R Z6912 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z478,Z3877,Z478,Z478⟩,⟨(R u96 Z1444 96),Z5267,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2133,(R Z6252 u89 89),Z2133,Z2133⟩,⟨Z2988,Z7061,Z2988,Z2988⟩⟩,⟨⟨Z652,Z4808,Z652,Z652⟩,⟨(R u32 Z1628 32),Z5491,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2247 48),Z6552,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3208 u125 125),(R Z7208 u74 74),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨Z150,Z3512,(R Z7436 u89 89),Z150⟩,⟨Z1001,Z5007,Z1001,Z1001⟩,⟨Z1871,Z5852,Z1871,Z1871⟩,⟨(R u112 Z2430 112),(R Z6795 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z310,Z3718,(R Z7709 u89 89),Z310⟩,⟨(R u96 Z1235 96),Z5147,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),(R Z6102 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2780,Z6944,Z2780,Z2780⟩⟩,⟨⟨(R Z533 u9 9),Z4720,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u61 (R u21 Z1486 21) 61),Z5304,(R u61 (R u21 Z1486 21) 61),(R u61 (R u21 Z1486 21) 61)⟩,⟨Z2167,(R Z6308 u89 89),Z2167,Z2167⟩,⟨Z3018,(R Z7118 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z692,Z4854,Z692,Z692⟩,⟨(R u96 Z1651 96),Z5538,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2285 112),Z6596,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3319,(R Z7255 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z186,Z3557,Z7461,Z186⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5057,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1919,Z5895,Z1919,Z1919⟩,⟨(R u112 Z2473 112),Z6843,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3813,Z7760,(R Z347 u67 67)⟩,⟨Z1324,Z5198,Z1324,Z1324⟩,⟨(R u48 Z2045 48),Z6152,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6993,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4753,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z5423,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2203,Z6364,Z2203,Z2203⟩,⟨(R Z3051 u115 115),Z7145,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z737,Z4884,Z737,Z737⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5632,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2317,(R Z6714 u74 74),Z2317,Z2317⟩,⟨Z3372,Z7293,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z262,Z3635,(R Z7520 u89 89),Z262⟩,⟨Z1134,Z5078,Z1134,Z1134⟩,⟨Z1951,Z5990,Z1951,Z1951⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6885,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z378,Z3858,Z378,Z378⟩,⟨(R u83 Z1394 83),Z5242,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6202 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z7038 u74 74),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z616,Z4774,Z616,Z616⟩,⟨(R u32 Z1577 32),Z5459,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2227,(R Z6502 u89 89),Z2227,Z2227⟩,⟨(R u61 (R Z3128 u57 57) 61),(R Z7183 u74 74),(R u61 (R Z3128 u57 57) 61),(R u61 (R Z3128 u57 57) 61)⟩⟩,⟨⟨Z773,Z4925,Z773,Z773⟩,⟨(R u51 Z1775 51),Z5712,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2351 48),Z6741,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3422,(R Z7343 u89 89),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3460,Z7378,(R u65 Z68 65)⟩,⟨Z923,Z4979,Z923,Z923⟩,⟨(R u116 Z1847 116),Z5788,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2403 48),Z6772,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z294,Z3680,(R Z7689 u89 89),Z294⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5132,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨Z1976,Z6048,Z1976,Z1976⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6921 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3881,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5287,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2138,Z6262,Z2138,Z2138⟩,⟨(R Z2996 u114 114),Z7073,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z663,Z4812,Z663,Z663⟩,⟨(R u32 Z1636 32),Z5499,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2254 48),Z6564,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3260 u125 125),(R (R Z7238 u74 74) u89 89),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨Z161,Z3519,(R Z7442 u89 89),Z161⟩,⟨(R u83 Z1016 83),Z5016,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5860,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2434 112),Z6803,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3752,(R Z7716 u89 89),(R Z322 u5 5)⟩,⟨(R u96 Z1242 96),Z5165,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2020 119),Z6112,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2785 u114 114),Z6951,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z539,Z4736,Z539,Z539⟩,⟨(R (R Z1516 u85 85) u125 125),Z5309,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2179,Z6315,Z2179,Z2179⟩,⟨Z3029,(R Z7123 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z697,Z4862,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5580,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2295,Z6622,Z2295,Z2295⟩,⟨Z3325,(R Z7262 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3572,Z7469,(R Z190 u67 67)⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z1924,Z5955,Z1924,Z1924⟩,⟨(R u112 Z2477 112),Z6851,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3826,Z7771,(R Z352 u67 67)⟩,⟨Z1351,Z5213,Z1351,Z1351⟩,⟨(R u112 Z2058 112),(R Z6172 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7001,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R u96 Z1549 96),Z5434,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2208,Z6372,Z2208,Z2208⟩,⟨(R Z3078 u52 52),Z7153,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z741,Z4902,Z741,Z741⟩,⟨Z1751,Z5652,Z1751,Z1751⟩,⟨Z2332,Z6723,Z2332,Z2332⟩,⟨Z3384,Z7299,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3644,Z7528,(R (R Z269 u2 2) u5 5)⟩,⟨Z1140,Z5097,Z1140,Z1140⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨(R u116 Z2672 116),Z6891,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,⟨(R u83 Z1406 83),Z5255,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2110,(R Z6214 u74 74),Z2110,Z2110⟩,⟨Z2962,(R Z7044 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z622,Z4778,Z622,Z622⟩,⟨(R u32 Z1581 32),Z5467,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2231,(R Z6516 u89 89),Z2231,Z2231⟩,⟨(R u61 Z3163 61),(R (R Z7191 u74 74) u89 89),(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4929,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1785 51),Z5722,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2361 48),(R Z6748 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,(R Z7348 u89 89),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3441,Z7357,(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4934,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5733,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2376 112),(R Z6756 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z281,Z3660,Z7536,Z281⟩,⟨(R Z1145 u85 85),Z5106,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1963,Z6020,Z1963,Z1963⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6902 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3869,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1424 32),Z5260,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2119,(R Z6228 u74 74),Z2119,Z2119⟩,⟨Z2973,(R Z7051 u74 74),Z2973,Z2973⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4800,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5476,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2237,Z6534,Z2237,Z2237⟩,⟨Z3201,(R Z7197 u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z7403,(R u1 Z92 1)⟩,⟨(R (R Z934 u81 81) u114 114),Z4985,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u116 Z1854 116),Z5816,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2408 48),Z6783,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z299,Z3703,(R Z7697 u89 89),Z299⟩,⟨(R u32 Z1215 32),Z5140,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1998 u55 55),Z6070,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2763,(R Z6935 u89 89),Z2763,Z2763⟩⟩,⟨⟨Z520,Z4124,Z520,Z520⟩,⟨(R u61 (R u21 Z1475 21) 61),Z5295,(R u61 (R u21 Z1475 21) 61),(R u61 (R u21 Z1475 21) 61)⟩,⟨Z2150,Z6282,Z2150,Z2150⟩,⟨Z3005,Z7080,Z3005,Z3005⟩⟩,⟨⟨Z669,Z4833,Z669,Z669⟩,⟨(R u96 Z1644 96),Z5506,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2269 112),Z6576,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7245 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3531,Z7450,Z178⟩,⟨(R u116 (R u83 Z1022 83) 116),Z5037,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1901,Z5870,Z1901,Z1901⟩,⟨(R u48 Z2457 48),(R Z6832 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z334,Z3760,Z7736,Z334⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5184,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2030,(R Z6127 u89 89),Z2030,Z2030⟩,⟨(R u119 Z2821 119),(R Z6983 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z548,Z4743,Z548,Z548⟩,⟨(R u32 Z1522 32),Z5342,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2187 u74 74),Z6330,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3038,Z7132,Z3038,Z3038⟩⟩,⟨⟨(R Z719 u74 74),Z4868,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u61 Z2309 61),Z6642,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3333,(R Z7270 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3616,Z7486,(R u65 Z227 65)⟩,⟨(R u21 Z1101 21),Z5067,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1933,(R Z5964 u74 74),Z1933,Z1933⟩,⟨(R u112 Z2482 112),Z6860,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z360,Z3831,Z7800,Z360⟩,⟨(R (R Z1358 u74 74) u89 89),Z5233,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2070 112),(R Z6180 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7011,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z586,Z4762,Z586,Z586⟩,⟨(R u96 Z1560 96),Z5439,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2214,Z6392,Z2214,Z2214⟩,⟨(R u116 Z3093 116),Z7170,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z748,Z4911,Z748,Z748⟩,⟨(R Z1761 u114 114),Z5679,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2344 u125 125),Z6732,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3395,(R Z7309 u89 89),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3449,Z7365,(R u65 Z30 65)⟩,⟨Z894,Z4955,Z894,Z894⟩,⟨Z1820,Z5743,Z1820,Z1820⟩,⟨(R u112 Z2386 112),(R Z6762 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z286,Z3666,Z7544,Z286⟩,⟨(R u21 Z1151 21),Z5119,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1969,(R Z6035 u74 74),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6908 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R u32 Z1431 32),Z5264,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2128,(R Z6249 u89 89),Z2128,Z2128⟩,⟨Z2982,Z7058,Z2982,Z2982⟩⟩,⟨⟨Z648,Z4804,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5486,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2241,Z6542,Z2241,Z2241⟩,⟨(R Z3205 u125 125),(R Z7205 u74 74),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z7409,Z141⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5001,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u116 Z1863 116),Z5845,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2427,Z6788,Z2427,Z2427⟩⟩,⟨⟨Z307,Z3710,(R Z7703 u89 89),Z307⟩,⟨(R u32 Z1221 32),Z5144,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6084,Z2007,Z2007⟩,⟨Z2774,Z6939,Z2774,Z2774⟩⟩,⟨⟨Z530,Z4320,Z530,Z530⟩,⟨(R u21 Z1483 21),Z5300,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2162,Z6294,Z2162,Z2162⟩,⟨Z3009,Z7088,Z3009,Z3009⟩⟩,⟨⟨Z678,Z4850,Z678,Z678⟩,⟨(R u96 Z1648 96),Z5534,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2279 112),Z6590,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7250 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3543,Z7456,Z182⟩,⟨(R u116 Z1031 116),Z5053,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1911,Z5879,Z1911,Z1911⟩,⟨(R u48 Z2465 48),Z6839,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z341,Z3764,Z7745,Z341⟩,⟨Z1315,Z5191,Z1315,Z1315⟩,⟨(R u48 Z2039 48),Z6138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2828 119),(R Z6989 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z557,Z4750,Z557,Z557⟩,⟨(R u32 Z1532 32),Z5417,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2193,Z6344,Z2193,Z2193⟩,⟨(R Z3047 u115 115),Z7140,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z724,Z4874,Z724,Z724⟩,⟨Z1723,Z5618,Z1723,Z1723⟩,⟨Z2313,Z6680,Z2313,Z2313⟩,⟨Z3341,(R Z7284 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3620,(R Z7515 u89 89),(R Z244 u85 85)⟩,⟨Z1114,Z5071,Z1114,Z1114⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨(R u112 Z2487 112),Z6867,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z374,Z3848,Z374,Z374⟩,⟨Z1373,Z5239,Z1373,Z1373⟩,⟨(R u112 Z2076 112),(R Z6197 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),Z7019,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u74 74),Z4769,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1574 32),Z5453,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2223,(R Z6496 u89 89),Z2223,Z2223⟩,⟨(R u61 Z3115 61),(R Z7179 u74 74),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z768,Z4920,Z768,Z768⟩,⟨Z1770,Z5704,Z1770,Z1770⟩,⟨Z2348,Z6738,Z2348,Z2348⟩,⟨Z3417,Z7313,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3455,Z7372,(R u65 Z64 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4965,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u52 52),Z5749,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2390 112),Z6769,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z291,Z3675,Z7558,Z291⟩,⟨(R u119 (R u83 Z1181 83) 119),Z5126,(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨Z1973,Z6042,Z1973,Z1973⟩,⟨Z2749,(R Z6914 u74 74),Z2749,Z2749⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3878,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5277,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2134,Z6254,Z2134,Z2134⟩,⟨Z2991,Z7068,Z2991,Z2991⟩⟩,⟨⟨Z657,Z4809,Z657,Z657⟩,⟨(R u32 Z1629 32),Z5492,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2248 48),Z6558,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7210 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3514,(R Z7437 u89 89),Z158⟩,⟨Z1003,Z5011,Z1003,Z1003⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨(R u112 Z2431 112),Z6797,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z317,Z3719,(R Z7710 u89 89),Z317⟩,⟨(R u96 Z1236 96),Z5157,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,(R Z6104 u74 74),Z2016,Z2016⟩,⟨(R Z2781 u114 114),(R Z6948 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z534 u9 9),Z4732,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5305,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2168,Z6310,Z2168,Z2168⟩,⟨(R u51 Z3019 51),(R Z7119 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z693,Z4857,Z693,Z693⟩,⟨(R u96 Z1652 96),Z5539,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2286 112),Z6602,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,(R Z7257 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z187,Z3559,Z7463,Z187⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5058,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1920,Z5919,Z1920,Z1920⟩,⟨(R u112 Z2474 112),Z6846,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3816,Z7761,(R Z348 u67 67)⟩,⟨Z1325,Z5208,Z1325,Z1325⟩,⟨(R u48 Z2047 48),Z6158,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6994,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4754,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),Z5431,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2204,Z6366,Z2204,Z2204⟩,⟨Z3052,Z7147,Z3052,Z3052⟩⟩,⟨⟨Z738,Z4896,Z738,Z738⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5635,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2326,Z6715,Z2326,Z2326⟩,⟨Z3375,(R Z7296 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z263,Z3637,Z7522,Z263⟩,⟨Z1137,Z5089,Z1137,Z1137⟩,⟨Z1953,Z5992,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6886,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z379,Z3859,Z379,Z379⟩,⟨(R u83 Z1395 83),Z5247,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6206 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R Z7039 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u74 74),Z4775,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),Z5460,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2228,(R Z6506 u89 89),Z2228,Z2228⟩,⟨(R u61 (R (R Z3130 u53 53) u57 57) 61),(R Z7185 u74 74),(R u61 (R (R Z3130 u53 53) u57 57) 61),(R u61 (R (R Z3130 u53 53) u57 57) 61)⟩⟩,⟨⟨Z774,Z4926,Z774,Z774⟩,⟨(R u51 Z1782 51),Z5718,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2352 48),Z6743,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3424,(R Z7344 u89 89),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3462,Z7380,(R u65 Z71 65)⟩,⟨Z926,Z4980,Z926,Z926⟩,⟨Z1848,Z5807,Z1848,Z1848⟩,⟨(R u48 Z2404 48),Z6774,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z295,Z3684,(R Z7690 u89 89),Z295⟩,⟨(R u32 Z1206 32),Z5133,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,(R Z6058 u89 89),Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z6923,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5290,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2141,Z6266,Z2141,Z2141⟩,⟨(R Z2997 u114 114),Z7074,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z665,Z4817,Z665,Z665⟩,⟨(R u32 Z1638 32),Z5501,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2255 48),Z6570,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,(R (R Z7239 u74 74) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3521,Z7444,(R Z162 u2 2)⟩,⟨(R u83 Z1017 83),Z5019,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5861,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2435 112),Z6804,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3756,(R Z7724 u89 89),(R Z323 u5 5)⟩,⟨(R u96 Z1244 96),Z5177,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,Z6114,Z2021,Z2021⟩,⟨(R Z2786 u114 114),Z6952,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z541,Z4738,Z541,Z541⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5310,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2183,Z6318,Z2183,Z2183⟩,⟨Z3031,(R Z7125 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z705,Z4863,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5583,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u61 Z2303 61),Z6624,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3326,(R Z7263 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3579,Z7471,(R Z191 u67 67)⟩,⟨(R u21 Z1096 21),Z5062,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u112 Z2478 112),Z6853,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z353,Z3827,Z7774,Z353⟩,⟨(R (R Z1354 u74 74) u89 89),Z5214,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2061 112),(R Z6174 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,Z7004,Z2840,Z2840⟩⟩,⟨⟨Z568,Z4758,Z568,Z568⟩,⟨(R u96 Z1556 96),Z5435,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨(R u116 Z3080 116),Z7155,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z742,Z4903,Z742,Z742⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨Z2334,Z6724,Z2334,Z2334⟩,⟨Z3385,Z7300,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3651,Z7529,(R (R Z270 u2 2) u5 5)⟩,⟨Z1141,Z5100,Z1141,Z1141⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨(R u116 Z2673 116),Z6893,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,⟨(R Z1409 u89 89),Z5256,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2112,(R Z6216 u74 74),Z2112,Z2112⟩,⟨Z2965,(R Z7045 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z628,Z4779,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5468,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2232,(R Z6522 u89 89),Z2232,Z2232⟩,⟨(R u61 Z3164 61),(R Z7192 u74 74),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4930,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1787 u33 33),Z5726,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2362 48),(R Z6749 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,(R Z7350 u89 89),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7359,(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4935,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5738,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2377 112),(R Z6757 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z282,Z3661,Z7537,Z282⟩,⟨(R Z1146 u85 85),Z5107,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1966,Z6022,Z1966,Z1966⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6903 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3870,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1425 32),Z5261,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2121,Z6234,Z2121,Z2121⟩,⟨Z2976,Z7053,Z2976,Z2976⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4801,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z5479,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2238,Z6535,Z2238,Z2238⟩,⟨Z3202,(R Z7199 u74 74),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,Z7404,(R u1 Z99 1)⟩,⟨(R u83 Z967 83),Z4989,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u116 Z1856 116),Z5834,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2409 48),Z6784,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z300,Z3704,(R Z7698 u89 89),Z300⟩,⟨(R u32 Z1216 32),Z5141,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z6072,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2768,Z6936,Z2768,Z2768⟩⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,⟨(R u61 Z1479 61),Z5296,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨Z2156,Z6284,Z2156,Z2156⟩,⟨Z3006,(R Z7084 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z670,Z4838,Z670,Z670⟩,⟨(R u96 Z1645 96),Z5507,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2273 112),Z6581,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7246 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3533,Z7451,Z179⟩,⟨(R u83 Z1023 83),Z5040,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1905,Z5871,Z1905,Z1905⟩,⟨(R u48 Z2459 48),(R Z6834 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z335,Z3761,Z7738,Z335⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5185,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z6130,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2822 119),(R Z6984 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z550,Z4744,Z550,Z550⟩,⟨(R u32 Z1523 32),Z5362,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2188 u74 74),Z6332,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3041,Z7134,Z3041,Z3041⟩⟩,⟨⟨(R Z720 u74 74),Z4870,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2310,Z6643,Z2310,Z2310⟩,⟨Z3335,(R Z7273 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3617,(R Z7512 u89 89),(R u65 Z231 65)⟩,⟨(R u21 Z1102 21),Z5068,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1934,Z5966,Z1934,Z1934⟩,⟨(R u112 Z2483 112),Z6861,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z365,Z3832,Z7801,Z365⟩,⟨(R Z1359 u74 74),Z5235,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2071 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2866 u52 52),Z7013,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z588,Z4763,Z588,Z588⟩,⟨(R u96 Z1561 96),Z5440,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2217,Z6394,Z2217,Z2217⟩,⟨Z3101,(R Z7173 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z749,Z4912,Z749,Z749⟩,⟨(R Z1762 u114 114),Z5687,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2345 u125 125),Z6733,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3397,Z7310,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,Z7367,(R u65 Z32 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4957,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,Z5744,Z1822,Z1822⟩,⟨(R u112 Z2387 112),Z6764,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z288,Z3668,Z7547,Z288⟩,⟨(R u21 Z1162 21),Z5120,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1970,(R Z6036 u74 74),Z1970,Z1970⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6909 u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u32 Z1432 32),Z5265,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2130,(R Z6250 u89 89),Z2130,Z2130⟩,⟨Z2984,Z7059,Z2984,Z2984⟩⟩,⟨⟨Z650,Z4805,Z650,Z650⟩,⟨(R u96 Z1608 96),Z5487,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2242,Z6544,Z2242,Z2242⟩,⟨(R Z3206 u125 125),(R Z7206 u74 74),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨Z146,Z3496,(R Z7434 u89 89),Z146⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5002,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u116 Z1864 116),Z5849,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2428 112),Z6790,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z308,Z3715,(R Z7705 u89 89),Z308⟩,⟨(R u96 Z1229 96),Z5145,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z6090,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2775,Z6941,Z2775,Z2775⟩⟩,⟨⟨Z531,Z4512,Z531,Z531⟩,⟨(R u61 (R u21 Z1484 21) 61),Z5301,(R u61 (R u21 Z1484 21) 61),(R u61 (R u21 Z1484 21) 61)⟩,⟨Z2164,Z6296,Z2164,Z2164⟩,⟨(R u51 Z3016 51),Z7090,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z679,Z4852,Z679,Z679⟩,⟨(R u96 Z1649 96),Z5536,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2280 112),Z6592,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3317,(R Z7252 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z184,Z3553,Z7458,Z184⟩,⟨(R u21 Z1044 21),Z5055,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1917,Z5883,Z1917,Z1917⟩,⟨(R u48 Z2471 48),Z6840,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z342,Z3784,Z7749,Z342⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨(R u48 Z2041 48),Z6142,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2829 119),(R Z6990 u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4751,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1533 32),Z5418,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2200,(R Z6360 u89 89),Z2200,Z2200⟩,⟨(R Z3049 u115 115),Z7142,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z735,Z4875,Z735,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),Z5624,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u61 Z2314 61),Z6684,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3351,(R Z7285 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3632,(R Z7517 u89 89),Z247⟩,⟨Z1121,Z5072,Z1121,Z1121⟩,⟨Z1946,(R Z5986 u89 89),Z1946,Z1946⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z375,Z3849,Z375,Z375⟩,⟨Z1376,Z5240,Z1376,Z1376⟩,⟨Z2083,(R Z6198 u74 74),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7020,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4771,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1575 32),Z5454,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2224,(R Z6498 u89 89),Z2224,Z2224⟩,⟨(R u61 Z3121 61),(R Z7180 u74 74),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z771,Z4923,Z771,Z771⟩,⟨(R u51 Z1771 51),Z5706,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2349 48),Z6739,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3418,Z7315,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3456,Z7374,(R u65 Z65 65)⟩,⟨Z920,Z4968,Z920,Z920⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨Z2401,Z6770,Z2401,Z2401⟩⟩,⟨⟨Z292,Z3677,Z7559,Z292⟩,⟨(R u83 Z1191 83),Z5127,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1974,Z6044,Z1974,Z1974⟩,⟨Z2750,Z6917,Z2750,Z2750⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3879,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5279,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2135,Z6258,Z2135,Z2135⟩,⟨(R Z2993 u114 114),(R Z7071 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z658,Z4810,Z658,Z658⟩,⟨(R u32 Z1632 32),Z5493,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2249 48),Z6560,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3236 u55 55),(R Z7212 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z159,Z3515,(R Z7439 u89 89),Z159⟩,⟨(R (R Z1014 u19 19) u52 52),Z5014,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5856,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2432 112),Z6798,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z318,Z3724,(R Z7713 u89 89),Z318⟩,⟨(R u96 Z1238 96),Z5158,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z6106,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2782 u114 114),Z6949,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),Z4733,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5306,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2170,Z6311,Z2170,Z2170⟩,⟨Z3026,(R Z7120 u89 89),Z3026,Z3026⟩⟩,⟨⟨Z694,Z4858,Z694,Z694⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2287 112),Z6604,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R Z7258 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3560,Z7465,(R Z188 u67 67)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5059,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1922,Z5943,Z1922,Z1922⟩,⟨(R u112 Z2475 112),Z6848,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3817,Z7766,(R Z349 u67 67)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨(R u48 Z2048 48),Z6162,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6996,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4755,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1547 96),Z5432,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2205,Z6368,Z2205,Z2205⟩,⟨Z3075,Z7149,Z3075,Z3075⟩⟩,⟨⟨Z739,Z4897,Z739,Z739⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5636,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2328,(R Z6720 u89 89),Z2328,Z2328⟩,⟨Z3378,Z7297,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z267,Z3639,Z7523,Z267⟩,⟨Z1138,Z5091,Z1138,Z1138⟩,⟨Z1954,Z5994,Z1954,Z1954⟩,⟨(R (R (R u51 (R Z2600 u19 19) 51) u52 52) u55 55),Z6887,(R (R (R u51 (R Z2600 u19 19) 51) u52 52) u55 55),(R (R (R u51 (R Z2600 u19 19) 51) u52 52) u55 55)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨(R u83 Z1403 83),Z5253,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6207 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R (R Z7042 u74 74) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z618,Z4776,Z618,Z618⟩,⟨(R u32 Z1579 32),Z5462,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2229,(R Z6507 u89 89),Z2229,Z2229⟩,⟨(R u61 (R (R Z3131 u53 53) u57 57) 61),(R Z7186 u74 74),(R u61 (R (R Z3131 u53 53) u57 57) 61),(R u61 (R (R Z3131 u53 53) u57 57) 61)⟩⟩,⟨⟨Z775,Z4927,Z775,Z775⟩,⟨Z1783,Z5719,Z1783,Z1783⟩,⟨(R u48 Z2359 48),Z6745,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3427,(R Z7345 u89 89),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3463,(R Z7400 u89 89),(R Z87 u74 74)⟩,⟨(R (R Z931 u81 81) u114 114),Z4981,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1850 116),Z5809,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2405 48),Z6777,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z296,Z3697,(R Z7692 u89 89),Z296⟩,⟨(R u32 Z1209 32),Z5137,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1981,Z6062,Z1981,Z1981⟩,⟨(R (R Z2757 u50 50) u53 53),Z6924,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z517,Z3884,Z517,Z517⟩,⟨(R u96 Z1457 96),Z5292,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2144,Z6268,Z2144,Z2144⟩,⟨(R Z2998 u114 114),Z7075,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z666,Z4827,Z666,Z666⟩,⟨(R u32 Z1640 32),Z5502,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2259 48),Z6571,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7240 u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3522,Z7445,(R Z163 u2 2)⟩,⟨(R u83 Z1018 83),Z5022,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5862,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2436 112),(R Z6829 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3757,(R Z7725 u89 89),(R Z326 u5 5)⟩,⟨(R u96 Z1247 96),Z5178,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2022 119),Z6116,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2815 119),Z6956,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z542,Z4740,Z542,Z542⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5312,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R Z2184 u74 74),Z6320,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3032,(R Z7126 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z706,Z4865,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5586,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u61 Z2305 61),Z6634,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3327,(R Z7265 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3613,Z7472,(R Z192 u67 67)⟩,⟨(R u21 Z1098 21),Z5063,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1927,Z5958,Z1927,Z1927⟩,⟨(R u112 Z2479 112),Z6854,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z354,Z3828,Z7777,Z354⟩,⟨(R Z1355 u89 89),Z5217,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2064 112),(R Z6175 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7006,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z569,Z4759,Z569,Z569⟩,⟨(R u96 Z1557 96),Z5436,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2210,Z6376,Z2210,Z2210⟩,⟨(R u116 Z3086 116),Z7156,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z745,Z4904,Z745,Z745⟩,⟨Z1756,Z5659,Z1756,Z1756⟩,⟨Z2339,Z6726,Z2339,Z2339⟩,⟨Z3392,Z7302,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3654,Z7531,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1142 u85 85),Z5101,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z6004,Z1958,Z1958⟩,⟨(R u116 Z2674 116),Z6894,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,⟨(R u32 Z1414 32),Z5257,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2113,(R Z6222 u74 74),Z2113,Z2113⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7046 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z4782,Z634,Z634⟩,⟨(R u96 Z1599 96),Z5469,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2233,(R Z6524 u89 89),Z2233,Z2233⟩,⟨(R u61 Z3165 61),(R Z7193 u74 74),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4931,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨(R u48 Z2363 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,Z7353,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3446,Z7362,(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4942,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R u112 Z2378 112),(R Z6759 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z283,Z3663,Z7539,Z283⟩,⟨Z1147,Z5116,Z1147,Z1147⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z6906 u74 74) u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3871,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1426 32),Z5262,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2122,Z6236,Z2122,Z2122⟩,⟨Z2978,Z7054,Z2978,Z2978⟩⟩,⟨⟨Z645,Z4802,Z645,Z645⟩,⟨(R u96 Z1605 96),Z5480,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2239,Z6538,Z2239,Z2239⟩,⟨Z3203,(R Z7200 u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,Z7406,(R u1 Z101 1)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z4992,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u116 Z1858 116),Z5837,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2410 48),Z6785,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z305,Z3706,(R Z7700 u89 89),Z305⟩,⟨(R u32 Z1218 32),Z5142,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6074,Z2004,Z2004⟩,⟨Z2769,Z6937,Z2769,Z2769⟩⟩,⟨⟨Z522,Z4212,Z522,Z522⟩,⟨(R u21 Z1480 21),Z5298,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2158,Z6286,Z2158,Z2158⟩,⟨(R u51 Z3007 51),Z7086,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z671,Z4840,Z671,Z671⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2274 112),Z6582,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7248 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3536,Z7453,Z180⟩,⟨(R u116 (R u83 Z1024 83) 116),Z5042,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1906,Z5872,Z1906,Z1906⟩,⟨(R u48 Z2461 48),(R Z6836 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z336,Z3762,Z7741,Z336⟩,⟨Z1307,Z5186,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z6133,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2823 119),(R Z6985 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z551,Z4745,Z551,Z551⟩,⟨(R u32 Z1530 32),Z5368,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨Z3044,Z7135,Z3044,Z3044⟩⟩,⟨⟨Z721,Z4871,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u61 Z2311 61),Z6646,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3337,(R Z7275 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3618,(R Z7513 u89 89),(R u65 Z233 65)⟩,⟨(R u21 Z1103 21),Z5069,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1936,Z5970,Z1936,Z1936⟩,⟨(R u112 Z2484 112),Z6864,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z366,Z3842,Z7809,Z366⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨(R u112 Z2073 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7014,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z590,Z4765,Z590,Z590⟩,⟨Z1570,Z5441,Z1570,Z1570⟩,⟨Z2218,Z6396,Z2218,Z2218⟩,⟨(R u61 Z3108 61),(R Z7174 u74 74),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z761,Z4915,Z761,Z761⟩,⟨(R Z1763 u114 114),Z5692,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2346 u125 125),Z6734,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3399,Z7311,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3452,Z7368,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4959,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z5745,Z1840,Z1840⟩,⟨(R u112 Z2388 112),Z6765,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z289,Z3670,Z7549,Z289⟩,⟨(R (R Z1173 u19 19) u55 55),Z5122,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1971,Z6038,Z1971,Z1971⟩,⟨Z2734,(R Z6910 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5266,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2131,(R Z6251 u89 89),Z2131,Z2131⟩,⟨Z2985,Z7060,Z2985,Z2985⟩⟩,⟨⟨Z651,Z4807,Z651,Z651⟩,⟨(R u32 Z1627 32),Z5490,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2243 48),Z6550,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3207 u125 125),(R Z7207 u74 74),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨Z147,Z3510,(R Z7435 u89 89),Z147⟩,⟨Z989,Z5003,Z989,Z989⟩,⟨Z1866,Z5851,Z1866,Z1866⟩,⟨(R u112 Z2429 112),Z6791,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z309,Z3716,(R Z7707 u89 89),Z309⟩,⟨(R u96 Z1232 96),Z5146,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z6094,Z2014,Z2014⟩,⟨Z2776,Z6943,Z2776,Z2776⟩⟩,⟨⟨Z532,Z4536,Z532,Z532⟩,⟨(R u61 Z1485 61),Z5303,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨Z2165,(R Z6306 u89 89),Z2165,Z2165⟩,⟨(R u51 Z3017 51),Z7093,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z680,Z4853,Z680,Z680⟩,⟨(R u96 Z1650 96),Z5537,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2281 112),Z6594,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3318,(R Z7254 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z185,Z3555,Z7459,Z185⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5056,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1918,(R Z5887 u74 74),Z1918,Z1918⟩,⟨(R u112 Z2472 112),Z6841,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z346,Z3810,Z7751,Z346⟩,⟨Z1317,Z5197,Z1317,Z1317⟩,⟨(R u48 Z2044 48),Z6150,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2833 119),Z6992,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4752,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1534 32),Z5422,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2202,Z6362,Z2202,Z2202⟩,⟨(R Z3050 u115 115),Z7143,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z736,Z4881,Z736,Z736⟩,⟨(R (R Z1734 u2 2) u33 33),Z5625,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u61 Z2315 61),Z6713,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3352,(R Z7290 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3633,(R Z7519 u89 89),Z261⟩,⟨Z1133,Z5077,Z1133,Z1133⟩,⟨Z1950,(R Z5988 u89 89),Z1950,Z1950⟩,⟨(R u113 Z2518 113),(R Z6884 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z377,Z3854,Z377,Z377⟩,⟨(R Z1385 u19 19),Z5241,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2084,(R Z6199 u74 74),Z2084,Z2084⟩,⟨(R u113 Z2933 113),(R Z7037 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4773,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1576 32),Z5455,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2226,(R Z6501 u89 89),Z2226,Z2226⟩,⟨(R u61 (R (R Z3127 u53 53) u57 57) 61),(R Z7181 u74 74),(R u61 (R (R Z3127 u53 53) u57 57) 61),(R u61 (R (R Z3127 u53 53) u57 57) 61)⟩⟩,⟨⟨Z772,Z4924,Z772,Z772⟩,⟨(R u51 Z1773 51),Z5707,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2350 48),Z6740,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3420,Z7318,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3458,Z7375,(R u65 Z67 65)⟩,⟨Z921,Z4969,Z921,Z921⟩,⟨Z1846,Z5785,Z1846,Z1846⟩,⟨(R u48 Z2402 48),Z6771,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z293,Z3679,(R Z7688 u89 89),Z293⟩,⟨(R u119 (R u83 Z1192 83) 119),Z5128,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨Z2754,Z6918,Z2754,Z2754⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3880,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5280,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R Z2994 u114 114),Z7072,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z659,Z4811,Z659,Z659⟩,⟨(R u32 Z1633 32),Z5498,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2253 48),Z6562,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3254 119),(R Z7213 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z160,Z3517,(R Z7441 u89 89),Z160⟩,⟨(R Z1015 u52 52),Z5015,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5859,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2433 112),Z6799,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z320,Z3733,(R Z7715 u89 89),Z320⟩,⟨(R u96 Z1241 96),Z5160,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2019 119),Z6110,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2783 u114 114),Z6950,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z538 u9 9),Z4734,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5308,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2176,Z6314,Z2176,Z2176⟩,⟨Z3028,(R Z7121 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z695,Z4861,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2292,Z6612,Z2292,Z2292⟩,⟨Z3323,(R Z7260 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3561,Z7466,(R Z189 u67 67)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5060,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1923,Z5954,Z1923,Z1923⟩,⟨(R u112 Z2476 112),Z6849,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3823,Z7769,(R Z351 u67 67)⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨(R u48 Z2050 48),(R Z6170 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6998,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z565,Z4756,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5433,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2206,Z6370,Z2206,Z2206⟩,⟨(R Z3077 u52 52),Z7150,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z740,Z4900,Z740,Z740⟩,⟨Z1749,Z5649,Z1749,Z1749⟩,⟨Z2330,Z6722,Z2330,Z2330⟩,⟨Z3380,Z7298,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3641,Z7524,(R (R Z268 u2 2) u5 5)⟩,⟨Z1139,Z5094,Z1139,Z1139⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨(R u116 Z2671 116),(R Z6890 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z382,Z3861,Z382,Z382⟩,⟨(R u83 Z1404 83),Z5254,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6208 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z7043 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z621,Z4777,Z621,Z621⟩,⟨(R u32 Z1580 32),Z5463,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2230,(R Z6514 u89 89),Z2230,Z2230⟩,⟨Z3158,(R Z7188 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4928,Z777,Z777⟩,⟨(R u51 Z1784 51),Z5720,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2360 48),Z6746,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,(R Z7346 u89 89),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3464,Z7401,(R u1 Z89 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z4983,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1851,Z5813,Z1851,Z1851⟩,⟨(R u48 Z2406 48),Z6779,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z297,Z3699,(R Z7694 u89 89),Z297⟩,⟨(R u32 Z1210 32),Z5138,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1988,Z6063,Z1988,Z1988⟩,⟨(R (R Z2759 u50 50) u53 53),Z6929,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z518,Z3885,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5293,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2145,Z6274,Z2145,Z2145⟩,⟨Z2999,Z7077,Z2999,Z2999⟩⟩,⟨⟨Z667,Z4828,Z667,Z667⟩,⟨(R u32 Z1642 32),Z5503,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2260 48),Z6572,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7241 u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3524,Z7446,(R Z164 u2 2)⟩,⟨(R u116 (R u83 Z1019 83) 116),Z5023,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1899,Z5865,Z1899,Z1899⟩,⟨(R u112 Z2437 112),(R Z6830 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z329,Z3758,(R Z7730 u89 89),Z329⟩,⟨(R (R Z1275 u9 9) u17 17),Z5182,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u119 Z2023 119),(R Z6125 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2816 119),Z6957,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z544,Z4741,Z544,Z544⟩,⟨Z1519,Z5314,Z1519,Z1519⟩,⟨(R Z2185 u74 74),Z6322,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,Z7129,Z3035,Z3035⟩⟩,⟨⟨Z707,Z4866,Z707,Z707⟩,⟨(R u96 Z1658 96),Z5591,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2306,Z6636,Z2306,Z2306⟩,⟨Z3328,(R Z7267 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3614,Z7480,(R u65 Z221 65)⟩,⟨(R u21 Z1099 21),Z5064,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1930,(R Z5962 u74 74),Z1930,Z1930⟩,⟨(R u112 Z2480 112),Z6856,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z356,Z3829,Z7779,Z356⟩,⟨(R (R Z1356 u74 74) u89 89),Z5224,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2065 112),(R Z6176 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7007,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z573,Z4760,Z573,Z573⟩,⟨(R u96 Z1558 96),Z5437,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2211,Z6384,Z2211,Z2211⟩,⟨(R u116 Z3087 116),Z7164,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z746,Z4906,Z746,Z746⟩,⟨(R Z1759 u114 114),Z5662,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2342 u125 125),Z6728,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3393,Z7304,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z276,Z3656,Z7532,Z276⟩,⟨(R Z1143 u85 85),Z5104,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1959,Z6012,Z1959,Z1959⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6896,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨(R u32 Z1419 32),Z5258,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2115,(R Z6224 u74 74),Z2115,Z2115⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7048 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4790,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5470,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2235,(R Z6526 u89 89),Z2235,Z2235⟩,⟨(R u61 Z3167 61),(R Z7194 u74 74),(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u115 115),Z5730,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2364 48),(R Z6754 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,Z7354,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39542 ok39542)
