import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s16837 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 8043555122140730982430) (lf 2113602) (lf 2113602)) (node (lf 8523341883) (lf 141302814310504) (lf 8523341883) (lf 8523341883)) (lf 2105565) (lf 3539285)) (node (node (lf 972878685320454280) (lf 9371927868729675431980) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 126458200129735) (lf 1107993268392067084) (lf 126458200129735) (lf 126458200129735)) (lf 16846332147) (lf 783705504496336912)) (node (node (lf 57727112224777) (lf 141297310679052) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 107762206408726) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501134042) (lf 927843783054745658)) (node (node (lf 65424767508503) (lf 8657453082) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885001) (lf 108864805060676) (lf 16711885001) (lf 16711885001)) (lf 3424537) (lf 9150404799263056248856))) (node (node (node (lf 24740957921293) (lf 8855274911780210950174) (lf 24740957921293) (lf 24740957921293)) (node (lf 516145) (lf 17249026170) (lf 516145) (lf 516145)) (lf 133056612319460) (lf 3228003)) (node (node (lf 120958896832669) (lf 9371900852629469298742) (lf 120958896832669) (lf 120958896832669)) (node (lf 114912455598217) (lf 213006) (lf 114912455598217) (lf 114912455598217)) (lf 139104664461525) (lf 918820090991370268)) (node (node (lf 7315234853) (lf 137449758998540) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771155) (lf 1044943972181000218) (lf 134704738771155) (lf 134704738771155)) (lf 1153060609606779068) (lf 1144052852273938499)) (node (node (lf 3825639449) (lf 127554154201124) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 115462009143366) (lf 1810525) (lf 1810525)) (lf 3260709) (lf 9150296715071022415900))) (node (node (node (lf 82209907429036952849072140) (lf 9372080983420424912926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105505) (lf 7748515291257270468616) (lf 2105505) (lf 2105505)) (lf 128108608430249) (lf 3211639)) (node (node (lf 999903581619609750) (lf 9372080998813587701818) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12249052440094493409292) (lf 945864778902454286) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 140204444672215) (lf 1080956277062393896)) (node (node (lf 12752117926) (lf 88520752545812) (lf 12752117926) (lf 12752117926)) (node (lf 119311441748167) (lf 115455969345572) (lf 119311441748167) (lf 119311441748167)) (lf 2105599) (lf 7600833256674315042832)) (node (node (lf 4228341787) (lf 141302814277682) (lf 4228341787) (lf 4228341787)) (node (lf 16980353229) (lf 127557442535506) (lf 16980353229) (lf 16980353229)) (lf 3195187) (lf 7822230220953321111580))) (node (node (node (lf 47832447049751) (lf 7379535393577343860780) (lf 47832447049751) (lf 47832447049751)) (node (lf 116561924391109) (lf 114700) (lf 116561924391109) (lf 116561924391109)) (lf 2056427) (lf 3391869)) (node (node (lf 1368103) (lf 141302814277665) (lf 1368103) (lf 1368103)) (node (lf 5436416017) (lf 115454224138260) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 819750794189783086)) (node (node (lf 32439284441139) (lf 2105364) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777753) (lf 945864778902454322) (lf 1777753) (lf 1777753)) (lf 3416479) (lf 7895918115857467949080)) (node (node (lf 4094074909) (lf 945864778902454305) (lf 4094074909) (lf 4094074909)) (lf 14967038111) (lf 3342661) (lf 9371909845535072895004)))) (node (node (node (node (lf 40134926016521) (lf 7822230222052832739358) (lf 40134926016521) (lf 40134926016521)) (node (lf 8523341855) (lf 1108013062487457896) (lf 8523341855) (lf 8523341855)) (lf 1777825) (lf 3490139)) (node (node (lf 50031738740763) (lf 9372080991117006307372) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 1044950569250865164) (lf 57729259986953) (lf 57729259986953)) (lf 16846315731) (lf 1116971880478695440)) (node (node (lf 828759099802173576) (lf 91270269943820) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 133055538430163) (lf 115458787917846) (lf 133055538430163) (lf 133055538430163)) (lf 9298289549712696230074) (lf 1080966172667043898)) (node (node (lf 65424633159703) (lf 141302814277658) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278171) (lf 115461874925636) (lf 51133398278171) (lf 51133398278171)) (lf 3244315) (lf 9372026936926361485336))) (node (node (node (lf 1206988891270283277) (lf 7600959365160463040542) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1564849) (lf 945830694041518088) (lf 1564849) (lf 1564849)) (lf 16577798375) (lf 3178857)) (node (node (lf 34636696870935) (lf 9372062982216054931510) (lf 34636696870935) (lf 34636696870935)) (node (lf 8560262142083443769480) (lf 107756703334414) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9298276040563618513076) (lf 783713201077731358)) (node (node (lf 12617908397) (lf 17247191054) (lf 12617908397) (lf 12617908397)) (node (lf 134704738771141) (lf 1126008766681628698) (lf 134704738771141) (lf 134704738771141)) (lf 115457138711704186634616894) (lf 6420169578360718196752)) (node (node (lf 8120639513) (lf 2105380) (lf 8120639513) (lf 8120639513)) (node (lf 6241820749) (lf 1044943972449714246) (lf 6241820749) (lf 6241820749)) (lf 3227943) (lf 6862945485923151052828))) (node (node (node (lf 114361021759633) (lf 8043618178033072422952) (lf 114361021759633) (lf 114361021759633)) (node (lf 680003) (lf 8560235080896750436360) (lf 680003) (lf 680003)) (lf 132506789159081) (lf 3375481)) (node (node (lf 270367) (lf 9372081008709192351820) (lf 270367) (lf 270367)) (node (lf 120960239378628) (lf 1044950569250865166) (lf 120960239378628) (lf 120960239378628)) (lf 140204310323415) (lf 837764093187670060)) (node (node (lf 7583703081) (lf 17247272980) (lf 7583703081) (lf 7583703081)) (node (lf 135804653068499) (lf 134148204101668) (lf 135804653068499) (lf 135804653068499)) (lf 3162371) (lf 9371765723749927010320)) (node (node (lf 8254873627) (lf 2105394) (lf 8254873627) (lf 8254873627)) (node (lf 6376087639) (lf 134154512400466) (lf 6376087639) (lf 6376087639)) (lf 3391803) (lf 9371765730346996776988))) (node (node (node (lf 118209782161559) (lf 8855337969871575646252) (lf 118209782161559) (lf 118209782161559)) (node (lf 1630279) (lf 108856348983308) (lf 1630279) (lf 1630279)) (lf 62129722466349) (lf 3506557)) (node (node (lf 161631833538599) (lf 141296371138568) (lf 161631833538599) (lf 161631833538599)) (node (lf 16174948559) (lf 1044943972181000212) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812229816) (lf 927837185984978990)) (node (node (lf 1482805) (lf 137449758998548) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 1126008766681628722) (lf 5973385289) (lf 5973385289)) (lf 3547567) (lf 6641584554839210524696)) (node (node (lf 8389107741) (lf 108862456561734) (lf 8389107741) (lf 8389107741)) (lf 778329) (lf 3424585) (lf 9371927859933582409756)))) (node (node (node (node (lf 110511187435657) (lf 8855256897381701435422) (lf 110511187435657) (lf 110511187435657)) (node (lf 17114325179) (lf 135250735710316) (lf 17114325179) (lf 17114325179)) (lf 876611) (lf 3408225)) (node (node (lf 1270064576834289691) (lf 9371765743541136310324) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 114912455614661) (lf 127550597431308) (lf 114912455614661) (lf 114912455614661)) (lf 66528305913909) (lf 810731500307120152)) (node (node (lf 8560118009301034123400) (lf 141301337702412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734814781461) (lf 107756703334426) (lf 46734814781461) (lf 46734814781461)) (lf 68727329366109) (lf 1080973869248479299)) (node (node (lf 135801968320663) (lf 135250735710234) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844770185242) (lf 13154222148) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3440925) (lf 6715326497336932417564))) (node (node (node (lf 43432789811215) (lf 8043735266125826129950) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548465) (lf 7748308125674411048968) (lf 1548465) (lf 1548465)) (lf 16577781927) (lf 3408241)) (node (node (lf 52231030431771) (lf 8043708259921224646714) (lf 52231030431771) (lf 52231030431771)) (node (lf 15772377293) (lf 7248166926) (lf 15772377293) (lf 15772377293)) (lf 9298276040562678857908) (lf 981871586225709086)) (node (node (lf 12617908397) (lf 108862456250382) (lf 12617908397) (lf 12617908397)) (node (lf 1098999269854716114) (lf 882796790993436708) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445881521099733975230) (lf 6346391609265000529936)) (node (node (lf 12416622761) (lf 1044926383820439590) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 13288439878) (lf 8389369885) (lf 8389369885)) (lf 3522857) (lf 7379472334386467536924))) (node (node (node (lf 46731190542357) (lf 7527055302971760164908) (lf 46731190542357) (lf 46731190542357)) (node (lf 1459208065542299714) (lf 1107960283043561480) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 8855486620552901755048) (lf 3473785)) (node (node (lf 1319071) (lf 9372081013107238862932) (lf 1319071) (lf 1319071)) (node (lf 122059751022790) (lf 1108000964973576206) (lf 122059751022790) (lf 122059751022790)) (lf 9372063017957968363734) (lf 954857684640227372)) (node (node (lf 11879702673) (lf 17247387668) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164759) (lf 945847188461338662) (lf 135804116164759) (lf 135804116164759)) (lf 3227907) (lf 9372026932528314974224)) (node (node (lf 137451705696443) (lf 141304022384690) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604055) (lf 135255500439656) (lf 8523604055) (lf 8523604055)) (lf 3440961) (lf 8855274910680699322396))) (node (node (node (lf 963870386419859607) (lf 9150503889449974857772) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1468220762757849154) (lf 107756703334412) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 62129722695729) (lf 3408255)) (node (node (lf 126455515512999) (lf 1044923633363648520) (lf 126455515512999) (lf 126455515512999)) (node (lf 14027432081) (lf 884756) (lf 14027432081) (lf 14027432081)) (lf 69827377979499) (lf 1080959575597277230)) (node (node (lf 64324987297813) (lf 141297311383574) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 127550597431346) (lf 5973286937) (lf 5973286937)) (lf 3293455) (lf 7527046284777389129752)) (node (node (lf 12685058221) (lf 1107994370789785670) (lf 12685058221) (lf 12685058221)) (lf 106390194915959185433296928) (lf 3457357) (lf 6715371534432717832222)))) (node (node (node (node (lf 109961364504713) (lf 7527109338470707314718) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819226783) (lf 17248977012) (lf 12819226783) (lf 12819226783)) (lf 1990885) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 9372080995515052818484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912455614601) (lf 134148204101644) (lf 114912455614601) (lf 114912455614601)) (lf 139104664576213) (lf 711654507528044572)) (node (node (lf 163834346553388) (lf 1318924) (lf 163834346553388) (lf 163834346553388)) (node (lf 102762089264516544363790356) (lf 107759387836442) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 114852675792886373586534460) (lf 1135019264605519939)) (node (node (lf 9076653869361651826838) (lf 10804936740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070931) (lf 135253084520516) (lf 14967070931) (lf 14967070931)) (lf 3522847) (lf 7822131141761518780444))) (node (node (node (lf 9346855575561) (lf 9150566932148176764958) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515681) (lf 7748380183268449107976) (lf 1515681) (lf 1515681)) (lf 66528037642281) (lf 3506545)) (node (node (lf 86441664369572614550798358) (lf 9150566947541339553850) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128657491869900) (lf 107759387836430) (lf 128657491869900) (lf 128657491869900)) (lf 66528440148023) (lf 783718698635870248)) (node (node (lf 104465417232550) (lf 10805411854) (lf 104465417232550) (lf 104465417232550)) (node (lf 47834326425623) (lf 1044943972181000228) (lf 47834326425623) (lf 47834326425623)) (lf 1056895) (lf 7895918111459421437968)) (node (node (lf 16711622809) (lf 1125991177113255974) (lf 16711622809) (lf 16711622809)) (node (lf 14832853149) (lf 135253218738246) (lf 14832853149) (lf 14832853149)) (lf 3260715) (lf 6862972507520915324956))) (node (node (node (lf 1237015) (lf 9150395803058917769260) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 108856348885004) (lf 125907840344261) (lf 125907840344261)) (lf 1925227) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 9372063014101892137072) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5436448841) (lf 16509747214) (lf 5436448841) (lf 5436448841)) (lf 9372063017957162926262) (lf 1116987273641484332)) (node (node (lf 16174686381) (lf 141302814277652) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571270) (lf 891820483057057842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443) (lf 6862891440528599253016)) (node (node (lf 4094124085) (lf 141300398391364) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 135256305746036) (lf 14967070927) (lf 14967070927)) (lf 3178821) (lf 8043681221830785957916))) (node (node (node (lf 84628054252200188107210760) (lf 8855401020266358947884) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023109831) (lf 891820483057057804) (lf 127008023109831) (lf 127008023109831)) (lf 140753663492304) (lf 702640711203520528)) (node (node (lf 26940786663461) (lf 1125988426656464904) (lf 26940786663461) (lf 26940786663461)) (node (lf 12470404365078758056002) (lf 7748380190965030502422) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 69827243499579) (lf 837769590745808950)) (node (node (lf 16376070325) (lf 17247272986) (lf 16376070325) (lf 16376070325)) (node (lf 16711885015) (lf 135247849947186) (lf 16711885015) (lf 16711885015)) (lf 3522833) (lf 8855247886883911794712)) (node (node (lf 16980091037) (lf 17248698450) (lf 16980091037) (lf 16980091037)) (lf 2105567) (lf 3293523) (lf 6862963501421172195358))))) (node (node (node (node (node (lf 1122313) (lf 6862972508620426952734) (lf 1122313) (lf 1122313)) (node (lf 4228309023) (lf 15570575464) (lf 4228309023) (lf 4228309023)) (lf 1810593) (lf 3424599)) (node (node (lf 32437673631771) (lf 9150666019036560490540) (lf 32437673631771) (lf 32437673631771)) (node (lf 126458200178887) (lf 945864778902454284) (lf 126458200178887) (lf 126458200178887)) (lf 16443662547) (lf 837748700024881168)) (node (node (lf 89464347826477860678582280) (lf 10804740108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970954121427) (lf 891795196839772182) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9372081034555501134010) (lf 954865381221621818)) (node (node (lf 30239992635415) (lf 17247387674) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564270233) (lf 9002902928456405270596) (lf 14564270233) (lf 14564270233)) (lf 3473689) (lf 9371765728147973521432))) (node (node (node (lf 42333143965709) (lf 9150422816960100646942) (lf 42333143965709) (lf 42333143965709)) (node (lf 96718788214909369626001440) (lf 1126034058066739316) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16443580645) (lf 3260771)) (node (node (lf 120958896832669) (lf 8855401025763917086774) (lf 120958896832669) (lf 120958896832669)) (node (lf 128106595131529) (lf 115454224138254) (lf 128106595131529) (lf 128106595131529)) (lf 139104664461493) (lf 963856087936163868)) (node (node (lf 7315234829) (lf 10804690958) (lf 7315234829) (lf 7315234829)) (node (lf 121510330785989) (lf 108858899480602) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609204125884) (lf 6420151563962208682000)) (node (node (lf 8120639541) (lf 141302814277668) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 9002956972751445442630) (lf 6241869909) (lf 6241869909)) (lf 3309861) (lf 9297870667660967264284))) (node (node (node (lf 82209907429036952849072136) (lf 7379481348182792060968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9445588753034933305504) (lf 8560172030501967134728) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 128108474212521) (lf 3228023)) (node (node (lf 122058542678175) (lf 9372026963314640552008) (lf 122058542678175) (lf 122058542678175)) (node (lf 12249124504285802504204) (lf 108858899480590) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 140204444672183) (lf 1116985074618228776)) (node (node (lf 3288702993) (lf 141297310679060) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415303) (lf 14093533220) (lf 135804250415303) (lf 135804250415303)) (lf 2105597) (lf 6715398548333900709904)) (node (node (lf 3959840795) (lf 10805411890) (lf 3959840795) (lf 3959840795)) (node (lf 14832738461) (lf 14093746258) (lf 14832738461) (lf 14832738461)) (lf 3277107) (lf 8043591149838238384156))) (node (node (node (lf 1252047979033116695) (lf 8043618180232095678508) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 125358017413317) (lf 882787994900283404) (lf 125358017413317) (lf 125358017413317)) (lf 68727060930667) (lf 3416479)) (node (node (lf 30239724216359) (lf 137449759055994) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965201) (lf 7248166932) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848) (lf 837765192699297838)) (node (node (lf 168228903354419) (lf 134151224066068) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973401685) (lf 108858899480626) (lf 5973401685) (lf 5973401685)) (lf 3449251) (lf 8043492068447412797464)) (node (node (lf 8389107765) (lf 945864784204152902) (lf 8389107765) (lf 8389107765)) (lf 17114587343) (lf 3162439) (lf 8855419025868775440412)))) (node (node (node (node (lf 40134926082057) (lf 8043591150937750011934) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819325111) (lf 1157560359734657128) (lf 12819325111) (lf 12819325111)) (lf 2105553) (lf 3539291)) (node (node (lf 1270046982769180699) (lf 8043618181331607306286) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 99135164195684672269221896) (lf 115455969345548) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2007157) (lf 702645109250031640)) (node (node (lf 1044936280432255142) (lf 10804936716) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 133055538446547) (lf 9002956946363166375958) (lf 133055538446547) (lf 133055538446547)) (lf 9372076526007534436538) (lf 1116994970222878778)) (node (node (lf 93696104730989123407855638) (lf 10805411866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 9076743947946906239044) (lf 52232909905947) (lf 52232909905947)) (lf 3277083) (lf 9372080980121890029592))) (node (node (node (lf 1207006484530069517) (lf 8043681222930297585694) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1564833) (lf 1107960283042775048) (lf 1564833) (lf 1564833)) (lf 15638257863) (lf 3244397)) (node (node (lf 52228882915351) (lf 9372080996614564446262) (lf 52228882915351) (lf 52228882915351)) (node (lf 8560262142083443753096) (lf 108856349179918) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298276040563618382004) (lf 837756396606275614)) (node (node (lf 1441965) (lf 17247272974) (lf 1441965) (lf 1441965)) (node (lf 134705007206597) (lf 115455969345562) (lf 134705007206597) (lf 134705007206597)) (lf 14093889002893577273406) (lf 6862891436130552741904)) (node (node (lf 12416639145) (lf 141303619682340) (lf 12416639145) (lf 12416639145)) (node (lf 8389369941) (lf 127556637229126) (lf 8389369941) (lf 8389369941)) (lf 3260711) (lf 8043537106642709839900))) (node (node (node (lf 936845490254913672) (lf 9371846801737359360040) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1613893) (lf 115457848393736) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3408249)) (node (node (lf 270365) (lf 9372026966613175435342) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 115455969345550) (lf 1695823) (lf 1695823)) (lf 140204310323383) (lf 900814488306475052)) (node (node (lf 7583703057) (lf 91270269943828) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631447) (lf 7748515307749944885286) (lf 122609976631447) (lf 122609976631447)) (lf 3187075) (lf 8043618164838932889616)) (node (node (lf 94905178124558541550665754) (lf 134151224066098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604059) (lf 135254024044626) (lf 8523604059) (lf 8523604059)) (lf 3350935) (lf 7822257242551085383708))) (node (node (node (lf 100066162573463) (lf 9150485875051465343020) (lf 100066162573463) (lf 100066162573463)) (node (lf 12027664488512367419458) (lf 213004) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 68726792233005) (lf 3539325)) (node (node (lf 100617059377319) (lf 88519813136392) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448465) (lf 1098987168514752532) (lf 14027448465) (lf 14027448465)) (lf 9445854497302006923448) (lf 954858784151855150)) (node (node (lf 29140480991253) (lf 141304022384660) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 1044950569250865202) (lf 8120901717) (lf 8120901717)) (lf 3211529) (lf 6715371531134182948888)) (node (node (lf 12685107373) (lf 141300532609094) (lf 12685107373) (lf 12685107373)) (lf 761945) (lf 3457353) (lf 9372026939125384740892)))) (node (node (node (node (lf 110512261177481) (lf 9150404802561591132190) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819292335) (lf 141303753916524) (lf 12819292335) (lf 12819292335)) (lf 23757406274) (lf 3440993)) (node (node (lf 15944730714125) (lf 7822257255745224917044) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502125765) (lf 15570108428) (lf 119310502125765) (lf 119310502125765)) (lf 68727329169461) (lf 837753098071392280)) (node (node (lf 1044936280432255112) (lf 141302814277644) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 64327135158293) (lf 108856349179930) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658419772) (lf 1117002666804314179)) (node (node (lf 855785096552431766) (lf 141304022384666) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853203) (lf 1098986069003436100) (lf 14832853203) (lf 14832853203)) (lf 3490077) (lf 6862900449926877265948))) (node (node (node (lf 43433863553039) (lf 8043744273325080887326) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548449) (lf 882780298319003656) (lf 1548449) (lf 1548449)) (lf 15503777959) (lf 3441009)) (node (node (lf 52228882882575) (lf 8043735281518988918842) (lf 52228882882575) (lf 52228882882575)) (node (lf 1794253) (lf 409614) (lf 1794253) (lf 1794253)) (lf 2023543) (lf 1116979577060089886)) (node (node (lf 1433647) (lf 115459526115342) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716100) (lf 1044942872669356068) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1153061709118423230) (lf 6862900443329807499280)) (node (node (lf 16711622837) (lf 1157552658723962918) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 1098987168515063878) (lf 14832853205) (lf 14832853205)) (lf 3162411) (lf 7822194192156302082076))) (node (node (node (lf 46732801155093) (lf 9150368781461153497132) (lf 46732801155093) (lf 46732801155093)) (node (lf 1459212463588810818) (lf 1342291980) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 9150634525732254580904) (lf 3506553)) (node (node (lf 1319069) (lf 9372026971011221946454) (lf 1319069) (lf 1319069)) (node (lf 5436465229) (lf 15570108430) (lf 5436465229) (lf 5436465229)) (lf 9372063017957968363702) (lf 963864884029186092)) (node (node (lf 16174686383) (lf 108862456250388) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 115459861659686) (lf 135804653068487) (lf 135804653068487)) (lf 3252619) (lf 9372080975723843518480)) (node (node (lf 137451705696443) (lf 945863679390810145) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054815) (lf 16509747308) (lf 6376054815) (lf 6376054815)) (lf 3506497) (lf 9150422815860589019164))) (node (node (node (lf 117659959279767) (lf 9371864818334892130348) (lf 117659959279767) (lf 117659959279767)) (node (lf 118211393167559) (lf 115454224252940) (lf 118211393167559) (lf 118211393167559)) (lf 13577380161132188794928) (lf 3441023)) (node (node (lf 126456052383911) (lf 141296371859464) (lf 126456052383911) (lf 126456052383911)) (node (lf 16174948553) (lf 134148204101652) (lf 16174948553) (lf 16174948553)) (lf 69827377979483) (lf 1116988373153112110)) (node (node (lf 12617973941) (lf 10805755926) (lf 12617973941) (lf 12617973941)) (node (lf 8120901657) (lf 15570108466) (lf 8120901657) (lf 8120901657)) (lf 3408145) (lf 7822194189957278826520)) (node (node (lf 16980091061) (lf 1126008769299300422) (lf 16980091061) (lf 16980091061)) (lf 1827037) (lf 3490125) (lf 6862945487022662680606)))) (node (node (node (node (lf 109962438246537) (lf 7822257243650597011486) (lf 109962438246537) (lf 109962438246537)) (node (lf 17114325167) (lf 16510099574) (lf 17114325167) (lf 17114325167)) (lf 1925351) (lf 3539297)) (node (node (lf 85837127663781805736230924) (lf 8043618185729653817398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107668906183) (lf 135247849947148) (lf 128107668906183) (lf 128107668906183)) (lf 139104933028053) (lf 774704902311346204)) (node (node (lf 163834346553390) (lf 2105356) (lf 163834346553390) (lf 163834346553390)) (node (lf 102762974726248130400632852) (lf 13153894426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105067245789) (lf 1135026961187029059)) (node (node (lf 3825655861) (lf 17247387684) (lf 3825655861) (lf 3825655861)) (node (lf 16846151899) (lf 137452107808836) (lf 16846151899) (lf 16846151899)) (lf 3178789) (lf 7895918118056491204636))) (node (node (node (lf 26939175854093) (lf 9298140884738121613342) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105529) (lf 945830694041829384) (lf 2105529) (lf 2105529)) (lf 62129453998121) (lf 3539313)) (node (node (lf 86441664369572614550765582) (lf 9298140900131284402234) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1679437) (lf 13153894414) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 837761894164414504)) (node (node (lf 11812593830) (lf 1318926) (lf 11812593830) (lf 11812593830)) (node (lf 65426780905495) (lf 108858899480612) (lf 65426780905495) (lf 65426780905495)) (lf 1056893) (lf 8043492064049366286352)) (node (node (lf 1531963) (lf 107762944606258) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 137452242026566) (lf 14832804045) (lf 14832804045)) (lf 3309867) (lf 7527055294175667142684))) (node (node (node (lf 30238650343447) (lf 9297969755648862617644) (lf 30238650343447) (lf 30238650343447)) (node (lf 125908377215173) (lf 115454223958028) (lf 125908377215173) (lf 125908377215173)) (lf 8255283307) (lf 3244411)) (node (node (lf 160531650773029) (lf 9372081028500401651824) (lf 160531650773029) (lf 160531650773029)) (node (lf 7583965261) (lf 882787994900283412) (lf 7583965261) (lf 7583965261)) (lf 9372058511608756486326) (lf 1135001672419401772)) (node (node (lf 11879653521) (lf 10805411860) (lf 11879653521) (lf 11879653521)) (node (lf 8191327264458147414166) (lf 107759387836466) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163) (lf 8043483061248158040088)) (node (node (lf 4094124077) (lf 13154656324) (lf 4094124077) (lf 4094124077)) (lf 14967070879) (lf 3227973) (lf 8043699236229295472668))) (node (node (node (lf 84628054252200188107194376) (lf 9150548925446248644652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1035945575865450695) (lf 945863679390810124) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 140753663295664) (lf 711647910458277904)) (node (node (lf 22542605918217) (lf 10804641804) (lf 22542605918217) (lf 22542605918217)) (node (lf 1522263958689046594) (lf 891795194289471510) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 13946306041455445884986) (lf 1144014369366499382)) (node (node (lf 16376103093) (lf 91270269943834) (lf 16376103093) (lf 16376103093)) (node (lf 14564384921) (lf 16375513138) (lf 14564384921) (lf 14564384921)) (lf 3326229) (lf 9297969744653746339864)) (node (node (lf 1564735) (lf 1098993768604794962) (lf 1564735) (lf 1564735)) (lf 1826977) (lf 3342675) (lf 7379472335485979164702))))) (node (node (node (node (node (lf 22541666230281) (lf 7379481342685233922078) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341879) (lf 17248878696) (lf 8523341879) (lf 8523341879)) (lf 1777873) (lf 3359067)) (node (node (lf 50029859676187) (lf 9372026947921477763116) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 108858899480588) (lf 1646665) (lf 1646665)) (lf 16846348531) (lf 918813493921603600)) (node (node (lf 89464347826477860678565896) (lf 10804822028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119861130461395) (lf 9224263832052555104278) (lf 119861130461395) (lf 119861130461395)) (lf 9372081034555501002938) (lf 963872580610580538)) (node (node (lf 65424633258023) (lf 108862456250394) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711884953) (lf 9224263857341322543172) (lf 16711884953) (lf 16711884953)) (lf 3490073) (lf 8043618169236979400728))) (node (node (node (lf 42334217707533) (lf 9297996769550045495326) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 1126035157578367094) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 3309923)) (node (node (lf 120958896832669) (lf 9150548930943806783542) (lf 120958896832669) (lf 120958896832669)) (node (lf 8560262142083443769540) (lf 7248052238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104664330421) (lf 981870486714081308)) (node (node (lf 59926403915789) (lf 17247141902) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206611) (lf 1098987168514752538) (lf 134705007206611) (lf 134705007206611)) (lf 2089087) (lf 5829873768000938803216)) (node (node (lf 3825541145) (lf 17247862820) (lf 3825541145) (lf 3825541145)) (node (lf 8389369947) (lf 9076743949046417866822) (lf 8389369947) (lf 8389369947)) (lf 3162407) (lf 9371657643955939688476))) (node (node (node (lf 82209907429036952849055752) (lf 7896026211044618059816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 565315) (lf 7748524298456525225992) (lf 565315) (lf 565315)) (lf 136905372803273) (lf 3252619)) (node (node (lf 999903581619609750) (lf 9372081006510169096264) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14027432133) (lf 13288128526) (lf 14027432133) (lf 14027432133)) (lf 136905775308983) (lf 783720897659125804)) (node (node (lf 7583703085) (lf 10804740116) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 127550597431332) (lf 119311441649815) (lf 119311441649815)) (lf 2105593) (lf 7379481334988652527632)) (node (node (lf 8254873651) (lf 17247862834) (lf 8254873651) (lf 8254873651)) (node (lf 16980353181) (lf 1108000964973789266) (lf 16980353181) (lf 16980353181)) (lf 3309875) (lf 6863008536317934354460))) (node (node (node (lf 100615985504407) (lf 9297996777246626889772) (lf 100615985504407) (lf 100615985504407)) (node (lf 125358554284229) (lf 891795194289242124) (lf 125358554284229) (lf 125358554284229)) (lf 68727060930637) (lf 3441021)) (node (node (lf 161631296618535) (lf 141296371073032) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027448525) (lf 891820483057057812) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072) (lf 900815587818102830)) (node (node (lf 168229171789875) (lf 141303619682324) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901719) (lf 13288128562) (lf 8120901719) (lf 8120901719)) (lf 3482023) (lf 8855148807692109463576)) (node (node (lf 4094009373) (lf 945864782056669254) (lf 4094009373) (lf 4094009373)) (lf 14966972575) (lf 3211591) (lf 9150566931048665137180)))) (node (node (node (node (lf 1188989886728896521) (lf 6863008537417445982238) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819325103) (lf 1126027460996972648) (lf 12819325103) (lf 12819325103)) (lf 1712289) (lf 3318163)) (node (node (lf 1270064574955225115) (lf 7600959373956556062766) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 99135754527527676485877768) (lf 14093533196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727597867093) (lf 774702703288090648)) (node (node (lf 1044931881915957384) (lf 108862456250380) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1744981) (lf 127553416003606) (lf 1744981) (lf 1744981)) (lf 2072701) (lf 1135009369000796218)) (node (node (lf 135802102669479) (lf 1318938) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844770185298) (lf 1044942872938086468) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3293467) (lf 6346391615862070296604))) (node (node (node (lf 1207006484530167821) (lf 7600977379558972555294) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 2105535) (lf 945830694041534472) (lf 2105535) (lf 2105535)) (lf 15638257831) (lf 3342701)) (node (node (lf 34636696870927) (lf 8043681238323460374586) (lf 34636696870927) (lf 34636696870927)) (node (lf 14698537165) (lf 115454224252942) (lf 14698537165) (lf 14698537165)) (lf 9150688575524852891828) (lf 918821190502998046)) (node (node (lf 12617908397) (lf 10804936718) (lf 12617908397) (lf 12617908397)) (node (lf 9003002018649834406084) (lf 14093533210) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093889002893308837950) (lf 7600761199080276983824)) (node (node (lf 12416639129) (lf 137449758998564) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 9003056051943247773766) (lf 6241820701) (lf 6241820701)) (lf 3309863) (lf 6641602571436743295004))) (node (node (node (lf 936845490254913672) (lf 9372026945722454507560) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 46734412161093) (lf 9076743914961557405704) (lf 46734412161093) (lf 46734412161093)) (lf 9150666052579048063176) (lf 3424633)) (node (node (lf 270361) (lf 9372081009808703979598) (lf 270361) (lf 270361)) (node (lf 14027448519) (lf 14093533198) (lf 14027448519) (lf 14027448519)) (lf 140204310192311) (lf 918828887084392492)) (node (node (lf 11879702701) (lf 141298384551956) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164807) (lf 8560172046994641551398) (lf 135804116164807) (lf 135804116164807)) (lf 3195139) (lf 7600959357463881646096)) (node (node (lf 12752224443) (lf 135250735710258) (lf 12752224443) (lf 12752224443)) (node (lf 6376087583) (lf 137453047332946) (lf 6376087583) (lf 6376087583)) (lf 3375425) (lf 7896044218846057807900))) (node (node (node (lf 117658348617879) (lf 7896125292435443646508) (lf 117658348617879) (lf 117658348617879)) (node (lf 1468216364308684866) (lf 108856349065228) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 13429734148749316948012) (lf 3359103)) (node (node (lf 127005875314855) (lf 747686057956655112) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027432137) (lf 1044950569250865172) (lf 14027432137) (lf 14027432137)) (lf 9445854496202495295672) (lf 963865983540813870)) (node (node (lf 64324987412517) (lf 88520752578582) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 115455969345586) (lf 5973385241) (lf 5973385241)) (lf 3244301) (lf 7895963151853741735960)) (node (node (lf 12685107357) (lf 13288874054) (lf 12685107357) (lf 12685107357)) (lf 1056857) (lf 3490121) (lf 9372080982320913285148)))) (node (node (node (node (lf 110512261243017) (lf 9371765731446508404766) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292319) (lf 137449758998636) (lf 12819292319) (lf 12819292319)) (lf 1892581) (lf 3473761)) (node (node (lf 51129237069845) (lf 8043618184630142189620) (lf 51129237069845) (lf 51129237069845)) (node (lf 128106595147973) (lf 1099005860212703244) (lf 128106595147973) (lf 128106595147973)) (lf 1675407239156768852) (lf 1080947480969371672)) (node (node (lf 163831125229612) (lf 10805411852) (lf 163831125229612) (lf 163831125229612)) (node (lf 64327672045589) (lf 891820483057057818) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672658288700) (lf 1080976068271767619)) (node (node (lf 1107989974287311014) (lf 91270269943844) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003542139091) (lf 1126007667170312260) (lf 138003542139091) (lf 138003542139091)) (lf 3359007) (lf 7526983236581629083676))) (node (node (node (lf 43433863667727) (lf 8855401012569777553438) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105533) (lf 945830694041714696) (lf 2105533) (lf 2105533)) (lf 1908841) (lf 3457393)) (node (node (lf 86440483642843358226989070) (lf 8043744288718243676218) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 15772377295) (lf 891820483057057806) (lf 15772377295) (lf 15772377295)) (lf 69827109511255) (lf 1134993975838007326)) (node (node (lf 3154436111) (lf 127554154201102) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 13153894436) (lf 1761367) (lf 1761367)) (lf 1153061708849987774) (lf 7379409277394614468624)) (node (node (lf 12416524441) (lf 11141390374) (lf 12416524441) (lf 12416524441)) (node (lf 14832853197) (lf 1107994367904022598) (lf 14832853197) (lf 14832853197)) (lf 3195179) (lf 8043555121041219354652))) (node (node (node (lf 46732801187861) (lf 6862999537914772619308) (lf 46732801187861) (lf 46732801187861)) (node (lf 1459212463857246274) (lf 2416033804) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 9150666052579047833768) (lf 3539321)) (node (node (lf 1319065) (lf 9372081014206750490710) (lf 1319065) (lf 1319065)) (node (lf 5436465225) (lf 134148204101646) (lf 5436465225) (lf 5436465225)) (lf 9372063017957968232630) (lf 981879282807103532)) (node (node (lf 11879686313) (lf 115459526115348) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 127554489745446) (lf 122609976533143) (lf 122609976533143)) (lf 3260675) (lf 5829873772398985314328)) (node (node (lf 16778756283) (lf 945863684692525124) (lf 16778756283) (lf 16778756283)) (node (lf 8523603999) (lf 16778215532) (lf 8523603999) (lf 8523603999)) (lf 3522881) (lf 9297996768450533867548))) (node (node (node (lf 13745439023113) (lf 9150539918246993887276) (lf 13745439023113) (lf 13745439023113)) (node (lf 127007486189767) (lf 7248166924) (lf 127007486189767) (lf 127007486189767)) (lf 13577380161131920359472) (lf 3506559)) (node (node (lf 126456052433063) (lf 10805641224) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027399313) (lf 882787994900316182) (lf 14027399313) (lf 14027399313)) (lf 69827377979451) (lf 1135002771931029550)) (node (node (lf 134153036562613) (lf 1157560354231730198) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384981) (lf 884786) (lf 14564384981) (lf 14564384981)) (lf 3440913) (lf 7379481339386699038744)) (node (node (lf 12684992669) (lf 1044950573076250706) (lf 12684992669) (lf 12684992669)) (lf 1827033) (lf 3162451) (lf 7895963155152276619294)))) (node (node (node (node (lf 109962438312073) (lf 7896044219945569435678) (lf 109962438312073) (lf 109962438312073)) (node (lf 17114325151) (lf 17248993398) (lf 17114325151) (lf 17114325151)) (lf 1990887) (lf 3162467)) (node (node (lf 12617777309) (lf 9371846809433940754486) (lf 12617777309) (lf 12617777309)) (node (lf 128106595147913) (lf 16509747212) (lf 128106595147913) (lf 128106595147913)) (lf 139104933028021) (lf 783712101566103580)) (node (node (lf 1417261) (lf 141303619682316) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 1126007667169984538) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153060609606975708) (lf 1117024657037197379)) (node (node (lf 3825655833) (lf 108862456250404) (lf 3825655833) (lf 3825655833)) (node (lf 16846119123) (lf 8560235114981610897478) (lf 16846119123) (lf 16846119123)) (lf 3195173) (lf 8043492070646436053020))) (node (node (node (lf 44531361898509) (lf 9371927861033094037534) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450145) (lf 74774038855688) (lf 1450145) (lf 1450145)) (lf 66527500509225) (lf 3309941)) (node (node (lf 104464343359638) (lf 9371927876426256826426) (lf 104464343359638) (lf 104464343359638)) (node (lf 44535388872717) (lf 1098986069003108366) (lf 44535388872717) (lf 44535388872717)) (lf 1684415537923154006) (lf 900812289283219496)) (node (node (lf 12752126127) (lf 2105358) (lf 12752126127) (lf 12752126127)) (node (lf 103367511432038939215151126) (lf 13288128548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056889) (lf 6420223621556246741008)) (node (node (lf 4094124059) (lf 108862456250418) (lf 4094124059) (lf 4094124059)) (node (lf 16980353237) (lf 9224480031222948347974) (lf 16980353237) (lf 16980353237)) (lf 3326251) (lf 7600842270470639566876))) (node (node (node (lf 47830836387863) (lf 7527091331768779194412) (lf 47830836387863) (lf 47830836387863)) (node (lf 125908377247941) (lf 127550328258572) (lf 125908377247941) (lf 125908377247941)) (lf 893035) (lf 3277179)) (node (node (lf 160532187643941) (lf 9372081032898448162936) (lf 160532187643941) (lf 160532187643941)) (node (lf 5436448785) (lf 945838390622994452) (lf 5436448785) (lf 5436448785)) (lf 2039929) (lf 1144008871808360492)) (node (node (lf 16174686377) (lf 17247862804) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571222) (lf 13153894450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211) (lf 6198817661073102192664)) (node (node (lf 4094124061) (lf 17248583748) (lf 4094124061) (lf 4094124061)) (lf 14967038159) (lf 3260741) (lf 8043735265026314502172))) (node (node (node (lf 972878685320454294) (lf 9298122878036193493036) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 117661570236615) (lf 13153894412) (lf 117661570236615) (lf 117661570236615)) (lf 1153054011328954544) (lf 756683906732064784)) (node (node (lf 57727112241189) (lf 17247141900) (lf 57727112241189) (lf 57727112241189)) (node (lf 1522266157712302146) (lf 7748515298953851863062) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 13946297033705294348346) (lf 900822184887869498)) (node (node (lf 134153036562613) (lf 3355713562) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368585) (lf 7748524331441874059332) (lf 14564368585) (lf 14564368585)) (lf 3277079) (lf 7896026202248525037592)) (node (node (lf 4228341815) (lf 1108000967859552338) (lf 4228341815) (lf 4228341815)) (lf 1810649) (lf 3391829) (lf 7527046288075924013086))))) (node (node (node (node (node (lf 40133852274697) (lf 6862999530218191224862) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243487) (lf 1157559260223012968) (lf 4228243487) (lf 4228243487)) (lf 2105561) (lf 3391835)) (node (node (lf 50031738724379) (lf 9298276000423524368428) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 13288128524) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275) (lf 1080943082922860560)) (node (node (lf 128104447402121) (lf 17247272972) (lf 128104447402121) (lf 128104447402121)) (node (lf 133055269994707) (lf 945838392368316438) (lf 133055269994707) (lf 133055269994707)) (lf 9372081034554964132026) (lf 981886979388497978)) (node (node (lf 65424633258007) (lf 115459526115354) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 945863681135755332) (lf 1794139) (lf 1794139)) (lf 3522841) (lf 8855401009271242670104))) (node (node (node (lf 42334217805837) (lf 9371783745845017919518) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564857) (lf 74770146230280) (lf 1564857) (lf 1564857)) (lf 16443547845) (lf 3342691)) (node (node (lf 17044242358287) (lf 9372026953419035902006) (lf 17044242358287) (lf 17044242358287)) (node (lf 7969930299079227113608) (lf 945847186716147726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298276040563618513108) (lf 774706001822973982)) (node (node (lf 12617908397) (lf 10804740110) (lf 12617908397) (lf 12617908397)) (node (lf 134704470319301) (lf 1107994367903711258) (lf 134704470319301) (lf 134704470319301)) (lf 14093889002893577470014) (lf 6346382602065745772560)) (node (node (lf 8120639529) (lf 1318948) (lf 8120639529) (lf 8120639529)) (node (lf 6241869853) (lf 9224317901636362715206) (lf 6241869853) (lf 6241869853)) (lf 3211559) (lf 6346436651858344083484))) (node (node (node (lf 114359947894920) (lf 9371765736944066543656) (lf 114359947894920) (lf 114359947894920)) (node (lf 581699) (lf 108860778528776) (lf 581699) (lf 581699)) (lf 136905372803241) (lf 3309943)) (node (node (lf 1318945) (lf 9372026965513663807564) (lf 1318945) (lf 1318945)) (node (lf 14832738501) (lf 1098987168514752526) (lf 14832738501) (lf 14832738501)) (lf 140204310421719) (lf 810742495423397932)) (node (node (lf 3288670225) (lf 17247191060) (lf 3288670225) (lf 3288670225)) (node (lf 122609976631495) (lf 884772) (lf 122609976631495) (lf 122609976631495)) (lf 2105585) (lf 7527055287578597376016)) (node (node (lf 67623924949019) (lf 1318962) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 1126015363751706706) (lf 1826911) (lf 1826911)) (lf 3359031) (lf 8043600157037493141532))) (node (node (node (lf 118208171548823) (lf 7896107278036934131756) (lf 118208171548823) (lf 118208171548823)) (node (lf 125358554316997) (lf 10066509836) (lf 125358554316997) (lf 125358554316997)) (lf 68727060930605) (lf 3473789)) (node (node (lf 161631833489447) (lf 88519812956168) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027448521) (lf 945864778902454292) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812360920) (lf 918829986596020270)) (node (node (lf 168229171806259) (lf 135250735710228) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401625) (lf 1098987168514752562) (lf 5973401625) (lf 5973401625)) (lf 3514795) (lf 6420223625954293252120)) (node (node (lf 8389107757) (lf 1157552660871446598) (lf 8389107757) (lf 8389107757)) (lf 17114587295) (lf 3342663) (lf 9298140883638609985564)))) (node (node (node (node (lf 92919001391241) (lf 8043600158137004769310) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819325087) (lf 2105452) (lf 12819325087) (lf 12819325087)) (lf 9445732885817342951584) (lf 3375457)) (node (node (lf 1270064576834273307) (lf 9372080992216517935150) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 99135754527527676485861384) (lf 1108000964973576204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727597867061) (lf 783709902542848024)) (node (node (lf 1044936279962468488) (lf 115459526115340) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 294938) (lf 64327135158341) (lf 64327135158341)) (lf 68727732084845) (lf 1144016568389754938)) (node (node (lf 135802505322663) (lf 141303619682330) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 127556503011396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773) (lf 6641539521041959993372))) (node (node (node (lf 25840603766799) (lf 8043699237328807100446) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548473) (lf 945830694041583624) (lf 1548473) (lf 1548473)) (lf 16577781959) (lf 3285391)) (node (node (lf 52228882915343) (lf 8043699252721969889338) (lf 52228882915343) (lf 52228882915343)) (node (lf 1695949) (lf 127550328553486) (lf 1695949) (lf 1695949)) (lf 9298262528114529304756) (lf 927828389891956766)) (node (node (lf 1540269) (lf 107762944606222) (lf 1540269) (lf 1540269)) (node (lf 990910679573217476) (lf 884762) (lf 990910679573217476) (lf 990910679573217476)) (lf 1153061709118619870) (lf 8043483056850111528976)) (node (node (lf 16711622839) (lf 141304022384676) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 9224416980828165046342) (lf 6241755165) (lf 6241755165)) (lf 3506473) (lf 6862963500321660567580))) (node (node (node (lf 29139004497941) (lf 9372080988917983051816) (lf 29139004497941) (lf 29139004497941)) (node (lf 11953868503918762827842) (lf 127552476479496) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 9150666052579048063144) (lf 3449251)) (node (node (lf 270353) (lf 9372026969911710318676) (lf 270353) (lf 270353)) (node (lf 14966972615) (lf 1098993765584617486) (lf 14966972615) (lf 14966972615)) (lf 135805189939383) (lf 927836086473351212)) (node (node (lf 11879702697) (lf 10804936724) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 107763280150566) (lf 118211661586583) (lf 118211661586583)) (lf 3219847) (lf 7600977371862391160848)) (node (node (lf 137451705696443) (lf 137449758998578) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054863) (lf 1099005860212736104) (lf 6376054863) (lf 6376054863)) (lf 3408193) (lf 8043618171436002656284))) (node (node (node (lf 117659959230615) (lf 8855355984270085161004) (lf 117659959230615) (lf 117659959230615)) (node (lf 1468220762355195970) (lf 945847186716147724) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 13429788191944845393964) (lf 3383707)) (node (node (lf 1035927981531660455) (lf 88519813251080) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16174948557) (lf 127550597431316) (lf 16174948557) (lf 16174948557)) (lf 2056315) (lf 981880382318731310)) (node (node (lf 64324987412501) (lf 141297310793750) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 14093533234) (lf 8120901705) (lf 8120901705)) (lf 3293453) (lf 6641602569237720039448)) (node (node (lf 16980091067) (lf 17248600134) (lf 16980091067) (lf 16980091067)) (lf 729121) (lf 3539273) (lf 6641584558137745408030)))) (node (node (node (node (lf 92369178460297) (lf 7379535385880762466334) (lf 92369178460297) (lf 92369178460297)) (node (lf 17114325175) (lf 16375881844) (lf 17114325175) (lf 17114325175)) (lf 1925349) (lf 3490145)) (node (node (lf 51129237069837) (lf 9372026952319524274228) (lf 51129237069837) (lf 51129237069837)) (node (lf 110514274869385) (lf 884748) (lf 110514274869385) (lf 110514274869385)) (lf 1675405039931916340) (lf 1116976278525206552)) (node (node (lf 163834346455084) (lf 17247862796) (lf 163834346455084) (lf 163834346455084)) (node (lf 64327135043605) (lf 945863679390810138) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672121417788) (lf 1117004865827602499)) (node (node (lf 1107989974287310998) (lf 141298384551972) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16846135515) (lf 134153572876356) (lf 16846135515) (lf 16846135515)) (lf 3408159) (lf 7600770212876601507868))) (node (node (node (lf 1216014783430770703) (lf 8855419026968287068190) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515697) (lf 7231871349203642138632) (lf 1515697) (lf 1515697)) (lf 66528037642313) (lf 3482023)) (node (node (lf 86441664234464075638292494) (lf 8855419042361449857082) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1794255) (lf 945863679390810126) (lf 1794255) (lf 1794255)) (lf 69827109511223) (lf 774711499381112872)) (node (node (lf 104465417232550) (lf 141302814277646) (lf 104465417232550) (lf 104465417232550)) (node (lf 65426781003847) (lf 945864778902454308) (lf 65426781003847) (lf 65426781003847)) (lf 2105473) (lf 7526983229984559317008)) (node (node (lf 16711622825) (lf 17248337958) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 134153707094086) (lf 16980353243) (lf 16980353243)) (lf 3244331) (lf 9297933718055750565916))) (node (node (node (lf 1243039680132513813) (lf 7822230229749414133804) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 117111747322053) (lf 3355557900) (lf 117111747322053) (lf 117111747322053)) (lf 9150666052578913616040) (lf 3187075)) (node (node (lf 1319057) (lf 9372026973210245202010) (lf 1319057) (lf 1319057)) (node (lf 5436465169) (lf 16375513102) (lf 5436465169) (lf 5436465169)) (lf 9150697582724241866934) (lf 1080958476085649452)) (node (node (lf 11879686289) (lf 127554154201108) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 11140956198) (lf 135804116066455) (lf 135804116066455)) (lf 3285391) (lf 6346382606463792283672)) (node (node (lf 16778772667) (lf 945863682545041476) (lf 16778772667) (lf 16778772667)) (node (lf 14967070935) (lf 1108019656671527020) (lf 14967070935) (lf 14967070935)) (lf 3547567) (lf 9371783744745506291740))) (node (node (node (lf 84628054252200188107210772) (lf 9298113870836938735660) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023060679) (lf 409612) (lf 127008023060679) (lf 127008023060679)) (lf 111225898279994892218925104) (lf 3539327)) (node (node (lf 1384489) (lf 1157559253780561928) (lf 1384489) (lf 1384489)) (node (lf 16174948497) (lf 945838390623109142) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 1144009971319988270)) (node (node (lf 134153036562613) (lf 10804822042) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384969) (lf 134148204101682) (lf 14564384969) (lf 14564384969)) (lf 3490065) (lf 6862999526919656341528)) (node (node (lf 16980091053) (lf 14094180434) (lf 16980091053) (lf 16980091053)) (lf 1827025) (lf 3277139) (lf 8043537107742221467678)))) (node (node (node (node (lf 900812294652559497) (lf 8043618172535514284062) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 516153) (lf 16778535034) (lf 516153) (lf 516153)) (lf 1990891) (lf 3195235)) (node (node (lf 14765260957) (lf 9371864823832450269238) (lf 14765260957) (lf 14765260957)) (node (lf 128107132035269) (lf 10066509838) (lf 128107132035269) (lf 128107132035269)) (lf 136905641074869) (lf 837755297094647836)) (node (node (lf 3020201997) (lf 135250735710220) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530437) (lf 945864778902454298) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609606975676) (lf 1135039055815114819)) (node (node (lf 8120639543) (lf 115459526115364) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967399051474) (lf 945864780647383110) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3227941) (lf 8855148809891132719132))) (node (node (node (lf 26939175854089) (lf 9372026940224896368670) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105521) (lf 9127215112) (lf 2105521) (lf 2105521)) (lf 1621361843598065704) (lf 3162487)) (node (node (lf 122056529404054) (lf 9372026955618059157562) (lf 122056529404054) (lf 122056529404054)) (node (lf 59928551661581) (lf 1107993268392067086) (lf 59928551661581) (lf 59928551661581)) (lf 1684412239320891446) (lf 918826688061136936)) (node (node (lf 104465417232550) (lf 135250735710222) (lf 104465417232550) (lf 104465417232550)) (node (lf 103367511432038389123694614) (lf 1098987168514752548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1056881) (lf 6420241635954756255760)) (node (node (lf 34638576115739) (lf 115459526115378) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 1044950569519480914) (lf 14832803997) (lf 14832803997)) (lf 3162419) (lf 6862999529118679597084))) (node (node (node (lf 47832447000599) (lf 9371765739143089799212) (lf 47832447000599) (lf 47832447000599)) (node (lf 1026937276964864197) (lf 7247872012) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1007723) (lf 3375485)) (node (node (lf 160532187676709) (lf 10805583892) (lf 160532187676709) (lf 160532187676709)) (node (lf 7583965257) (lf 108856349065236) (lf 7583965257) (lf 7583965257)) (lf 66528440393833) (lf 810743594935025710)) (node (node (lf 16174686353) (lf 1318932) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 1126007667169984562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935) (lf 6862900447727854010392)) (node (node (lf 8389107771) (lf 1126007669787672644) (lf 8389107771) (lf 8389107771)) (lf 17114587351) (lf 3293509) (lf 9298122869240100470812))) (node (node (node (lf 7969822190145161576584) (lf 9298140892434703007788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 126457663258823) (lf 1098986069003108364) (lf 126457663258823) (lf 126457663258823)) (lf 16577896691) (lf 774698305241579536)) (node (node (lf 57727112241161) (lf 88520752545804) (lf 57727112241161) (lf 57727112241161)) (node (lf 1522266157846519874) (lf 882787997585014806) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 140204713140459) (lf 918836583665786938)) (node (node (lf 1499191) (lf 10804936730) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 891820485607211076) (lf 14564368537) (lf 14564368537)) (lf 3408153) (lf 8855256894083166552088)) (node (node (lf 4228341791) (lf 127554154233960) (lf 4228341791) (lf 4228341791)) (lf 1810641) (lf 3424597) (lf 7895981169550786134046))))))
set_option maxRecDepth 524288 in
private def p16837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123c3258573019614dc2038241047613940408003016a02dc3a8884b09720112425c2dd123a187a25cc5470a8208fc11a8143024e221205bc00f0022212a05ac241047615042a3854511b215fc61a8789080e30dc03e81a30a86236c24785370c9613842e7859703d2032c205823f012600f4469806700d220fc0f38203016a088c01d8c3c807b18442cb85430a82151c46d83b10196151446c85370816090411f84b903ce019441f83d307e202dc01e8c3d80921d4261bc91d0c3e18cc439895c986b068c0658373009e01da618c5450a860c9c24184a69427193c2c049eb82e60cba2e8c5d1044527660e888be938b1094226498f819a01ec02289718b02193c2ba45c78cde171a494c2410476101c03e491d8a8e15042058401048208fc11a82b3055e235c02480a31856232c3a887eb107e00c4042892891e7194c463c6190b0922a60348c12914f07a404d48a1891e30fa44fc1a309c9212e2a38541109610dc44f484b8a8e150442588c28c17160432786128ad315a430545958cde1652320c6590c8122464b889c5047608b40cb8a13030e079a439c5470a861504439889111b5227e21e884c909710e4425489d8a8a150c2a088dd09722352448c469111121ce2a3854108ca11ac442485f847608d40b948478546098a3e4c5470a8a10b4083844e8e9315a42bc461f847e15042a188c90a8e231c11a813110e6119c4c7426b84d6187c209432f8a8a150c2038401095211dc241832e8df7102c120823f00260132318c61d082515962b286348bfb08ec11a85e3891605f222bc5470a8a113c00a844c88ab115c20a8454896313941478651095718dc2f544778962106425541e783ce24740f385410a8a22a42a188ab047608d42fe41e78a82151c45385451152178c44e843705be150c45585370802090411a848b0c66217c0a2846703ce11dc31885610cc214641d88c3c8bfb123c44845e38a8217f444f85e30006102c120823f009a1f243a445fd8a8217f442385e30006101c120823b186917f62058401059215042a188ab0df6178c0018545115214dc2038401048208ec11a824b04ae2284246836b075623cc21a84e50c9615842fe831d01021e0c0288c3c91e7178c001823f0476044a2f1c5410a8a22a42a388a7047e08ec2f184350872211c47981128f9315042a388a70a8622ac232891700461f22479c5410a8e229c2a288a90bc610e442380130e9223cc319885f00421f2661887c891e7150c2a088ab0a8e229c11f8235122e119c093885e8df715042a288a9080e090411d81a9188e30da2f1c5410a8622ac2a388a70bc6119c42f8633847e08d409845e38a8215144548547114e150c455853711e628041518c41188618cc2b1864d188e178c450848d06d613922f1c5410a8a22a44798c4714020a7415189d913d60a1437d830d188a0d94137825317ee178a623c1a70352211c00a8782988b23cc50082a30a82151c4538c41188618cc2b1864d0a8a22a429b8407080213942458332988715042a388a70a6e102c200847705b60b2444f4c418292052c42380130e9130fe0f18518987b028c3e44c3b8c9630e63318660986b30d43a48005186f02043c14c358816090411f804c86370c6c611864a8bbf168c30685de912305f44484c338ad2161a4d2c6570c39263e48b811f1349247648e85411862263c3e44c318802090411a80a4931f263c04989648bef0bfc2aac0010bee18bc2aa4c2f8306153a616c17101bd1ede10780c28f5f1ebc0ef81db0f6d1ebe3d781e70fa930ae11683f9018519b61f885290cda183a614c14d025911f62a382f308f930862428196911b151c23e48298b9e088a402c829006600c44024829905200bc44644d99842088a26ac4d5083a1362613c5690c3530962b1864c8787034c1e180a286330fc418c86111847198c2fe46178ace185c1f845f38c3217ca610c5cd0cdb19bc3364c1f870213aa2c4c6450b1130762128264920f112c2764905920e241412141f182aa07c409349af935a26bc1214c1b890a108260cc1f102e902f606880bc929b252c4a682428ebb034406a875c982f162c60ac62f0b7101fe06a838300fd304e06a807e9823034410780bc8a5b14e41e8852c97df14e429645bd8a760ec4111809b0b9e163e331858e84f70a5413d45ab8b5615f6317857c8b4b30042d2455f8abe16f22ecc5590b75153e2a780e88aaf170c2ab85b78aaa00022a5c2550a9317642a585490001154e2db80db0aa6167a5f0cbe117dd0bf612482fc8b6730042d94c0f97ee17d2603c461180d2fc60008bf101bd301e20e8c06811f024c0474c0d8c1a17e2605c62f0bed30262308c078a86150411a822d039a140a5fec5f90c1a17122d3c41317fa059a2a7c5a70a9e17040b340578126015a073c54f0b4e039a602c18502cd188e3118412980716fc600c6570b352ffe0b6816497fb188c5fdc62f0b852fe65f081188b6b16d42a785a701c915462a8800097ef195c2ec4beb97d6169a5fac4590ab7104c31285598ab615640004bf380022fc62cd86570a9100b6049802c97df04645f6c121135109c613885e58bca2fae2a7854d8a9a000230fc61f17d319642f24be78c8a16da5f2c62108252f8e1a7830a97c3104c2db86450c412f7e32c85a685f3092417c4bdd85be052421d847497b7102c20382730549) (ReplayFast.packedGroup 6 0x194c32786370c32184c2f5858507e20a3c03d83150496013619988d080830b4409f85430a8223344478033127900fe30c8576807b052c17180408023026421a85ff0916150c2a0854511ba151c29b8241080e10041fc823b046a08b401e80030f92028414e80a50fda032c008878b03520dcc272864d0ca6193c30c85750b0a01e402c803f0df6113c214835f03320d9201fc0cb000600ec2a18541047e08d43a9814b05c60132008c5430a8208d42008241014a1fb404c803d01420a8c2ff84570022106c3a9803f0046028c464403f8816100411f823502620b2401f410986be2352050c5ff0132150c2a28547047608d4226841d02e612a2026c045004204c4444403d8bfe08ec11a89eb0a8615042a288dd048208ec20380810f160dcc0d4848b013210d429b84e50ca618642c280cd007a016403c80a10816100411f82350212095c46480a5009a1fb43a98c35000a008c44c884f03e200fa084c5430a8214dc2458099086a090411d840701021e2c2a288dd007a01642b18401046a12e4468403d8142026401e82950bfe217c197403d8142150c2a082410476101c040878b08160a9c2b3840707f20d6c2a28541007a042423f84d08213150c2a0823b045a192a050c545047602642ff8547047e1154226842d021102661208401046a02842a085430132217c44c40998a8615043f685ff0916151446e803b0a6e0904203823b02d2068c197824b01321e2c040800303ce06fc46241e785be10dc1b784b0837f17fc19782410476101c04085430a8a11dc2a087ed04ae00444648753004618cc01f40998bfe15142a18169095211fc240832f0ace11dc0f0854111ba068c0658721007614dc1b9804f12b225444b58437118a095c46483af03ce257402c847108b601dc20985850b02188430c864f0c8a174c2c8865b044602640df84fa8c97065c1b245ff884e15ce2a185410482100411a86330ae6029444488c9007e009c3f645fd9346048450044b980a202843f6403d8a8a150c2a0840707f20d6c01e88ab09aa12e21b2c4b91155028e2a18541048210041fc8235045a0acc0e680c30146230428383650fd9173e23f8423085210822cbc4410841164e1a7806c807f00fc30f457f852e098a2b9c40b08020b222b3c427186112e62a18541113a12e446a4563819a06a41b9807711e613922b0c6190b25146614b801c83cf00ec2a18541080e0fe4120823b045a0d74448807d032e11940f3889d11aa1e2c25cc05f12e90f4e2138420816f02dc3f487d701121e9205bc0b7104e021445e436b84ae0b2215ec2bd0392070c4e843658a8202dc15ec993038a260a0cfc297003502de0438083107902d60e4811880cf26cc5058185138100ee2a385410802090411a803b014a1faa032c297003100fe4398916807b08ec11681930862065a01dc03b00b2151c2a1854107f2090411d822d018220fc01e88d7010a02d43c4805b03ce00fc4c984611842140201fc5430a82151c46d8235045a13bc27b89d8807b00ec02c85410a8e101c120823b00ca15042a3803d007e233c0288946807b15042a3822d07f200ec02c8241018220fc11a80ab010622fc03388cf016a1e24028803d09de074a05ac03b00b224a2033c5410a8e00ec02c8241080e08ec01f806580fa1e2201fc5410a8e08b41fc803b00b20904060883f0a86236c2a288d90a6e101c200837303520174469830106ba0e7c25984ef007e123c42f8896807f07a41d885151876138201ec5430a82151c46d81e90762032c2a288d90a6e102c120823f091a0dac28a86610cca19a42b085630ace15fc30885ff0b260fc418e88a7057a187c15688cb05ae0b543a888c3009a1bec0088003109a1e240d3807a8077151c2a0823f047608d41168131110a00ec01e8121120900f601d85410a8e08d411f8131007900ee2a0854700761584330854311b607a41d8854511b214dc45085190bfa225a01ec123110900ee2a085470196151446c840b048208fc2bf864b0076225c01e878906e606a403c8003009a1d44002884d0a6e08fc11d823502fa044c245843509c900f62038241047601f432585410a8a151c46c85370816090411f806711a60d9401f8751009a02dc0078011109a11540d3891312b2138c049803c807f15042a2854711b2019c469803f034e02d4426403f8a82151c01d889700ce234c2e780cb0a8615042a388db03d214dc01f82230c2215042a2854711b20d942a188db0762032c29b8065107e0f4c42583f080cb151c2a083f9048201940f381fd0f6e22fa05ac2410476101c04085410a8a151c46c83650c22150c46d83b1019614dc00a88c305c20fc41e98c2b107d019e2a085470b9e150c46d81e90196151446c853700ce01a441f81e7033e080c11185410a8e00ec44b840b048208fc61e803f8a8e15040a38143109a07c4442403b8b9e165c2bf85430a82151c46d81e90196151446c85370816090411f81a3186a1e2405a83e906ca0dbc46988c31252019c034883f03ce080c11180490ea200fc2a38541080e08ec11081470076213405d8015107e019c609403f8a82151c2a288d9016a0dbc461836511a60fa42bf8c350f12068c2e785970a86236c0f480cb0a6e24040338069107e079c10182230176051c01f884d002a239205ac5410a8e151446c857f186a1e240d1854311b6)) (q (ReplayFast.packedGroup 6 0x136066804c81670e9c0594563819616f20f3c53d03cd07c61b681f085b314f42b140b985b202e2082c53b020916362a2890684ab091412a44e58a7a1392271c53d09c5026e065809a8a5314e4294452b8a7214aa293c5390a4d093e122824e84a709141294251848a0942270c53d09c1144e29d851284df091c1374045819e011203dc0cd00f501de066807680f3033403c45158a76145228bc53b0a2d11ce29f84728003172c000457b8b9615ea2c5c60d0b1915be306856e8b0f18dc2f845858c9e180a2c1c64f0bd1160633186068af3198c2e445778cde18122b9c62f0b1515c6322862a8adb19142b6456b8cb215aa2b4c6570c51104e312841287e3186c1f845678c2a0fc22aec61307e114de30883f08a6b183c1f842238ba6088a000c55d00010dbe29d83cb09e60e941b742fb84920bea17fc24905fd010e06780428177032405d45338a8a307a0abc0d702ad00f6067803c836306c460c404781ae011a025c0d70095012606b8048813f034c04f409d81a60272060c0d1018111ee2a3847a88f3151c23c408181aa020203ec0d500f9148e2a1852289db151427645318a8214d2275c54509d513a62a284e889cf151427340bf81a202fa061c0d1018514be2a085328a431504298451f8a8214ba28ec5430a41140e2a1851e8787150c28e404181aa01020fac1f5078513ee0b381410231134e11183f1184e17521b2c41306ca187225cc5cd044512c611185d70ba908a60b3811b028330542e1413b827608a40a0431586b615142a084d302fe104c31285a70c1a0a3c18a40118a861504008426d8bca09b2254c16d01b1126630685708817102c2038259054911fe26f84be865f150c2a0832e88ef18bc32e445788ae287223ac033006a1ce2238c135136d115e4f7833713f110b6123826c871f037c20989a50b350dbe1c685290c12186433a43658cae166c06d435b980e0c5a197c39d0a010c5e4e482bd046a08b40e9823f0476283c4d4817302522584090816b10a909c61238270862b17e417f42df8c4e104a147c4f909ee003a146c86309ea21fa126c7470e9e00d439b4241900a1d320f8c0cb00a2069403d40a380f60a340518586837f001c0a18021131d05f624c84a10841055e0ab804882930bb41da840e821314fc23a41078a8606cc24e84e8814b034c052410583d2145a081c425108d010603481ad008103161bb83dd05ce103a05cc369049a0a2a059c0cb079a021403080b9071e15a42cc40a1819e008c1d7809a8133032c0f28021013501360d4837307e2182c03b404186f601f2008c4850a05003e2a185410a8a237401d823f0476003c0088573008224dc21b8439118a213c14b81128083151c2a2842b052a2712008c00f0082026414e82950022150c2a08241080e100411d823502fa0204050833311321e2c02689648133010400780110a8615042a288dd0076101c200823f047608d40be80b3113210e44278113052e005404c83330f16013602988d08083150c2a0854511ba00ec462843700820134059c011140e268c2a18541047608d4059404d8076150c2a088c505be151446e836f001e09a421b828d0bda186432980110a8e14dc11d823508561134212817d0142227c44c40418a8615044628241081608fc001804b0ea600e42a08543048208ec20380810f1600442a288dd0076001c06288f7009a23a2007c5430a8209042058407047e08ec007804b0ea602043c5804111fa23a401c8924818b0dcc171814b019e10dc0038045051e15e4051c5d70bdd003e01d85410a86151446e800f086e231421c884f002a1e2c02080998022150c2a0823b046a25940be8949113205b44a840418022150c2a08241080208ec11a80a502fa1fb40278898801f003c04c80a3054603142a08543020a1d4c0678003008218642bb80450a8615042058401047e08d416481311192009444440418a82150c0828753001e028c04c80030a8a23742d7804101c2041c42781a702050416120840b047e0122062c5430a8200ec120840b047e0312051c00f013200ec2a185410a6e0904205823f014611d4062c2e300921d4a051c00f0022281c04c80030a8615042a288dd047608d431a863b0c6e175c2d880a30f16005442781a7020a02ce4ac817d02e22262051c5830ca223844f385430a82151446e8537080e0fe40d4837309c601e4259833b00b2042204cc03b0a8615040a4814b109e004c3a9400f800600442a185410a8a237401d8537118a0b7c1b780990f16028c5038959009a0a3c2f686190c7211d45ee814b109e003c3a9404d8022150c2a084070802092c18b804c814715042a180990f1615142a38455020e003c3a9804188160fe411f822d0081026604c80590a8615042a288dd118a0dbc01d82df000614dc06681a900f216142c386190bae194c2f784e5051e092c050c0110a8615042a288dd080e100411d823502fa0ccc44c849111a102662a0854312521e2c46280030132150c2a0854511ba06a4008803b0a6e101c200823b046a05f444c80a103ce25941258053009902662a0854312521e2c1fc822d0482031442088c5000600444d5896f013224aa050c5430a820fe41168241018a21040b88943124a026605980c90a8615042a288dd06de00ec21b82df002214dc203840107f206a402e88d506be12cc271864d0ca2) (ReplayFast.packedGroup 6 0x85c290400f87ae003a254c6590a2912661dd817888e30f8c297445787c614c2227c43301e900561c18014887f112c089440f873a181a007c377001d102e163829302f1101e4bd80931295075621781d488030ba40a9888c87df10cc13f435b87c202fa197c37909d50c5e1f583ed07de13d41008636848706dc2c6419b83fa066c414423f8346123c270423b87be085c2668520846b117408b422d870a06e404041d78886165a0eac357050500ae091802b0b9a045a0bdc38509d905261ce84890611003e0078148818b003c0624179801e103a077c00f0485019e0ea822503ad00460bd822f02f1003e18b8401090228644d489c90816003c26f823b062e1004240823502ea08fc0948a0f0a8a04840b68858801f0cbc1248a0f08ba18c4600800f06b6151c2a280111336270409085d3089d00461978249141e11743188c01001e0d6c2a385450022113c07b840700ce169c0e1897880cf283c197824908ba18c460085450a8e0d6c007844f01ee101c205817f030a08b44cb4011865e092418b84610022283c22e86311802188c5fd835b134610fc2fe8bff080e05fc03380f70cb603ba21fca0f08ba0cbc12489c10b4e070c4c4440b862e11840088a1c845b0d6c11f822d027a03d2197c31708c20cbc4fc4407824212a2200cc09062d0fe6128883a871f02143ea4365848a156a188c3d5041219b217cc7db105e020c45742d98f1a200404387f8857b072408d42ad8fe2211402e876a851f2fcc2fc419586ae0652128c8bb01061f9a114c1c5045101a6187825280772fec0b1400f8c660a3c50e82ad001e109421386571409003e3328a0f0a8e277417c800f10de0afc48d400f85f22774156803b051e28740078665141e117412482bd0a86101c1fc831106ba016448d82bf0b22187c25b863110ba2fdc034825504a21dc4187843705b10c4643e846510d90be64ee803b001e0aec17c42ad8076003c3328a0f0a8e15142a1888711061194188803b141e117412482ad0c62300433285450a8e220c2a1888708ca21c45028259135221ac18ac43b01b50a3e3328a0f08ba00ec12485470a8a150c1478887110611944388315084e09744d48a19071e21d218aca0f051e00ec00786650a8a151c4418543110e1194188c9dd05f316444b042ad8cca00ec15e8545080e1004212842313ba0cb450c830f10e90a3e01d800f0cca0af42a1840708020a3c5028425084627741968a1913520c3c17d88770bea123c24c428f8076003c3328a0f08ba092414784271432166c2a1823b046a1234248817510b50a3e01d89dd0622277401d8a0f08ba19944d4843504920a3c156843d06c90ab620b89dd007610641ad85410a8a13440078665141e11742a3886904a62f6c2ed85dd0ae2302c23682f905760e1c15c428f886e10e42ef8252801f283c5f68417062a0cd41ad803b083215042a284d1143a0a0c507845d0492150c20584b5001e187c5f282ad17ce14044408119051e2882205c315047e08b419a835b0076151409e893d05020a14507845d0492214c238863101e215a407b8443087e281218ac03b0492106420b835b0a8a1504507845d08161344008833513920c54510440b8a8e283c22e82bd0cde00ec124840707f20d6422b863117ee199443c846510da102c212842313ba17a450c440b8a8a21ec2a38879140a102c21b88668cdf0af420b86650a8608d4116866f002227240e78a21038a2192337c543080e0fe41ac845710f919965f68a0e80770af44fc400f807611940074663848e156a24ccc0101bd0af620b832f0a8608fc11a822d03a6283c51082bd0cc6109c09489a9143204843324037893200da332c50f10c9198e51089dd048a283c22d8be084d712d4135466181fa03922ecc5d9022d19760b880dc8c9b19340b245a581fa036c2d280e48cb70d6c11f822d01e604e2008c235045a073400844bd89be12f2197c489065d0e3e249838e8aa7154c08c4659987214da32bc4df143119463bf805d1021193e0e284fa86230c444b0464d97fa0bf2073c0db01ce16720d7c1af09d50076024804702b600720f6c3bf03da0292325c15308f5191609d813d029e03ca10cc2190185005600a81b5010118de28a8c39105118d60bf80f2811b16dc2b9808c8c5f244448782428c570d64036462986fe01f2313c15908f514ae19b826e89b31364295402b824600aa312c2fb050a0cd41404621882a09fa30ec42b04fd186e1518c1c8c33142c28081ef0a4518560d784e88bbf177c06d46138b3e2f9c08c461183863012307c425052a098a255c4ab0acd18362848523044a14c2305cb4b026a2ada304c327060d181e244830a8a93152412846058902108c2104499893216ea301c29704c917fe148827e8a0f10ac14a827e8a0b141c20f85048bf303ec06d45ef885617ba2f8c13501d117be14a82808b6716cc08b45ed884a10822f5c135022d12fe25f84bd0a7208142d7852a8b37166c20945e9861e09522f2c16f02c5175e01c802a8bab0a1c13740ef82fe058407780f701b1174e07b80da8b9b15bc2dd4591862216422e5c0390aa215b401545bd8b4616ec2de45c99806037a2e1c1c309f516f606d811701ee04cc07843d389020f4a2d8c1eb025916be30b86748b37303417d45998a9a2fa4137459185f6303c12a40a386e2028a0dfc2e1037d))) (q (q (ReplayFast.packedGroup 6 0xa3413580c701a608cc201818b00f6087c0ce81a90342203c41c880b088e20dc17181c1016e01e425984c510660f4429486750c2e0b5c083c49d0a4501e6068808301ae1cec0ee84090472041c275861505ae20ec21a848b0a2a199c2b2807883830fec11584c30a6101ee0e0807a863b08f4115813880f7015c04180d701a21cec206823d00f6052c04d40998a2a20ea03dc0570106034403d880b051a035c39d80c7031607742e88a13044600fc127882b055620dc2b084b10c0219ac358823308060cb4291848b094a20c41d680a080f7031c02b8083031607742e88a13051a013c04c807a81430144050854906390cb602b808304d603440698233047a0b5c41d810508ce0be609482d88557103411e84491119093e00382e100f607fe04980448317034429f853d106e111c41c409981a2015c041840d047a026429f809b88f620da04cc05701a2020c358828d01ae1cec00085e1000e20ac001804f03ba09ac20480c701a6103420182230ac2028417c80991062093c12b89df0556110c220846108421814244832c813302841d680990136172c4914057851a08e406b80d1018e034c1198403047a1e7439781ff00ae1f9c291818b093a126c3e187dd03b20684029836d11be076c3d584470fc6052c2e88a1300f6000c003843f0fb1076e00281470bea01ea0c5c4030466034c02b87e70a4603443ce81ff051a103411e87e503520dcc0c5888d0fc60eac26c81db0cb61ed226cc0d301ae1cbc0a58373035214f424583fb018e08ac258865509b10eae06980570fce100c11981b18a3a148c24084610a15062e06987e50a7a100c1198523091603443ce81ff01ae1cbc063840d047a10d4272847b0caa1f8c0a584b103b604a43da414387f608ac27f85cf0a61015e06880d30f3a07fc06b872f051a10340ef818b0fca06a41b981b100ae10d40a1850d0a0a0dcc0d4853b07f6031c11584b10caa0eaa02bc50d03520dcc0d885050a76034c06b872f07f6031c206823d045622343f1814b0962088c32a803f118e015c1d5c3ab09c5015e335850d0a0a09ac02b851309be284416fc48508c2142202bc0d3047a103444687e30cd6195406b872f05c60dcc0d4853b0d4a03443ce826b018e118c288851507e2123424780af01560b7c01e80770af6015a288c37307f608ac28884d98b360eae2598530836314ec06980d70e5e03443ce826b07f6031c206823d045628540d88521016e0f541d58435111a1f8c0a584d887570344069879d07aa14ec06b872f018e08fc3f1814b05c612c426986550a22139211fc40d047a11ea0d8c53b01a6035c39780c7081a12cc0d8843509c6195425881438286052c3da86270fc506c6259826b142a14ec06980d70e5e031c206823d111a28343f1814b0872119c25887ab0f6a1954270823f091606c43e1418b83be14ec28680d101a61e740ff80d70e5e0a3413584090472031c206823d0316141405b855d111a13ac27687e30966122c0a585270ce219dc61c84b10a2a06841d587c3093e1f722aec26b01a6035c397855d11f2001c00287d908961eaa2aec0d701aa12e422580168973035c06a801883170fec115853103be14ec06880d30f3a07fc06b872f051a031c206823d0966130c3e3805b033a11ec3f1814b038612e42e3818a867b15742c2833c8c77035c0688733029620822d7c0d101a6208c04287d2871f0344069838e89e3034406980d50eb202143af426b89de0fec115852f04d50fe601e809300ed0b5e04183b110750a3606880d301aa1d8c041875a84d7100c11984ef0a3a035c06880d3081a02dc1fc86650e9609ac0a1814b051a189c45b426b81a61f3c201823309de147445d83b103d2034440f83d5041203543c280d70e9614e4063840d047a16bc11184b10cee19545f784b30c7622dc446843504d622e422288ad05c20dc4269426b81a61f3c201823309de147445d83b109e2034440f83d501aa1e1406b874b0e0e14e406384b506e622d430b84e505c20b5c28788ad04d622c413989e88c77031c258863b01aa1e1406b874b081208e4171807909a610d41b984eb117116be068881f07aa082406a878501ae1d2c29c84090472031c0d2819d03520684424889b1172225422388b705c619b4275832b096613144598bef116a0d8c2d7466d886a112c08488ad0c720dc430b4447881a08f4223888c87f3034406984f909ea0fe2332c0d101a613cc1c7c38f1049196e119823d025119662cb81788caf086c09f84310a6118de1248245148118ce08f80da8197032c0678028865706cc24f84ec86530ca419581788b9304842e4463185020b9c1414037806e046a311c29705011866230861888a310ac14a842508a1187e06980d50ede01443d641958472034411580d500d60654036460781a20354451883500b61e1a2fec9f313d217e622d84128b9317240b2459381a203542c945f5942617422f4c1e90a29177e2ab81668bbb0bac2a145db848a1562097c29d04fd04ae0958231025d01e60a582e30211010e0d4837300f225c402145d386ee0d6205dc02f040e02ea2e6c2dd075215722d3c1ab029e03ac088459b835213822cbc37d06ea0a022c8c21707be1334298458d86f2139a2b4c2e908f1151e10e83e7018515161db851c8a87054402444578436115a2a0c5050a16120429144b787c6) (ReplayFast.packedGroup 6 0x9ac11984030a82287a01fc26b0466100c01f85230086100c119852307f608ac29882df0a5d00fe01f80d3000600f404480d701a2021c392823f0f3e0b8c0a5853f01aa1d5413580c7091601143d183a503be1454334861706da0d9c1b987990f361e8424f809b0f1e02dc0d08316808b00fc0698003007a022406b80d1010e1c9411f879f05c6052c29f80d50eaa031c11984030a3a1204022849d094a128c3d08799084206a41b983a309fe185c05b8201037a088a022c40304661474001803d0112021c02b80d301a21e3c20182330a3a03543aa84ff02fa1e64029895e807f000c01e808901a6034404380d50eaa0fec119840304560f241e5879b016e14c429784cd098e13243c884610842142429184a109461e643c7805302c2253a01ec0d701a2103411e803d0e6600fc171847b104100fe068803d007e1aac13582330806010c28e8bf50a8100fe00184f1007e16bc1b981a9008a0344069803d0f260e9c355826b07f6031c119840d080608f4115804d0c2e194c334847b0a62208425984e10916148c1c7810508c6156a026c003007e16bc06880d3007a1e4c1d384f107920e2c40e837301a2034c3c983fb0466100c11585310a5e12cc26484c708c2142421085230946122c25088070b36206c027831a807f0114068803d0006034c03c803f009a0f241e5881d013602da022c0d1007a09ac0698233081a100c11e853f0a7214ec4718821016e209444681430a4500fe068803d01a61e4c00184f1081208e41b6836706e2206c40e8817013602dc03b863b00f600fc27584ed0656131424d8807101a0e3c0f1804f034208142b1403f80ee18ec068882100f2035c399843508961fcc0028045007e18e4084407b81a2035c39980d30f261034201802306d6206203bc40d047a01da03cc0d101ae1ccc206823d05c60b84410881700ef1114446404d80060344069803d0f260e9c06b873309e2031c206823d0c2e14dc1f886690b1e308c3a48c33009a20844468447088a1fcc40b8147034a093a026c00301a2034c01e8793074e035c39984f104d608cc201814b009a122c291838f020a119c32d82d8809b034406b873301a61e4c3558233080617a441285230936127440d88070342078412780a0807b08cc201803d0362013202bc4610a81013601e826b0087141450f403d81a6000c042840d047a00f423d87d0807b000c04280d300ae1ee406b872b079a13c41fd8233080608ac298852f009a12cc2d78373007a0e943ea852309fe122c021859b0992132c32487cd0f8a165403080ba80af000c04283fb01a608f411585310a5e12cc02685af007a0e943ea84ff0cae010a01ec00309e20dcc0d480d701a6021439582e3029614fc01e83cd018e08cc201823d09a6185c32984e10916148c09487ae809b034c04284f101a203540e0809b0f8a01c402d89728087034c1198403074a0e8c3ea87cb02fa148a01ec0d701a6000c042872b09e203441108209015a02a41038203016e1ee43e2823f03821f442d782e3008600143d480eb0639000e02b840d047a01ec06a80570f0a01e445c83730352026406987cf01ae1d2c068881f018e08cc201823d02960b8c02682510a3a148c001803d03ca04c2001c0d50f0a035c3a580d1103e034c10480ad0152081c10180b70086222c44d8143000600142d38848807b02ac171814b09a6088c04a8097007e231c01e80a700ed02ae0a580aa809b052c1b981a903d20134055c0b1015e02ac111803f118e0fe2026c1e907620b8c0a583730352134c1f880ad01521d2401e8093009901e604c805701aa1e1406987cf01ae1d2c068881f04d6102411c80c70466100c0838079034a06740d088491136225422381c1116e02dc17183d50316148c274824304a212cc45683b106e20c420c5c0d50f0a034c3e780d1103e031c245849f093a22cc12883ad06da12a204cc057081a08f429f807b88f622da03cc05703b6041c03c80d50f0a034c3e780d70e96034440f826b081208e40638233080608f41118829118e026461c88ad0316212400281f1116601ec29184ed04a211141d88105116e119c098c13110c5062e02b81db020e01e406b874b04d6111c0c582e3116d076e068881f01a6082410180b70382226a083c0d300ae1f3c068881f0466100c0f081e9112a041c128418b81aa1e1406987cf01ae1d2c068881f0812031c1118829118e30e404c88ad048601ec45983ad06da014426980ab00ed0266463803f06e2093a03dc48b093609441d8851480f3035c3a581470296212422388b680af09ac06b80d1018e034c14680570106077439d807907d20fb41f5836d06ce0dc41b98831106620ac41c807b013602dc04c818b0962051c0a587f7055620da0c5c40901a206940d087f71016127c1214099881208e406886770cd614a425984e90916126c04c409b87f608ac260853080f7034406981fd0402203c0e080b680f3034402b808301ae1cec0ee828d0472031c069823300f21fdc0028147034a01ec05b823f106e14fc171809b03fa203c0e088390872062c4c78045009e15d44058c250bc613920c5c0d101a608cc11e802105f1026e0d28147000a088c0ed803f03fd01ee14681a501ae0344041873b028e00140ee80c7081a08f429c820103b6088c049803f008a0b8c04d407981a2015c04180d70e76)) (q (ReplayFast.packedGroup 6 0x7c4cc801f12161184119822b039a08f40938269003e25fc204823901ae034c119840d01aa253c0b980930f5a1c9c3ab817113960f34240807111de001c00280830f4e075c154407184d210241fd823901ae034411e80d5002e12e40eb810b048203b41ac807082ef007c0bb890a80a71eb43ab80530f65071e09189c282ef007c2c989bd12fe0e744e781c9048e25fc1c3894f026f023c2c485508107034406988610ff6020c3d8406b846608ac1ce8370803f04dc00f859301a20354035817f130a27a414d899c82df05b44b14163848e166209bc01f01a20354035817f026e076c2e2413782c6059c0dd8003073a04dc0b58969038e251209bc239046608f411589af038e25da00fc16f003e04da0b7c289003e102411c823308060cc40bb895f062605bc1e2898c817709ac05d4289803e285a120c0d101aa06440354137846608e40bb840308120cc44fd82ab12a9007e06a80d100d604dc00f80d101aa01b426783cc832b239c1448934826f065413483d2803f065413483d3081a10240ca826907d20a9411c80d701a208f406a806b0322042c00f8269047a04dc12089da87d302ec214842304d50f96240846100990f4e20483fb01a20354315424b866a01b20cac19501a2035403683350496000c1c3830a878b034406987c110120214041864c832b034406a89e3032a05fc03542ab82de261c0698233045603540e681c30eee224c02887be832b25540ca89d5078a176c2e2419592aa03540ca82ab01a201b419a83d3017610cc1e543d393fa10cc204823913f613a42f285c10b7e1904600847f13ea0a542128453133e03dc32e43cd81760f2e23083d281770fec05d43c582c605ac4cf43ad81ae03441d683c50796009c39880350e7d0f2e06b80d101a61ca401a8724878b034406980250062008c3c643ad878a008c1d643c581ae034c3a080270e590ede3c0877d096a1e0a0c1c183031227321d8c00b00121c8a1d6c0d101a61ef401787968757091401f42e1830e0b821d3c1350b490e9608080ff1329088648588ff1206070c1104391826a03921c7c23901a208cc11e822b124625344b48941128a04d40e480a710050a9e001824b846608ac0e64241881a0fec168824b08120a9c06b80d113da23d449d8287100a09043a280350e69090606b80d104810dce1c381bb00050dc60e6800281eb03cc0a780f486db140c2a283250a390dae1ba83bd02f101be10a806f017d0ce629b8581072105460a8813c85ef0f14291404985ee0122192c32506550cbe0d6832e866709242ac432f86f622a2196c65905a1057e174864a8093057c024432b89060c22077c21302a603ba18ec38109cd0c6e1d9837507ae05e218bc26504ce003c184431584ca098c1ba8498862304d45a9430b849217da136c24704d900ae22e802a85c3117c32740b588be02d20dbc45d036d0af622f82bc821310ac08441eb83d6073211bc183067216dc2fb82e1046d031e187816d092e0bec063816285f3155c30842e18afa022403142df8852306a16cc45302ba11ea121c33705f5062e122800082cb116c0c5415b97f611dc0b2824309f9012e0ad804a85af0e1c047421f8c3e215a106c21d0a6106160e1818504190246053809083a30c3c10f40bb8456100c11981d101750aae2178014853b0014514428d814e0a342db429b88ba04842e1410582da0412110c0a7044216da105c20b09a10a362be806284d7118460d425388562f020d9c2110a61011625784a703660cba00ac015008a07541f2821884a30cbc25642438a1a090a127c46109121082121c169095d086e0b78b3e820f086c238401583220d5c08380f3002a01c211bc1830bbd045e0908116844709142a542218ae6024209bc213026d087e3128252841b04d42a7420b89ae085c23841c186860a020a0c45d028106f60e08427084a2f3a0a0c121038606f40a08bfe82f7091c0bd42099692108c5a241b183622bca103cb7108462dda101c11f17e1080622e8af083ff03f431941a1824a06820f8c11f185907960928c2c80af056c02b415982b222320f1c135185d00de053803683c305ac06e414382d6050a0efc1210b790776190830283b7091c2ac41c19726108c5c641bf963a070c5af41ab81ea06ac07841bd838604620dbc45f17a906d622e8b748363108c57741a9850e10b203bc0770035069607e81011471068618a846c833b1434280419b86ea0cca0c5c50f09f9037e06f846f0ae2167a0bdc1c317f102ce14380b28297082c0a54147883210540a3414b841a113a0a3c3410b2e0c1a0a1c1c302c904e61ff8405066504c61ed80be825f0d0414d807a8077037401d85a082530edc1e1410f8b46171406e80f70c6a058a086c1b709d9042614e8280820f0d5c1404105838a1722066c1c30aae2ffa063c33502fe137426b40bb873e000a059c2450a91028e06680a28163033c2e640af83b2066a056c291081502ae1b881be8153080c05940a18906182204dc2470001026608782370219025e0918234812b10cc141407d885604ba03dc433050101e60dc817a80ef06d403e405785d60122026c43308410116218819101e9010e0758138807f2f945f385ea807b121c1a6830a8007263406880d3000600f4044808701aa1d541fd822b007e010c29884c9099601c43cd879100be25ca021c03f0836) (ReplayFast.packedGroup 6 0x18a0c9c26504c21054157827e82130c1c141863107b20ecc2cb805e815f07640b080af0af2072a05dc3dd011901f621281090c3615fc03e837507760f7405d805e8317155417d417982f20392079c43301e5060e2c28672805700e40154181824a037a0bdcb3702da2e8a0bcc0330019044610e811082ef0f8c1684175880a0de403d82d082df0894118813c82c730a40a68225027905762bf82970c4104fe035805f058e097a09bc32304ce0c8c20c830881870ae420b826681730574224847c80ab0f6c061404f809e1dbc0288856809f01540278772816302c42c180b8825b083c060411187ce0302085c2ed00bd03be16d847281db03b459d812314d903b6090811f150903a61c080dd85ce017a06bc22f044e073206ac0fb02ed034e08f85d880df01bc06140d185061074183406381d216ac03140c584b6022c14040bb85ca0a7c13140ad87ba098c172808c8007120c193800281570dd41ac400380060c1a050c39700bd005620a80148007000c18b408d80060c52045c00306d5020600180ee80eb000c18d407180060cb2035c0030651003e001800e80cb000c05640618006031202fc00302f100ee14882c50c42098a017c06d005306b4040401f885609ea00bc41504ea098a001c029005e005c119822b003e28944c889f1123e091c2a8858912ce074c00181c905ad007e01d805f002e102400f83fb005e0d7c0eb80d101a60354085868b0d320174351405f8ab200bc01485fd0077075c01d8029046608ac123833b0ab2074c001838700be01842048017003e0fec017835f011a100c014822b0466074c001839f01420e1c2ac85a312d2288c09b81f1049501860148403046614742ac80610bf2256a030c3fb0456005c01485210812007c017835f01a6024c09b87e109ea1f7a02fc9210bf22452014c0290077249c00b802f130a062c12380d71206102400f83fb06be03442ac82710b7611d4144402981a6005c204801f07f600bc1af81d701a200a405380610076017c076869880bf005c204801f07f600bc1af802900c2017c01dc1d7014e034406a824701360cec04585fb02c60a343b08181081e0194049805105f600ea032c0d101ae1ce406a8761046608f4055812d0ffd018600b802f13e2091c030402983ae005c204801f07f600bc1af8931127e091c19d854d0b6e058c5f48c0b050a103c49982fb061a075c19d80d701aa00640144061923e24fc4b380930115017e01789850216022c498402f802e023400f840907f608cc11581cd000600bc02f80610bdd017e017823304560734001801f002e10241fd805f00c201aa02fc0d5011a035c0328239047a044c017823304560734001801f002e065c20483fb01e601c402f8061873a0d72017c23304560734017800280bf017c030406b847a005c11c80d5011a035c0328433022201aa017c387011a08ac00b80d7003e08e40cb80d500ca075c11e813d089e24ec017813503061b843a1817b007223d202fc05f03ad01c603888f111d603f4476406183ae034406a82ac80bf01d4030805f0eb901d60eb80d101aa1db402d87f480d708e4115801f0332023411f845100d601d4204823909d602ec45288450872280a05dc409047213ac11583fb0a62034405d8815102612d450d40bb881208e427581d701aa01740e383b70ed610e4504406b83ae034406a806b0ca2181a03ac1d7030626d2035c1d701a20354303806100be1d9201dc239046608f4115862e805f08ac11981d303ae08e4069823d01aa24244a688ed080e088403a8758802f00bc01d80d5011a035c03282390466109c0ba8019002e196c12d80f700d626644e189cb129e242c0b88125043d01ae4d3806b011a109c0f0816f01b901ae2d181db13d900ee11e808d084a08cc20184270a4608e40ba811300d6271c4d3823d081a22340eb80d502da00ec05d89ff11e2255c03a877b0ef21a442338bf08177040447a403b83ae034406a87690076016c3f7406b811a109c50b402f8176007c11c822b005e064c035813f13d901ae24383fb045610bc1a684db00d614ba09fc247047a08ac09f801f04660734035893b123226340458093071d02ee01781d70176091c4c689f7136a08dc4e340bb93da10bc05d402f886202ec243842108b208cc11e822b039a000c15882b5025a00bc1a680948513025c4c5408d811a103420182c8806f04d401b426f826a16d42f5408b83ae16dc2b9808a811b075c119823d123224ec4c680a7025a0a24137408b814e022c1b9808c8513035c06880d305121e5401087368513035c06880d3004e0094392426f81ae034406987fd0f1a008c398424d823e184c319424b935a07244bb408d814e0232110c97b039226e20bdc01f044223ea017c13d123200bc4968931124e24e4091817a848300e434041d7803e25ca0e3c78100ba22920cac48509ad062e00f896d067626420bbc247024f2fac072410b930a03b64a98093121901c603883a51361020e421873d000e1d9a038c0fb01fe268200fc01f054d00be06b80d101a60eb4126802f10a200843dd402f805e00cc416402991ce09bc2ea8285032a3074497401f803e05dc4df838701a2035401489bb031617ec12582fe8053007c485897f02ee26fc12483fb08060e7c06b80d5038e01c44de8065125a23bc01c85510ada00a4049894e80e3)))) (q (q (q (ReplayFast.packedGroup 6 0xe7409cc6190366183206cc04d006e0bec09c803b025a001c06c80dd04922f2c5e484df178104e6003804d006e0bec06c8249007604fc02f83e106aa1acc5668139161104fe02682fb06ee0dd40c9412d86a608f206ec42b052a109413d40d980760de402f83dd06a6141c2c64037809a00dc20c848905f60e5c1ff8461058e0ae413980ba806f0134230839707fe0fcc124800701ba1404284859104220b5c0d9842f06ae04b401b83bf07760ae43228273089e04ac06b801d02222b3406c8139814e2cb206ccb0b01b22b740b88af68223092415586ad0d321a9c0138a8a806f1184026839701ba140428482d7006e0b1c17d4037809a11841cb80dd0a02092428481b306ae10bc16b821103761644122841105720b2c13986450326113c55b8b1715fa00dc5a540dd809a11841cb8249048a0f041de82b9029209cc0c98b88809b0134044848901ba0e542308501077a052206ec089091201340038619073a0222055c17d163d022612382491741016e133800f04c9013600382450492091c20883350a4a0f7c026805b173e2df40558ba3174a0d642e98379166e02242128b9d09be12f438986430c7e15c46008261057606845414089848e09241228b7d166e097c54182bb024a2b9c0f285a30ade00b458f405b891201341ef800708c20e740a483750a8e022402d81d70646088406e8262811310540888245048e04ac07686d5010a2c5459385ed09ce2c8436c84df1649021604480850d9207b434d4111848e04ac07686a6809b0134003824702720d44088812b01da1a9c0b68afb1556029c58941398492091c0bd8b6080b7001c1228249048e2df40a4819b02720eec1688220809b001c123812b01da0044363400788c2001c2408245048e016c213813f073a0524250812b0536142416b8ae5162a29e4076804c827f016c21382fa80b7118400383df0902092412384210992016c09f8a8302d20d6209fc2fb08c21204210800707be00ec13b81bd027d016e0038245048e0e74001829b0a8e016c5bf8ae5162a29e404981230d4a1a6434d80890d3e08440f5405b8006001c0a483210a8e016c14d8245069e0f9409d8a6315ea2b6c13a82b080b7001c2308481084213241ef824500b20d7c1f2813b0b2214c413a82270dc21aa4314805b0d1d05f604f812b009b024c34d400783021204122824708c20e742808003000e08840a4817d04f22e02003c18108c20e7400184810a02146c285848b048a091c16482ed05e20bbc0a484a1094a126c5c0804d069e09d409d80d70d021bc434786df0dca1bcc00381a28303091c12482f7174105a6122824704922df42138b9f08220ddc1bc837504be129c0d682bb0a1a05a40c08b3685ef0bdc0dec245049206f413c83cb171106f61ba8377032606f217bc2f707e60fdc1ee82ff08c20aa217fc2f706aa0d4c1248335084e0f945e58acd16122cb40318b5280572efc5648a891492086c01540638312018a050c4610a1600ec05042fb848a09245c442f7848a092417b8b8903af0b1c0eb42f78902118417b82b90a020b3428d805e85ef0914124839700be00ec5c442e7814e2aea048c1c9057a305c04842e5848a2e5a16cc0670dc5008616c802100461b3216cc6a1004a1a6a16bc34d03650b0e122814900ce06fc35542b5826e017a158c0930d3908d61d18338837b0ddc1228249066a0fbc1a08345068606f2118cbe3069e1074141421d8462087411a810116990ab65a88b6d16560be45e241e3960e2f1c5658b5103c62db2106c399041906fe0df81c9038a2c420f1c1c503c50aae35386b508d61ab2154c05f05920f5c15c41bd95fa2adc5c58b171696182c0de40d994622be45838af7026a0362153c185147508d607d821c81b303ec06c410b84fe0a0c1aa810a83cf0a9411a40d988ba04842d980d88347068c0f34063814e04d403142a594fa049459a40d98242036214fc1210aa508ee1228126841308ec25b8282837b029c0cb41b1853e08240de82450362080a103c11f051d06c6103816b03610a7e54c842315210a6e04f83b90649035e06b8628851b0dec1194127826a049a144c289051a21d42498886851b124424788768513216c42c848d10ad070614981c083f307e417b41e181fa2fcc0f0427b85b21132041c08307621d14002877484eb2aec12dc135169d08361c9805e81df0b6c1d78469004e03bc31c85f3058505d652d811f1545031620a80c480a70e040ba404f809e014a08bc45d022d077e1f3820c809711740ef401385ea004c025418b8492062a00ec01d0031092e17a8046843f087c08f812114bd08fe1bb82f500bd02c61b480b0847b0d0c02f41fd948e2a1c01c8ac4815f07f4057421b826a2d520b6c21b02d605b4575421b84362b7a11cc283059e017a0d9c3df036508de5708aed020228ba119c3b507ae017a118c21d148603f451b422b87b20e5c166805e844311841ce82b8843f29540918aa481d30d34167842f01d20a02021c14f0426010a0eac43301e106560ea8357085e065423884d48007109c00142058976081210eca33166603fc59841b9870a06e4275420f81f603f45274205840a14b20f8c3c10a39076623082b883af0b1402f41d3863a139c18f8264839b0c9c195403b859a00ea0e5c347038f0c8c02f41ad882a10742564199884e0c9c13241978312) (ReplayFast.packedGroup 6 0x106c1404055806a00ec23c402f805e01ca01ac00f0c1d00ae1228aba801f01d4157800f00b6103c015824500aa06fc0338245048e1aac3718701006a2ad404a827480ab0abc007805b081e00ac122808d00ce06fc02c8547048a091c05186f9042a01541188b8081470924123870f0e021c1425d83cf040a060c19f408d801e016c2a3840f005609141248131017e02f460883f303f6089410a81bf0df21c3c383870509760dbc28e870c810b05bc28e4075855e003c03a802b02d101d604a813a80cb06fc033870880b70bec015c2af001e016c015825704f9015e1248a8d159a2cb4584817100ad00ae02d82af001e01940158399060900ae00782af00b609f414b801f012a0aec124802b049210445e18a8d159a292c5a9812301fe09ba032c06504f9016e007808d058e027c03a840f0566016c03383c302560212043c087038607245b44087962607145944085848e1b5434d86c90db6021c27b8b2880eb091c076405b864e120c1814057814e19ea022c42f090e03a4105403384922f0404c80470492292c5a98a8d159a00e407f867c802309240ef853108ae085c35486ef0d3a1bb405486e0801f092412280330022003c003816d17362e241a68b9905c22d72019c00f02d100460078245054a09145c8800f848e0b140198011052a03b4162803306ee075c022834b0692004414a8007048e10440078bbd16d22c1459481c300e9003e162803300220a541238411001e18b42af8119016a0714589400f858a00cc1bb81d7008a0d2c1a4800f07c20f7c0088295000e0aec123841100ce016c042846f00ae143c0fa8b67164a070c3644085848e10445818bb516462d8c0e48075830e13ea02bc247082211bc28780571649016e1628033008a095c007832a80af07240a580b6808b0b140198011052a0a8c00382bb0492091c5228ba7150605ec58f80b50b7615bc2eb8ac08023015c0448033058e0ddc0eb805704ae09640108007069201140e983c308f20044123812b01da0a2401b8bac808b120c02281f1045e07cc1284057818600cc1bb805706a6075a02bc2491782015c1248479004205ec095803680af00cc1bb827704e60b1c085824904ae096430182bb0042001c0d780f3025600ac0f18b430242069435b403380660eec1ba805f07c20f7c03a800700ae016c0448057806609741dd808506ea0aec0108249039604b423c80a30a3206e402b40a388f20dd40e580bb04920fbc010802b025605ec35b86cb08761b5a042c03304ba02ec30e803307760dd402f83df00ea001c1248247010a2e9c5cf8a83024604ac36a86dd09e613e436d86c903de1472042c3e107be0eec003805b83320f0c123812b01da1b5435386db0dba02142798b2880a304ac35b4033855e0aec0108007058e016c0618c1d01560834146837904ca027c2138033048e03b412386cf0d6e1b4436586d90d1a1a6c16a81a7087a002c02880a281570c2420c826480b70abc02d8507011b091c1248b37173e2a0c0928ae7058e02aa02dc2af00420914124824700b6075c11983c70256064c4f289e1166e2e7407686cf0d6e1b5436886cb02020e8c16a836909560a2a02dc3790042092423c8057827e2f02019c247082204740ac813f175e2ea45748bad1672143c06f402386ea071a010c02307ba00cc0c080c3000e091c00182b7055e015c09b80610786098409580ed06ea1b6c366867f00be027c01082e903422a12011c00700660604011840507ea0ddc1ba808d00b6109c09480c3048e04ac07680b90db5016e0c08033004610141fa837706ea016c046c30908320232011c1810066000c0c080330046075c1ef82c504660b1c06180070786091c5dd8bb1150e02e409187210e361b6c27c81550e1902e65dd8bb10a1e2eda011c0330302030c003810d0346107c01181cd06120c8c1e182630026027c05c81ad00be0f841a5812b01b20084077868681b3091c5428a5914d2036453240ef8cfe1a1433c814501dd06b60c080330026030c1508247025603b40fe867e804700cc08681810186091c1eb83010726097c09580ed013e08fc366869b0cfe008c54341a385720c0402d410d806606040618007048e105c2138425057204a4086812b01da0c0410686cd0da21b6c36c8261091a0bcc5d981a188ca1b5a061c0c3068e0d040eb82cd04e6072c13040c3868e0d040eb819b083617fc1a3834103ae072c10680c2833700ec10682b8830306041248007179a07245964181849203dc2088181029e2d0a0c0ca8b049a2d020bec249151905ee5e18123151905560aa85b082e32b3401c8a4a806700cc0b4816d848a09245c4834f1601053e208829e806709141238b8100660914124834d171100ce1228b99000e09145cd8245049200cc5c4408b87e60fdc1fa83dd055100ce0b48347068200cc166820d00be0c94172805906b609145c88b1b1576143c05382c301161ad20a5c4f30e0d00ce0b68059000e0d6c0a58033002609fa0a5c245029e010c09e813b029606fc37c818716b900ce1228b1b00662aea0b6c059048a10cc09d835b04ea1aa41738b1a82d309141238b8081bf05c406f413f827e1c74389843b0d8504fe09f86bd086e1b0209fc43d08721c4206cc0a7055500ce05386af0cf600cc35440378dae1b6421c86b6800f01340038461006e03642448347069a)) (q (ReplayFast.packedGroup 6 0x1401885ef001e0034219844f01ea044c1138644801f0014079800d8062002c2f780070076009c019400b800e0014007803100760924013800d004209cc079803308a203740af8627045a1b9c34080830d8a009451440078062003c0ae808d002e0084015819e800b003c01880070492009c0048005179900260ae8297011a0b34020801c800b00c4013800908660054023800501d6192c22880110492002c33e8bc102022d0a008c2491495002e124817d00722b32002c031001210cc00a80470022001c1048249004e00340d580050dee1a0403d85ef0dda2b3452580390a662a3c25a86f2801304ec0188027001a0924004842b0076026402386b90d02019401a803914de03fc54440058492009c0068021065e1ae43478a4b000a002c340824b0dc900462178011001304ec015800d0d0200bc35c8031033e0924013800f0c1e00d400480050dca1a3c1498028806b28e452480fd146900be018800f0042023402d402b80620054013854302ae004a00ac2cd0bfd004e006824902f61b12008c42f031e0044009815103a9004e0108013050100462178031038206340c8818f0966001c1248027001a003c00880150042010c140808d012a18c437386ed0d0201fc1678471019e0b7434780c100be1bdc1b386a907420f4402e853906790056007824903aa1afc33e816f027a073c0a686bb0d6e00940e28a72802310bc01881c1031a06440c7817f0492009c07b81d5033e05bc09e8c13010205342288011002a131427680950c620b3c035823702e605ec04e804e802b00ac07b800f049200dc34b8717002a1a22015c0f7001e092426e8439006e1a1c38a8695002b009414e4011801a0924208822916d5001e1248245004e00340078007005600440ec809502760e5c37386eb0dd21bb414182d3079e0d8c20a826713a6275c58b8a7b00a2024c04f869c80230b34015800709de0924013800d001e1044018808d0bde011c2b4803300f60a4c115812b002206ec0bd811b0da21b3436b86d30daa19fc2dd853f05c60d8c1e480cf0b1600bc11a4011805600c40078461000e02342f782cd004e00cc03d82930456099c20c84330796011c16784ef001a0284284854703f2004400a8056806309241228027171100be1228249075201442b385350b0e15dc160838d011d00ae0038249048a009c006802b07660e6c15b809504fa04ec1be805f05220a6417a8ab70c6e090453d402b801e001c277802703b20b34167803107420ff41de83bf006a086400782450492057c0b1802b02222e1c5658b2b011a029c0178b06806b003400782490dce1bd437686ef0d3a0f241c681e90aee197c28b846b0056189c3624031801a003c122824900be01c41bf8433002e01bc036813b156e2c5c35480a715f9009e0138007081d009e0138031077a0214007803500b20112018c00f006a01640188045801a09140df82d8806300c40af804502c601ca022c245001e00d402c8b908063003c01a8059048a04ec04a802101e6084c0b1813d02a601cc5c84027801e013401a838702920164006804501a20d3c0298027005615140b781f70dce1b1423486f080570034007807302c601d2013c035001e0524026839307320114068834f06b6009c1a0805f00b2003402482f307de04ec01586e900621a02029c00d048a2e5458c8aff01222ae2013c00d001e1aa4356816f02c602941b686a705561a640138a96808b003c01a814900b209140df804480a3091412483a9063101160078149009a0e6401a8393059a08341a080450a3e01641a08361001a003c12480670e061b8c37f87050e1e0ea410c813b07a214e4355812f00a601ec06484010e160e0c02a84b50d260b6c02e833c809b003c0a4803500b200341228247037e019c38186e30dfe013415c82cf020e177410c870f060a1a0c161853907aa008413986bb0dfa0024058404d883e0c2201ac087009a00341228247082200d40288b8516fe2c5415e81c90b7211dc0308417083e0c241c381651706056c5ac4061801a0af42dd858b0392003c122824705720e1c53c808f15c900d6043800f02d200d415b830500c20982043c08702d20c8c02683270786091c03380b90e19021e0268247010d01ce00780730146119c23587148147003c38c84690e3d01d637386f508ca1bc2039c00f0db606843664065954e28b407f8ac880b717bc04c4055848a0192006c245001a2aec00682450266096c5ae805503862c6a02ac245048e2e040ea80f7166a09140a78b90801b00341238249174201460018247176209245d08b3d009a2eec5db810516c90136026840e806b0e4c09b400d801e003401a82930afe098420a8596806b092400682930266016c028807b0145003602d8075026600d402a807301520a14007808d0492292c05580f101ee2a340b8800d0ad616743198b428157092402d80a28153092421980a386222b32039c00f011a01cc03d8099027e028c12f828104fa10bc27382cf059a01aa051c415050102362bf84150c4501d601a805b00e60154007802100ea15fc14b8519084e01e409f40758266016c028c02103aa00d4039824917862d4c5258b43151a049407f805080e709245e0405b801e016602c831f0526051c12f405980b200ec0cd820d059e0ad202cc0c30836107c183831f06460164148823880b3) (ReplayFast.packedGroup 5 0x2de2007cb77030a2f5a004c3330b7610a40048135022e06145ba400d885209ac2f085fb066618f4230800d061e01a411182fd050a0aec1c3801b0006076426e82eb092a05dc0ce400d8b7616b402a40038006006a004ca9d001e2f4a001c04908a900060008003007a000c006833300021184302800915ae009c5594009809e009c53b8033147d0006022800d000211841e58017007601f414b8623083209fc00e82cf055e0adc0c980790012031428085090422035c0ca81b28003000c19985ad01c2014c00082750cc22e3a000c003008a003419985bb0b5a00042f085fb03a2015c56b81350cc22a5408f804680af003400184610902108402a805101fa2b4a02ac135022e19840d840538006011400683330b7600042f085fb01c2014c13a81e71721014e230860503a22b5c027c4610c0a10d42dd8135022e06c41358bd9030a2dea01ec3330b4600f407e81ff006a298201ec20f006a2b4a006c045085e000c027800d15662b6401e8a6080a30ccc2d1821f01b5013e2158ad3066616ec215804d826a011c08f8a92808f04540e18b72808b2ec4009c45d000d004607d80348007004c0018011009a094a021c04d178100f60ff8c030c2100460018ba0801b03f401a40038026010c01e839d083a2f8c230842b000601142078149002209dc1a3830d00be09e415c82bb05e200340708001004a17845ef825504ea0874072404586820772021c04308522d945dc81851589010e0228baa807b05242078489073a118401e8347008d004e0098043159a013c1358bcb030a2dba027c4251712013c5e1402b88ba0484015404f88ba04841d5404388c2004c302839d0912093c2f6840f0292010c045803d008f04e41de850905ae1402021c043158e2b0c0a08aaa808710d4076804308ba00aa021c1b1004e2d8a009c043008e004c026cacd026a19842d48be7022e2f0a009c0fd073a004c207803d066a013456c8a9f14c2062408f80e6809b002c54e806314cd011e0218045958a002c5434043975603845e08ad3073a004c586840f014e00f419a8bd10436065a009c4890025010600a810e807f05844c0897d015d0016002828e807300141564037800a078201ac005024d00ce002820680630014069402f800a0be2015c005007d00a60028202804f00140664025800a1532010c0050aa1007e0028412800300140004019866e0c2a00bc623052e02b413f4015800a1562009c34f02122f8a008c3950649003e09a8096801b01dc00c400b823e0e9a003c55b000b009c04480310076001c02380070062002c0028021012a007c04c4005800a03cc09d80270256004a005c00b000e))) (q (q (ReplayFast.packedGroup 4 0xe740e6840f00460f7c30c40038136179c199864709de0cdc00c818b0a5609c41c58389050a0da416a84bf09ba000a002c0090002003c00b8011000a03ec11d4011803a006c0084017801e002401e40119492002c514400f801200040078011003a0004004800f0022001614380b304da005c002401d803628b2008c46100220b7c00a801b00710046008801b054e2932007c00908c2003c00080250ad6026c2fd85e7066618f42e285bb0b5a118400e803b090a10a416f8055061e031c1118a27057e28f201dc09b0bce0ccc2d680250ad6007419985bb026a045c51e818514a100160ba80051459007607d81a9050e05e2004c0010012007400d8042803b00240008461003a173c16f801b0076005401c403b955a009c56740398b7616b409a8055022e009c5b6401d8012000400e801b155a00bc568401d8002006c004813501c200542dd81170071006e2078149066a0c341388223002f0b2c15d822080130ccc2d185bb0b8a002400b801b01fa014200dcaaf14ba070c319811f02ce038c08a401780120ccc2dd85ad072203f4026400988c20024007c00f0c0a0d9422e8ab1004e2b52007c429001b2b640178ab28013000404d83330b5a09a423080090c0a003c242839101ee0032007c09b0bf60ccc2dd8135022e003c013830f0486) (ReplayFast.packedGroup 3 0x162d181ff15a5000e01a80fd1525000623080050002000c21282df0019000e554802f004e2afc2e78abc8003000400780030022118421282df026a035400c80170912040c004861a80332a3c0c28a72802300cc08f8135002a00c401085bb08ba15b408a81c30022040c51f4011857600b4571400388c2003c21282df0006004200bca27030a28aa008c011030a00ac54d4011802629d2001c001026a0354007811f002a00c401a80210b76117407b856d022a032c0e18a3d08c2109416f800316f1003e0028461001e29c40c28a810b9e29fc0a08a96801f04d408f8015006216ec22e811503862d6a004c2c50776)) (q (ReplayFast.packedGroup 2 0x12c57840038006198a005c16b008100060058001161d002e0008a6b00022a8400a85bb0b5a047c2778135006a17c408a80f9007e00a2004c45d165d0006000800580262d1a001c45d168d00060008003000a297452b803714a5001600a80048007000400181350016047c00a80310b76117408a81c316e1) (ReplayFast.packedGroup 1 0x3845d036e00045ab80050006002c00281db0b8a001c100814300110016002800b802a06d400f4005808a001400a84330016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16837 : (runProg 6 (evenMask 217) (s16837,get4 s16837 0) p16837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h69 h74 h77 h82 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s16837 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z5217,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u32 Z1576 32),(R Z6656 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2479 112),Z3715⟩,⟨⟨(R Z617 u74 74),Z5502,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6999 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u113 Z2924 113),Z3995⟩,⟨⟨Z1005,(R Z6040 u70 70),Z1005,Z1005⟩,⟨Z2110,(R (R Z7358 u55 55) u119 119),Z2110,Z2110⟩,Z3152,Z4523⟩,⟨⟨Z1370,(R (R Z6307 u77 77) u89 89),Z1370,Z1370⟩,⟨(R u112 Z2285 112),(R (R Z7737 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3434,Z4999⟩⟩,⟨⟨⟨Z261,Z5264,Z261,Z261⟩,⟨(R u32 Z1629 32),(R (R Z6700 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3769⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5692,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1857,(R (R (R (R Z7078 u55 55) u71 71) u77 77) u119 119),Z1857,Z1857⟩,Z2989,Z4155⟩,⟨⟨(R u21 Z1102 21),(R Z6098 u70 70),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2165,(R Z7455 u77 77),Z2165,Z2165⟩,(R Z3208 u118 118),Z4731⟩,⟨⟨(R u32 Z1425 32),(R Z6378 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2348,(R (R Z7778 u55 55) u119 119),Z2348,Z2348⟩,Z3493,Z5070⟩⟩,⟨⟨⟨Z377,Z5312,Z377,Z377⟩,⟨(R u96 Z1657 96),Z6841,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2664,Z3852⟩,⟨⟨(R Z773 u77 77),Z5752,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1946 u37 37),(R Z7138 u71 71),(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z3031,Z4299⟩,⟨⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R Z6170 u74 74),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨Z2217,(R (R Z7547 u82 82) u118 118),Z2217,Z2217⟩,(R u112 (R u96 Z3300 96) 112),Z4805⟩,⟨⟨(R u21 Z1480 21),(R Z6512 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2388 112),(R (R Z7819 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3555,Z5120⟩⟩,⟨⟨⟨Z531,Z5454,Z531,Z531⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R (R Z6897 u55 55) u70 70) u71 71) u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 (R u101 Z2724 101) 113),Z3874⟩,⟨⟨Z936,Z5930,Z936,Z936⟩,⟨(R u48 Z2048 48),(R (R Z7208 u74 74) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z4375⟩,⟨⟨Z1255,(R (R (R Z6220 u55 55) u74 74) u119 119),Z1255,Z1255⟩,⟨Z2242,(R Z7698 u89 89),Z2242,Z2242⟩,Z3331,Z4931⟩,⟨⟨(R u32 Z1531 32),Z6573,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2434 112),Z3641,Z5182⟩⟩⟩,⟨⟨⟨⟨Z160,Z5240,Z160,Z160⟩,⟨(R u32 Z1582 32),Z6666,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2483 112),Z3739⟩,⟨⟨Z634,Z5508,Z634,Z634⟩,⟨Z1828,(R Z7016 u70 70),Z1828,Z1828⟩,(R u113 Z2936 113),Z4039⟩,⟨⟨(R Z1036 u82 82),(R Z6050 u70 70),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7379 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3156,Z4539⟩,⟨⟨Z1380,(R Z6328 u77 77),Z1380,Z1380⟩,⟨Z2302,(R (R Z7750 u55 55) u119 119),Z2302,Z2302⟩,Z3445,Z5053⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5269,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1645 96),(R Z6724 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2603 113),Z3793⟩,⟨⟨Z736,Z5706,Z736,Z736⟩,⟨Z1869,(R (R Z7118 u71 71) u89 89),Z1869,Z1869⟩,Z2994,Z4199⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6112 u71 71) u77 77),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2176,(R Z7460 u77 77),Z2176,Z2176⟩,Z3234,Z4754⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6388 u55 55) u82 82) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2359 48),(R Z7782 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3501,Z5077⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5368,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6863,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2673,Z3858⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5816,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z7152 u71 71),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,Z3042,Z4327⟩,⟨⟨(R u32 Z1219 32),(R (R Z6180 u74 74) u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2227,(R (R Z7558 u82 82) u118 118),Z2227,Z2227⟩,Z3317,Z4848⟩,⟨⟨(R u21 Z1486 21),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2402 48),(R (R Z7827 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3591,Z5137⟩⟩,⟨⟨⟨Z548,Z5469,Z548,Z548⟩,⟨Z1765,(R (R Z6937 u70 70) u77 77),Z1765,Z1765⟩,Z2750,Z3878⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5964 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2064 112),(R Z7259 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3101,Z4391⟩,⟨⟨Z1307,(R Z6230 u74 74),Z1307,Z1307⟩,⟨(R u48 Z2253 48),(R Z7704 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3339,Z4939⟩,⟨⟨(R u32 Z1535 32),(R Z6582 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2457 48),Z3654,Z5186⟩⟩⟩,⟨⟨⟨⟨Z185,Z5254,Z185,Z185⟩,⟨(R u96 Z1602 96),(R Z6682 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u49 Z2500 49),Z3759⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5597,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1845,(R (R Z7022 u70 70) u118 118),Z1845,Z1845⟩,Z2962,Z4071⟩,⟨⟨Z1040,(R Z6076 u70 70),Z1040,Z1040⟩,⟨Z2145,(R (R Z7434 u77 77) u89 89),Z2145,Z2145⟩,Z3175,Z4575⟩,⟨⟨Z1406,(R Z6342 u77 77),Z1406,Z1406⟩,⟨(R Z2319 u37 37),(R (R (R Z7759 u55 55) u118 118) u119 119),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3454,Z5061⟩⟩,⟨⟨⟨Z309,Z5293,Z309,Z309⟩,⟨(R u96 Z1649 96),Z6772,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2616 113),Z3827⟩,⟨⟨Z740,Z5727,Z740,Z740⟩,⟨(R u101 Z1905 101),(R (R (R Z7123 u71 71) u89 89) u118 118),(R u101 Z1905 101),(R u101 Z1905 101)⟩,Z2998,Z4235⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R Z6134 u71 71),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R Z2185 u74 74),(R Z7491 u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3260,Z4769⟩,⟨⟨(R u96 Z1450 96),Z6426,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7787 u55 55) u118 118) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3515,Z5092⟩⟩,⟨⟨⟨Z472,Z5422,Z472,Z472⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6876 u118 118),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,Z2677,Z3862⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5852,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2028 u71 71) u119 119),(R Z7156 u71 71),(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,Z3046,Z4343⟩,⟨⟨(R u96 Z1235 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2231,(R Z7613 u118 118),Z2231,Z2231⟩,Z3321,Z4900⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z6532 u89 89),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2407 48),(R (R Z7838 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3616,Z5144⟩⟩,⟨⟨⟨(R Z563 u67 67),Z5478,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6982 u70 70) u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2853,Z3882⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6006,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u112 Z2071 112),(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3107,Z4407⟩,⟨⟨Z1327,(R Z6276 u118 118),Z1327,Z1327⟩,⟨(R u48 Z2260 48),(R (R Z7718 u89 89) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3388,Z4957⟩,⟨⟨(R u96 Z1556 96),Z6594,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2471 48),Z3675,Z5196⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5259,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1606 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨Z694,Z5652,Z694,Z694⟩,⟨Z1851,(R (R Z7028 u70 70) u118 118),Z1851,Z1851⟩,Z2978,Z4123⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R (R Z6086 u55 55) u70 70) u119 119),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z2158,(R (R Z7448 u77 77) u118 118),Z2158,Z2158⟩,Z3184,Z4615⟩,⟨⟨Z1411,(R (R Z6358 u82 82) u89 89),Z1411,Z1411⟩,⟨(R u101 Z2332 101),(R (R Z7764 u55 55) u119 119),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3467,Z5066⟩⟩,⟨⟨⟨Z354,Z5304,Z354,Z354⟩,⟨(R u96 Z1653 96),Z6811,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2646,Z3831⟩,⟨⟨Z747,Z5744,Z747,Z747⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z7132 u71 71) u118 118),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,Z3009,Z4259⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6150 u71 71) u118 118),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2204,(R Z7533 u82 82),Z2204,Z2204⟩,(R u48 (R u32 Z3274 32) 48),Z4778⟩,⟨⟨(R u96 Z1458 96),Z6446,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2378 112),(R (R Z7792 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3522,Z5104⟩⟩,⟨⟨⟨Z512,Z5440,Z512,Z512⟩,⟨Z1750,(R (R Z6892 u70 70) u71 71),Z1750,Z1750⟩,Z2681,Z3868⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5870,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u48 Z2041 48),(R (R (R Z7168 u55 55) u71 71) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3050,Z4359⟩,⟨⟨(R u96 Z1242 96),(R Z6212 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2236,(R Z7688 u89 89),Z2236,Z2236⟩,Z3325,Z4910⟩,⟨⟨(R u32 Z1520 32),(R Z6552 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R (R Z7849 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3632,Z5152⟩⟩,⟨⟨⟨Z590,Z5495,Z590,Z590⟩,⟨Z1808,(R Z6992 u70 70),Z1808,Z1808⟩,(R (R Z2887 u118 118) u119 119),Z3979⟩,⟨⟨Z990,Z6026,Z990,Z990⟩,⟨(R Z2105 u9 9),Z7325,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3121,Z4471⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6296 u77 77) u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z7725 u89 89) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3399,Z4987⟩,⟨⟨(R u96 Z1561 96),(R (R Z6640 u55 55) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2475 112),Z3704,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5224,Z141,Z141⟩,⟨(R u32 Z1578 32),(R (R Z6658 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2480 112),Z3719⟩,⟨⟨Z621,Z5503,Z621,Z621⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7002 u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u113 Z2927 113),Z4007⟩,⟨⟨Z1014,(R (R Z6042 u70 70) u77 77),Z1014,Z1014⟩,⟨(R Z2130 u97 97),(R Z7365 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3153,Z4527⟩,⟨⟨Z1374,(R (R Z6308 u77 77) u89 89),Z1374,Z1374⟩,⟨(R u112 Z2286 112),Z7738,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3436,Z5001⟩⟩,⟨⟨⟨Z262,Z5265,Z262,Z262⟩,⟨(R u32 Z1642 32),Z6706,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2550 113),Z3771⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5694,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1860,(R (R Z7088 u71 71) u82 82),Z1860,Z1860⟩,Z2990,Z4167⟩,⟨⟨(R u21 Z1105 21),(R (R Z6102 u71 71) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2167,(R (R Z7456 u77 77) u118 118),Z2167,Z2167⟩,(R Z3210 u118 118),Z4737⟩,⟨⟨(R u32 Z1426 32),(R Z6380 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),Z7779,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3495,Z5071⟩⟩,⟨⟨⟨Z378,Z5330,Z378,Z378⟩,⟨(R u96 Z1658 96),Z6842,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2670,Z3853⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5785,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R Z1948 u37 37),(R (R Z7140 u71 71) u118 118),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3032,Z4303⟩,⟨⟨(R u32 Z1215 32),(R Z6172 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2223,(R (R (R Z7548 u55 55) u82 82) u119 119),Z2223,Z2223⟩,(R u112 (R u96 Z3306 96) 112),Z4814⟩,⟨⟨(R u21 Z1483 21),(R (R Z6514 u89 89) u118 118),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2389 112),(R (R (R Z7823 u55 55) u118 118) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3559,Z5122⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5459,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6922 u70 70),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2736,Z3875⟩,⟨⟨Z941,Z5951,Z941,Z941⟩,⟨(R u48 Z2050 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077,Z4379⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6222 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2243 48),(R (R Z7700 u89 89) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3333,Z4932⟩,⟨⟨(R u32 Z1532 32),Z6574,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2435 112),Z3642,Z5183⟩⟩⟩,⟨⟨⟨⟨Z161,Z5242,Z161,Z161⟩,⟨(R u96 Z1599 96),Z6668,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2484 112),Z3741⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5537,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1840,(R (R Z7017 u70 70) u118 118),Z1840,Z1840⟩,Z2946,Z4051⟩,⟨⟨(R Z1037 u82 82),(R (R Z6058 u70 70) u89 89),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7380,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3157,Z4543⟩,⟨⟨Z1383,(R (R Z6330 u77 77) u118 118),Z1383,Z1383⟩,⟨Z2308,Z7752,Z2308,Z2308⟩,Z3446,Z5056⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5272,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1646 96),(R Z6729 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2604 113),Z3813⟩,⟨⟨Z737,Z5707,Z737,Z737⟩,⟨Z1870,(R (R Z7119 u71 71) u89 89),Z1870,Z1870⟩,Z2995,Z4211⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R Z6116 u71 71) u82 82),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z2179,(R (R Z7469 u77 77) u118 118),Z2179,Z2179⟩,(R Z3235 u55 55),Z4757⟩,⟨⟨(R u96 Z1444 96),(R Z6392 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2360 48),(R (R Z7783 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3503,Z5083⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5381,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1712,(R (R Z6865 u55 55) u119 119),Z1712,Z1712⟩,Z2674,Z3859⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5834,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1977,(R (R Z7153 u71 71) u118 118),Z1977,Z1977⟩,Z3043,Z4331⟩,⟨⟨(R u32 Z1221 32),(R Z6182 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2228,Z7590,Z2228,Z2228⟩,Z3318,Z4854⟩,⟨⟨Z1489,(R Z6522 u89 89),Z1489,Z1489⟩,⟨(R u48 Z2404 48),(R (R Z7828 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3613,Z5141⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5470,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1786 u51 51),(R (R (R (R Z6942 u55 55) u70 70) u77 77) u119 119),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2754,Z3879⟩,⟨⟨Z967,(R Z5974 u82 82),Z967,Z967⟩,⟨(R u112 Z2065 112),(R Z7262 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3103,Z4395⟩,⟨⟨Z1315,(R Z6232 u74 74),Z1315,Z1315⟩,⟨(R u48 Z2254 48),(R Z7712 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352,Z4940⟩,⟨⟨(R u96 Z1547 96),(R Z6584 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2461 48),Z3656,Z5189⟩⟩⟩,⟨⟨⟨⟨Z186,Z5255,Z186,Z186⟩,⟨(R u96 Z1603 96),(R Z6684 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3760⟩,⟨⟨Z676,Z5601,Z676,Z676⟩,⟨Z1846,(R (R (R Z7023 u55 55) u70 70) u119 119),Z1846,Z1846⟩,Z2965,Z4079⟩,⟨⟨(R Z1041 u82 82),(R Z6080 u70 70),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2146,(R (R Z7435 u77 77) u89 89),Z2146,Z2146⟩,Z3180,Z4579⟩,⟨⟨(R Z1407 u89 89),(R Z6348 u77 77),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u101 Z2326 101),(R Z7760 u118 118),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3456,Z5062⟩⟩,⟨⟨⟨Z310,Z5298,Z310,Z310⟩,⟨(R u96 Z1650 96),(R Z6796 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2617 113),Z3828⟩,⟨⟨Z742,Z5733,Z742,Z742⟩,⟨(R u101 (R u69 Z1906 69) 101),(R (R (R (R Z7124 u55 55) u71 71) u89 89) u119 119),(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,Z2999,Z4243⟩,⟨⟨Z1148,(R Z6142 u71 71),Z1148,Z1148⟩,⟨(R Z2188 u74 74),(R Z7525 u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R Z3261 u119 119),Z4773⟩,⟨⟨(R u96 Z1452 96),Z6428,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2375 112),(R Z7788 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3517,Z5095⟩⟩,⟨⟨⟨Z475,Z5428,Z475,Z475⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z6884 u70 70) u71 71) u74 74),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z2678,Z3863⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5859,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2032 48),(R (R (R Z7159 u55 55) u71 71) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3047,Z4347⟩,⟨⟨(R u96 Z1236 96),(R Z6198 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2232,(R (R Z7614 u55 55) u119 119),Z2232,Z2232⟩,Z3322,Z4903⟩,⟨⟨(R (R Z1516 u77 77) u85 85),Z6541,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2408 48),(R (R (R Z7844 u55 55) u118 118) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618,Z5145⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z5480,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1796,(R (R Z6985 u70 70) u89 89),Z1796,Z1796⟩,(R Z2864 u55 55),Z3883⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6012 u118 118),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u112 Z2073 112),(R (R Z7284 u74 74) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108,Z4411⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6278 u55 55) u119 119),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393,Z4959⟩,⟨⟨(R u96 Z1558 96),Z6598,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2472 112),Z3677,Z5197⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5261,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1607 96),(R (R Z6694 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2511 113),Z3764⟩,⟨⟨Z697,Z5658,Z697,Z697⟩,⟨Z1852,(R (R Z7029 u70 70) u118 118),Z1852,Z1852⟩,Z2984,Z4131⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R (R Z6088 u55 55) u70 70) u119 119),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z2159,(R (R (R Z7449 u55 55) u77 77) u119 119),Z2159,Z2159⟩,Z3190,Z4703⟩,⟨⟨(R u32 Z1414 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2335 101),(R (R Z7765 u55 55) u119 119),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3488,Z5067⟩⟩,⟨⟨⟨Z356,Z5305,Z356,Z356⟩,⟨(R u96 Z1654 96),(R Z6832 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2647,Z3832⟩,⟨⟨Z749,Z5745,Z749,Z749⟩,⟨Z1924,(R (R (R Z7133 u55 55) u71 71) u119 119),Z1924,Z1924⟩,Z3018,Z4271⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z6154 u55 55) u71 71) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨Z2209,(R (R Z7534 u82 82) u118 118),Z2209,Z2209⟩,(R u48 (R u32 Z3280 32) 48),Z4779⟩,⟨⟨Z1466,(R Z6494 u89 89),Z1466,Z1466⟩,⟨(R u112 Z2385 112),(R (R Z7793 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3524,Z5106⟩⟩,⟨⟨⟨Z518,Z5441,Z518,Z518⟩,⟨Z1752,(R (R Z6894 u70 70) u71 71),Z1752,Z1752⟩,(R u49 Z2686 49),Z3869⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5871,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2044 48),(R Z7178 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3051,Z4363⟩,⟨⟨(R u96 Z1244 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2237,(R (R Z7692 u89 89) u118 118),Z2237,Z2237⟩,Z3326,Z4916⟩,⟨⟨(R u32 Z1521 32),(R (R Z6554 u55 55) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2431 112),Z3635,Z5160⟩⟩,⟨⟨⟨Z591,Z5496,Z591,Z591⟩,⟨(R Z1812 u97 97),(R Z6994 u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2890 u118 118) u119 119),Z3983⟩,⟨⟨Z992,(R (R Z6030 u70 70) u71 71),Z992,Z992⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7344 u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3127 u57 57),Z4511⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6298 u77 77),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3420,Z4989⟩,⟨⟨Z1572,Z6642,Z1572,Z1572⟩,(R u112 Z2476 112),Z3706,Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5225,Z158,Z158⟩,⟨(R u32 Z1579 32),(R (R Z6660 u55 55) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2481 112),Z3733⟩,⟨⟨Z622,Z5505,Z622,Z622⟩,⟨Z1818,(R (R Z7004 u70 70) u118 118),Z1818,Z1818⟩,(R u113 Z2930 113),Z4015⟩,⟨⟨Z1015,(R (R Z6046 u70 70) u82 82),Z1015,Z1015⟩,⟨(R (R Z2131 u73 73) u97 97),Z7369,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3154,Z4531⟩,⟨⟨Z1375,(R Z6314 u77 77),Z1375,Z1375⟩,⟨(R u112 Z2287 112),Z7740,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3437,Z5007⟩⟩,⟨⟨⟨Z263,Z5266,Z263,Z263⟩,⟨(R u96 Z1643 96),Z6710,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2551 113),Z3773⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5695,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1865,(R (R (R Z7090 u71 71) u82 82) u118 118),Z1865,Z1865⟩,Z2991,Z4171⟩,⟨⟨Z1114,(R (R Z6104 u71 71) u74 74),Z1114,Z1114⟩,⟨Z2168,(R Z7458 u77 77),Z2168,Z2168⟩,Z3211,Z4751⟩,⟨⟨(R u32 Z1430 32),(R (R Z6384 u82 82) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2351 48),Z7780,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3498,Z5072⟩⟩,⟨⟨⟨Z379,Z5357,Z379,Z379⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6849,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2671,Z3854⟩,⟨⟨(R Z775 u71 71),Z5788,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u101 Z1951 101),(R (R (R Z7141 u55 55) u71 71) u119 119),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3035,Z4315⟩,⟨⟨(R u32 Z1216 32),(R (R Z6174 u74 74) u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2224,(R (R Z7552 u82 82) u118 118),Z2224,Z2224⟩,(R u112 (R u96 Z3309 96) 112),Z4816⟩,⟨⟨(R u21 Z1484 21),(R (R Z6516 u89 89) u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2390 112),(R Z7825 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3560,Z5127⟩⟩,⟨⟨⟨Z544,Z5462,Z544,Z544⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6923 u70 70),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2748,Z3876⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5956 u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2058 112),(R Z7248 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078,Z4383⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6224 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2248 48),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3335,Z4933⟩,⟨⟨(R u32 Z1533 32),Z6575,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2436 112),Z3644,Z5184⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5247,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1600 96),Z6670,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2485 112),Z3756⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5543,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1843,(R (R (R Z7018 u55 55) u70 70) u119 119),Z1843,Z1843⟩,Z2958,Z4063⟩,⟨⟨(R Z1038 u82 82),(R Z6066 u70 70),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2136,(R (R Z7384 u55 55) u119 119),Z2136,Z2136⟩,Z3158,Z4547⟩,⟨⟨Z1395,(R (R (R Z6334 u55 55) u77 77) u119 119),Z1395,Z1395⟩,⟨(R Z2316 u37 37),(R Z7754 u118 118),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3447,Z5058⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5277,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1647 96),(R Z6741 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2605 113),Z3817⟩,⟨⟨Z738,Z5712,Z738,Z738⟩,⟨(R u101 Z1899 101),(R (R Z7121 u71 71) u89 89),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2996,Z4219⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R Z6126 u71 71) u89 89),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z2183,(R (R (R Z7470 u55 55) u77 77) u119 119),Z2183,Z2183⟩,(R Z3236 u55 55),Z4760⟩,⟨⟨(R u96 Z1445 96),(R Z6398 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2361 48),Z7784,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3505,Z5089⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5414,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1723,Z6867,Z1723,Z1723⟩,Z2675,Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5837,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u101 Z2004 101),(R (R (R Z7154 u55 55) u71 71) u119 119),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3044,Z4335⟩,⟨⟨(R u96 Z1229 96),(R Z6184 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2229,Z7591,Z2229,Z2229⟩,Z3319,Z4860⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6526 u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7829 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3614,Z5142⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5475,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6950 u70 70) u82 82),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z2757 u50 50),Z3880⟩,⟨⟨Z971,Z5978,Z971,Z971⟩,⟨(R u112 Z2067 112),(R Z7272 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3104,Z4399⟩,⟨⟨Z1316,(R Z6234 u77 77),Z1316,Z1316⟩,⟨(R u48 Z2255 48),(R (R Z7713 u89 89) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3375,Z4946⟩,⟨⟨(R u96 Z1548 96),(R (R Z6586 u55 55) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2466 48),Z3658,Z5192⟩⟩⟩,⟨⟨⟨⟨Z187,Z5257,Z187,Z187⟩,⟨(R u96 Z1604 96),(R Z6686 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨Z678,Z5603,Z678,Z678⟩,⟨Z1847,(R Z7024 u70 70),Z1847,Z1847⟩,(R (R Z2967 u50 50) u57 57),Z4107⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z6082 u70 70) u118 118),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2155,(R Z7444 u77 77),Z2155,Z2155⟩,Z3181,Z4607⟩,⟨⟨(R Z1408 u89 89),(R Z6350 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2327,(R Z7762 u118 118),Z2327,Z2327⟩,Z3460,Z5064⟩⟩,⟨⟨⟨Z320,Z5299,Z320,Z320⟩,⟨(R u96 Z1651 96),(R Z6799 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2628,Z3829⟩,⟨⟨Z745,Z5738,Z745,Z745⟩,⟨(R u101 Z1911 101),(R Z7128 u71 71),(R u101 Z1911 101),(R u101 Z1911 101)⟩,Z3005,Z4247⟩,⟨⟨(R u21 Z1160 21),(R Z6146 u71 71),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2189,(R (R (R Z7527 u55 55) u82 82) u119 119),Z2189,Z2189⟩,(R Z3262 u119 119),Z4774⟩,⟨⟨(R u96 Z1456 96),(R (R Z6434 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2376 112),(R Z7789 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3519,Z5097⟩⟩,⟨⟨⟨Z478,Z5432,Z478,Z478⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R Z6887 u70 70) u71 71) u82 82),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2679,Z3864⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5862,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2035 48),(R (R Z7164 u71 71) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3048,Z4351⟩,⟨⟨(R u96 Z1238 96),(R Z6206 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2233,(R (R Z7619 u55 55) u119 119),Z2233,Z2233⟩,Z3323,Z4904⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6542,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2411 48),(R (R (R Z7845 u55 55) u118 118) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619,Z5146⟩⟩,⟨⟨⟨Z567,Z5491,Z567,Z567⟩,⟨Z1797,(R (R (R Z6987 u70 70) u89 89) u118 118),Z1797,Z1797⟩,(R Z2865 u55 55),Z3885⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6014 u55 55) u119 119),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2074 112),(R Z7297 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109,Z4415⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6288,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2269 112),(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394,Z4969⟩,⟨⟨(R u96 Z1559 96),Z6630,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2473 112),Z3697,Z5202⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5262,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2512 113),Z3765⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z5671,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨Z1854,(R (R (R Z7032 u55 55) u70 70) u119 119),Z1854,Z1854⟩,Z2985,Z4135⟩,⟨⟨Z1095,(R Z6092 u70 70),Z1095,Z1095⟩,⟨Z2162,(R Z7452 u77 77),Z2162,Z2162⟩,(R Z3205 u118 118),Z4711⟩,⟨⟨(R u32 Z1419 32),(R Z6366 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2338 101),Z7776,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3489,Z5068⟩⟩,⟨⟨⟨Z357,Z5306,Z357,Z357⟩,⟨(R u96 Z1655 96),(R (R Z6834 u89 89) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2648,Z3848⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5746,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨Z1937,(R Z7134 u71 71),Z1937,Z1937⟩,(R (R Z3020 u51 51) u57 57),Z4275⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z6156 u55 55) u71 71) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨Z2212,(R (R (R Z7535 u55 55) u82 82) u119 119),Z2212,Z2212⟩,(R u48 (R u32 Z3283 32) 48),Z4785⟩,⟨⟨(R u21 Z1474 21),(R Z6498 u89 89),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2386 112),Z7796,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3525,Z5107⟩⟩,⟨⟨⟨Z519,Z5445,Z519,Z519⟩,⟨Z1755,(R (R Z6895 u70 70) u71 71),Z1755,Z1755⟩,(R u49 (R u21 Z2688 21) 49),Z3870⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5872,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2045 48),(R Z7181 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3052,Z4367⟩,⟨⟨(R u96 Z1245 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2238,(R (R (R Z7693 u55 55) u89 89) u119 119),Z2238,Z2238⟩,Z3327,Z4921⟩,⟨⟨(R u32 Z1522 32),(R (R Z6556 u55 55) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2432 112),Z3637,Z5173⟩⟩,⟨⟨⟨(R Z614 u74 74),Z5497,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R Z6997 u55 55) u70 70) u119 119),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2892 u118 118),Z3987⟩,⟨⟨Z993,(R (R Z6036 u70 70) u74 74),Z993,Z993⟩,⟨(R (R Z2108 u9 9) u57 57),Z7355,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3130 u57 57),Z4515⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z6305 u77 77) u89 89),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2279 112),Z7734,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3427,Z4996⟩,⟨⟨(R u32 Z1573 32),Z6646,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2477 112),Z3708,Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5236,Z159,Z159⟩,⟨(R u32 Z1580 32),Z6664,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2482 112),Z3735⟩,⟨⟨Z628,Z5506,Z628,Z628⟩,⟨Z1822,(R (R (R Z7005 u55 55) u70 70) u119 119),Z1822,Z1822⟩,(R u113 Z2933 113),Z4035⟩,⟨⟨Z1025,(R (R Z6048 u70 70) u82 82),Z1025,Z1025⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7378 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3155,Z4535⟩,⟨⟨Z1376,(R Z6322 u77 77),Z1376,Z1376⟩,⟨Z2295,(R Z7749 u118 118),Z2295,Z2295⟩,Z3439,Z5043⟩⟩,⟨⟨⟨Z267,Z5267,Z267,Z267⟩,⟨(R u96 Z1644 96),(R (R Z6720 u70 70) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2556 113),Z3774⟩,⟨⟨Z735,Z5704,Z735,Z735⟩,⟨Z1866,(R Z7100 u71 71),Z1866,Z1866⟩,Z2993,Z4195⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z6110 u71 71) u77 77),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2170,(R Z7459 u77 77),Z2170,Z2170⟩,(R Z3233 u55 55),Z4753⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z6386 u55 55) u82 82) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2352 48),Z7781,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3500,Z5073⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5362,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6852 u55 55) u119 119),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2672,Z3856⟩,⟨⟨Z777,Z5813,Z777,Z777⟩,⟨(R u101 Z1955 101),(R Z7142 u71 71),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3037,Z4319⟩,⟨⟨(R u32 Z1218 32),(R (R Z6176 u74 74) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2226,(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),Z2226,Z2226⟩,(R u112 (R u96 Z3310 96) 112),Z4817⟩,⟨⟨Z1485,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1485,Z1485⟩,⟨Z2401,(R Z7826 u118 118),Z2401,Z2401⟩,Z3572,Z5133⟩⟩,⟨⟨⟨Z545,Z5467,Z545,Z545⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z6928 u55 55) u70 70) u119 119),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2749,Z3877⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5958 u71 71),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2061 112),(R Z7258 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3099,Z4387⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6226 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7702 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3337,Z4938⟩,⟨⟨(R u32 Z1534 32),Z6580,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2437 112),Z3651,Z5185⟩⟩⟩,⟨⟨⟨⟨Z184,Z5253,Z184,Z184⟩,⟨(R u96 Z1601 96),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2487 112),Z3758⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5586,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1844,(R Z7020 u70 70),Z1844,Z1844⟩,Z2959,Z4067⟩,⟨⟨(R Z1039 u82 82),(R Z6074 u70 70),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2144,(R (R (R (R Z7407 u55 55) u77 77) u82 82) u119 119),Z2144,Z2144⟩,Z3163,Z4551⟩,⟨⟨Z1404,(R Z6340 u77 77),Z1404,Z1404⟩,⟨Z2318,(R (R Z7755 u55 55) u119 119),Z2318,Z2318⟩,Z3452,Z5060⟩⟩,⟨⟨⟨Z308,Z5280,Z308,Z308⟩,⟨(R u96 Z1648 96),(R Z6757 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2615 113),Z3823⟩,⟨⟨Z739,Z5720,Z739,Z739⟩,⟨(R u101 (R u69 Z1901 69) 101),(R (R Z7122 u71 71) u89 89),(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,Z2997,Z4223⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R Z6130 u71 71),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,⟨(R Z2184 u74 74),(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3258 u119 119),Z4763⟩,⟨⟨(R u96 Z1446 96),(R Z6400 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2363 48),Z7786,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3514,Z5091⟩⟩,⟨⟨⟨Z471,Z5417,Z471,Z471⟩,⟨(R Z1734 u2 2),(R (R Z6870 u55 55) u119 119),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2676,Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5849,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z2014 101),(R Z7155 u71 71),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3045,Z4339⟩,⟨⟨(R u96 Z1232 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2230,(R (R Z7593 u55 55) u119 119),Z2230,Z2230⟩,Z3320,Z4868⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6530 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),(R Z7834 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3615,Z5143⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5477,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6964 u70 70),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R Z2759 u50 50),Z3881⟩,⟨⟨(R Z984 u81 81),(R Z5986 u89 89),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z7278 u74 74) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3105,Z4403⟩,⟨⟨Z1317,(R Z6240 u82 82),Z1317,Z1317⟩,⟨(R u48 Z2259 48),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3378,Z4953⟩,⟨⟨(R u96 Z1549 96),(R (R Z6588 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2467 48),Z3660,Z5195⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5258,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1605 96),(R (R Z6690 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨Z680,Z5649,Z680,Z680⟩,⟨Z1848,(R (R (R (R Z7027 u55 55) u70 70) u118 118) u119 119),Z1848,Z1848⟩,(R (R Z2970 u50 50) u57 57),Z4111⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z6084 u70 70) u118 118),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z2156,(R Z7446 u77 77),Z2156,Z2156⟩,Z3182,Z4611⟩,⟨⟨(R Z1409 u89 89),(R Z6352 u82 82),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u101 Z2329 101),(R (R Z7763 u55 55) u119 119),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3462,Z5065⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5303,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1652 96),Z6808,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2645,Z3830⟩,⟨⟨Z746,Z5743,Z746,Z746⟩,⟨(R u101 (R u69 Z1912 69) 101),(R Z7130 u71 71),(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,Z3006,Z4255⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z6148 u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2203,(R Z7532 u82 82),Z2203,Z2203⟩,Z3264,Z4775⟩,⟨⟨(R u96 Z1457 96),(R (R Z6436 u55 55) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2377 112),(R (R Z7791 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3521,Z5100⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5436,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1749,(R (R (R Z6890 u70 70) u71 71) u89 89),Z1749,Z1749⟩,Z2680,Z3866⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5865,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2039 48),(R (R (R Z7167 u55 55) u71 71) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3049,Z4355⟩,⟨⟨(R u96 Z1241 96),(R Z6210 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2235,(R (R (R Z7623 u55 55) u118 118) u119 119),Z2235,Z2235⟩,Z3324,Z4906⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6543,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2428 112),(R Z7846 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3620,Z5147⟩⟩,⟨⟨⟨Z588,Z5492,Z588,Z588⟩,⟨Z1799,(R (R (R (R Z6988 u55 55) u70 70) u89 89) u119 119),Z1799,Z1799⟩,Z2866,Z3886⟩,⟨⟨Z989,Z6020,Z989,Z989⟩,⟨(R u112 Z2076 112),(R Z7313 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z4419⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6294 u77 77) u82 82),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7724 u89 89) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3397,Z4980⟩,⟨⟨(R u96 Z1560 96),(R (R Z6638 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2474 112),Z3703,Z5203⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z5263,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1628 32),(R (R Z6698 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2515 113),Z3767⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z5679,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨Z1856,(R (R (R Z7064 u55 55) u71 71) u119 119),Z1856,Z1856⟩,Z2988,Z4147⟩,⟨⟨(R u21 Z1101 21),(R Z6094 u70 70),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2164,(R Z7454 u77 77),Z2164,Z2164⟩,(R Z3206 u118 118),Z4715⟩,⟨⟨(R u32 Z1420 32),(R Z6374 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2344 u77 77),(R Z7777 u118 118),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3491,Z5069⟩⟩,⟨⟨⟨Z359,Z5309,Z359,Z359⟩,⟨(R u96 Z1656 96),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2652 u50 50) u51 51),Z3850⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5749,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1943,(R Z7135 u71 71),Z1943,Z1943⟩,(R (R Z3023 u51 51) u57 57),Z4279⟩,⟨⟨(R (R Z1199 u71 71) u119 119),(R Z6162 u71 71),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2215,(R Z7536 u82 82),Z2215,Z2215⟩,(R u48 (R u32 Z3284 32) 48),Z4799⟩,⟨⟨Z1478,(R Z6506 u89 89),Z1478,Z1478⟩,⟨(R u112 Z2387 112),(R Z7818 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3553,Z5116⟩⟩,⟨⟨⟨Z522,Z5453,Z522,Z522⟩,⟨(R Z1759 u97 97),(R (R (R Z6896 u70 70) u71 71) u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 (R u21 Z2699 21) 49),Z3873⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5887 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2047 48),(R (R Z7206 u74 74) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3054,Z4371⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2240,(R Z7696 u89 89),Z2240,Z2240⟩,Z3328,Z4926⟩,⟨⟨(R u32 Z1523 32),Z6566,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2433 112),Z3639,Z5181⟩⟩,⟨⟨⟨Z616,Z5501,Z616,Z616⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6998 u70 70),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u113 Z2921 113),Z3991⟩,⟨⟨Z999,(R Z6038 u70 70),Z999,Z999⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7357 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3133,Z4519⟩,⟨⟨Z1360,(R (R Z6306 u77 77) u89 89),Z1360,Z1360⟩,⟨(R u112 Z2281 112),(R Z7736 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3433,Z4998⟩,⟨⟨(R u32 Z1575 32),(R Z6654 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2478 112),Z3710,Z5216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16837 ok16837)
