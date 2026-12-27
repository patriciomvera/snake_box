import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25409 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 878304192522305566) (lf 2113540) (lf 2113540)) (node (lf 3288719399) (lf 8043618184630142189620) (lf 3288719399) (lf 3288719399)) (node (lf 114912858267791) (lf 8781559997477323096102) (lf 114912858267791) (lf 114912858267791)) (lf 1711436585126035516)) (node (node (lf 84672462880915) (lf 1116988376039227438) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819292311) (lf 8781388844198808289288) (lf 12819292311) (lf 12819292311)) (lf 5973401625) (lf 3227941)) (node (node (lf 32437673631771) (lf 981896882039767116) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 8560199054298754662412) (lf 12819325103) (lf 12819325103)) (lf 14967070879) (lf 3408225)) (node (node (lf 98967590576290) (lf 7600896313666168111132) (lf 98967590576290) (lf 98967590576290)) (node (lf 128107132035209) (lf 127553281785876) (lf 128107132035209) (lf 128107132035209)) (lf 140203907735787) (lf 119857706909712))) (node (node (node (lf 40133852274697) (lf 878300894658461736) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071953480082833550) (lf 8043735291414593568844) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125265038) (lf 8781695121958818873412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3219847)) (node (node (lf 117108525703317) (lf 1135014320561684532) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 8560181037701221892104) (lf 12416639129) (lf 12416639129)) (lf 16711884953) (lf 3391789)) (node (node (lf 981886983952621714) (lf 1135024764781297750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548465) (lf 7305649321597894688782) (lf 1548465) (lf 1548465)) (lf 1925283) (lf 3441009)) (node (node (lf 26940786663433) (lf 6715398561528040243240) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228418) (lf 127553416003606) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 13577312605488510795824) (lf 819744752580083736))) (node (node (node (lf 42334217805837) (lf 1144006675268616232) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 6124958618387998687240) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 1949806) (lf 16174948553) (lf 16174948553)) (lf 3178765)) (node (node (lf 1252047979033116695) (lf 900822190994817082) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548349) (lf 130851011411976) (lf 1548349) (lf 1548349)) (lf 8389369947) (lf 3293509)) (node (node (lf 990895282651873420) (lf 1144000075715018768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 8781532962685419290638) (lf 1630279) (lf 1630279)) (lf 136355079848104) (lf 3473789)) (node (node (lf 128105521160357) (lf 9371927866530652176424) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 130852219371546) (lf 114912724082829) (lf 114912724082829)) (lf 1085497268139327664) (lf 878294296783290396))) (node (node (node (lf 1216014783430770703) (lf 1116987276527599660) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622757) (lf 6124994647185017716744) (lf 12416622757) (lf 12416622757)) (lf 1761367) (lf 3424537)) (node (node (lf 10330573028832560988180) (lf 918844288233209928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058205) (lf 7305649320498383061004) (lf 12685058205) (lf 12685058205)) (lf 16980353181) (lf 3359055)) (node (node (lf 855771350710796430) (lf 7896026202248525037592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745221) (lf 82473304375316) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091597) (lf 94568939094032)) (node (node (lf 7315234829) (lf 7600977387255553949740) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898083468) (lf 130852890460196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139654621479094) (lf 954870333855924252)))) (node (node (node (node (lf 872488965) (lf 927848736225869854) (lf 872488965) (lf 872488965)) (node (lf 7449468943) (lf 7600977391653600460852) (lf 7449468943) (lf 7449468943)) (node (lf 113813078204559) (lf 8781695105466144456742) (lf 113813078204559) (lf 113813078204559)) (lf 16980353213)) (node (node (lf 46731190542357) (lf 837768497676632116) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 7453232278088559411208) (lf 3825655861) (lf 3825655861)) (lf 8120901705) (lf 3162407)) (node (node (lf 1270064576834289691) (lf 1135019269370642508) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292319) (lf 8707908114877520871436) (lf 12819292319) (lf 12819292319)) (lf 17114587343) (lf 3514795)) (node (node (lf 161631833489447) (lf 7822338307344378200092) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560226109437932765320) (lf 129752305074196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507191861423) (lf 138551552344080))) (node (node (node (lf 9740205152083120300036) (lf 900812295390167080) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3288719401) (lf 9371927890719907987540) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1622086) (lf 5436465225) (lf 5436465225)) (lf 3285391)) (node (node (lf 954848893111279762) (lf 878304194132918326) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16711622837) (lf 8560199052099731406856) (lf 16711622837) (lf 16711622837)) (lf 1558297154291458074) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 1135026963804553306) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 8707601871202370748430) (lf 1630403) (lf 1630403)) (lf 66528037642281) (lf 3252619)) (node (node (lf 89462576903014139050622984) (lf 9371756729744811786280) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535388921925) (lf 130851950936086) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107217) (lf 900827138058944536))) (node (node (node (lf 11544002701) (lf 819749701120606252) (lf 11544002701) (lf 11544002701)) (node (lf 450613) (lf 78074452492296) (lf 450613) (lf 450613)) (lf 51132995510293) (lf 3293455)) (node (node (lf 118208171548823) (lf 927843788759089210) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 8781289767206029213708) (lf 8389107771) (lf 8389107771)) (lf 8389369933) (lf 3227975)) (node (node (lf 34636696838159) (lf 1144008871808172048) (lf 34636696838159) (lf 34636696838159)) (node (lf 179226167328839) (lf 111060204470286) (lf 179226167328839) (lf 179226167328839)) (lf 130857723322570) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 6862999537914772619308) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629963) (lf 7231871364596804927524) (lf 130306960629963) (lf 130306960629963)) (lf 16980287669) (lf 810737553593761820))) (node (node (node (lf 13825851535) (lf 819750800632234030) (lf 13825851535) (lf 13825851535)) (node (lf 12685058197) (lf 8559964864919107715080) (lf 12685058197) (lf 12685058197)) (lf 14564384967) (lf 3391773)) (node (node (lf 101715094462613) (lf 963880282359513160) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 8707601870102859120652) (lf 16980091037) (lf 16980091037)) (lf 6376087631) (lf 3424597)) (node (node (lf 999903581552427150) (lf 7527028272577902870556) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 119310502125765) (lf 7231862348601457147924) (lf 119310502125765) (lf 119310502125765)) (lf 1135039063399416012) (lf 102265520603152)) (node (node (lf 130304007577765) (lf 9371900847131911159852) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104534087) (lf 127554355527716) (lf 52232104534087) (lf 52232104534087)) (lf 206716307046488) (lf 981891931620196380)))) (node (node (node (node (lf 1409392645) (lf 1080953531370700830) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221927) (lf 9371873829932193398836) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 130853024677926) (lf 131406606491847) (lf 131406606491847)) (lf 1720444884026638398)) (node (node (lf 10182836931263069331460) (lf 918841538447507508) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825639465) (lf 8781397851398063046664) (lf 3825639465) (lf 3825639465)) (lf 14564384969) (lf 3309863)) (node (node (lf 120407060603027) (lf 1135020366734786638) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 8781316789903305113614) (lf 17114325151) (lf 17114325151)) (lf 1827037) (lf 3342697)) (node (node (lf 95668787273890) (lf 9371873816738053865500) (lf 95668787273890) (lf 95668787273890)) (node (lf 1663051) (lf 90170020102166) (lf 1663051) (lf 1663051)) (lf 1144046262788374702) (lf 734173610880778264))) (node (node (node (lf 13423018121) (lf 927833893154439208) (lf 13423018121) (lf 13423018121)) (node (lf 3288702993) (lf 6124949611188743929864) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 129755928952906) (lf 7583965257) (lf 7583965257)) (lf 3350935)) (node (node (lf 1237015) (lf 927841589735833654) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 129751499767816) (lf 1531963) (lf 1531963)) (lf 122060556427466) (lf 3440961)) (node (node (lf 86322065875085) (lf 1117024659922944112) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459208065542299652) (lf 7453232281387094294542) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1621361843598065704) (lf 3473785)) (node (node (lf 128104447402149) (lf 9371783751342576058408) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 91269800181786) (lf 59928551710733) (lf 59928551710733)) (lf 132507191877809) (lf 954870333587488792))) (node (node (node (lf 112161730035853) (lf 918828892922937388) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 78074452492296) (lf 1482805) (lf 1482805)) (lf 14564368581) (lf 3457297)) (node (node (lf 118209782210711) (lf 981891933633462330) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 8707529812508821061644) (lf 4094009373) (lf 4094009373)) (lf 14832853197) (lf 3162443)) (node (node (lf 87421577519247) (lf 981886979388424208) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570228418) (lf 127552879132686) (lf 117661570228418) (lf 117661570228418)) (lf 62129722466349) (lf 3506559)) (node (node (lf 3959808045) (lf 9371756731943835041836) (lf 3959808045) (lf 3959808045)) (node (lf 130306155323533) (lf 8560172045895129923620) (lf 130306155323533) (lf 130306155323533)) (lf 16644735156) (lf 878304192388087836))) (node (node (node (lf 10035244958226898321416) (lf 900827139535339566) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825655847) (lf 8559982879317617229832) (lf 3825655847) (lf 3825655847)) (lf 122609976533143) (lf 3359007)) (node (node (lf 101715094446217) (lf 1117002669690388552) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341883) (lf 8560036924712169029644) (lf 8523341883) (lf 8523341883)) (lf 8523604055) (lf 3424599)) (node (node (lf 29140078370853) (lf 6862963500321660567580) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 8560036929110215540756) (lf 114912455614601) (lf 114912455614601)) (lf 1135039063399170220) (lf 112161125400592)) (node (node (lf 130303739076749) (lf 8043591159733843034158) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104501263) (lf 7453367402570055188518) (lf 52232104501263) (lf 52232104501263)) (lf 2040041) (lf 1135014318951071772)))) (node (node (node (node (lf 4630683653) (lf 878296496611885096) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 7822338323837052616762) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 8560199085085080240196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114587327)) (node (node (lf 99516071190675) (lf 963869287243235380) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639529) (lf 8560172030501967134728) (lf 8120639529) (lf 8120639529)) (lf 16711885013) (lf 3195179)) (node (node (lf 837756402579759250) (lf 1117009266760155220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564861) (lf 82472901722126) (lf 1564861) (lf 1564861)) (lf 1810641) (lf 3244399)) (node (node (lf 26940786663461) (lf 7527046293573482151976) (lf 26940786663461) (lf 26940786663461)) (node (lf 181425459019851) (lf 8781397859094644441110) (lf 181425459019851) (lf 181425459019851)) (lf 1974385) (lf 878296495538143256))) (node (node (node (lf 15944059559941) (lf 981877088682983464) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702701) (lf 8559919828922833928200) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 129757942218856) (lf 14027448521) (lf 14027448521)) (lf 3514795)) (node (node (lf 47832447049751) (lf 1135007172595253302) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222637210) (lf 8781695088973470040072) (lf 104466222637210) (lf 104466222637210)) (lf 122060489179290) (lf 3547567)) (node (node (lf 121506572230797) (lf 1144052854756982908) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284611965122) (lf 91268994875406) (lf 954875284611965122) (lf 954875284611965122)) (lf 136904835670185) (lf 3375485)) (node (node (lf 128105521160359) (lf 9371864816135868874792) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 108861986488346) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789224625) (lf 1134996726496591896))) (node (node (node (lf 43433863553039) (lf 954870334929666092) (lf 43433863553039) (lf 43433863553039)) (node (lf 3557072917) (lf 7305577260705321746440) (lf 3557072917) (lf 3557072917)) (lf 121510330671253) (lf 3293461)) (node (node (lf 963870386419859607) (lf 1135014320964337722) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107373) (lf 8707556834106585333772) (lf 12685107373) (lf 12685107373)) (lf 16980353237) (lf 3342667)) (node (node (lf 122606218076303) (lf 7379400274593406222360) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259987013) (lf 8781695092272004923406) (lf 57729259987013) (lf 57729259987013)) (lf 13429788193594314162220) (lf 89620666875920)) (node (node (lf 1417261) (lf 7600896322462261133356) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 111061680865316) (lf 130306960629901) (lf 130306960629901)) (lf 16711868599) (lf 918841536836894748))) (node (node (node (lf 10035389090457605734408) (lf 954858789453594670) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12416639143) (lf 7453223270889304653832) (lf 12416639143) (lf 12416639143)) (lf 1777753) (lf 3490079)) (node (node (lf 972878684850667668) (lf 1144024269602144328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228243487) (lf 107761535320076) (lf 4228243487) (lf 4228243487)) (lf 8523603999) (lf 3359067)) (node (node (lf 99517413531813) (lf 7527082315773431414812) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 8707745989688981749780) (lf 128107132035269) (lf 128107132035269)) (lf 62129856700463) (lf 116559171977232)) (node (node (lf 1062946280693858444) (lf 9371900848231422787630) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300615) (lf 8707755006783841157158) (lf 114912858300615) (lf 114912858300615)) (lf 16712016089) (lf 783715955963707422))))) (node (node (node (node (node (lf 1335443) (lf 918823944785068062) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 9371783757939645825076) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967695) (lf 130853024677926) (lf 131405666967695) (lf 131405666967695)) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 90169080578056) (lf 12282290327) (lf 12282290327)) (lf 5973385289) (lf 3260709)) (node (node (lf 50029859676187) (lf 1080976071694614604) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 8707773006888699510796) (lf 12819325087) (lf 12819325087)) (lf 14967038159) (lf 3440993)) (node (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 129752305074196) (lf 128107668906121) (lf 128107668906121)) (lf 132507192090831) (lf 131952334995472))) (node (node (node (lf 40134926016521) (lf 819747502097350696) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664227982) (lf 9371900864724097204300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 130855037943876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3227907)) (node (node (lf 117110136316053) (lf 1144013272338382900) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622839) (lf 8707754990291166740488) (lf 16711622839) (lf 16711622839)) (lf 9150562459341049888920) (lf 3457327)) (node (node (lf 1286173) (lf 1135024766928781398) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 7453223274187839537166) (lf 1515697) (lf 1515697)) (lf 15705063586) (lf 3457393)) (node (node (lf 31338833174537) (lf 8043564134837543878696) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173263995074) (lf 129752439291926) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 13577312605488242360368) (lf 837759151089598488))) (node (node (node (lf 9887797121270329483268) (lf 783720904101576748) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686377) (lf 7231763262812585050120) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360118984) (lf 8781713156148537688168) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3326221)) (node (node (lf 87421443301523) (lf 900827140340645946) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124085) (lf 6051171644292049518604) (lf 4094124085) (lf 4094124085)) (lf 6241869853) (lf 3342661)) (node (node (lf 990895282651824268) (lf 963862685005709328) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 47834058006599) (lf 108861181181966) (lf 47834058006599) (lf 47834058006599)) (lf 16040960235) (lf 3506557)) (node (node (lf 128104447385737) (lf 6862972516317008347180) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793849541) (lf 1261594) (lf 121509793849541) (lf 121509793849541)) (lf 16980582613) (lf 774708756574732316))) (node (node (node (lf 113811198828687) (lf 1135001675037114412) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622741) (lf 7231799291609604079624) (lf 12416622741) (lf 12416622741)) (lf 12617996333166656798742) (lf 3490073)) (node (node (lf 10330573028832560988168) (lf 927851485340483656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980091061) (lf 7453223273088327909388) (lf 16980091061) (lf 16980091061)) (lf 9298154428528259072156) (lf 3457359)) (node (node (lf 999886538786652302) (lf 7822320290746845429784) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259970569) (lf 84672327663636) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091565) (lf 95668450738192)) (node (node (lf 59926403915789) (lf 9371864818334892130348) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1343524) (lf 1695823) (lf 1695823)) (lf 16644751542) (lf 963859940924637212)))) (node (node (node (node (lf 1409359877) (lf 963859941058854942) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 8043699249423435006004) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491851) (lf 127554489745446) (lf 131406606491851) (lf 131406606491851)) (lf 139104060407996)) (node (node (lf 46732801155093) (lf 900818892459933748) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 91268592222216) (lf 3825655849) (lf 3825655849)) (lf 5973286937) (lf 3211559)) (node (node (lf 87421711769747) (lf 1144026466477916236) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325175) (lf 8781713105571002810380) (lf 17114325175) (lf 17114325175)) (lf 14966972575) (lf 3539297)) (node (node (lf 161631833538599) (lf 8043699236229295472668) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262138234951729288) (lf 84672461881366) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773485263) (lf 139648916504592))) (node (node (node (lf 9740205152083657170948) (lf 900827139132686376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3288719377) (lf 5460866824533992112136) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 8707908146763358076998) (lf 7583965263) (lf 7583965263)) (lf 3293443)) (node (node (lf 954862087250813074) (lf 900819991971561526) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416524441) (lf 8707773004689676255240) (lf 12416524441) (lf 12416524441)) (lf 12765570287955624935450) (lf 3350935)) (node (node (lf 10478164998020038606868) (lf 1135026965952036954) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 8781388847497343172622) (lf 1663171) (lf 1663171)) (lf 62129453998121) (lf 3408249)) (node (node (lf 97318121824421) (lf 9371765736944066543656) (lf 97318121824421) (lf 97318121824421)) (node (lf 51132458688581) (lf 90170288537626) (lf 51132458688581) (lf 51132458688581)) (lf 132507192107185) (lf 918823944382414872))) (node (node (node (lf 13691486349) (lf 837764099630121004) (lf 13691486349) (lf 13691486349)) (node (lf 483381) (lf 8559928836122088685576) (lf 483381) (lf 483381)) (lf 1531274456747122756) (lf 3375377)) (node (node (lf 118209782161559) (lf 954865386523361338) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 7231790286609372577804) (lf 4094074925) (lf 4094074925)) (lf 6241755165) (lf 3293511)) (node (node (lf 10551960982613777399830) (lf 981883680853491728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118211393167559) (lf 8560199055398266290190) (lf 118211393167559) (lf 118211393167559)) (lf 1941613) (lf 3408255)) (node (node (lf 8560118005452542083208) (lf 7527082324569524437036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793849485) (lf 8781397866791225835556) (lf 121509793849485) (lf 121509793849485)) (lf 16913465556) (lf 878300893853155356))) (node (node (node (lf 113261375897743) (lf 837765199141748782) (lf 113261375897743) (lf 113261375897743)) (node (lf 12148056213) (lf 82472499068936) (lf 12148056213) (lf 12148056213)) (lf 119311441649815) (lf 3440925)) (node (node (lf 119307280507029) (lf 963880284506996808) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 8781388846397831544844) (lf 1564735) (lf 1564735)) (lf 8523604059) (lf 3473749)) (node (node (lf 1351843) (lf 7600815248872875294748) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 90169885884436) (lf 128106595147973) (lf 128106595147973)) (lf 1135039063399415980) (lf 107214866432016)) (node (node (lf 130304007577741) (lf 9371909854331165917228) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 8781713118765142343716) (lf 61028197556295) (lf 61028197556295)) (lf 206716306915384) (lf 1080953531236483100)))) (node (node (node (node (lf 2483134469) (lf 1134996726899245086) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 9371927873127721943092) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 8781541999571487998020) (lf 122609439662223) (lf 122609439662223)) (lf 1720444884026638398)) (node (node (lf 10182981059645284720644) (lf 927840490224205876) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 91268592222216) (lf 3825639449) (lf 3825639449)) (lf 16711885015) (lf 3326247)) (node (node (lf 120409073885339) (lf 1144027565989544014) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371806279240076607646) (lf 6124994650483552600078) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1827033) (lf 3178861)) (node (node (lf 100066833784994) (lf 8043735265026314502172) (lf 100066833784994) (lf 100066833784994)) (node (lf 50033081294923) (lf 8560027923010472411158) (lf 50033081294923) (lf 50033081294923)) (lf 1080995317913600174) (lf 756694357796782104))) (node (node (node (lf 13423149193) (lf 954855490918711336) (lf 13423149193) (lf 13423149193)) (node (lf 3288670225) (lf 7231754255613330292744) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 130855440597066) (lf 5436416017) (lf 5436416017)) (lf 3416479)) (node (node (lf 30238650343447) (lf 963870386754863158) (lf 30238650343447) (lf 30238650343447)) (node (lf 499771) (lf 130851011411976) (lf 499771) (lf 499771)) (lf 122060556427418) (lf 3473729)) (node (node (lf 103914386186389) (lf 1135039058432458864) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459212463588810756) (lf 91268994875406) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 136905372803273) (lf 3506553)) (node (node (lf 97318121824393) (lf 7600977385056530694184) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 7453367395972985421850) (lf 59928820162629) (lf 59928820162629)) (lf 132507057856721) (lf 963859940656201752))) (node (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 3825639461) (lf 6051198663690790535176) (lf 3825639461) (lf 3825639461)) (lf 119311307415701) (lf 3490065)) (node (node (lf 819742003801809042) (lf 1080966176089964602) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107757) (lf 81373255860236) (lf 8389107757) (lf 8389107757)) (lf 16980353243) (lf 3195211)) (node (node (lf 105014032031895) (lf 981896874993221648) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 129751902421006) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 3539327)) (node (node (lf 19998818348) (lf 6863008545114027376684) (lf 19998818348) (lf 19998818348)) (node (lf 130306960629957) (lf 8707745998485074772004) (lf 130306960629957) (lf 130306960629957)) (lf 16913170612) (lf 900809546141335580))) (node (node (node (lf 10035389073414974177288) (lf 918829992434565166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228309031) (lf 6125057697579801018376) (lf 4228309031) (lf 4228309031)) (lf 14967038103) (lf 3408159)) (node (node (lf 119307280490633) (lf 1135017068199903304) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 8707610877302113878028) (lf 4228309039) (lf 4228309039)) (lf 6376054815) (lf 3473751)) (node (node (lf 1315075283132653572) (lf 7527046286976412385308) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128107668906183) (lf 8781397857995132813332) (lf 128107668906183) (lf 128107668906183)) (lf 1957999) (lf 112163272884240)) (node (node (lf 130304812884109) (lf 9371756733043346669614) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 8560172046994641551398) (lf 61028197523471) (lf 61028197523471)) (lf 2040025) (lf 1144021518205829148)))) (node (node (node (node (lf 4630814725) (lf 783718705078321192) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 9371864826031473524794) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 129755526299716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203706269886)) (node (node (lf 117108257235091) (lf 981883685752750132) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639513) (lf 8707745983091911983112) (lf 8120639513) (lf 8120639513)) (lf 14564368537) (lf 3244331)) (node (node (lf 981871590655615122) (lf 1135023665269669972) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 84671925010446) (lf 1564857) (lf 1564857)) (lf 1777873) (lf 3285391)) (node (node (lf 31338833174565) (lf 7895981175048344272936) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416455883) (lf 7305793441184017317910) (lf 120410416455883) (lf 120410416455883)) (lf 62129856946281) (lf 783715955561054232))) (node (node (node (lf 24740957921293) (lf 1080956280485314600) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 8707493781512778776584) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 130857453863016) (lf 16174948559) (lf 16174948559)) (lf 3547567)) (node (node (lf 1252030385236410391) (lf 1135014320695902262) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12752224443) (lf 127552476479496) (lf 12752224443) (lf 12752224443)) (lf 1810525) (lf 3178821)) (node (node (lf 103914386137229) (lf 1144052856904466556) (lf 103914386137229) (lf 103914386137229)) (node (lf 112163609419970) (lf 7453367389375915655182) (lf 112163609419970) (lf 112163609419970)) (lf 136355549880520) (lf 3391869)) (node (node (lf 128104447402121) (lf 8043708250025619996712) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 111061009776666) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1085498367919587536) (lf 1144003925751349272))) (node (node (node (lf 43433863667727) (lf 963864889196724268) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 81372987424776) (lf 33538661720085) (lf 33538661720085)) (lf 14832803989) (lf 3211543)) (node (node (lf 963870386419851410) (lf 1144016570873266234) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107357) (lf 84671790792716) (lf 12685107357) (lf 12685107357)) (lf 14832803997) (lf 3391821)) (node (node (lf 122608365592731) (lf 6346436649659320827928) (lf 122608365592731) (lf 122608365592731)) (node (lf 40136939708425) (lf 8781713106670514438158) (lf 40136939708425) (lf 40136939708425)) (lf 1639378441399271468) (lf 89620801110032)) (node (node (lf 4094009381) (lf 7822257251347178405932) (lf 4094009381) (lf 4094009381)) (node (lf 8707854109071898132676) (lf 8707773020082839044132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114521783) (lf 927831143905607708))) (node (node (node (lf 10134659219) (lf 963865988708352046) (lf 10134659219) (lf 10134659219)) (node (lf 12416639127) (lf 90169080578056) (lf 12416639127) (lf 12416639127)) (lf 5973401685) (lf 3522847)) (node (node (lf 972878684850667656) (lf 927853684363739212) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523341871) (lf 8707745985290935238668) (lf 8523341871) (lf 8523341871)) (lf 14967070935) (lf 3391835)) (node (node (lf 810742502202319010) (lf 7600869292068403839004) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912455598217) (lf 111060607123476) (lf 114912455598217) (lf 114912455598217)) (lf 69826438094895) (lf 116561319460880)) (node (node (lf 1062952877965025420) (lf 9371765743541136310324) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967755) (lf 8781541983078813581350) (lf 131405666967755) (lf 131405666967755)) (lf 2072701) (lf 810737553727979550))))) (node (node (node (node (node (lf 1597587) (lf 918841536971112478) (lf 1597587) (lf 1597587)) (node (lf 3154436111) (lf 7600959377255090946100) (lf 3154436111) (lf 3154436111)) (node (lf 122609439695047) (lf 1359910) (lf 122609439695047) (lf 122609439695047)) (lf 16980484317)) (node (node (lf 15944596496389) (lf 1135014320159031342) (lf 15944596496389) (lf 15944596496389)) (node (lf 855785096552431766) (lf 7231871349203642138632) (lf 855785096552431766) (lf 855785096552431766)) (lf 8120901717) (lf 3309861)) (node (node (lf 50031738724379) (lf 1117004868713644108) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (lf 17114587351) (lf 3473761)) (node (node (lf 30239724216359) (lf 7822320292945868685340) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 130851816718356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735759) (lf 136350381572112))) (node (node (node (lf 40134926082057) (lf 878301994170105896) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 8043735292514105196622) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8560199086184591867974) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 117110136348821) (lf 1144021519816441908) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 8781541966586139164680) (lf 12416622761) (lf 12416622761)) (lf 1794139) (lf 3309875)) (node (node (lf 15944730714125) (lf 1080983768276009050) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222612656) (lf 90169483231246) (lf 104466222612656) (lf 104466222612656)) (lf 1908841) (lf 3482023)) (node (node (lf 57727112241161) (lf 9371729708147047514152) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212802) (lf 130851950936086) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13577312604388730732592) (lf 878304192119652376))) (node (node (node (lf 9887797121271134789636) (lf 810742501865848876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1080961229026328744) (lf 7305550239107557474312) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1744981) (lf 3211535)) (node (node (lf 100615582834835) (lf 918836589504331834) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 6124958620587021942796) (lf 4094124077) (lf 4094124077)) (lf 6241820749) (lf 3162439)) (node (node (lf 1302559) (lf 981877083783626768) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 8560181040999756775438) (lf 179225630408775) (lf 179225630408775)) (lf 15906726091) (lf 3539325)) (node (node (lf 6789194545579406164104) (lf 7527055302971760164908) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 129752707727386) (lf 130305886871749) (lf 130305886871749)) (lf 16980582581) (lf 878296495806578716))) (node (node (node (lf 11678236815) (lf 1144008874291871788) (lf 11678236815) (lf 11678236815)) (node (lf 103915996881045) (lf 7305586267904576503816) (lf 103915996881045) (lf 103915996881045)) (lf 1540282755513507862) (lf 3277083)) (node (node (lf 10330573028832560971784) (lf 954873083104755784) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12684992669) (lf 90169349013516) (lf 12684992669) (lf 12684992669)) (lf 1826911) (lf 3375445)) (node (node (lf 999903581552459926) (lf 7896107267041817853976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485877768) (lf 84672327663636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507057627309) (lf 98966985670672)) (node (node (lf 90673421238059478307602444) (lf 8043708252224643252268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139655) (lf 8707908128071660404772) (lf 44535523139655) (lf 44535523139655)) (lf 17047404726) (lf 963877533110681628)))) (node (node (node (node (lf 2483101701) (lf 981874339568369694) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122137102) (lf 9371864822732938641460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439694991) (lf 8781713119864653971494) (lf 122609439694991) (lf 122609439694991)) (lf 2089087)) (node (node (lf 46731190509573) (lf 900827139937992756) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655833) (lf 8560036922513145774088) (lf 3825655833) (lf 3825655833)) (lf 8120901657) (lf 3227943)) (node (node (lf 102815008792731) (lf 981897981551394894) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 129751768203276) (lf 12819226783) (lf 12819226783)) (lf 17114587295) (lf 3211625)) (node (node (lf 100617059377319) (lf 9371864809538799108124) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 84672461881366) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773255855) (lf 139651063988240))) (node (node (node (lf 110512261243017) (lf 918826693899681832) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703087) (lf 5682227753418909384712) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 8781695123058330501190) (lf 5436448841) (lf 5436448841)) (lf 3318163)) (node (node (lf 954862087519248530) (lf 900827140072210486) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622825) (lf 8781559980984648679432) (lf 16711622825) (lf 16711622825)) (lf 121510733373595) (lf 3375425)) (node (node (lf 10478164998020038606860) (lf 1144034163059310682) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 7231871352502177021966) (lf 1613893) (lf 1613893)) (lf 66527500509225) (lf 3424633)) (node (node (lf 101716168335525) (lf 7527109343968265453608) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 90170288537626) (lf 59928551710789) (lf 59928551710789)) (lf 132507192074449) (lf 927831143637172248))) (node (node (node (lf 13691617421) (lf 900814494413422636) (lf 13691617421) (lf 13691617421)) (node (lf 483383) (lf 8707502788712033533960) (lf 483383) (lf 483383)) (lf 1531274456747122708) (lf 3408145)) (node (node (lf 100615985488019) (lf 963872585778118714) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074909) (lf 7453151215494289850380) (lf 4094074909) (lf 4094074909)) (lf 8389369885) (lf 3342663)) (node (node (lf 10551960982613777399822) (lf 918836583665713168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 113263121064130) (lf 8707773007988211138574) (lf 113263121064130) (lf 113263121064130)) (lf 68727060930637) (lf 3441023)) (node (node (lf 8560118009301034123400) (lf 7600869300864496861228) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130305886871693) (lf 91270471270436) (lf 130305886871693) (lf 130305886871693)) (lf 16913465524) (lf 819744752848519196))) (node (node (node (lf 113261375897743) (lf 878304193596047406) (lf 113261375897743) (lf 113261375897743)) (node (lf 846777897163456660) (lf 7305604282303086018568) (lf 846777897163456660) (lf 846777897163456660)) (lf 14564384919) (lf 3473693)) (node (node (lf 101715094462601) (lf 981894680869027912) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341815) (lf 90169349013516) (lf 4228341815) (lf 4228341815)) (lf 6376087583) (lf 3359063)) (node (node (lf 1368227) (lf 8043537106642709839900) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 8560027921910960783380) (lf 110514274869385) (lf 110514274869385)) (lf 1080994218401956012) (lf 109962102112272)) (node (node (lf 103915460010125) (lf 9371927868729675431980) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 129753378816036) (lf 43435743043599) (lf 43435743043599)) (lf 1693419987324829752) (lf 1116982328255512604)))) (node (node (node (node (lf 4630618117) (lf 1144003926154002462) (lf 4630618117) (lf 4630618117)) (node (lf 105015105872015) (lf 9371783759039157452854) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 108864805060676) (lf 131405532684431) (lf 131405532684431)) (lf 17114718431)) (node (node (lf 10182981059645553156100) (lf 954862087988478004) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 7453367386077380771848) (lf 8120639541) (lf 8120639541)) (lf 14564384921) (lf 3424553)) (node (node (lf 120407194820755) (lf 981901277938794580) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 82472901722126) (lf 516145) (lf 516145)) (lf 1827025) (lf 3244397)) (node (node (lf 100067236438178) (lf 9371927859933582409756) (lf 100067236438178) (lf 100067236438178)) (node (lf 181424653697099) (lf 91269531746326) (lf 181424653697099) (lf 181424653697099)) (lf 1144046262788145326) (lf 878294296514854936))) (node (node (node (lf 109962438312073) (lf 954870334661230632) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703081) (lf 7305541231908302716936) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1654858) (lf 7583965201) (lf 7583965201)) (lf 3449251)) (node (node (lf 47830836387863) (lf 981884785264377910) (lf 47830836387863) (lf 47830836387863)) (node (lf 516155) (lf 1114120) (lf 516155) (lf 516155)) (lf 999920078253801626) (lf 3506497)) (node (node (lf 121506572230805) (lf 1144046257687216240) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459212463857246212) (lf 8560036925811680657422) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 136905372803241) (lf 3187075)) (node (node (lf 128104984289447) (lf 7822338313941447966760) (lf 128104984289447) (lf 128104984289447)) (node (lf 59929625468997) (lf 107762474844186) (lf 59929625468997) (lf 59929625468997)) (lf 132507057856689) (lf 981874339165716504))) (node (node (node (lf 25840603766799) (lf 927836092177694764) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074917) (lf 6124985639985762959368) (lf 4094074917) (lf 4094074917)) (lf 14564368533) (lf 3522833)) (node (node (lf 963857191877664914) (lf 1116994973108994106) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107741) (lf 82472767504396) (lf 8389107741) (lf 8389107741)) (lf 14832853149) (lf 3244363)) (node (node (lf 122606218076311) (lf 1144026463994478608) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535120453701) (lf 130851414065166) (lf 44535120453701) (lf 44535120453701)) (lf 1639378441600868428) (lf 89620398407696)) (node (node (lf 19998916652) (lf 7600878308063751618604) (lf 19998916652) (lf 19998916652)) (node (lf 121509793800333) (lf 8560181053094384680996) (lf 121509793800333) (lf 121509793800333)) (lf 17114800343) (lf 900827138327379996))) (node (node (node (lf 10035389090457605750796) (lf 918841538044854318) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3691307031) (lf 7231862342004387381256) (lf 3691307031) (lf 3691307031)) (lf 14430036119) (lf 3440927)) (node (node (lf 828746454143238280) (lf 1135017070347386952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 8781397853597086302220) (lf 4228309023) (lf 4228309023)) (lf 8523604047) (lf 3490135)) (node (node (lf 1315079681179164676) (lf 9371720694350722990108) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 119310502125705) (lf 7453367392674450538516) (lf 119310502125705) (lf 119310502125705)) (lf 69826572574799) (lf 113260637044752)) (node (node (lf 846773498580074636) (lf 9371765740242601426990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929465358) (lf 8781532975879558823974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2039993) (lf 756694358199435294)))) (node (node (node (node (lf 1122313) (lf 878297596123529256) (lf 1122313) (lf 1122313)) (node (lf 855780697969049742) (lf 7822347331036307374138) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781587041621250719886) (lf 130855037943876) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3162371)) (node (node (lf 99516339626131) (lf 1080962877555081268) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 8781532959386884407304) (lf 12416639157) (lf 12416639157)) (lf 16711885001) (lf 3309867)) (node (node (lf 981886983952629915) (lf 1080981569252753494) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 84671925010446) (lf 1564849) (lf 1564849)) (lf 122060556402896) (lf 3342703)) (node (node (lf 22542605918217) (lf 8043555127638289121320) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 108861718052886) (lf 129207314800843) (lf 129207314800843)) (lf 13577312605488510992464) (lf 878297595049787416))) (node (node (node (lf 42333143965709) (lf 1116985077504344104) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 5534662808028219293704) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1900648) (lf 14027432137) (lf 14027432137)) (lf 3178761)) (node (node (lf 1252047977422454807) (lf 1144014371850010678) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12617998490) (lf 8781713103371979554824) (lf 12617998490) (lf 12617998490)) (lf 6241869909) (lf 3195205)) (node (node (lf 121506572181645) (lf 756690501989793808) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561655931074) (lf 8560172033800502018062) (lf 116561655931074) (lf 116561655931074)) (lf 136355549880488) (lf 3416479)) (node (node (lf 128104984289445) (lf 9371873823335123632168) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082885) (lf 111061009776666) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919390896) (lf 734173611149213724))) (node (node (node (lf 1216014782356914191) (lf 981879287706239020) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11363464596172608667668) (lf 8559955857719852957704) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14295802005) (lf 3277079)) (node (node (lf 1253401) (lf 1144021520219095098) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 6125057699778824273932) (lf 16980091067) (lf 16980091067)) (lf 16980353229) (lf 3457357)) (node (node (lf 105014031999119) (lf 7895963151853741735960) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964745) (lf 129751902421006) (lf 48933166964745) (lf 48933166964745)) (lf 139104396091627) (lf 92369915805712)) (node (node (lf 3020201997) (lf 7896044227642150830124) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 111061680865316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17047683286) (lf 927848736091652124))) (node (node (node (lf 10403094675) (lf 981880387217866798) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8560027915313891016712) (lf 105015642742935) (lf 105015642742935)) (lf 5973401673) (lf 3178789)) (node (node (lf 972878684850651272) (lf 954875284275494988) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523341855) (lf 8707754992490189996044) (lf 8523341855) (lf 8523341855)) (lf 14967070927) (lf 3318163)) (node (node (lf 94569275629730) (lf 8043591149838238384156) (lf 94569275629730) (lf 94569275629730)) (node (lf 119310502109321) (lf 8560199058696801173524) (lf 119310502109321) (lf 119310502109321)) (lf 1648379043718479918) (lf 117658683621392)) (node (node (lf 1062952877763625100) (lf 7527109350565335220276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858300559) (lf 108862791794726) (lf 114912858300559) (lf 114912858300559)) (lf 208915598770268) (lf 819744752982736926))))) (node (node (node (node (node (lf 13020446866) (lf 927831144039825438) (lf 13020446866) (lf 13020446866)) (node (lf 7449468967) (lf 7896107282434980642868) (lf 7449468967) (lf 7449468967)) (node (lf 131405532717255) (lf 8707908129171172032550) (lf 131405532717255) (lf 131405532717255)) (lf 16980484285)) (node (node (lf 29139004497941) (lf 1144009973803499566) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 7305658325498614562824) (lf 1515577) (lf 1515577)) (lf 5973385241) (lf 3326245)) (node (node (lf 50031738740763) (lf 1135019267223158860) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 1146892) (lf 12819292335) (lf 12819292335)) (lf 14967038111) (lf 3490145)) (node (node (lf 161631296618535) (lf 7600977378459460927516) (lf 161631296618535) (lf 161631296618535)) (node (lf 7969930299079227113608) (lf 1212436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203907735727) (lf 138549404860432))) (node (node (node (lf 9740205143287027277828) (lf 837761900606865448) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3288719405) (lf 9371900865823608832078) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 127556637229126) (lf 5436465229) (lf 5436465229)) (lf 3260675)) (node (node (lf 810733705035423890) (lf 837769597188259894) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416622745) (lf 111059801817096) (lf 12416622745) (lf 12416622745)) (lf 1558297154291458122) (lf 3391797)) (node (node (lf 10478020865789331144716) (lf 1117012565295038554) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 8560027918612425900046) (lf 1614019) (lf 1614019)) (lf 66528037642313) (lf 3506545)) (node (node (lf 57727112224777) (lf 7896017203845363302440) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1228822) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 900809545872900120))) (node (node (node (lf 112711552966797) (lf 878300894926897196) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873589) (lf 7453124191697502322696) (lf 3959873589) (lf 3959873589)) (lf 48933972254741) (lf 3244303)) (node (node (lf 100615985504407) (lf 918841538850160698) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 8707502790911056789516) (lf 4094124061) (lf 4094124061)) (lf 6241820701) (lf 3211591)) (node (node (lf 17044242358287) (lf 837764092583575568) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167279687) (lf 8781541969884674048014) (lf 179226167279687) (lf 179226167279687)) (lf 16040943819) (lf 3359103)) (node (node (lf 8560118009301034123428) (lf 9371729710346070769708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 130852219371546) (lf 112713566560397) (lf 112713566560397)) (lf 16711852213) (lf 783715955829489692))) (node (node (node (lf 13825720463) (lf 810743601377476654) (lf 13825720463) (lf 13825720463)) (node (lf 12685058213) (lf 82472499068936) (lf 12685058213) (lf 12685058213)) (lf 12617996333166656798742) (lf 3375389)) (node (node (lf 84122774184073) (lf 954873085252239432) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 8560027917512914272268) (lf 16980091053) (lf 16980091053)) (lf 6376087639) (lf 3391829)) (node (node (lf 999903581552459918) (lf 6346436651858344083484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614661) (lf 6125057704176870785044) (lf 114912455614661) (lf 114912455614661)) (lf 139104127393965) (lf 100066497314832)) (node (node (lf 97318390243469) (lf 9371873825534146887724) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 8781695104366632828964) (lf 44535523106831) (lf 44535523106831)) (lf 2039929) (lf 981874339434151964)))) (node (node (node (node (lf 4630585349) (lf 981891931754414110) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 8043708256622689763380) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 129753513033766) (lf 131405532717199) (lf 131405532717199)) (lf 210015244501054)) (node (node (lf 46732801187861) (lf 918833290969448500) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 8707610875103090622472) (lf 8120639543) (lf 8120639543)) (lf 14564384981) (lf 3260711)) (node (node (lf 120407194837147) (lf 1080977171206242382) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 81373390077966) (lf 17114325167) (lf 17114325167)) (lf 1585318752055656528) (lf 3309929)) (node (node (lf 819750800968704162) (lf 8043708243428550230044) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 8560262142083443753096) (lf 6125057705276382412822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144046262788374734) (lf 734172511369134104))) (node (node (node (lf 11275534473) (lf 918841537642201128) (lf 11275534473) (lf 11275534473)) (node (lf 3288703017) (lf 6051162634893771505672) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 127556905664586) (lf 5436448785) (lf 5436448785)) (lf 3326211)) (node (node (lf 954862087519273109) (lf 918841538581725238) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622809) (lf 127552476479496) (lf 16711622809) (lf 16711622809)) (lf 122610245001371) (lf 3408193)) (node (node (lf 10478164998020038557708) (lf 1144034165206794330) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 46734412161093) (lf 7305658328797149446158) (lf 46734412161093) (lf 46734412161093)) (lf 1621357445551554600) (lf 3449251)) (node (node (lf 92919941079177) (lf 7600896320263237877800) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 8781397861293667696666) (lf 42336231399437) (lf 42336231399437)) (lf 132507192074417) (lf 954852741401444376))) (node (node (node (lf 112161730035853) (lf 900827139401121836) (lf 112161730035853) (lf 112161730035853)) (node (lf 168229171806260) (lf 8781289765007005958152) (lf 168229171806260) (lf 168229171806260)) (lf 12544200349672429617172) (lf 3440913)) (node (node (lf 118208171532435) (lf 981886984287633466) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 81373255860236) (lf 8389107765) (lf 8389107765)) (lf 14832853205) (lf 3457353)) (node (node (lf 10551960982613777367054) (lf 927843783054671888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117661167575234) (lf 8781559984283183562766) (lf 117661167575234) (lf 117661167575234)) (lf 68727060930605) (lf 3473791)) (node (node (lf 8560118009301034107016) (lf 8043591158634331406380) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724033677) (lf 7453367401470543560740) (lf 114912724033677) (lf 114912724033677)) (lf 138555109834932) (lf 837759151358033948))) (node (node (node (lf 9346855575561) (lf 900815593925050414) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 84671522357256) (lf 1499191) (lf 1499191)) (lf 14967038151) (lf 3490077)) (node (node (lf 119307280507017) (lf 1080973872671359048) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341791) (lf 7453232280287582666764) (lf 4228341791) (lf 4228341791)) (lf 6376054863) (lf 3408215)) (node (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 91269397528596) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930401964) (lf 109964249595920)) (node (node (lf 130304812884133) (lf 7379508373079091216430) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 130852890460196) (lf 61028197556239) (lf 61028197556239)) (lf 1693419987324829752) (lf 1134996726765027356)))) (node (node (node (node (lf 2483200005) (lf 774711505823563816) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746023) (lf 7600977394952135344186) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491791) (lf 111063828348996) (lf 131406606491791) (lf 131406606491791)) (lf 17114718399)) (node (node (lf 86321931657363) (lf 954870335466537012) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825541145) (lf 107761266884616) (lf 3825541145) (lf 3825541145)) (lf 14564368585) (lf 3162411)) (node (node (lf 120409073901723) (lf 1080980469741125716) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441185969646010416) (lf 8781325797102559870990) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1810649) (lf 3342701)) (node (node (lf 1384489) (lf 6862963506918730334248) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 8560036930209727168534) (lf 181425459003467) (lf 181425459003467)) (lf 1144045712696787118) (lf 774708756306296856))) (node (node (node (lf 1155085) (lf 963862690173468712) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 76974940848136) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 8781695125257353756746) (lf 14027448525) (lf 14027448525)) (lf 3482023)) (node (node (lf 47832447000599) (lf 1080963977066709046) (lf 47832447000599) (lf 47832447000599)) (node (lf 483355) (lf 8707908112678497615880) (lf 483355) (lf 483355)) (lf 120960977551514) (lf 3522881)) (node (node (lf 103914386186381) (lf 1135043456478969976) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747322053) (lf 8781397854696597929998) (lf 117111747322053) (lf 117111747322053)) (lf 132506789159081) (lf 3219847)) (node (node (lf 101716168335497) (lf 8043699242826365239336) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 8560181047596826542106) (lf 59928551661581) (lf 59928551661581)) (lf 132507057660081) (lf 1080953530968047640))) (node (node (node (lf 43432789811215) (lf 954857689941966892) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074901) (lf 7231790284410349322248) (lf 4094074901) (lf 4094074901)) (lf 14832804037) (lf 3277077)) (node (node (lf 963870386017198226) (lf 1135009371618508858) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685107381) (lf 7453178237092054122508) (lf 12685107381) (lf 12685107381)) (lf 14832804045) (lf 3293515)) (node (node (lf 105014032031887) (lf 981897974504865808) (lf 105014032031887) (lf 105014032031887)) (node (lf 48933166964805) (lf 1163278) (lf 48933166964805) (lf 48933166964805)) (lf 1639371844329504812) (lf 107212584452112)) (node (node (lf 19998916654) (lf 9371765739143089799212) (lf 19998916654) (lf 19998916654)) (node (lf 130305886822541) (lf 8707755005684329529380) (lf 130305886822541) (lf 130305886822541)) (lf 17114800311) (lf 918823944650850332))) (node (node (node (lf 10035389090457605750792) (lf 927837191689322542) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107859607) (lf 7305649318299359805448) (lf 101717107859607) (lf 101717107859607)) (lf 999917878962077846) (lf 3473695)) (node (node (lf 972861642219094152) (lf 1144024267454660680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341879) (lf 7453367388276404027404) (lf 8523341879) (lf 8523341879)) (lf 6375989279) (lf 3539287)) (node (node (lf 1315079681447600132) (lf 9371729701549977747484) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128106595147913) (lf 107762072190996) (lf 128106595147913) (lf 128106595147913)) (lf 69826572574767) (lf 113262784528400)) (node (node (lf 1062952877965025444) (lf 8043618181331607306286) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100949364644900102929432590) (lf 8560181054193896308774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712016089) (lf 774708756708950046)))) (node (node (node (node (lf 22541666230281) (lf 810740302842593320) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176731410598) (lf 8043735281518988918842) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297806) (lf 1605700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3195139)) (node (node (lf 99516339658901) (lf 1135006073083625524) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639145) (lf 108860778528776) (lf 12416639145) (lf 12416639145)) (lf 14564270233) (lf 3326251)) (node (node (lf 981886983818403986) (lf 1117010366271782998) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548473) (lf 6125057700878335901710) (lf 1548473) (lf 1548473)) (lf 1925315) (lf 3375473)) (node (node (lf 57727112241189) (lf 9371720700947792756776) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300482) (lf 111060741341206) (lf 981897982156300482) (lf 981897982156300482)) (lf 13577312605488510992432) (lf 810737553325326360))) (node (node (node (lf 42334217707533) (lf 1134999476013858856) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 6051171642093026263048) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1933420) (lf 16174948557) (lf 16174948557)) (lf 3211529)) (node (node (lf 1252047979033067543) (lf 1144021519950659638) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12752216218) (lf 129751499767816) (lf 12752216218) (lf 12752216218)) (lf 6241869901) (lf 3227973)) (node (node (lf 990895282651873428) (lf 810733698323546128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 116561924366530) (lf 8707745986390446866446) (lf 116561924366530) (lf 116561924366530)) (lf 131957033337000) (lf 3441021)) (node (node (lf 101716168319113) (lf 8043735271623384268840) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 127553684439066) (lf 130306155323595) (lf 130306155323595)) (lf 1085498367650955440) (lf 756694358065217564))) (node (node (node (lf 1216014783430656015) (lf 1080958479508570156) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101716973625493) (lf 6051207670890045292552) (lf 101716973625493) (lf 101716973625493)) (lf 990910679573102740) (lf 3408153)) (node (node (lf 13745439023113) (lf 918844286085726280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 7231862344203410636812) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3490125)) (node (node (lf 122606218043535) (lf 9371702677753190219800) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 130851414065166) (lf 57729259986953) (lf 57729259986953)) (lf 139104127639757) (lf 107213658325008)) (node (node (lf 7315234853) (lf 8043618180232095678508) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 127554355527716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17047683254) (lf 954852741669879836))) (node (node (node (lf 10403111059) (lf 1080959579020197934) (lf 10403111059) (lf 10403111059)) (node (lf 12819292327) (lf 8707601867903835865096) (lf 12819292327) (lf 12819292327)) (lf 8120901719) (lf 3195173)) (node (node (lf 1269787) (lf 981896879892283468) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 111060070252556) (lf 12819325111) (lf 12819325111)) (lf 17114587355) (lf 3375457)) (node (node (lf 98967322140834) (lf 7527109337371195686940) (lf 98967322140834) (lf 98967322140834)) (node (lf 128106595131529) (lf 8707773011286746021908) (lf 128106595131529) (lf 128106595131529)) (lf 1648386740299874350) (lf 117660831105040)) (node (node (lf 1433647) (lf 7600896326860307644468) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8707773021182350671910) (lf 131405666967751) (lf 131405666967751)) (lf 208915598639164) (lf 837759151492251678))))))
set_option maxRecDepth 524288 in
private def p25409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1a394c16b0a451c9603e8131023d1c6e1d883948e2b168439187008e1b117419f46a9859a1aa2385c4c313551c2614f8cb28dfb121c68c43bb898a0eea37ac2a5193d1aae38486f48cf31c2433c462f8d5618ba321c6ab0c85196637e86588dc71c9437146dd8e4a1b72351c7250d451bc639786f08dd31cbc37446fb8e7a1bea36dc73d0db51be63a486f88ccb1c6c33246578e36195a382c7290e291c0e39b870c8c7f1cdc31f450f8e16143a380c7050a1d1ad6381850e8d671c0428743178d6a0c5a30ec6b3062d000630e80008c5f18bc000461f8c3e000268fc4311a5d332e16c8cca99f3130c68f4cc7864e331a19dc32706750e8619583a086730c9c19c434f86520d3a1a6c32906990e9619583a4832305b40c8439f86560e7a1d1c32b0745064e0b68192831f05b40c7417d82d605f20bdc16b02f506060b58180996b0c9c67c409d89aa0272023c2e5008d1a5639786948d6f0c5c2878cb50d6d1ab635683168d730c5c35c86b69a8705440334423882a0d4220ec07f02a20482111c4230a2a1072110c221063a088a6a0c32b0a45189e31380008d8b1b141a24d3f80360cca324c6fd0c911bce37187250de534f60d281889a77315434c46c98e321b2236ac6d503151c6639487189a73062c315c0010c561a42628cc510e3134de1a486c780021b1c39b861e9a6b1a4c0c54d3383b23182698c35906610e5e1cb81d498cf051c03086478002319c3234d2f846a14ac2d24d2d8a2e0e2e170814287130e2428d838a9a570ba43054d29887a134428e467b845a1682300c2d50c0113b626084ed0592041c177867b0c010f7e288851507bd349e24885031a4b10e428e4d238a86165a690c5330a6a00ca1ddc32f085a0eea68fc2c7020a04aa240c481016a038268ec2d1007604ba68dc49501f133d667a83329a33022426386689a2f1c9c329c7090ca5345611b843500e934462668d031a22180a2f7c29b091a038439985ee9a27133416a8603025634463a1866f8e1219ba33dc745029a18ee31d867a8d1f1a3c2d249419a22250402089489a2300f401f89748cc31cbc3304d0f80fa001a358c6b1062d343607280791a171984397864e9357040c27689ab0259342614d85eb01ca1cce39986638e12198a683c22d0b49341606580fa9a070b5409746518a1e01d438286378c6e194238fc71f0ce31d24338433f864e0cfa334c0e50cd204ba680c1af02fd33fe073807b01ad33f629d81c682ff05ac0bf4cfb814a172a67cc37f0675339667281748cab18ec32a472d862e1ac431ac6350e5a17aa67bc33119eb33940b94cf3814a09b2334c6690e7a197a391c6370e451b3e39887250d9d33c603f80068d8b0ccc35d86c499df08dc21a85a499db0b3c3014ceb8e561cee39e873a99d3006c19a86c30d0e05da673c69f0311339634286c18dfa1b02671cc890e55338606f8cdf800200ac31e861c8e6b00a4344863d8e6a18f266ec5090a39336e18b85ed19621ac21a8c32906a133664d5812e8e0f143c383844e8d4f143c353860e8dff143c30986a7994a1bfa04ec2e1013a044409f463389aa32da12ec6330d4e0972669c30719a5335e1878cd5860e1792669c23b031a0872668cca719151d1e3a387490e71333e16d8ccd85fe0c92659c30719653126191831b1891332e11c81fa996f13f428e439b864e10e427e8cc7196e14741cd8497067d332622085c0998f133c268833e998b0b6415d4cc380fa029a357c6af062d33062cd857c996f10e465b851c997f11bc1c64cbd85ae0aea65dc3270679329e6538316997305ac0b681c4832b05b40ca4cb786d2106a65ac63b0e1532ce0c68284996318d439649ab8a1e19a439e8700934326ac17d89a08d431cf43504caf89fa12d2656c5470a45011e26f804702811c1e38086e78e7a1b9a31cc6390e0e143a655c51308351b7e38486de99530c5c3098ca78d5a32963a487468cb71cdc32d4ca385fe0c142ef4ca1847e0b7c0bc81f48d5304bc12e866b0e5e1aa264fc2df047e0c9264ec329000d326e1938006993305ac12f81ad02fd325e05380ad093603ea64ac3a7072931861ca8c6103a9324e0308c8f0d91324634586d2991f1ca43234c8d89e2184a310c3450d8e18843698394991713d43094c898e7a19a2643c5a30d1f0c5c39187250d6518a613a86288cbb143c37c87490dfd18a605d865d0c521a3c0c446ed8e921bb2370c7490dc1321634b87138e6a1c4a1cbcc61072d320e1028c8198ca1a640e94c7f84d6060263ec71b0cb91b5636a83448d971bf4365439998d20e6263dcc7503ad188e311800098f308140eb4c77830e05d434fc67d0d1118c6318869e98eb1a74316c0010c5718b43154c7398c2075a349c693069218c436646458e6e191236ac6cb0dfa1a4234dc7290da9189634d81730c4a1a02343c6310d0d31c619583c7067d31be0bb8c6d8cfa1a5a62dc00118b605da635c359068902560928011012919f639a867c8c831cd43204c6980021b54633c7290c453196345818698c7006c0b946d18da20cc2630c69d0daf1bf436b46d18da21aee39a86ba98bf05d462ec00118b719f439a861c98b30eb419a4c578d3a075a62ac7370d8d314e394869a98a3062c312868c989f081c625818b189b1a64345c7370d15312e10381d6989305b410e4c47831a071a622c34b0709) (q (ReplayFast.packedGroup 6 0x2d2e16182890c39168e2bc85a2968b2d145ac83eb16953b7e191832104d9039604480e5089e197e373865e8d1f063410f45fd846e10d434744c1898217f276ec2370b411c5611b84350e293b6e2a283cd0745383e70780789db313042554e9b838605f2634cc6907290a5e14b8e9a9daf17c429d4ed58be214f266dc29b091a336a769c29b091a17b2395c72b0bd93a6e00f82331d360392741c48d1d053b4635a8ecf8de2119204dc09b01f13b361e38dfd07460d2c1cd833a9d971b341a2417383ba05ca737ceb71cdd3b2627d84769d8f0a9c0518ec5893603f2761c2090af93b06068850702c93afe22884570a393af61e283a29d770d44694834c9d730a0c72b4eb7869e10e41a84c6f98de075275ac2df04d93ace173823903e93ac61d18437074919fe381867e9d5f10ec2df4ead86da0d3a755c44501593aa60fc88509d4f172c15485d28d070f1c1cf409583ba02540bb86570d053a9671884fd07453a8e078802e9d430dac29f4e9f8812019a34fc69f02e53a762f885cc9d3719843584e9989f20bf40a64e9785aa17fa74ac5f10a813a4e31f861e9d230a840c94e8f854a0a740c94e8d83e20602745c1191d1313540a141fd86ee0d320fcc1f9064207f269bc3ed1a6d010e1d7804298d70fcc6354e87846e10d42d14d0b853612340718d0b00ed3a1602a82f9029d3a0e14d85ea9d0314340b44e7f892e123c1a741e983de07a41924e7d83ce07b41924e7b8a8a1ca2732c21500ca0c240ca434b88120e8219ec3290696399419d84d7067939e61a885db0b2939de6648db10b8139d672c80329ce7151c20783a084fb09f40ca4e7183260c1c14e8dba9cdf0e3c1a74e6d862214340b34e6b89a6182a734c49d09320cf2733c58f0b2e08f42e04e659a4e140c19e848f0a3934a627d8d289cc70ebc1984e6189be050a72fc4db028539760c082a502f9396e0df817e9cb311042df4e578432065272ac17d05be05fa729c47501ad3946284861a8057037c0154e4f85ce0c92694c4911a5139361ee856c9c970f0c1b4851c9c930c24068850702d1391e285850d0b2d391611f82d90649390e63f845e9c830aec08c4e3f8876162411e85be9c7b141c0b14e3b8a06147267ac01b19e938e613a8dd89c6f013402582e5027d38d606380f8825300f40944e3382d6001a718c3c51b9938be17385670c1538b625082af01f938ae248849f01ad38a625080f89c4f0f5c19d4e258b4e3884711c30f0b1d38862d385929a8b02b405482a701f50afe2d3856c8183191432d80611a8a03020dcc1b904f2064a15ec2bd06320afa70fc3a707c60e82672c01b19ca0cca70ec52f1aca155a70dc1af0325386614181929c2f11d41a84e15907e20ec2a788168d4f13e417e86a69c2731f405d4e11825a3454707c6370cd9383614d848d1c1717b42d187230e6138260cb81869c0f117465d4e05801a3172701c01b0661380665886b49bff04c403e80ac8c93075c32480609bfb0f1c1d04d0d804234326fdc3ed0c4137e600c8d719ae20cca6fbc475069d37d60d7803498e731cc1ca4df38c6e19da6f8c19f030d37be0d7817c9bdb0cc435d869699ef006c67b4deb8a86148a6c3cd87072937a60cf81889bcf082c0c34de5907621042bb881a9bc7221c2ba887e9bc30ca46efc16d0a4537766778d171a29376e65286129bb318ac0c44dd7801218b26eac2830329374e391874e9ba306bc0c84dcf8a8a0f341d04dcd8a8a0e826e5c0631b89372617281fa9b8f08f42de4dc5861a059a6e1c02d055603f2363c6c7068937061f583949b7f1cec3574dbd98ea07526c6c1c306ee369c0be834d048236326b2c1d91ac936ee16f8239064936ce6d981d29b7331d40e94d4d832e35326dbc49b01f136d612085bc8cbb19742544db383b205f2538c35b14e136c621d834c9b5f06c40c84dad9992090c120817c9b5707046d4c26102fd369e0e183770a7d361e6c386d88c6318c438e4da5801e188a6d1c6231b221a6c3a44da187fe36126cfcc5d02e536666cc804a9b3b0dbc1a6473d87da1cf26cdc68118a6075239ec73d0689366617281f69b2f11146b883348e930d4c3a44d958882125c1c24d93833e28e26c8cd710661363e00586269b1b10ec2de4d8b8b3614ba6c4c1390a391926324869c8c870dfc65d40438662010c32186c28da30d441a783e306a61b441ca4d878c62074a6c2c3670699360e1b5834c9b0308240e94d7f801a18b26bec65b018135ee102818a9af31b8c3804d7786d60d3a6baccbb0676123c26b851c9ae7006c0068a849ae31aec0004d6f802218b26b6c1df02ed35ae10281d29ad30d7c1a34d6784d634026b1c1d91ac635960cb817c9ac70e9c2a8833b06a614ba536c36314d935860d7817a9abf34040d782670322064c1838324817f037c00580bf18fa189a6aec00b0c5d356e0a880649ab309840d6817e9aaf12840554d5584ca06026a9c4e105d2050a395c72b0e7617fa108c2111aa306ac0c84d4f87aa0cfa6a6c25102f5352e1d6800f0661351e0ef8d469a930acc35b47498e920d326a3c1a7001a05ca6a2c46107c60d424d5c9ab02e534be10c81908c4b06540c981ff032e189268cc1ff032932ce1f1834c8c4b18940e94c9f83a626ae0cb81ff032115562fd85990aa91d261f183948e7b0e5439bc353074e0cea397c61f18aa) (ReplayFast.packedGroup 6 0x374600c868a9b8717c46d3c1811afb1744628ceed0b991c4e71485408e0b003c6d147038be21772368c1fd0b06369a35fcdaf03621af60bf8e7102f91a66537807d14b5166e20a82191cf2395a06cc0d91baa370c70b850b1b89156e2a38eba87b30eb435f41e78ab6001400185230a8e310434c859b17c637bc5c38c7f056e01ec0ec81d5174e0f646298c4f076e36946028b0703ce2ad234cc55b0032020c00280030a46151c5f18c410b361a645e1807f174e1b4435e835306c60d3455a83e318a23742368c003000a148c04185471882166c34c8bc300320e9c1db8b070da20f8c2048ec316ad1b461cf811100951a6607f82b70102385c1f1840508121c146be8c048bf7076463f455b8da230d45f183ad1bde2e1c1358c7f056e05fc0ec81d5032e318434c869707c61c0c389834d0ab60d4c2fd85310bce17326f7cb8700fa2f0a627c2b704ea313a345c2071e86187c0ec868b1c1205f2642c62d1909319e1f78c668da31b4461a4dd1980a357e6ac8d5e8d7f006404180ff0d7d3146103827518a215f26afcdef1ba208e46af4e1d840e34e613a8d388e0b081c62586310af91b461d680191b451afe368847501011af619886bd0d7e1c0c3828e1c9f53006479a8bd89deb31d46254dc39c2e03640318dd49afb03646e28dd49a9b0c3c2c68e5097832e9403f8bc098bb31747ba40d9850611d46fb81931b860362592c64500c12b9600a8ae48da70e5459286d3028e35f2060c205028e31e40608698990b1a9434e8691056e3d6c12781d91a9a062262bc00f0d9f0d8c6c845578c5a082462b43658bda1b3c1b243d99eb632142ab43d187a20f62751c1df03a5362e1a68ef50741327e0ee83af0e921a1434e8c9e88273994751841303e6083c024813b06493626777804b06e23622209c06900ca104c0b24c678412319a33fc67f1b153e9e20984010a3931be7c28c6e9f4b11bc20983509f4735fc0d386851ee93e860bb86850e931b0436b87491c050d861b0844706653bc677880329f3f0c740fb4f9d826e013a208c46f08220d42751c1b71d453d4e211841508de3cfa6b0c4371ea5199630d85de82131994084437588d20dd41a74265860e08720f3c1af1ba2064c18381e704ca3a8c73e41e7835e079c6b08099005d3d9e0ef801b0002188c33e8c531ecd3e6e2f1830b1ca10dce1b98f9988d20d3a7cbc24300653d661d68f589b3f067c6cf4f95874e01325dfcba100f62e025ddcbbf00fa2e025d1cbbf00fe2e825cfc73301c52dee5bd807b173d2e465bd807d17752dae5b5807b17212e0e5c1807b17453e4e03e8b6a9f2332c47694f8f8dd211327c6c1e103a93e2e00981dd18b53e2600981dd0c5a3e1e62d8f858d3a2e2e12581d496c72d8c03e807b17152d8e5b0807f16c52b5656a807b159d3e0e28581649ec33d840cf86891f0319f47ba4df1833e05ca5b4c01300222da234fc19f0d3e37c27bfc3b71b213df612085c0993f327c0b94f7b876e34c202ec64500b93de600b8b769eef125c7afc49b0061324e649834484cb3d7c6b0826506493dd600b825902e93dce2f985dc9b7b0adc6de4f718bf61a027b7c259056e3db60ef8c6e9ed7096462d4f6983be1a1434e8f67993e318a7b2c62d0d3a35aa761c62f0e3a3b0a7b1c5e70a6135b600b82591ad93d8613a8de89ebf06fc12f817a9ebb077c7adc2b703a93d661ac80191b213d5e1ac8a7c9eab0d6c00786c699ef00bc1a9819719ed3d4e7a9809700953d4e21c80309ea30d6c1a24f4f86be1b1a7a6c1f71e713bbe0188eef00653d2e288851908313d2679e802e9d9718bc1ad8eca9e8f0d6c55746c586b61b127a2c00d002e295a7a1c2071b713d060ec804c9e7f01a4033830d02c93cf607a80f9093e00ca79dc5110a2e11da79cc049009a137c09f43d987b21472659c35319653cde09880a8949b0eb45264f35875a368a799c43707b53cc626b804a9e5f09040264f2d874a0e8427d84d109653cae1bb80349e530b7c0fb4f27854e125407d4f0b86b23c2a792c2e105be0122340c1770ab61c14340409d813a013a791c3d100993c861ec8f1f827a013a78ec3590d8d3c6e1ad8d909e3309fc10b81949e2f0c3c2ef4efd87823bf278ac2ff1e2939060b48e409c770e947588e3a9e2b0c040ca4f1380960b940264f11861a05a2787c2d900a13c36187861a83e707cc0f583249e170d6c5254f09837600d275dc407074a3aec1d04f07899e135c1d14f0586b20d1a781c3fb07820e82780c377069d3bfe2c685e49dfb0f2c28e4efb9a520e9277cc23d04393bde09181d9009d3bd61d383531b21039624380e4812b004404a4b4b85da2d2a725c3671c95390e0b58e429a230b546884ee7886e3b9a25cc2370971168e11685a282e7004c0b94ea5878a3a92754c16b1d513b7603d80068253132c0944ebd886a3b7274bc4cd1d2d026e24d809a8397151475e41c983960c8c0e44e218a86388271ac2a11c6938962a18e249de707840e94601899a1802681c4cd1a053b061848ec09d030c447404e69864e39a2714c2af1c5138be26e8e2e9b87127c6e14d2b89c234aa63fc16b18fd3bc6003803100fa01fc777c2ab01f13bb617384d90c153bae2d3853c9dd30d647014ee788720cea772c31d06460a1225cc43500ea345c76e44b78972144425b4ee384720872770c1f102f9))) (q (ReplayFast.packedGroup 6 0x3ece14f802e8f3b1e943ccc7990f3a001a7d8c16d05091e763cb81d10f351e663cc81d10f391e963d187a5000d3ebe17281f49f5b08fc0fa48018ffe20040034ced8676117a675cced19d617b27d5c4ff09613ea669585d29f430cbc60f4f9d83220a127cdc61b0bb93e4e17185ca9f0713842e94f8185c209b27bdc2e5064a08fc0174dc9847e37227adc2a11eb534161508d048cf71c8c103867a9e3f147477e8f1e9eeb0be40a64ccd853a33326a8c20f1aa109f610b827c9ee3029c05584db02813d6e24a8d049b8f0de429f4c77899e13fc28e4bff801a067463b40a3814603e25f8cbff17e20edc5774baf887616246e34b99975e051c5cc4f538aca36d279ac2a701a53cae0328f8300d13bee1618efa9e0713840a04f0189b604fa77dc2910d593bd604f813e9ddb0c1c11e83248127037c00580929db7133c2478ec389f6147275dc5cb05c609b2752c9071d52153c4814e779aae1742704c13d09c536c62a0853b048632e2679c5cd0b96178c170829d19e5369615e8d8d85760c0c08d4d8b854a0aa42a04d899116224c1a188989a930dbc6d8853a99cf0464280811e991f0f1c19d4c03840a08246014c8590fe210c2a78882990305b40034c6f84d605fa31dc4390c75319e00a8f7a81cb131c0724043802a010a5b4c01516d1168e21585a298cb15147524c538a8e3c0a625c131023130ee25783a497c3090c73b4bd9847e0b9c0fd4407880e0d425e0c4411b692efe0dd8192977707fc1f18e20975703ec28b81409747070c0bf434b88120d2a5c1c16d16c30cac0034ad588120d423a4c5a70a751b2666086c906891b3e0d881928d2f123c2f1463d82fe06040d68e7c8c573b5c2a0843f0bf7090c2de43ab8be2172a1d4c26f032e063a1bac5190b7d0dce2a285470b790d86632861e83fb065c74a409d899e117a04ccedb079a07c404e8e8c80c318ac6bd402b8056000c00285fa805730d404c83750d2e00ac04180b100c22f8c12c81b906e6020400c832d0c7a2c1c5b18b61074e368a030c74917061d24015869701620dd4041808100322f8c61e8c4104b23e8c55a863d160e07f45ab862f07de08243118da30d861c742bf8c8f07560ea41b086a700c118f60ee83af1f4100ae61a802b01331d2434b8375003200140018deb18823874602402b8d2e0dd404c8c3f0d7e357c00c8ab5187a0d8c3678001075e18f45838ad500552e0e00280031bd52dae22f85d286eb001400183750bf71d242a285228827003c31643758d2e37bc1ba801b001e1d242098005000637ac6028c4f1881104e5f18d5f15690dd66f7874906ea0adc00280031bd6104c6208ef51809104e07f82b70d2e02c40408b6b156a2f8c61a8c410bf6319c583841316ad2dae15b8da518a63d6c0ec8be3186a17ec6d18f95160d0dd66f783750d2d1d2604c8c3e8bf70ebc0ee874918dd0dd605880ff010231d42fd8f5a83fb3e941ba83d103f92d8675a8f9d04d92b560cb8ee08d2f1a5c00c801b16d6005456a807b170d2b5604c8b8315aa07c463f8b608d2f0264002800317462e9c03d8e1708ea03645d58c05187e2e1c6f58c410da617c415b8c4b187a1a5c0cf8f8097572e9c03f8bc29747026400280031746148c5f18c3f0a862e963458c4097472e9c06c8c048e2709ac38940d980f601fc06c4a67853a173204cca670006001429185470132006c62081df17463d0c6024ba39ece0262533ca6718692e466738f74970b141430d4b7b850602025b1c5f10766173426c845e94cf0eb404c801b1b451c4e22d83b28e0b11d45d3434b869a0d2c1a84109828e042431346d39f361772368c2511ee11a6626d804a8c77146428a843d09660e7a1ecc613029e0ed631d8752876717c42e8434b88123bec1a541a184d6068463f43778272012a0fecfa506ea36220f3c26b18fe081c0d0c17f03b2065c6404149840e074c6b2818681332f8c04c81e71ce102fe1bb80bb837600ca04cc0bb1bde02fc05d81e717c602645df855b0a9636340a48b8500f62e920a4c3b30183003c55a4099816230f404c855b189e2acc13a800f190902fe05f80bb03ce2d8c5dd8b9101620eb406081490133070c1bb80990e263caa0a4c7050d3103067c98baa817f02ec0f380bf0ae6052406086d1177d03062b986d1018102660e1817f01323caa060c0b101fe09d415b80c11ea62d420a4c0bb03ce2dac5ef8bd904ea0eb43828a7b03fa3c041f1841508c21b4a05fc0bb03ce152c05f8149177e2dec6c683ad0e0a299c03d8a5a8293152c0a48d8d189e3b0c0078ab28293313c61d40bf81762dac6278be08177079c70480bb017e156c0d040bf987605245f040bb9c1202ec00c81a1017e2f0404180ff0102006415b862d0d3a31e470b840916a906867d48e090176079c36881a087670adc77a41a1985e0f645d140bb83ce2f8c7048ebb1dda02ec00c80bf02931afc60140bb83ce38245f18ebb1dda006405d80bf880e151c6c540bb8a96363455980df04ea00646ae862d0002187c05f86c30d3a18f432d846101760d3c1a884f306a610246c8833300562d541d983b5088e06840d18c7902923522776c55b18753aee00c8ebb0da33cd400280030a461b4461a8eed15693cd62a58c331b1a2acc776c3ad0e093b0e79a8c329d773cd46174e0983ce2f8c7048e71987a1afc6024e0997c6) (q (ReplayFast.packedGroup 6 0x2a41d3838f010600e40ec82510a32145c28884bb0a4208e411f874107a2353c1e588b9126e1ee401980fb1bee24b448d89330d0210d420c84c10cd2164249bc92d0f0d1ee6042803902d60b7c2e582a904da020c1c786b5012a08e411f87410a22145c1e888b9074e07643dc892d9a06241633787431d2d1ee60428d4f04a2146425d891b126610d426089210f721a0644189330a4205ac2c9891100d201642bc8b2b1682006c34048b99a9e12ec2908d11123624cc3c38883086a130449089051172164c488806900b215e45ad4905907e1e1c49988f3006614fc011852b156d1d0611f8239097605ac0fc854b07a6344448d89330f0e20fc21a84c112421d0445c88f3006614fc011852b147122e628c87b99daa31123a0c8830f0e24cc2908593122201a402c85791591025635a84df071e129416f85170a2205ac3a0854b07a20f4c1e48ca103ea089411c80948e83137c35a87eb010a1f7c0b582df0b960aa4136800301520e3c0418517097607e47948d4f047208fc3ac87c70f7e10d426087e30e821f4c76a87c70eb214640b68c450bb21f6c03487cd00b2061459c47418f7e1d643f5816d06a6008c29580330a7e2a3468281850f991ad60b582410aca3ca21c7c38f0d6a137c26887e68d6b05ac16f80850b960aa41368125027a012a1c7c16b05be02142e582a904da020c091838f1252134402581258a4205ac09281f8871f048c01c82df0a22000c0b58d111a06152c33681f91e5218dc025831d04720904268878110fa249468a82bb00a6015408f8167101900e616f8511097614840b58037194207e40fa854b063a089411c82410c0a15a426f84d107a60f2404a8039124a24a43c0887d05aa10d430187410e4616842b985770c3624b201cc2df006e32840b581f90a9607d418e82250472090430285210ad2137c26883d3079202540428ff9000602a404181d904a200e4689883f11060e3c45c8185083d19a62ea89208983139c23d8f8f0d69107e0b68c04871f220c3c3800302da3b9406380650236204c02a8b1a807303fc08282b90ed200e45e940958a32145c28887e70fde1efc3ac87c70fd610d426087410c6e1c8c2d08d1f1a0e15cc2bc87d30a4a1f6c1c7841f003a014c03b40858a4205ac26b84d9010a00dc04a81f905be04962b4824103e9021609284cf09b6136426b852104a205ac582856f08b6171c0ec8eb505be0c6c14382a5054e02143f387ef0f1e1fb448284c0810b12ec3dc8f6d126e02143344f6d9a2202160428bd382d6316c5f147b980061ed43dc82d50c061d0c337812d01fe041415c87a4824b136c26b816b0a9604945d9c04b03f119a625d848d1a2220fc0b6816b0576235c5f18c05058e06743344b6982da162410f4b0589b6135c0258b04812b025426d87c309ae2bfe4288ad7807a1d82092c4db012a1f0c26b88510a42013c2678f0704a2000c0b5845b0b8e3fd456b8b69076e0ec45ba8bcf024a3db45d982b1023d2b5e57f83ad15f11cae0b581dd17a60ebc5ed40958a42136426b856f09b6013c267844504a2116c56b872b05ae02527fec16b1ff72c14671c1dd17c50256001811f02d62f8c5c48b0d012a2f12395cad70b8e116c26c84db097605ac13682a70e561fbc3f6878f05a6180c482c73f19623a0a395c16b08b609b41528ad71ff2171c29084d909ae15bc26d804f0a3212ec1688ce3160a0104482872b105a149429485c11205338e483804116092b5e22d8ff90b8e3fd429084d909ae15bc26d804f0a3212ec0b58ff705a23fec48389370082154449985c10a4a2b5c16b826d06360a1c15382b90f7203fc246812d19c617b256bc4cf09b224a426b890709b614847838003023e235c60f8105075a2b5a7fdc4d709b2136c7fb82d108b63fe42e385210ade013c26785190976000c0b585530a9e23fc48289030b82149439582d7023e23145f1810503c62b6a395c16b04da0a1c15387ab091a1caa7fcc16b1dbd3fde3f785530fad3fd628c85111d7e0cfc26e85ca9fe705b4142830b0bb93fc623484209fdf08dc03b4fed854e03d265bc3511d6e32da7f5c15101a93fa608d82db057506de1948c80836706cc0db83249fcf1384174813e9fcb10dc784c37906752efe281833b086e35d23ccc31f054a3dc2324c2050c9117be3cc87a50bde23523cccbbf0f3207442f78860977f1e6c2f788808d271a4c0c348e191be238429140c586ce0ef419d409b977e3c2406282a101353f8e0ac80669fc3035415080fc9fbf05b46f54fdd87da0e52048c0df1b1e195c0484d418a8a3502641c1971905366e1d78c6882e707746cd81729af7081442146478c8e017a4b1c08712c500a6749802898f335ec63c4fdb803605d27ecc3c506753f5e006819d18bd35ee6268d7a9fab0d4c3634fd3840a1a7a7e8c1ff1a713f3e10383eb1b0d3f36075845988aa02a2229c45308b214727e5c4e102853f261568fc7847e073268dc2ab1a35393e0bf81810356393a6abc4991aad3f167e18195061a0c927e1c19304760652107c1b3041e0642051c49b01453f0619f8384988b12446224fbf82f2174a7dec5bf1bd617027ddc48f09b214727dcc30901ae058a7dbc4f5046e15d46544fb581ae05926e9c2a7013e03e23a3c4f10c1e1d1c2ff46a38142346a106c20d0d461d3c30943f786860fda308cdd30c21) (ReplayFast.packedGroup 6 0x7741d78ea8825b02341218107010a00e40b6816b09c602340838085007214d42e64107811a00e425d87c9020e04b43f785fd0a4a14d429b87ed0fa6122423145fd811a041c0968039048605b40b584e3838e0ab42e64463852a33aa083c0390a4204b408385690337135c2e941078072000c0838463171104b601c812d0f91023601c816d011a134c04287c90f7e05c414887c305ce138c3e78c050586067c15a81350fd617f43ac413585ce05ac2b1824103ed02160428039025b000c26c80ad0c0a09645c440858072000c269889b025a047c0428888825b134c16e84e2811b00e425d80030a4204d41698f0709ae133c0cd82b1011a227c3e4881f111e226c16a8199033a0af427180ff02360b640a2856f009e21140ee8b03025a0e4c33686490c6e01c43b2408d83360b4c267808d02e218043e18863057a03fc12c8d128c030b64271c0031b49066e16981350072066c40f808d84b20232225c1dd1619066e0cd84d70896235c3e788c51a2200f43b4444b8006133c08f82b708b62d920cdc0390896066c0cc803908c60b5412c88890c021d1415a86b8895b109c1c983f488c700e412c87c88897096444f42ed82da0ae611c821e811b05ac41f87bf011a344407f82b7006e0774413881705b20ae418e81f485530b6408f4135826a0aa416984d7099e096401c84bb000605b444f87c905aa180c3a1866f025a00dc0ee8845024a0b6408f8bb085a700e42e942a9826a00e407f8259056e0af4444413582da2dbc01c8003020f116c056408d907e344c3df4039826a0aa426884ad0bfe00e408384ad000604d415484d10bfe047c01c82b70119041e3e7803b0ed102360b581dd175900e60018135055213442ff811f020e00e43f788d7125202160828bc2807304d415484d10bfe0214169803911962454082808c85a704d415484d10bfe1f3c15b808d800604d415484d10bfe047c25685170a220bb41e88ada807312b41698003026a0aa426885ff023e041c04285cb007212ec74b87390e7e1d0c39d86ed0df21ba4337812d025e020c04680890896233c02484e28897000c08281030f4a200471480c901622334273847b0d66118c253844b07ca0d5436344ad8552134409a8039095917fe00185fe895b000c256884b0bff0b5c6d244ad90ba1f0c00182b1020a047c5e142a9826a00e425688510f862b5c01c8107095a218c09a87c30552212c02782d50976138c07f812d0cde1d0c2ff44e3856e2b6a26fc16b03be2b7c1d68ae2895b04d40838039009e14842b7844f9ffa07842274485825a07840ee8bec8553148401c81070ade04d4027808509c60cfc15e84ad090a0aa43eb8ff70cd50aa624282d705760c041828107010a04d427182bd022e03fc0b585cb055209b404184bb05a204ac333867109be19a449c881311063a6402a87868cd3154c68944df9216200c4398e9900aa1dc2242c2d705760c740838085026a0af407f816b0b960aa413680830a4200e42b7851910a2218c3e18d130a9a217c2f885c0826b041c04285cb055200e425d816b05c2137c26a826d010604d409e809f057a14841d1856f067e19a442588c5090a19ae3958b0c8cd314842b7833f0cf6218c334866a8cf714842b7816b0cf6338c335467b85921e5c42b84870bfe3e3c39f46698a420e8c0b589070cd21caa335c44f161919a60f18be2890b235c2a988c4889f05ac1e5c1df15d90bb60b58bc503be2eb2083c4d309ba021400184e105c600e412884bb02d6171430282ed04da020c05483cb0cf6041c08d8303023d041e18e804f067e05b40b582bd17c6301460f866b0d02113c3e78741020e1f4c3de866906120c343df87cd030a1f1a227c2d1020a231446a88cb00821214197844f025d19ae42887c310ae2184425832f0cd519ee25d808500720b8c26984dd09c2171430282ed02d609b4041800301520f2c027833f02da0c9415d811f17c6301460f86b50e8219ec3c0c851065e215a3a0c7df065e1f5a35ac0850006134c26e833f097600e417184e10b8a1814176816b04da020c05483cb0576047c60f816d180a2f8c192804f04a2144435a87c30f9e1a0408387bd02ca1bf606380c90bc51ad633d885710c2212c335c48519f2113e227866a8cf719ec082868183ba077c56c444f8dd232c4227844d19c919ee16888c511aa232c0208485025e19ac3368cb1089e209c121823b0ed2234c435842f0aa219ea227c299033e17b21e5c85d124e245447f87e705a21214020812f0cd619b43378cb10dd21c8c227832f11da0f2c175831d0cd220e41178299062d19a60168cb8879705b40b583250bd60a6441c802d048608ec3c081c9124a21f421785250aa2341a176c04f0a420e8c19f800306360a1c15282a7053a098c15d811f05da21743da891511fe1f9c0448041159a2b441c7c3ad15950bb6027816d02d62f8c602838f0f861fb43df878f0f9a1f3c117819f05da0b1466d438f82da30140b58be3005e0e3c3b087710ef21d543ae82d10082067437e438f82da30140b58be3012a2b4c1c788cb0f5e20cc082801f14590e3e0448793033a28da04ac03b007a214201cc16b007213742708605176500e616f808502d6172c154826d071e129401c8e09024900e616f85170a2205ac01c8f2907a207d201cc0950d6a02140b582df0b960aa4136800309be)))) (q (q (ReplayFast.packedGroup 6 0x275c0e889f492ef25dc12389b092ef01442638977048e286a4bbc289128225dc0c28add13ce091c0b889de92ef271c4bb89f902e2023c35449e795de2b741c9817113cd26a602889a9141a284c4fd89f3142225040c2839315dd376e17889bf9bb63bea4dac9b5097e13144df49b5936e12f44da4f8f89ba157c3054f838922124c3a44f6d8a2a146c23b4f57877a1472718c359105131966328ebf07fa38c2787c26b18fe31bc7e485d09db304c40534eb387860ef42028e4b1f32147274cc31b063e0aea749c43900cd3a1e2f885e31cf311b4239851c9cbb0d3c1a68fe519c938ce07380d29c1f3a4c0134e099ec6178a6fdc039069e3adc715851c9be706c4637465b8c3e196c05e4da59cca3f0c1924d3189f612d2692c2ff0612046268fc3291c651b261f986c89a1b06f40be4d079a0e006400a800f1455341e6838a5700122b2a683c011001628ca682cd03152e002c5bb4d038032003c52d4cab8a3632aa67cc6cb0dae1cf2534c3511b0a29a202ec06f00ba187a117c22f05960c5a177c0751be60bba39dc231099a1cea666c2d7199933ae21b851c99cb140c6ba469789321a5a321c3371c6d026e193837f0c86026c6404ce387ae32d266dc31906420872633c12102360b6c7304c458476071418d821c959b060472e823b15992f4e71785d2978b0aac0e646f18de21d325dbc5f504f6178a5d9c33b197610dc2294a719c5639ba536ca6d06b229c2536ca6d176d2eb61c080308607046c181811e97370eb46fd4b9798ce28da54fcd3106620d8c54f4b8989fa106c28c84b095ff0c4457f4b7f818e05a2163c4eb058e32a239dcd1d0076383a339c2430a6a3ef20a5c14b0ce61cec74b43f788520fda5bcc4f900b615ec1ec4b7585560712485c5a300b60be44854b6f80420a3424580e296db15a4759856c8e3f3a6438f8e8696cf0cac7d54b65807a021c51549939d0e345c5704989855a0c92383c2430a6e39622f6c483065e1c1a14ac2950bd917e62fc851c85df0bbc0a644c7898e264c4c484bd1315264e25f84c51325131e26384cb09862882599c4e71da12c6e15784a101f50c0e1818168960b031c57fc50d02c92bde21e851c95db0b6c78743f789de0fda570c4351fdd2b6e56d8bd703c22b8256dc1df03ba2bf2357c08b08660a4c68646a1814203f20f2c1710d5e1a840f24ad9886e18ca56bc1c9039a08fc63f4ad198062cca566c2d706020c9253cce7903291af635e8190839738c40e5839b1fb129a66388edb0d0519fe0d3867f1a8d297e0078015145d295624e8d248ffb1f343fe8754945b1eec3cb82f719160b2c1178ca69273148430a858e922721dc4878577122524de123812e8f3b000c3ce492d8006034c28380d6925322c40c288768e7f1cfc3d0491b88de0d4248acc05033a2f8a485c71f029d24163cd801f0ec523fe60481a71795235e45b8ddd0ecd22e629085ad0b2522d60a880d291671d7401788310f26208c00180d30fea019c05980571479227e4188351106e0e3441483431851226e21c88838eba20fe0108828902720b441d875d0a42013440b856d007e154451d480b82da05ac5348a5f033e2982401c1a7172d1ff601187a68fdf2d9c0d28b6c889f113c42847ed916a226c12388ce8fd7067c53c47e787263b623f1c19f150a0d6454347df833e29523edca771eae29d23e9c83110520d0c41b47cd803e00943b647bd890e122c47247b982da2a4a3d5c81b02e2210a34fc00d0d3d1e1e3c388b30166202a3c7c00301a60d3419d87a10f4e1eac3d787b30f5a1e44197834301722e6a3c3c0b5016e1ff23a2c7d30fc60d0c3ed47418116021c3ef473f8f2606143cd46ed8f861f243df817101090b4616382d1059a2722374c1710d511a0615a84f90d011ad6121803902da05ac24a82ab0a3a16b40e34681856e052c1dac3b50c1d19ee0b5809f04d919be00182bd06023fa2335cef90b1d19a60ee80131b71199e29c81c88c93081410384b88c0b05ac0b681c900720aac07781c70a3a08fc300c437009917f6047808b0f1d13660b582a71d75040e00188cf02062002269c43d087e14ea25dc83b107a149c414444b847e32e21c7cfb902cd0b4e16e82ba825f236c2bd886a807300e4042410789be3ff2046c16b176502160b58be2807300e40b580850a9602340ef884503f2041c26b8698820f00e42e9808d010a152c01c852102d6137426984d9020e223c1d1833f03f221140f184de811b00e4046812f0d3204bc08382d2825f02140ef82590a9600e4754838f025e174c2a58ea90a423c1c25d832d089512ee0b5854b03f2136c3e185211e0e2bfc25d444b88b6112a25dcaf708ba2b32097c16b010a152c0fc81df1d5209641c7886304aa00e425d812d0ba6136c3e18905025d138e2c28e50871f021401c80030a42134c26c84e107460cfc056844b025a0e3a225cacd076e2dd20cdc457067d04b62a581e307623aa2083c4e10095023626e819a810b00e404284db1f05021601c808d020e02142e9408d811a041c01c812d09ae133c2718601108a013c22544e39136000c444811f020a2f12046c107010a023401c816d0a4205ac27184d70ad2090c2e682ad0a6a071a271c107010a0b4a231c16b05b207d2096c12d020e021401c85190a22148412c85d308b63afc78384d70ad2012c5bc8b7f15a2) (q (ReplayFast.packedGroup 6 0x307c5f181710f022132117c841106620a441889b50fea20b424184270d4d079601c851d000602b40a082e909ca05ac0b681a9026a16fc2dd831d044a08f42a58561067e3cbc15d8f03024218cc27d83510bca3f0414280b10462079442088310fea08bc40d42319146224c3fd822f10cd0796019835102da14840b5829104621bc442688f711ca1db4470886f05f60792118c7ab02e21fdc4328855045f0be45bc414185d200e4001861509fe143430c8d2b057616fc2b081211e5e0502038c05102d605b42fa81a9026a01c4117823109261264250849d0f3e1e5c3c9834f19761e9c01a8084846300e400185c30a3a33742ea85d70c2a14341a885bb01b615847148fc10f1d08be0b5816d0bea06a401c80dd0be6147466e85d50bae14344968787005e227c48a8a6a810b05c4378407180a201c42f980850bca03740b5816d0bea06a409a8039000614842e1851d0462089411e8ee5005e0354723850b02aa16ec1a88fe70a9615841c686ed0f7a0224117881f10661d7441b882d0b0220a2118c003007214742f280dd02d605b40d481350a4217042df87df0a961584208830705fe0c247e08597005e1ef427e81211fce1bb4044822f102e207c419875d106e20b441482310ab908be0b6816b0f9a1aba042c0dd02d605b42fa81a9026a00e400184930bb2170c28e84e50a0611bc28384fb0df615847e0802f010a16fc3ef8d23060204847f386ed044e1f343578089810e022444a422781ba220c45940858ac205b4112823d0b5601b46148085180a089c40f84ab106620b4414829304b5089e0b6816b0f9a0b4449483f3149101c60288039044e1284714851d08e601c2113c05102d605b42fa81a9026a1e7c3cb879302e2089c11e822f005e1e4c01c816d02d6179439f85f314e6147465f87fc844f01443cf816b02da17d40d48793052204d401c85bf0ae610bc11385e50f4217cc28e8503145a1eb2113c7bb0bb2089c27887b2885f01441178039125a0c5e2f9851c845f176403841a98486071a038c5e5026a17d401c85f30b861474272822701620a043ef823d00e21d9444c88950f3e219c23d8e350ff63a14767867480e31f7c11e8243044a02c401c851d09ca04d403888651082221c3c587bb05960a4471a881505f23a1433886ac80e31f7c1218321044a02c401c851d09ca09bc09a80710f56210c43d881b10f21d8c3cd82cb08f60a4471a80fd0ff2007401982fd06a60c5c358822f0d561a540a784670352015c36a40718fbe0c8411280b100721474272813505f61c0471a80fd003a01c4148822f085e0b2c0b885830d721a543a981a9040e184a217c7f71d0a1d82117c2910ce219e477d822f0576212a038c2430642089440b874f0eba1fd433b80550c6e01dc038842f006e00ec4168e610f7d1f7e2e0860706491d3e121875d1d0a1fd2380c003007214740b6852101aa391c28585bf0f5a090c017857b010a30441668792844f17d40b6816b1c523ec4772879f0f761e5c17583070b7e071c165879b0ae61e4c11386130522329a37dc5211cce16ea378c6e90fb60d8c1ad8bd48dd329d45e881a517911ade0b88a530d6e261404589588d6f023c4b146af94ba1f7c5294673945e28e4519819f06b228c46f08a348bdb10b426285ec8b070bec35845818b02157601f855c8b031314216899f12b613c404585ec8abb131421686af0776257c36d84f10d6512164cd895d134e12144a144c7855a06040e344ab93420bdc17989a484b710b424184c50bda096c35b41e5898a10bc01f84a9095611ec50382cb03c912ae01f842f0e0218e431b86dd045e01d41dc89ef00a601641c88223140912a626284830e021b741dd4485807e1aba168c2cd11fe2a42166c19d033e2ae2163c2f719190836378846480a317142e18fbd0ce6148c18e82250642090411e855d1f1e05ec2dd8d2b1cd615cc2c08cad0b062504028820d138a272c4b9899913c20bec166829119a1083626382c70576083416842c7898e262c50589b7144225d44a9420d858e0832168c9fd135a28644bf897512990b1e1788c8b0e963294644848512d23bec4bc420d9366261c5048a1705220bc4163405180a2131c0bd82bb041a0b4425583930dd2253c4ff8a1d130212a44d746e9872613ac17886130e963294644848512923bec4bd4485858a041424244ab9352010401f893f127a05c45ee42d189560b4417882fb13ed0b46645874b05a232244c18a01143e25440478d1c8957255c4c78a0f13762894254c03f0dd10b463a78637194a109c2548efb12da251416889a28953109c4be894b13e20b46020805900e9083610689df139e26744f282f109ea26fa106c4eb05a217641068955095108364a389d913a6265c4e1805905ee061410644a989d60bc4309874b0df612ac1c989cd048e2752168c4eb05a20bc44aa86130e961bec25442d193ba251c4e4897113b611ec21782d1007a023c66c495589d604144b78ddb12cd25264b6839312d5250602884c712ee17644a482bb128125264dc898d12aa28324a0c941132225244e84991936226a44c88393132a28a437489c09363280c0e889f292ab25544f18a2312eb0a440b8808f00761aa24a4c94912ea27b44f589e9085e023c26049919322289c4de86e9811e0a4437449a99606077c5714977831e0aec4d48977142a) (ReplayFast.packedGroup 6 0x1545ac44c1897a1302270c14508c21e1c05c87a089b7145c28d83dc88fb09042df408f88fa023a265c5f90b7d13262688ec2895f12741c242c789fe0c5a106c20d058d12ae01284858dd22a640cf8a8481c31ccc07044278756155476b435786fa3d7c65d41cf9bee0a0c70c8539039d0d5613f827906490b3e56181e116510b261e28fd9092e0cfa161c43f1ea5028e15380a2813305ac04c800685470d6c1f586c685273afc19f425b8a2a151c213423184760c1c347409180160242117c4af0d0507960988048839f11d42f141cd87e6379c105868d0e3215f20a5c00b1e9d05061b58e5c824708246c086311981039632086bb008a0cd40918eaa80a306740d38b70807b090c2e085bf007a0142045c08b0526113432f80e0811f10cc359405184860ab40284071832a071a028c5430e5237ac0b681c6807b013c2e982430b8201c419383290b7e0ab46ca814108b600f4028828105060792028c2ad1c52023c71482ad03d200c40e7403d82820ca41568499048617042df8071045e179479d80b108c2001402784cf08b614442b283271b2a03940cb804b00a200f478c81cd0062032408d82bd04620c4c0ff8e3f0296307c6028c29030e1a4c34886cb1e0a096a01ec5650096001422281d9064e0ca4121819703d20c9472281c70582047c0ca8e5702ce38fc5f182310296307c6148c6319ea0d5c1aa83590d0a096c3bb87dd101200f4385425b86560e4c6b78b00829724ac46887e9125e243440782c309ea04040a5422f855a175c2c38617032a07960f481a880a3152c2a182ad09320394028804b045e07a472281c7039e00c46db828303c908be2a5854300a2012c0028f19039a00c46db82810bca032408d82bd03cb08c4193832b15a6307c11783af16f9050615682430b7e01c42e0856509320ca41938d9501ca013c28e8ced0106185427285650656150c2b9854b04860ab402881e5058207bc16c81c7052212dc0a089090fb2240446381051a25050619584b7085a096c2ec818d02820b0c25f82a30c721d0c301888505f624ea161c8d105e224ba12dc42d04b6132430187430c720a8e1938329183e0d5c614425b9176228412388d883cb185427285730a96090c19282eb03ca3bb410b8301035205bc118825b11761e2445087f1051200f426586a884b7132412d876b0fa200f4688425b8592180c39c8ca50c26229412388be846322444638247115d0796175861509ca150c2b9854b1c8e348c28184fd0bca0bfc0a089090ee621d44028901118e0154276414182821f2c3f487f10fca1fcc16784bf0e8d050621684cb028200f46888923127611f437f41418f121dfc3c682d50e8d014647087d500a200f43b740e585ca136c1928ced0142023e0188f19039901c61938329048617042df8543055a013c0c0856f039e174c26b84991b2a117c03880a1006101c6193832b09ae01241ee40518faa344447a404f8be6079416e805106560c9c11885c5085e06040028329070a05042e1804f0066013412d82a30156354c038808f090a064c16188210ebe20943ca87c1051200840724485809e14440f282dd0bea01442e283270b860ca41c28005085e182c0a08033054602ac1958231009a354c038808f0906096c2a581810bae176477682ff03221f7c11282c3104220bc40c875f0aba1212161c32706521bc416187e315310b0e01180250ead0a8e15782a284b700cc16e85c3000a17d412d82a3963603f423980ad057a043414bc0db05020aea12dc04d006606040028327065202ac6a98071011e0a5c161832f0fb6008c3b9408f800a02ac0198181111a213c415876f0d6e007c3d4404f80a210bc195832704621474270804f0b8600142e280ad02820ca41c282a304b620ac41a882f10320a5c3e0808f00822b2a151c04f064e223444b8891108e1f2c197804115f1096e02883270b8600142e2851d09c202b41948385065608c4217825b10b2213c15187c5011e2dda12dc5c5085e06040b88be283cb014419583270462170c0f28c1e8463137412d41e580a217140f28141085e0b0c2e2842f030208c45ef4141885e17141568243098e1f7c2df821702820652217c2410ac61702161c297054605c444b832f11210a8e42c832f10a50a5e41a832f105d09765b3825c85230014673425d89f61792118c1e500a208be1938329183e0d6461441e580a20ca419385f3070a171444688c303ca091c45641e580a20ca419385f3070a171444688c30586170c2eb85d911ce23e447582f108f605040f2822f048208f442781d110e108be02885c5111a050441582910bb223ac2eb88f909e20a8c2e085bf0fbe158c2b98281109e184c71481710e96020c12e41e586520c9c1c2882b0f52022c14b876e82830a8c2e282430b821f7c2b1827f098d01c601a87e111ce1ec447e8897106a1dec0128b6480a3171402885f50072000c0b680711aae170c28e80ab015a05040f285070bca031c184828483cb17d40018d57007214742e180ad02820ba427280830a4207942088231070a08bc44a888b0bda223c2b083db084f102c733423180720cfc2b0860a845f00e428e85f50822050417485c309ca0e14117840b0462096e2b083da846305ac0b685f5035204d41188833105217b4416422f82d605b40d481350df6348c2b08eed0bca13ec117823182d6))) (q (q (ReplayFast.packedGroup 6 0x2d6c5a7812d0f9122761ad83591325226e5f58bdb07d62f5a44cc2b718f5224e07381428597210c16588668f9710dc21d87ca8af7224c2bd8866912f13e40a7489582da08241038ac4912305b40b5823b038a0c6c10f488d840a2f2a445c8430ec600fc4394885840e2d02415c16d02d620ac595488385c23bd243ac4930bbd1fee433889300b61fea438c27518f1219676d85ca90b30824166883100b61fd2429c16d02d6072422585f50a75211e1a6816d107e211c427835b040e2cb2427c16d040e2cba423c8ef0af2238a41fc16d040e290241ac205149520be1838f1689771ef425d452d90de2204296881a9057081c58f47958f2a1d92082c067082e041240ac16d00ce08840b582cd102a1aac2768a3f033e290240cc6a90b990b4640c82d0900f10dc403482588d2147240cc0330a7a019440a8819103620ec2bc8830904335d41ee48198f7a13b2403cff10a391cfe39f88070eea015443b47ff8ffe1da402a886a902b1cfc10488768ccf199c52742cd82da05ac16644ed8d56292a168c53f006605b40b584ed0f7a0b445f344ed8a7e01943fa875d103612ec276480f9ff21742406c80b0ba11b6e131832480e701cc6ee864d11de245c48186db0775202e6c58db0901304d42b0804c8efb14ec3be47cb806205b40b5853b088607243d487bd0f9520163c9883d091a0382331c16d006205ac29d81c9104620a43c9875d097620ec0108cef151a1c9c13a866316dd1f5e0b6816b0fad200e16e85cc895b123427484ac8ffb08b411b87628fe7215442f857510c91f260b581f902da2b240208d7b15e917f62e480a8811317f404487c88fe300fc26f80948fdf028407b47eb82da0c3410f46ef891e1742373c927123212f448f84e70dcd038614d80e11d051b9e232844d0dce1bba3f4c16d02d632e40e482430a7517a62f4829b173d1f9618884a10bae3ed23f1c35f10511f8645888690af622f23efc49b0942174222cc00308b11f7611c80688f3f0a142f140898bfa02243cf47db8ffa1d7441f87928e83081440d45518aa220b22fec5fd0e821eba3ecc29f0bc51f5e5188d93145d078e2d8823d03c50b3616882cd179606945f347d58642087a3e8c16b06323e7a020c16b15d6077c585403b8076010442847cd87da1b1a3e5c439006214842b6804d02da05ac0e487a90ffa1f2c3d847c382da1f0a3e2ceb70a2a05140b6852102d615cc2c8858f08060fec0ff830d07c610dc21c821d1dc605a4026856d047614fc01985e5018e1ea43fe87b10f8a1f2e53e8a39025a2ada3e2c7fd0a4215b419d816d02d61f142c188ee8f5310e401987a90f251f16026852102d614ac3b688e1109a2b6c64987808f87018c11047c191ee23bc2bb886e8f7f09646c4474782da0c343a347bd8f7a24c429588f08f7b14a429688ee8f7705b40b587fd059a1ec41f58a871542067c53b47b182da05ac55487eb15110b360b6816b15020b3454847a9886e226c40947598a5238322f7c0030bdd021e3e18845010e1e5a2a8c83b0aa2205a020c03b00821f0a2a9cb4d167e0ebc563403b8eb200ec2a947598eb200fc3eb47958ece091c3b44791916e234c123889c8eef0d6c0ce8bf68aa701043b8454d8aa6153204ac16d02d62bcc574819d1475010604a80410ec1023e42d808f10a909060b581f9048224423b7c0951c2118ce31987708e8b17c40e3408f909a13bc04745b782d61f0c3a28ada848305ac49088630ede23ca0f1c43b00d210fc220833b0a420e8475b8f2f048216dc12185b90ee61c643c881e3109a2384471877710dd078e0b6852102d6008c30186f10fc619cc1688aa1156e2a3455481e3076e3f3a3c8c16b106e205c418876f10511e3e0b6823d043d1e360348e808f1300dc25c4781807e154425c477d82da05ac3be477f90620fdc414477d85561dee01881c88a9b217c2a688628eef00fc02c84df158d1dce0b5877d0ec21dd43b6876f86862b6a3b5c8c5087a23021fac6370dc61c8c03a83f507623af2256c4ad097e35e23afc01d13251d6e20180688eaf100c3a7c21300d11d2e0b6823b00ce08723a3c23b043d1d0e0b68b13040e2c5a39fc73f0ff201643ad473f80b6015c3b1473b844e1e4a399c5f502da05ac39947398bea05b40b587191a4206a2399c53503511c6622080328987130c25f87d68e2b33cc08c470b8a4210dc21d85688e030d6c41446ff8ba203cc26c46fb82da019c11046bb82da202c37d86ba89c313843c387908df7067440146ed8ff202d43cd46bb82da05ac4058b8f034a2e4a35bc4970ba11ace28e869581d6126c34a46b18a82110429e46af82da05ac3558205041223fa355c16d02d61aac0d281a7163d1aae0b6816b164e067459a46a982d60b8467d826c8d4f02842e941d191aa0744440469589b21742347c0a10235094e129825519511a3623d84bd1665199e0ce8b368cbf05b40b586668aa715442a98932810b05b40b5883b11de217c042889c8c73244c6f1857b0af224d2082c4030a39040e290816b076e137c33980230ec10406081810502022032319c90710a21cec3eb46318aa21c52301c16b02da1bc430181a7033a2fca301c16d02d6160c54c45ed80720c5a2c1c7e30fb5160627b890a8afb0c4403645659482292c0cf8a3e8abb1ff4405455594822a441f98a8680a31abc02887ee89db) (ReplayFast.packedGroup 6 0x5b42eb88d51292088466d82651dda334c2b987690382234c4d1c82700ae1aac29489929293096c15e88c9119a0d4461483431182127c20f80390a4221ac10389d70b2618544d1487190e205864a4816106121ba2438c25b1cda032406385e484b70af40b6852110e22774335859704b62324435812f1331275e1028b5e8cd7000c0b68521044222fc335425b90e2277412d852113b2165c4eb49dd800639b406a89db8bb6034a4ecc16d056e2ef45d88b1d040e0fbc43b49d7856e2f1a4eac16d0a42088466d8c491dda163a4e9c2bd13a32324290886b0b2e04bc4e7c05b16bd083610688a692c305b44b049cd856e2e3243dc0391a611bb6376887a92c33b9413248718a421e1c71e8e6d02c20c241868597070a107c15e80030f4a2334453886b016e08143a14787857a000c1c2862b900218ac0a3cb57028e2e9a315c41f171a21c458e4385856e2f0a12dc0390a420e942598f2d09fe179412d85211e5a000c1d280390966140406a835109fe144c28a83a102da3b942ee8265070a165c2ddc6390e7e2d7a29ac16d1821096e018825a89c31e1c13a84e112c1096e12d8521074a00e4259850109fe0e840b6816b131231142cb873f16be18e429a880b0c56173212dc0350a423cb41d280390966140427f87db04b6150429f85f502da292439f8cdb1dda179212dc7db006a14847968003074a00e4259850101aa13fc0b6816b04b6072c54b8dcf14922a4c39f89070442336c624858f1dda1cec4aa855c84b714841d2850109fe14540b6825b0b7608844e5c6390e7e293a4e4c16d02d6014452e8a591c62295a4e3c5f113110e162998385078a33224e2c53b0a82162401888908c5714ec2b0862a938700e427f84b290f321cc43c832f10dd270628e843b1dad25ae290843912d526fe01c84b2937b21dc43d834310dd26ee1888e6d081e39424dcc5f30da526de1a78a550da526d601c8cae936700e465d833f09222bda4d8c3d70e1926be0aa851c935b08e410f831903ed26ae7518c6d1a8d11462288c7093532a2c55789a7833e29ea4d2c47501b5268e220851c93430c1430d495187fa25424cfc33b067e357c35f84970719267610482071661266e2b9820715a126666018b54932f3f8406d499583ee3c4c0fc4991948e0814544498f9c5e182c1718180931b0adc5dc498b887a0e121e5cffb03c20f2a4c4c16b02da0722497c92f1ae92096237882492f30cfc6948cba89930dec28e43c387863d5a1e4c54507920efc2648e3a88d711ac28e46e99d02239a242c4850dd225e40d38bf2930f005400c8ace930b14dc5f0497f802a0edc4bf498380362b924c0c3c9077e14724bfcded1de525f600a8f7e92f725ec009800914e925ee56f800d146525e60ce86e888e30d341a8847115ed25de0f081df15bd25d612c8f8a92e706ac0d683248c7b06ac0d6863d12e3099c192496f878a319419f46d187661b441d5496d879e013234cc23b188d182611f89888b1708441a7835108220ca46ef86990b160d542ee82670be62954737860908ae174a4b5cf07092e14724b4c4611c110926124818883ab077c6f48c4d03a902461d3801b18b63bdc0484967803618b24b2c507019205923f7c49b0fdd258e24a84c892bf120c23d8964903b207440d800692bb0ca423b495b869a3db24acc49108ed0afe71082bf07c632524abc31d1e550afe2a182be879b0f34739495584ea01824a9c20506c11a660ca8eff06a10e761e38c71191e0e741cf8e7f06ce101434c851c873b3b341ce8a6892a3103428e494f929a0d3448d8e4b0a3a331c1cf494d86d23e624a5c4950061252671e81630a160d424a3c2ab1d2125161ca8032910b067c00b8c5c8caf26ac751412383be048a0bace0502e902be6c786570125011e05580af00fa011a213c427110a2cb2213c20504122fd2198c3ad18b20cc42228353084d16be285838e838316bc29e41bd91ee07040de83249287125c63b4941888214cc027493f84723ce249ec3551b4924ee14180da86db3ab41b68933925e33941a6492f9dce3612495c3af18ad05d60d3800d02e924a622a8e768f9710e43e547a988761ea2106c4f10419022e243808a9247003c78d47e789d21f9a02ec00900b924861568ad6836f03640db4915865632b2489c07b1f99225e17e8896922301f476c40998656026201ec535007924361848b7e92170c245824909847a2da2483c01b14bd240603f8fea91ff10541a648fd85ba39aa47dc5f10b960b8c1d948f98bc614142ef48f784ce181c74e48f580fe0352383c3d703e21c1c74648f3856e093a1cac1f9047e36620c3c20507da061c64883948e0f05f419f833b0b9215c42b785430e0d23c61928e7d1a1923ae00c80df1c1d1cd639a818691cf17942ef8f3b1eda141c46cc4930a39234608a8682918f096459548c3843201b245fc30d060e034a45ec4bb105220f441d829b0862382a3bbc16d02d6180c3bb86f091771fdc42a80570ec122ce29083a102d62b6c26f89a911630fb447d48a182da2282457c0fd0cf622b605085d0914b1cac04a48a186023be2167c2cf03ba077c563489f82da05ac40b884d09da1aac2c147f1809a206c42188730fe21d8a44ac88d02da08146068c0117f6077c1f68854911b08240b6816b111904b60ff882b025a22540ee88510aa60ec41db8b3a825b)) (q (ReplayFast.packedGroup 6 0x225a0a6c2bd01662334001880109e6051c02d805305d60c741858307029e21ac33c875111b6233427986130aee234c3818eae828f0af4059805b0162107c13a88a7027e02d41508fb1060e019209fc16d15fe0c242ee85f50509040637d806c81670af4059886b0202140c28386fa82030af408088c9016621ac78688db00b6014c0018f3f00ce1da40ae874701921e3c01788270f4a234c00f8575132614941664101807204fc28e8425057a02cc4358f0d11b6016c029800312a2349c21d84370f8612d4460876911a6231440088cf046e12fc17e84f9028e1e8c0b186511a2a122432588d50ce217d444b814d02021f3c24180b10d46232a0b1c8c502da14840b58037007e2db44d6884a828f122c010850f0caa2b8209fc2bd016621ac7868875057a02cc4358307027d02ce059805b03fe3b04032413f892605b42368285025f0a7437740b383fe016c15e8039027e1e8c24a80b300ca141c4b2851d062204ba059c2bd027e1e8c45381ff00b609d405980c900c904fe15e88a705e607fc02d8039000605ac06e828d027e034c496815d170a236c236851d028e04bc25a8185119e209c27585df17c6081c10086130ea61ae416081db0c12212a09fc2bd114e04fc13a841e825f0af446d81ff02da30440978577119210ec469414787fa01a209fc16d172a02ce1038ba880b70af4001816d027e0ffc1c78e3d028e1e94400820d114e02cc02d822110d61d0c10482051731016e15e8147071e083402d80390a06058c1fd851d09260e4c4358d4d0bbd0e4e15e8147071e00e402d850302c60fec28e84931a4e04fc00187a5041a230446a85730bbe1614469822d0861083609f82bd0006051c3d2805b00720e3c69388c109160ffc71e88010bb625842ec88db10d6235417d84f9053608342b986130c6a1d32106c05b00720e3c28181630a42201c25983a2828f0e3c23083ff02c6016c1f18039139a0adc106814704ea34d44c683f910490e3e1ff8163027e016c0b6838f0a16102c1108393139a0834376439382da016c0b1838f0816088428583ff027e0af405a886b0e8608241028534841b0adc106438f800604fc1c782bd07260e1405ac003016a1e921c9c3ff00b604fc203803902c60e4c28e846b12c2108415e89cd10d6000c3d2857302da17cc2ee88d50b0a185c4698285045a0a7421888c112d61742218c4310a4e3832235c5f30bc5101e0b1805b0072101c4db43ff827e016c00185af02c60e4c02d8503007211b428e4163827e016c001816308d614546e283ff10e203521ffc05b027e11ac21c803102c605ac0b68c450fb61ee428a8dc512c221ec1ff846109c121c6001816d117e034c77185d90f950ffe02d816d02c6088423583ff087207fc09f83e3057a258443d8275114e34d44c6446b82c6016c6a6846b0a062522235c05b02c6353409f800308d6142c06a862b92c21792235c05b02c635344a44163827e016c01c800302c6107c315846b0b5f16bc06a446b8a0611ac20d462b857a016c09f81630c5621c41c280030f4a2524281850b016b233405a8800929300e420d88250bba29541a74871857a27344358205163118ae09f82bd000639b44ee8871139a18aa438c05b0072058c66e8cab1cfe107c15e827510e2176c1c288a690e304fc4ee805b0a1239b401c834f09c229547f98167853a17420b1c05b027e10e40b1816713ba21c42eb887b0baa220e270841e90f700c415e8003139a29ac3d288c100421da2438c13f00b610e4018843b0f9614ec42986498fb61ffa0b3c05b087614842c88166841b08340a3416782c6016c21c8437067610ec5e182bd056e234c32488c482c704fc02d843b0a2a000c2908e6d02c6059c2c883091ca6088a3ffc4bb15751e1e28e84950a0b12842ee413f827e2f0a106c2051639051e0b68bb0827f016c15e803902da0adc0a3820d136a141421c843711820cec462878702021f3c5ab87ff19b604fc0508fa1119519263b4816d044221ac3ff8427133a0ebc1d6864916711e1e02d8147041a141421d80030a4239b46e28163121a16440648dfb044508360a382b700b60af401c84b30726147423c84950936127c25088cd069e10842b9820d02021f3c44185d0841b051c15b82bd1cda058c48688db0162083235ac99b1331051e02d841f00060af415b850b1002140c0a380db04de31e45ab45058072147420d8495093e0d3a1c9c0390a4214542598eb084b705b40b58cdb189209b202dc3850a42016c1d289bf057a232402d8521074a096c435800309fe14042cb812f139e200212dc52100b60e941d0825b02da08844e1858f0a0a10fc4b1405b8072016c25a887b09fe0e4c282c9d50bc90e4e02d8039096a13fc00182bd10e22744400405b80060af443888011192096c01c816b119e252424a87870a0a176c28e89a310d6016c35a861b0baa0c6c18e899d07262314269843f087a01c4168499d82da26745a746b58072125428e816d0a4205ac2c986b5117210fc22088270e321aac19d834d1182160c52549a380062004464816d0442161c187857311a617543a588d50d62268c3b44787857a23240018871100213dc0b688db13a60bf411085730c261d4433c878701620af444b80570ed1252600182bd10e220043c380db129227544e94949857a2324001825b10e21e1c06d82a11002) (ReplayFast.packedGroup 6 0x18dc0418c89169604a4433809f0f8d009608b846107c61a4c0cb803308c20f8c08b86931a6a058c437813f0f360094245828b00a61d8c219823300ee193c330827501c5058e08b850308c20f8c01c8d4d02c634d4349826f032e00cc2ef84930a3a10ec29f82750d75058e0b68229027e05343ed8a92829b05b40b58989047627142fa81c4827f3d6c1164117822e08a40a6811700c6058c2078521069605b409f822d150e22443ed41638a06051e01c84b080c7018c02d800302c6048208bc14d007221bc08b813f045a1e6c0a3816d150e08d60108762845b140c01c8495163603ec28e831b0806199208bc14d007205b401884951f4e2ff2086c0530a06016c07f8039092a1474032843b086e055c08b810d10fe00cc3b182bb10fa1f1c26182ab1c8a0b043b742298a0600e40b6816b006200cc24a82ab047627040e3416380c619ba09fc0391eb617640b18825027d076e17f82bb063e3ec20b1c3fd087610040ed414d82da05340b18ee50bb2080c106813f07fa10ec0edc7cb0a76214c3ed81da827f08340b68ee50bb2080c2ed85030072147423c8229027e0c1c4e287db1212076a114c05b10de22043cd80650ec60a6c0ab843300423ec41b2829f0a5908360b68ee50bb200c4101c503007205b40b584951eb60a8428e843b19fa00ca0b1c14d0a06058c24a847682c705345ce85030072058c28e8403087610dc19d8275006205b40b5886911561e843b388910042208c29f85831541058e0a6816d02d6124c247816310d222ac3d089c500621d9c71f81c90042076e25d8aa082c700c40a787db101a26220a7c27514c9053601c81478802209209fc5dd0bbe11b438440d5907621042ba8830817315ec45140b58bba161436940b3887601a202dc38500b60af401c8003016602d409f861501721d6c28e80d511a616140368aff08da1f942f140d5857a1da415e80b5114e02cc02d80b90a4216642c9840f007204fc30a875b0a3a1a5c4da841f04ea233c4658617086a3cac346846d119902e6059813f0c2e0af405a88a70ae6016c02985870426234c0a385e30bea0c9416080d50ed202e40a6882705161874139841e829b05b40b581c7197214943af40b9857a016c05c8769007202cc09f8615016a051c2f180030fca147406a858d11922334277858711a610ac2b980530dc60fd41fb876a81730af4059813f0b1a23240a388cd09de185405a85e3114e15cc02d80530072000c40082f50172053c33b86e307ee230424e8e930a39051e059813f0b1a016c03382bd016a229c09f85d511aa0a3c059858d1192161c469842b03fe185c02d8053000605ac57f80d512ca02c43b487a51a16107c2468be304e605345ff413f857a02d445380b30ae6016c001852111b617942ef814705ee17d4435821304360c94160813f12ca018c3b487a51192163c6458733104e0a343a982330d7104fe05a85df0bca124c059805b0072041205ac0b30ae6016c02982bd000605b405a831502c6235409f85db1d82236c400814709f221ac309821b03b5058e15e85d702c6236a09fc0b501660af42f385dd027e35342c2886b045a234a09fc0b30bce177430b80b500b60af40b68203027e0a14036829f0b0e209c11a88d284070af446480b30bce1774466847f016a15cc02d8053016209ec12a88c101aa08940b6852102d621ac2c98229104e14dc0e340d581660af42c388d3046e1da205ac0b30ae60af4001816b041a236c2ed85d7119a235405a890b15fe1e9413d80d50b1a161c46488d30856383429285290d32209a06ac29b15fe02c423f80b30c2e185402d82bd007221ac3ad851d01aa23243a784ef064a0b0420f846504061ae437b425589de0d0c1fb86f308cd035657f80b1016615cc02d82bd081e16144da88d30ed2233c21a84310d1a230424b88ca816b0af410688db0bae176c02d80b30c2e185401c8003016a3ec406a82550eb61aca12ac0b300b6163403340b580060af4400820d11b6175c46a85db119a02cc2b9805b00a60a1c150829d053e1e9405a8889104e095417c886b0b1a161c46488d308561d6212ac4f3029e19d433886610d5a095c240420d816615cc02d8053057a000c0b6860d028e21ac10d816311aa1774760880109f20bf430981db8e9a1d446588679112e02c414282a11d061e920b1c0b300b60af40a3886b043615cc02980030bea17647d888cd016213c40b1815f10020bf41ec416380b602cc21182bd119a183401c8c290be6147420181050f8a232422083431181051e30680b30ae6016c15e80390a4207fc17d875b0b2e103c20b89b50a3a233c27586130e9a32c42f982bd0166016c01c84170a3a105400188d50bba349c24a8d7511821e9460f8c2906b23b4a059c1470166016c0b181db0bca143408041db80b604040af813e82c70af40a388c90166016c029800302da05ac0b188db0bca0404184813f018e1e940ed82310f1e1da4413802f11a6007c2ba8a911502067c4c941db80b6051c03441638c363c342be41478166016c0a385e51a9a3944188806481d7126c07584d8829b09543964147857a02cc4668003028e04fc06387a500b6018c43583091ca2236c17d84f10ed208ac285805300721b4c52a88c10866008403b864b194a183a0a3c147057a02cc466805b00a6000c40084f3029a394446d82fd076a))))) (q (q (q (ReplayFast.packedGroup 6 0x144010803902da05ac3f481c700620c84302889281c301440108039000605b40b580e10a06147421d84370a76058c069822d038e0a3e18e8321057508b629d84bb006603f4116828b813e22b2116c04b045a0b64139c463063a0aea116c04b02da14840b5803b0ada28e45788ae7161206742a841638a76032c17f80310576262416d82d915da12ec3ed803b14710386010800301b60bfc15d8cbd1005014601c8d270872014466e85dc80a3016c01080391a4e127c02880b108f2125c47a80031c560a7c0a985dd09c602cc0b6816b01c20e0c40781c681c3125c4078cb88167016c00180830152043c0b180e10f661edc3da87af01661d520b1c91f123224c44938785016710d434640518042016c01c8d27093e23d40a980031c56125c23c80b102d61adc14e85dd0da6138c2b98f93064a09b41128083015233cc08788051a56152c37382990bd6038439887b70e4614a42cf4021807201440108d2703b6009452a85dd06163ec421c851d092e059a028c0390042349c2f285e30a122952010c1630042179402880b30556058c010816d02d63b942ee81c70e663b5a059c16300a2008428280b3054209ca059c0b302c70144010805b0006058c116831906360c4418281190cf61f7c010805102c608b418d8273806603ea116c22d0bc608ce1508fb0845b00cc58d416380a2008401c816d0556058c66e84a10f3e0c2c2f14163845a0144155805b000605b40b5851b087603e4119831d0622071c08c853b0142058a119c0510556146c07c822d1a9a1424010805b000605b414285e30c361d6c0b4816301420462116c05105561424010805b007214840ed83051c8a178c27182bb094238a416d82dd0a3a07942b58437045300ec0a6c203161902ce01085e480a302cc0288021069e016c001816d006226240a68cb90fd20c741908ee5057600942f2822d0c361d6c1fd816917120482059c0210bea1f6402840638bea10ec3be40518452076c0b68051006a008402d80030fb608cc090806302ae0a142fa854101661772119c02100a208a40ed8025007212c44a8840f137108b601c85e50bee3372114c0510042016c01c822900ca055c0ac85e30bca39443ad8316845300846a685e480a300840288d4d0c55014601a87db0042014421d8229045a1504119888314d508ce01c850b0bf108b6114802104ae1f6c01a816d0aba29843a08a3c8453014421d8021069e00e40ed80250a3a10842c28f7280a300d43ed8021069e14fc0a78abb0bea08b40288437067608cc12b8fb1061208a437642578bca3a0444142338fb600d42ae8a651c62298a116c509004a076c2f24051829e00841a780390a42147421085910bae11aa012c05b000613f428581208043008401280390a06014428e8495006a124c2a087db029e38fc55d852d045305b4549820d840a29420a7c7db006a15043ff4051804a00845df850300b6000c0b5851b087610dc106853f0066053c3ed8051009608a40fc870b05ce07d418e8e4080a300942818bbf0042146c21d8437029e1f6c019853f084a016c01c816b045a00dc0988f13009a076411980510e1607dc7fc825599da174a11ac3ad156d08ce0b6816b14862a645428a751e8a3f4a028c7db006614fc11980510d7508ce3ed88290f2620ec416875d091608dc19780791066193c2e485c31962207c25d829510790146681816d02d6014411989a702da05ac7b58a72846705b45258955151908b60128503177e008428d843b041a053c3ed80330a7e016c01c800302d608a47d782e5063a05a415d80e284530f8c0b6816b0f5212143d887d7120e366a0a7c03300b6000c07d8b1b1e4e0c6c74c816902321fbc2e840258042140c02d8039000605b4290816b004a1254155851d087610dc0a781630a76071c18e8321047e05a415d856d023234ac6e985ce82c70aac07d801d086e10ec07c805b02d6058c6e9813302623eb4290856d1f51083601c85030a3a0fe423b42038a4215b42a68ea482c710dc21d84250106000c02580ad0b8a3284385863300761534586414f8072140c24a851d00b6000c351830308ee0fe425840258a0600e4012851d087600c476b8988827f21bc11a879a804b124c28d80250042140c0b6816b08d2177c21085850a761dea012c0210a06016c01c800302da05ac7248ee50bb2076c14f81210232071c29d843b104a3b6c21087491a56172a010c16d02d6009477285d90406008414f8031038900860b680250bb23b94101802103fe140c02d8039027e1474377829d1f62055c032413f8a8200d421d8648821b1e7468481d110c100960128503007204342008f6c825309d446b402580422efc28183e3007204fc01284930baa14747d384030876271c0b6816b0a7e1f6c55d8117025229cc5428a871ae63c72094c53f157607fc0c2814f105237941ac8a9c822f22ac411852b116d0096012802103fe177c3f48541022e02ce3ff80b30b0a16fc18e84e2822f00943f4813f0fb5009601081ff063617d401285030072177c728875b021b252c28e40e389620482012c5f50636177c01284e30a762622012c5f50a8204fc18d85df09c61922010c16310de0094071813f0f361d8c01087b881c700c400e816300a6140c02d80ff00721254086851d10d6083421d843710d221fc4398763006608dc5708d1b0c9a) (q (ReplayFast.packedGroup 6 0x2d7c05ac02102da1fec05a82590f5608145b940b582d62fba054c8c71621023601c852102d607d4726405d8042016c2908c3a80ab171400185c30156014402a8fcb197600841a680390c1617d402d816d0be617c428e80311312013c49c80890442017471781f3045a056c30c8859102a03540a7408980423f8c02d405d804224e44c4834d00b605b41108245064a056c30c88150e7e03540a7881a80ab171400185c3015632ec010834d011217c4089405180b600e400182e905ba046408f80258a020c5a010c03900ba0a6401080a90a390086010802500aa016c02e805102d602342e28cc30bea00e40b68521087610dc05a856d006200ec30585c3064202240e287db14550086012805500b60174028808d0b8a330c01081351c5e0cec2e180890062214c29f87db1bee2722054c5f300a1023602e8299004a015402885f50072000c0b5808d01a61c2c28e849309320d3c65d80a91d6a17dc0448113806226243ed89c881a7017414c802500aa0144010805b0072000c0b6852102d607e43e880b50a3a124c1a7890101ae108477185d70bee3df42c840b580ba10dc025408d816a1c2c04640b580ba0a642f68050811b017421d8437009a08a202ec05d0119029651d8a9b075e2aaa02ec02500aa00e402e850300a2124c28e8031086e10ec2fa805b02da14840b58321026e0b9417481c50ada080c29f80b4811b00e402e850300a2124c28e84370876016c0b5808d0262034c05282951a5607e41018e9d0169034e02d808d0262009402a803900ba140c02884930a3a10dc21d800301561714092870b04063b5c05ac02500aa00c40b6816b13121f6c3d48a8f14fe067c55b408d804a015401c805d0a060144249851d086e2efc2fa802100b6000c0b5814304da01342ec80d308be054c2e981f30c150176012805500a2008402d80390a4223d40aa810f00ba3ac418b405d80a2009402a802100b623d400180d70bae0554480834f0836088c21d87c4804b014401c8d27004a295202ac0510942008402d80390006148402e85030192147421d843700aa012c08c808d0e1615b416e8272811b008402e80c900b6000c02a811b023200e402884a10a06147421b808d11fa00ec01c85030a3a10dc025843b0535015601c805109420174281851d086e016c02a813305d20b8412a405580720144250805d0a06147421b85f500b605ac02a80b5026201344a280fc816b015469580510bea19ec01c86a70285015602885f50cf600e4250805d0a06147421b843b004203245df852102d615b414a805502862db40fa80e700ca0c7411f853f0baa37dc2c8822d016a0814103814e819714842c8836306b630b43bb8de480e714842c8853f10521f0416640558a4200e402884a100ba140c28e843b086e15b414a854b00b600840648113084a032c2fa816d02d600dc09881eb01fa007401981c70a4a1e5402a8d4d00e608dc2d281179a2e01e2039c917126a23bc408890309f212a202ac07305e6204402a887e822700e402884a100ba140c28e843b0042032402d852105b6044c15d8e3b0cde0c142c880651bee088a02ec051094200e402e851d004b009408b82db05310176010805d01ce014401c816d02d610dc019829705ea34ac1ca804d0716050c1908e9d098d0be6424824710950bde3b28845007e223a17ac29700ba00cc21b833b0a2a0084073805109421c2c6a985c516c61812179c7fd0b4a1c9c32986df00f21db43bc83bb0ee10a5e02e8033086e10ec290816b00960a5c385856d05ce3eb214bc02100ba039c14b8437009600cc21d8051007205b40b581f900760a6c30583210b8623ec263429b82d607e40a64297886e012c21d80510bea05ac2e28eb50e1608a202ec34f00a2128401c816b1c5a0a5c02e85c5013e0a6428e843b086e1c2c02581f904510a66010805b00060a6214bc0511c5a1284010805b0072000c05082970a3a0a660aa84fd02350a5e222805107c605ac28a843b086e2ecc025829503f200ec14b85c304050a5e0b58a3b15d22bec57e800d0d890a5602885c30e1501760288e2d0942008402d8039000614840b58dff015a04cc2e9860b022e147421d843700ba2db46ad41178042016c0018155052e009202ec03900a238b402d8003015a04cc2e9860b1bfe17d4290816b087610dc2b68b6d089607d418e82bb069e10dc21d853f045a14542128cbb00a2008405880390a4201741038205029e0fec2c884b10bae03a40c2811709d903a60748838829f05b421382cd029e293c1b1882880bb0d3c21b843b0a7e08b402e80b4845b32ec001886f103a21e4301405d887614542128051007205b429083fb0b2212c42eb8a930006016c09081450a7e008405883e302da05ac3f680e90d56017457881a715b903a6419868d106d02d629f816d1ca202d41668c0917f61f8c54840b582da379410486af1481018e14f87e880a30084031846d016a018c010869500a203a20b1cfe90241053e1668ab918421c04616406380a2008402d803900c6055428e843b0dfa03a629d80e180622624324406380a2008402d80390006038474c80250232048428e8ad90876018c0a780e9054e33b42e840e180a2016c01c800301c2009408c851d087614ec0b18033029e03f4099805100720384012851d0006016c08c843b0a76058c01988ae82c7) (ReplayFast.packedGroup 6 0x147429083a5009e176c14f829d06a202ac229849707ba00d42a087db0ade17043b984bb13260212068c00300b602cc090803901d617742ef850701a204bc28e40eb8612177a059c05b011a04cc65182ba811b016c01c8cc308b214740438cbd026a17fa043c05b0006339a02ac16b147229f454c81dd19d1013e02d80390006013c02a82d3038a0a5428e808d023202cc04385fd1985021e01c8055038a0a5428e80eb092e39fc7dd86970b92013c00182d300b6023408c80b3023e021c196861b004214840b584b10742043430587490ac200c403187db0976272455087bf14f90436010852100aa071414a800305a6016c046811f0072021c25883a11c5e0cb4303804907c103ae02780550072071414a851d01d611b45db85d102d63aea075c04f00aa00e40e282950a3a000c169805b011a0464059811f0c360084290816b02d21d3c075831f02ce182c2f18f830ba21244258825104aa0e841e6802f0ac212ec3ed8a391f1629f2075c32505c61742059c16d092a178c15080c70509023601c8055038a0a5428e804f0166126c04685d101d6027c7f640b3809e00e402a81c5052a14741748d2b0c3615cc23c82d3004202cc34b8fbb092e11543a48d531b9e043419280310b56018c324410d8006016c01c84b102420a1c5db829f02d2014c0868021106220f441488370bd60fdc3718730821b00d43ed80e182da05ac4d440b3809e00e402a81c5052a14741748d2b08f2186c169802100b6000c2e880b308da176c2488f8301c20c9411282a51a5a00bc6e784b1024205a4029810c825320cc414832f1059043601b854b02da20243ed8663097615740948a8c81c301540e282950c36013c2d580e08167016c0b6816b0bc60a74142826d064a02c447a85ab0165021e0e28055052a00e428e84790c360b4c027802100b6000c0b5814f010e047c1748d2b021a17240e8867b04da0c943a785ab02d202c423680b283a311e430d802102da05ac14382a5054e0a7477585e3136612440178485106220f44198829107210a42f584bd09d23802086c03900060154169805b010e047c695804f038a0a5428e861b029e00840b6816b0ba2125c75f81eb0d2e39fc24d87490062018c24287d31829021e02a81c5052a00e4258804f00aa071414a80390a3a186c0a7805b02da098c18f82e3010e054414286970ba1021e13182e30642008429083a11c5e01540e282950c36016c02780390a3a053c087847905a605b40b4821d016211b42c985e30ac224342e085d10a4a250c2a08063003a04343ce80870bd20742131c055038a0a5430d855b004214841d0805b009e00e428e814f021e05b430582c90ac2164c1318169043a11b44898ff9047607042f185d1121a250c14b4263804201540e282950c3614842c980390c16152c027851d029e016c0a8874f064a098c2e886971286126c3848749052f00c43ed84bb1531098e0b6816b054a0a9c14e853d005e0e242428662844b000c1318928829f0b4c010805b0072000c0a7811905d234ac2588dcf044a3f2c3a786db125108961748d2b0ae611e4010800302da14840b583a11b9e156c0e585611f96164c494821d013e089411d81c1005e0e2424288bd0f250a5628684ff029d071602781c50bbd09560b58f93054a09b20e2c1c500aa013c06881670bba07ae2838fba81a33ec406885dc838b01540278039038a14742ee8fbb0ba207ac14e846d1f6107ae43a85dc838b01540a7804f0389053e02d80030236048417482ba80ab013c02d80390006053c02a851d04aa07aa139c0210fc221240ee8ac884ab016c00184ff060a04820f5c8f905fe04840e2c4fb0bb901560a780390632182c010805b0006144c02a81eb1b9e12c40e2812083d7053c02d805500720c6422a8003028604640e2c2ff0d2d01560a7805500720c64305831d0636013c010816d02d617440f584a304aa00c40e2880b0fb609cc18785db0e7e159439d427382d605b418d831d0062071401085df060e348c2df82d084ab053c010806683d7008424881eb048b335c03641eb80b623d401085dd061e0c2c39f88831629053e1888309009e177a02ac03900b60154188815b0f0d015601c83190c160c7418d804f0042016c0018055011a14740a781eb1b6e091408c81211f9613ec27f80db08be0c1c7138ce300da348c72c85ba848b0bfc47c41eb829e016c00180a10232046c09ac2ff0269053e18e805b0006174426c809f0232046c666813589f6178a046c49b0dfd015602d80390006015428e84950936174426c809f0a0a0c1408c4055863a0c6c02d80030a2603ec07e80510ba2028408c811b09f60bfc06d405180b6000c04f81190236333427d80da809f17142e180510072182c0278055093a14744a085f50042016c0b6891b0be224e47e0856701120884122832502b618642dd40558072127428e85f50042016c001816d02d6197c29c81c7123600b4257831d1f8202ac1eb82bb1cc2339a027c03900a2182c2e1816b0b8a17d4010805b000605b42908cbb00aa128428e805d0be2013c49c808d038e022418e823f04760aec2b683dd1bfe38a40aa873f024213fc089c63916a9023601c84a10a3a008449c805d19760d3402d852102d6044c1ee808d16da15b43ee8033163608b40aa8859024b211c0a7411380b637fc0198e2c81a7))) (q (q (ReplayFast.packedGroup 6 0xc01a80db004a008428a816d0202088414080518c3616ea01ac0b1004a146c02d8151018e054c064803500a20c84191828f03c603f401285150042016c01c816d0a4205ac2f2861b0b26311477181e500ba10f42b6860b04062d74290856d00b60794031803b1619018e290856d00420e8402d81e506a20094212816b013e0284087833f01d2025417b82f902e22b6c39588b117b5017602d81e501060094212853f1c0e017404f80a1021e03a43ca806310ba215c260885a80c700841a8816d0a4205ac03180230de207743394063804a109447488ed0d1a239202ec021004a110c29f83510a2a016c07f8039000605b40b5811f09620efc30585b70ee6090416a8d13099a38540958c89011e077c2a786f111dd014601a802101920d4402d8153018e05440128515084a03fc001816d0a4205ac5ba821d0bca178c5db861b1c5a0c942c98083058204cc22085a9087e381c1d08f1304d207e43b980ad0b6e00ec3f8822b0b86049c120866d1912344c2668637011e22cc03a40358192016c0a980c702a2039c01a85e4809f05ac0fc8209039a2b6c42140358042009428a803902da14842f1861b0e72164c66d821d1dc608ec019843d009a15b40a1860b0451009602d8039000600940598051006a013c06d80ef135d013e0598035004a013c71485e2809f00e4028802501e6147401a80b300b6000c027805d00c6046a02ec03900a20094079851d01e20212027c025009e017201ac0b3004a013c02d80030542021c01a81db1f6217741848e290232017604f86a6806b00842908087006a27542cb802505420144027805b0072000c0b580e701de031c02e8319063a0bfc1368119028602a431c85bf0b7a338c5b540a9804a031c0108035010e275439f80a880bb0144012805b018e039c150804f0006034408c805d0ba605ac7c040a9806a0084290808713aa165c5af405d804a031c05980870bba008401a89d50a42165c2f8805d08fa16ea02ec03900a20094073805b01de008404380c708be000c0688119006a2754290859700ba0c840a1804d0e7e0cdc7cb811280bb02cc043816d004a0a842ee805b00720144077851d0042031c07385c70be2000c0688119006a275402e85210b2e013c0b58325038e39d409b86390ad61f241ef80b501520bda068c0b3010e05b401282a10bba008401a89d500a2031c07385210b2e05ac1478ccd05760b642f881c71cea18e40694087804a0a84028805b0072000c0b6830b050a03bc063851d09fe048408d828f199d0146059802500a22c6c2ee85e3061608ca028c0b3004a013c01c8bb7024a0144075851d01fa0344043410d859e04b442140eb824a009402780ea80a30494012804f00720434147812501662edc01280030a26021407e80db00a2333c056412581662edc0108351006a009402d8039000605b4290849b1d8e3b1428e80a100ba0214043811b01b60a3c27f82ff04ca165c2ee82bb0e7e0b64046812508ba0e1a092c16d004a05ac5ba802101660d4401a812f0f5617c470385bf024904be01080b306a200d46c48b42821b1474075c4a10b95034604f85d28167000c02d8039004a125428e850709f6048474c811b05b619ec02784730d46174a01ac0250042016c01c8003006a125428e850709f601b433781208113016c00180fb01ee3a646254035804a00e401a80250042016c0b685e30bba0a841858d430509015614780210fd61bea01ac4a101121472012c025051e05ac0b680550bea1d1402a8039062e022402a85f5010a02cc01a80250042034445087db0e7e2942068c0550bea021402e851301660094027802100b600e4290853f1272034415d8cbd05b60b642e98cc3009215ac1ef8cec81a302cc01a802500420bfc40a873a8167015401785f10072127428e802112360e32012c00300b6009409080550bea00e405980850a3902ce2f98054804b015401c80250072015406885f500b623d40598fb100c600e418b8054816700e402a80d10042091401c8055058e00e402a80d119aa02ca068c4fb11b102ce010873f004214842cb831d16be0084290859700aa18e439985bf0a6600d43ed8a50811b00840b58b2b10562c8c59083eb10ed0216010891b00b605540ad81591f621ba2031c4ff0bc90156027816d011a0344184805514ce0a1202ac04f0b960234068805b02aa09ec01c851d00420544042804f000614840b58445092e02cc7fc8ccd04b61aa475a8ebf023e12c41d083a700620944031880b00921f6c52880550a5a08143dc40d1809e00e42e588f90d2e1472059c04f0b990236027805b0006023408d81211d322062046c04f10ca013c02d88f5000605ac2f181db0e29021602785cb011a021476d89430bb9023602d808d010a043c0278021016600d403387db14a21cfc62488188167016c0468085021e02cc098813301060084001816d02d6019c0188063188a1fa40e48323054a14940fa80ab1db6220c2f740858166016c046804f0072000c0b5812101a21434188851d010a05a42368cf2810b0344001805b0166048428683110c3600e428e852100420e9404681310266013c0b5874f064a07d404285e30d2e124405588211b160a942b7802f0fb6170425d8203156d021602d808d026205ac099802101a2000c05981210a1a0c4430d874f03ea0c9402985730072) (ReplayFast.packedGroup 6 0x10421f83a100b6350c01a844100620cec1a6816d02d60884031805d0fb602a443b881b0f7616cc2dc89950fe102a6104883e80bb018c010805b004a01046a1844102da088402e80350062090c65c829f054a3a643f080b9048e24dc4644063804a01042208035006200e405487330486262465c82a50b660c7c03140a98042016c01280411a8605b41108521087e0e8401a844100620d343ed8a4f154a2ab405983ed0ee90286059875c80c7182c2e6404180c6017401a80250042016c0b685211a86088431c8041010e1494050843d06de0e041d080a916be02cc3ba87630f161e0c2d184f505f61842059c021003e21dc40d8905154a0fb4556401f804205b402c87ad1062007c1028a908153018c010805b1a86009401a816d0442017431c8041010e02841c0844b0a720a7c2ef40a18062214c29f408782da0884010800302d6021c01881c9059a1f6c3ae8831103a0164527408782da0884010800302d6021c0e482cd0eba20c440e805916bd021e012843d084a05b40b5801d005e023c37a823f072a071c2a5831f1d320a7c0fa87910f2a00dc11b81170b410106010806302da016c6a1822100ba18e401a80250a4205ac020808701422624018843d009a15b43e4803b1a56080c5ad8beb181a310c0ee80131fa5028605080311581028601280210a420d4c21e836f06f20e041d0856d154a2a745278aad17362af2047c02502da05ac18d831d19722eb40e3405d804a145430d831100b9021e0b680630042016c6a182210c722d7c010806302da016c6a182210c7205ac020801d039200d40128087011e027e2f884d2811f009401085210742110c2b6836f1129021e0b68221004a148409f8763087a01bc026856d0f910106031816d0042016c6a18221006a009428a852102d6021c3ed808d087a01342b682cf0e7e054c30d863900820774037888d0ec5021e01a802f00c605b4010805b1a860884043815300ba272a043c16d0442009428a80210c3618e45604063806a009428a802100b600e4001816d0a42163c2c981ff061e385c02e806302a20e8466d821d1dc6110c15d823b009a15b41a9802f0c16080c04380d70baa1ac42588389023e26cc22e8142811b1e5c3b0801f102d021e012816b04de175c358808714a20b3c3558816810f05b40b58087154630ac5eb8bf915b61a7a043c16d010e303c0b5818b0daa1a241f6867d17b637c4581408782da05ac55b8b09180e2f94006806f033a1cd2031c021004a14842c78593006a016c001816d02d610f46a18031188a14fc3ed806301ae175c3ff4063804a00d421e802100b6350c0b585210b2605b40188c450fb614fc2c785d50ffd017601a805b0006276c47a4035804a0084290803500ba018c21e843f0066021c2c78593061e1d2a043c087004200d4012806300ce146c01c8471087e10f4058851502da05ac110873f011a3bf41df81f9059e21543fb8843109a217c2c0842706b2023a046c02500c600d4010806702da088439f843f013d021e012806300ba00d401c80e70a2a016c00183bd079e12c46334063806a01740768063004214841d080e7004a05b40438e93011a088439f809f822600d4012851500b600e400189a101c50236010805b000605b4290858f0b26336c18782bb1dc6048408c804d1d11021e0108443004902165a28085186e0fb4616408587e60fbc6124063804214841d0802502da05ac2208719067606a403385ad0b6608841ca873f009a043202ec035004a146c28a802100b600e4001816d0a4205ac02e8441087e0cec03383a100c612c4090811b1d320a3c45082db0cf603f45ba873f057637fc18284630b2e02142d9808c810b0084033833b069a05b440a822d0252109a03ac021069a05ac042407380420d340b6899d011e20fc04f842680c7009428a80390962009428d805b0006048408d8e990d41017601a802500b6000c050843d00ba32ec1de83cf010e1a3c633405d80ea05b40318221006a008401280a10e7e146c01c8471087a017428a805b000605ac0398121010e3bf41e481f9059e210c426876110be211c047889d084d01ce0b68221004a1454010816b051e26845ba86390a7e01cc52780cb1681028603a816d00c6088401a80250a36008402d80030a4205ac1d080870242046c74c828f01fa2dd409880a11f5e0cfc39f856d011b04b43f84087804a14540a3407580ba00d4010805b1a860084290858f0b260c3c01285d50a36016c001816d1892087403a80fc80bb00d401285150042016c01c800302da148406d805d1d2610f422083a1010e164c132828f01c5021e0128441087a3a4c28a816d02d6021c5ba865f063a3e6a043c02106a214841d0816d04421cfc0468087102a199c29e85d70c71021e010873f004a109402d80ff00062074416875d107620c43fa8837045615e427783f50cee3dd202ec003006a036c02e82a100420d44012816d0a4205ac0f1843f16ea019c1d0833b04ca1cfc043808d0152206c3b189bd10de008c52240a980420d440b68427133a023c3e98667107e027e1f5835b11c5023e4278b46810f05b41328025087e0cec010852102d622e42d4859706160c9478981f9010b0b3c44f405d800600d406d80250a36265c010805b02da148402e858f0b26175c031826500eb0a3c145811880c700846a1805a80bb)) (q (ReplayFast.packedGroup 6 0x1d40298cb9063e17d415284d30a763a4c03b8037009a012c1ca810f0a960224046859d09721c843aa8f910f090236012842500421edc4878931095a2492044c90309721dc203bc0250a42134c01c816b16da182c74e407380e620a44168817014a1cac56d835b15f501ce00f816b012a19a45f6404f804a008401f85210b2600d428d816b009e037407d80f7163601d4191831f1d320a9c1508c490bc6019c230814500e61aec03b808903ea023421e895a811b00e4290856d0c16080c04a4089804a145402d803918a612c4392407780ee05ac05e8c7d0c4e004c54140778012196a039c823104e091c40f404f8042148401f858f0b260c3c01a80250a2a05b40278f1112c23b8c03b80730f26089c21e881280ef000c02d80210a42164c01a80250a2a3c442c7830f02da336c15d812100721f6c21e83a1096101ce0b680210a4200fc2c78593061e013c7718cdb004a00e4039843d009a15b43058203157d013e02780771daa05b40b580891816069c5e6408982d606740d28be880ef013c76a80e080e70084290803f0b1e00d429f86bb15761ef403985d50bae1edc45b80b7123901ce3de852b0baa175c3d388ab016e23a2027c025007e1d5c02980210a42163c2c98573084a20ec3ae8237009e264c03b864b0ca61b8439385a10a9601cc21e84bb0efe175441b407380aa204a027c75d10760094290816b0fb610f44168781011a01542a5878916d900fe01285150042016c01c816d0a4200fc03a804f00e614fc6e3843d074202241108f0d00ce055c3f582ed064201342b6860b0406113c052808d0e562c2c04a80d481130084012803f009e01cc3588075003e00d440d8069120a2b0431c80630baa175c39f8257147901ce027803f00ea1494448801f10fe00d401285150042016c07f808f0ec601a40b4861b0ff21cfc31c871f110d013e01f80750112007c012802102da14840b58599088210fc2d985b900820cec1d0887700d204fc560855500aa1fc40268843032e013c167405582d6265201fc01f004a00840b6852102d6072401f8441087e0d3419d83a1008221dc3b1881b10de01a4011858301090106010805b02da08843c7815700cd00fe0b5816d0392007c01a80250a361454010805b000600fc166881d0eba20c441d822100aa3c340338157104e21043f582ed05e20c8c772881701f6208c1628793051a3eda01fc16b02da072400f80250a2a0084001803f103a3c3406a403f82d605b40e48035004a1454010881500c61fac7868ee5007e10f41a688e6807f00840b6806304421fac3ee80250a2a3c343f98321007214840b583a1009a15b4020860b1b0a080c2278095007e077444d877480c700d4010878d0c71010601085210742007c0128515007201342b687f10fd63c3419087f30c16080c452844e803f00840ff806903fe0094010816d003e22e4031807500e62b040448041111a02a4050819d182102a603a8035004a145401087db0e7e023c0b440a1806a009428a80210a4210f439f83a102d2023c050404180e60102044c02500423672039c01f00c601d401081ff004a22e401a851504121d0c03986391d02186c18d831d061632e444185d50d6101ce1048063004207fc012801f11721484220843f07420cec0394075806a009428d80fb16360aac3584063804207fc012801f117214840b5838100ea10fc38c85b300620e8465a8197072a03740268063041204b203ac01f004a0e0476b4063804207fc012801f117200d40b680410e7e05145d486291821010601081ff004a007c45c8b5e803f07fc0108521003e01742c9804080bb00940b6816b08821c6401882ab0351010600f81ff006a009428d85150042016c0b6816b008210f401880330556071c07c831d1dca08fc0b4861b03ca1cfc31c882b0e862cdc13a82728083010401085210742007c0ff8035004a05b4740863908860d4c1bd8371084e2d7c0b6888d003608145fd87cd1801010601081ff02da1cfc5af82071671007e0ff8035004205b40b581c900820174031801f0e7e20544158743107620c400685791c722cda00fc02500ea10f40ff804100c601740b5816d039200d428d8515004214840b48e81063618e407d82cd010e1d74026856d102e007c167407583fe0104031805d02d605b40e48035004a146c28a80210fb603ec58d831b02d20b42031c05d02d605b40e48035004a146c28a84410fb603ec58d831b0542199202ec16b02da072401a80250a36008429085930b5216c42cb8441087e3a043ed833b0e7e03ec0448075063e07d2020c1ff004a008429080a91582164c220843f00420d3455d816d0a4205ac1d0833b132208345428a73150e290400d83590f9900d6012802100b605b40b580350082110421f834d067600c46a1805d0b5a07243ed80b300c602d405c88290eba20c402c8a4506b2290a05cc0b5004a010401a84410062008402d8d430a4210fc1d0816b02da01742d681c90fb602cc03189910b520cec1a684850b06238c3b688df00b2293205ac0b300c600940208035088205ac0b6803100ba16b40e487db0042016c6a18835151902ce02e802100b601046a180350b0e19aa031c025008200d4220816b02da00c402e85ad03921f6c2d480210a4210fc1d0833b069a1e6c40d887310de12ac3d88583046901760108521004a) (ReplayFast.packedGroup 6 0x398a0e2c329183e00ac00341b386aa06cc0c941b58646087a048c0911b4503ee4a380fa8353151402741a7856e155a0c8c1691c920c647e241498d221a740a4418b82fe3f1c0c041719eca35944a9416d82fe37240c0416b83be1a1434e865682cf0c0415d41538476255a0a7c321127d05361558798808f011c63f414780fa3cda0a1c4dd131d016e02d8c6e827f121c4af413580fa312a099c07b1c6504be00782a2825b10046c2412b867e3c04025412983ca3d22093c6cb0dae04961f58dc10e6e0d1208dce9517823b5208bc3eb0195044e098804a821b135c22f40d383ba034a083ccf70061040e109832482030ebc6d14061840a31ec126806081a70ebc06940fd9d16048207bc207031503b600680eb833a0222074c50312b9034e069800081cb3e147c540e38736323a070c1ff00d103561c180f30061034e62d825101c90346012833a81971174703833f06a60e9c31040c99baa0a0c06c8e17134a142c6e540c780f6025205ec8ff0b36261469740b7816e178a05cc327009e1c3422e88fb1f1e0eaa05bc3531ec5000e0018fbc816b000c48a40b380063bc2054c0031db902960018cf08143000c687409f8006327204ac0031935001e0018006811f39e467f408d803602263168c5f0d220922043c1df00360eb46cb86d080f3000c1938dea80ef000c6f5407581ce00c2039c5f11aee01cc6a481b908de06d40318ebf11f501ce6c18d770a060dac0c88ea10a8208f45d785890876132c75f83d30671018e1aa83251e2e065202ec15d00c9016e1358c7f1c0e00b4023405592660d3a023c45d008e0cfa029c8f7037a0c942da8ed480a30c7c64b404f8006148a01fc1b9007d01061ad8d3e807f23ec13683b28077097c72d40398006350201bc20b0d9100d60018b60804b0df4264402180323c7200fc00b19c100762fb83830a75000e00e8039007e0094001843d006610fc01b801f006a1454010852100760c7411d816910fe164c3b180630e7e12e201dc0250a2a000c28d804107a200ec01f843d006200cc155843f003e00840b6852102d6071c19281f50a4a134c1758e250ad608842e2887f00c6219c1658052808300ec01c803f004a000c21e8031006a146c01982ab01f200dc02d816b161a079411f81f6807300fc0128003087a00cc21f801f0072152c00e803b0c16010411d823f1909010601c854b003a00ec305803f004a000c21e803100660aac21f801f004205b4290816b064a07dc0398c84807700fc0128003087a00c401982ab02da05ac18c832119b6071c2928050803b00fc0128003087a00c401982ab004205b40b580690476027c0e34003804a1454010805b0072000c29083a10082007401d854b009e1d3c02a804d0406182c69582dd0962047a027c03b0a9600840208521003a164c2c7830f007205b466d8ee30c160134101403b80420104290801d0b26163c187803f006a00940b5844306e200ec11c805516da07cc2fa804f1eda178a027c03f006a0a84384802e807701042908037009a15b4586401d808200dc010803902da148400e822100ce0c343f582ed064201342b6860b029900760278041006e00fc00e801f006a009428d84250042016c43f876300d21ff403c86530e4e00ec02e804b0262018c04385a101f2152c191805480c7007c43f87fd0ec6008443b8037004a1454212805b01fe18e403189a10ff21cfc43584f705dd017601d8037003e1d8c0128425007e0074020887f0ffa01e432987270a2a0084290816b03f2152c2b48ebd05ce18e40fa831d0c3500ee012803f00820084221837b003e21cc29083a1006e01342b6803a809f0104010803f004a0e042214041804214841d08037007e007c012816b08821c6402e85ad0b66010419d839510e6013401dc107108500de00f802502d600dc0278075007616b42d9804103f2222a03ac03f004a013c1c0843f1dad014e00f87630ffa00fc00e80250a2a10940108993190e1cfc144890d10d101460108025087e14842c9801f0ec621fc01f801d006a14540b4861b0e7e18e44c9404f807e00d40128515004205b4290816b00ba00ec21e803100660aac0e3831d047601a42c9816900a100ee01d8037003e14840b5804f10e62db402940739c460882029c0371ffa3aa201dc037003e00d40128515004205b4290816b074e00ec0fc856916da0b9c034859303ea0c7477281690c3621a439f8639175209d459b403b874e013c0108521074200dc01f801d004a016c07f856d088600ec1bd8d2b0e56218c42a876110be01cc029806715c2043c325885d0df21f9a039c01f1086008429083a7074200d401285150aa63c4445d404f806e05ac2a581f9040634ac01d403f804a00840b6852102d600fc0278441087e16b42d485b107420cec02a804d00e601d403b83b1076e2fc45e7897b183225dc6cf407780ea01cc012804f087e00fc2d885a900aa07844284075804a013c21f803f0b6216a402a804d02d605b42d681c90882148403a8771105a238401187d680eb01cc012804f087e00fc2d885a900aa01340b5816d0b5a0724220833b004214841d0834d09be213440b81030c0501ce012804f087e00fc2d885a900aa01340108521074205ac0b685ad0392110419d834d00e5013e01f8573004a1094010805b02da14840b58593009e2624622823b0a4a)))) (q (q (ReplayFast.packedGroup 6 0x17c7b48c3e80bf1a74342832b18363d746b68bb500be2dda048c7cd1fba0d4c1ac83ad017630e2045c16b1835017e03e8c80804f2d5c01580270c5e1b64366873c804f2d5c006802b00be009c0488c34804f026c0138c2f18660fcc0458fd51c4d022e61981231861009e0138c8e80bf017c0e58c3480bf18b4342869d07962e2c0bb402786a6008e36383f318810036011800d1569008e5ab802b004e017c011407981962e1a02fc3ed01fe31a40458398804700ac02f862f004630d46208547183e01e455a405f8056024c07280238c3e19141f982090aae1b1c02f824b156a008c62f40938c5a1a740498c41017f02d461a409384123a8c61f408b897e34dc3e68ab509ce0d74216865c80f30d6c36686c31ea2387c7014027804e0034045807914a1022e013800d14dd01e6013802b00f2024c078808b1362034a045c00d01160fb455882b703be31841d3833f08ba034a045c00d154d01e604980f1078e0324638402796ae00ac0138bc30c5a1a7431786d9034e0adc7ae8079065a30d40eb83ed1b7a07fc05f8c3f01162ad203cc62d0d3a3d7415b81a70c5e1b6403c81d707da36f40ff8c3f156a3104045c1d9057e3d3c61e40798c5a1a747ae81a7182e30cc03c8c30804f009c5e1404187e63d42013c02b0c3e18fc31686a50d3a18bc36186cd01c60e4408b81a7056e3d740ba835b0082248c7a8872f098a0fc41f3847b0352096422686e50dd61be436e83b900de009c2538109011506a611981b682eb02d460e41178c5a1a741958117034e3f7c55940e381c606a422e8c71067e0f140ba41a9978618b4352889903fe06a40dbc8f30752317a0d4c259170d045e7ae8ab081c7038c19580731565038e0d38a6e817f2b047658c228123151c071402b80562f8a039c547009d00ae6148b57012200ac2ad8c40805700ac05f8073156a091c08b4073805601cc60f402b835200ac01a41a983520db460f41a9841230f455a81a9135630fa0d4c329035106ce6ff849b122105ce037802881c737f41e380e30745051e1db8c56824b073c0db410782a20462049c01b012503c6009800d146d034e00b800d14b5027e22b86428127003454b403f813e034c0f5803f013e034c5f18005183e006c3168f6904c500fe5f180d3013e00fc0498bc3012630a461a8c1f18820fac092810701e1049600d82b7010237545bd8e1903fe18940cb8c7303b23e540b9409380fa095c614403f81a62f8c01f8bc3183e006c0928dbc807f034c5f1809f01fe30a460f8def188209644ba8b071cca00e461f8d6d0d0a1964360803f187a0d647748245074e083c78981b2807f027c03f8ba701fe37bc03e81b9007e024c55a412583be045e01c8c3e81a7034c097809081a7034c0a3809f17c6045c72b821916f601ec7328f2a822f04946148c35022e3102092cc29170e30d40928c40828f034c4b78be3028e2f0c61f81df1b7a004c22e8c71160d051e5c3801704a9049600b822e81a7027c03e8be301a630a45c38c35002e18b4311861f0d0a1a6c62a8d6d187e0494072c0791881034e5f1809f00fa25bc0698b8701ca0f2c7b54115822a0e7a097c12d0812253a072c013002e2b4a069c225191e31c424b84571d7e25444688e928193117422b8e36813f027c5f180c917062f0c12d80e501e2034c083cc29188230d41f582b7025e2ad4732820f03663c4c09d83a71a660122078cb07002607746de40e58432399475c8f2a81a7025460f40c9813e039412d8007041e2e0c06480d30262044c0f283a703b22f8c60f8107003603cc07882891bfe111419a86c30d0e318c0cb8d2f00660b0c76a898a81a7096c5f18c1f130630d40698b0681cb09cc5f18b8304b603940508131050e39940a3427382a209cc10c806484e709cc5c1823d1a85039655a8b0703ba375c072417382e62c1a144c2df1e520c941e88f1505210a1e09887251e2a0142139c151083a3c540b1414780a20a442588517099e03ec0a3426982b212c211ecf4b04790996268804a80a30aec16b80508123024461a425f81be384c6c7425584aa2f0a12dc09f18522f8c12f8d2f032e025412d862d0d0a307c5c382591fb5098e03b8c3e84bf2f8c5c1809504af095c61a425b80363de212bcc41183e2e1c1f5801b04b231a44ba8c5b074e3d045834255970e09267b78c3e848f104c7b44245956a19fc61f424384ce174a0ddc2830375024e22280928483353c1d588fb0c1508f627e84b0846f13542584235879e3c220ddc93b01ae251c7e241b9837606e47a4423383fe2262117c62f0d9a1b64092422d801201bc323422b801631ea095cf13025508a6363873718d1089e7c6800918e90896206822e841b25bc0e5420b9ade1a7477942038a8a25444c083a083f30f541bb41f58bb217cc73741b781b237dc23a828314e103ae1988c3e819301f404a409197c603ac06481f5012201cc61e80ff012a3e8c6f74175879605d2048c091160e327c60f4091865202840db8ba7170e003412c8091183d05d60068d7f1f0d03265f180c901d7078c55a800d01d63012064cbe3038a078c04a81411bc207e455a80c9187a020422e8175067e09442af85d283f307d40068d7f02d630fa0fac1e3156907ae0158c1e83c70db40e241db849a31ea016cdf71c320a0c0168e5283a300640b841cd89a2135402541c9802a) (q (ReplayFast.packedGroup 6 0x256022821f063601760e38f48808b0c8c11d8f48807b00d419580a9014200dc06a803d00d23cac6b0840d06320c740fb8f1e807b00d419580a9014200dc06a803d043e0c6418681f700ce014c2068f1e806f0114795831906360c7401b4045807a087c18c831b006f07dc0e38036807b08e40a980378092025c0174025829e087c18c8f4c804318bc36685a71dae3b541a98197068a2eec1b0401180022f8a007c4b7039a048c2584001804a00440008021013202d400780a71a062e92012c021016a00440008099004a370c0bc8c1f078e0132008c021002200dc1b681eb006900de0228c3d007a008405a805d188200840008c8f06a60084000809918522d5c01b8c3e807b004404a800f0042000401e8dd1183d025601080b5188100f61e38c71191e115c0688225013d00460228021000200440c1803d004200041ce805c807b3e9456a84691dfa040c0264011956a002c05d80210002060c04c80e1007a02d40088c40807b09846478451007a0e3473e896c807b0f1c6388c8f08a2115c2e3838d12a220bc065863b007a0e7a010c045004207140108141187a00840f18ab5001635740d287111bb209bc04a8df708ea02da04ac1a501a500860108c34804b046c0be402198520094010805d983e07445ab4025804202bc00081050e0e30f45ab8c3f040a041c04a4021800202bc087800f00423a6c0e1805d03e239f47a4803302ba01941bf838100ce0c047a5823d07b6107471b4021804a307c61e801906b200843978df907c60fa41f28449088e01a47e88ed0804b003c00080af004a032462040af800202e455a800b1aba18b43618149015e0d6c7aa8d4b07c6310461f8e25037a3b82057cdab183e1c1c11a85f11b8609041288267088a3afc05788f111f20a045d340bb82e22d5a05ccab5001602ec61e405d9d3639f402e80b8820b070c059c37f006502561f68116804b02541ab810506ae0c9c09180b306f6009475f8d4e820b020409583cf07aa14740af8104820f33e40834123882e3f8a08bc1871aca361a087c1bf1b5104363408b24820f1a743878d631ad502ee0d2862f1bb21b3438880ba81e318bc3618a9f1b223d1c6134011801e341434540098012004452d40e1830205fc0c582ad1af9026e1958e7a802300240088a36810b05b4170806b9cbe398419f402b9a7600aa01ec10f00d500ae1a38349010a0d646b48a43007a2a52000c00103c6026c078802b013701140088b06808b003c5c3402b960e026c0308327001e30d45ab8c29170e011403b8229005630fa04dc00f01360384078c0b500e5026e007809b01c3261c5bb801115f1026e0008c290c5e307c3618b0700e6026c61a8c3d06b2072205cc1c3174600bc1538f3c814f070c08d8e9a8137070c74d85f11caa070477581fa8003000455a402b84160f8c070400181360004007800902e22d5c097802a8003026c0078001001201ce0538c408013002c0048ad2808b30a462080c9186900061938073064e2c1c004862d0d220004320862f0e2e1b642b98c29186a2c1c5c38077008a30fa04dc09b183d01160f082270416093415a82b3040234f4022402b86521ca40a080b91f4a115c07b802b067e15246d68143082a108c2e582431d4e175407841038ab6102474f8069061a0ae207bc3d3033503c62ca821b02050116022827103460622022c3b10e3601141f28c870ab236fc74b409b8136003c6818c29160e01845ab8101186a156c56a8c411c3a1c12071c4db0219029e3168691040e076c07b409b956a2c1c7aa892307c60e9c1d783b7186a373461f40538782013201ec3ed07de304a01dc0e31ee1005618981210232186411b400f802a0ca402781e304d631fc0ec805b183e060c0788e8d0a86003c7a18c40802b09ac00a8c6f18fe016c0838c3516ae014c0e1803b013606840ff8207188200f408b80a71851045e73e861700ca042618488e6807b00f40f440a7987a307c1ac819717b217342f385310e1e1b040e48b06813701ec07380a71ef60a0404d405384d6005402d8c1f16ae31bc0cb818301e23a34007805301a738e45d3405384d63a346378c7f01a6062c0298e9d0e260a040ae85631d0e3a4c76b4107816a079c62040f184d631bc63f8dc31e1e2484628403d8a86185c6918591087610bc01e85cc81cb04c46c6872481c72eac64b40918be6174200ac17f01220602007c015001e28da06cce7d02f9034e03d82ab04f622d40a6405d84360172065c3cf0095024e4a684111b42147202dc09317c6016c4d880c79f122c1a05ccfa5129a04b428e405b80b602e45f18c3f187a0c9c0638ba7014209d45e182b703a90326093814881370574099409388ba31fc386826b17a5016e0c1805b0126026a05dc26f034a0d7c4b48d68813731fc6378047047e2f12049c45d1c0e31bc386826b0a72050c2e7409183b2320a047c00902e5022e03f8106805b00b40924079818a253a016c0d90059011e1358046807f00fc006405f806a12c2015c92f069d009e7908f23011d004e2808168801b2f8c5ab800d0036307c009800d002e00ac61a83ed00f1004e006801b183e003400b8013078e1c345c34013801a004c583400d96ae017c015800d004e30d43e6835306b202ec61e4027804e307a02fc0390056009c006805f0c5a18bc36c808b01223d9c618405f8c5a) (ReplayFast.packedGroup 6 0x2c61a822f188100260188c051ce2000405880831ab2012c55a80830682012400080b1041a3564025800906be008c0228b56806300c41378c05010608446af8d59032a07fc10b804d064a0024133818100a707646dc4031817e30146af8e7100022ad4005835f0296097c3e683e3028a230c5ab401982de00fc6028c1f000209d45c8819d032e3d8461e80b3156900065d3807b170e014c0008be300a60064002807700bd00665d3807f178600c460f8ba700f62e1c029800117c60064124405f802e01ca018c0310022014a018c05300622e9c03d8b87002e09647eb8ab506fe07f40444031974e01ec02f80311701017e4428c3c80a7014c602405d84fa0132029cba700fe2f0c5d382b7007e01ec5c38dd51abe07fc1158ab4808f357c0238e07093e03ea028c05506ce0da466380a08093012401f404b835e3d22024c3c7191e267c065863b0872044434140459aa239946ac83251caa099c0c08da71c9e3efc734845d08ae02044a88fe300ce0f0c08a402f818a01e475984050525009e35f803e8043341c317401d9cca0132009c1e500fa004c18c80e503b20114252801d0a0204d41588113074e0e5c61a401d803a1344089401d808a004c18c802e802704c403e8021003a3314009401d826201f4013815500920b6400e87251e62017a024c0270262244c08981551dfa01f4024851d09a20392024c519005f01f425880e4804f331409a402180fa009c010815100a636ec6ad4021826201f4010800f00a204d2010c07d026200bc28b845b004100be0ac802705be01f402f80e4804f01f4007802f026237fc0d9845b0092325c191831f03ee0aec09a802702b2080a024c131198a022a022c07d006900be098807d0092012c0f680e5005e134428a83c1096100be098804b00fa01240f680e509a207c4017803507b500be22e826b1bfd009e3928135099e09a2010c00f1a89007609d807b1e4a02b2007c00f000d004e08f8013023100560008c04801f003c0008014801f003c00ac0a51809003e00a800f014a0c9c194832b0042011400e802700d201942858f4b083210dc21c80751c6d009e0528027050208c410f802f01ce053a013c00506520cac013815d117e019c09980db01de3d2c23983d11c6d009e052805d043e07cc013814e80bb0c6c0da4045814a0ca41958d5b1a8608f405c841c80432f8c022805d0656008461a405d864e307a010c031003618bc61e86c30e2e00840754045865230a200acbe3064e2d5c60f801b00c1003e0078329002a029c2f188f908ee25644a54015855a0abc017400f808a003c052800506520054034806502ae0a1402e88e7016e394420180a5050a017400282bb01ca047c136813919ba3ddc0484015808a0294002832b002a3b941428d2506160bfc184813902620484258851309f603e42ee8745005d0056022800506521ba400a816300bb017409c826480bb0cac12e84b0802b0ca43748045001e00141958319063a005418285df0bca124c76480e51c5201c40174045801e01740228be280bb0ca402e4045801e2f0c15e82b710da02a404686a5032e01140c28f9d1151011619482bd06560adc046819902c2029428f82eb008a088c2b986170b220c4c21d826f0836139446e8253049d011628f80af0616165c02240af857a05841898617008b1ad4022408d864e023460f40718be201c2022c327183e006c69c8ba6801f07fc052800f19b6059c05780a50442011410e8ee3047604a2022c00506520c1c30b830d105e179409084931d91003e0ff80a5000a0c9c194832b015e003c00e80b9008a055c033823d0241011610f81f303ca011205cc3010faa0aea007c0050656084c10d800f064a02de09b82a9009102be5e182b703ae1a74054c32717c6259c60f40a785423eca052cd5f007d028665b8edb12f102660ad811c807b32640f4803d02f9025e7858099148500de01b8096813f077c6de409986b60d7c59e409782fe06040f78972812b09f404a803d1ca90256108827d064a09dc13e89730325003675c800c80a70a7479a404d9ab218f406c403d92e607a46aa40379d1e25c2019cd5903d205f40c0826712e500c60cf8885011a2e1c02d8c1e804b332c566817c803b00740188037004a356c032806902be3d2c20c84371c6d009601b8025012a014c0a88d43009a00cc7498f4b07b500de01b806900ca142c20c851b08723bba01bc045007900c601b80e7005e00c4029806500d210e40af841880a708ec01e4037806e0354029811303ca025403480651e96142c6754095847200f2029c0d500a601a40328f2b1e96142c18c831d0a3a07dc3004053807a08e40a98049009a00cc09e838107b500f610f8319061a07dc0338053009900de01b81130142079401e806900a73d2c799403d807a0ae201bc037000e014c02ec0651e562bfc0844053807a087c11c8153009a00bc01980f3131500f6183830d061e20bc03385e50be603a200ec32b006a00f400e80a5004a019403480cf01860334017803100ba014c29c89bb0bc10176190823f1e71014e0e3831f1e99007601e803501020174029806900ca10341fe810b0092012c6da801c80a7017401e8045043e0c6418d815703ee3d24033804d00a617ec206801d803a3bf202ec03d006a0254032810b00920174191823f1e9101760fb831f00b9))) (q (q (ReplayFast.packedGroup 5 0x35640008d5f1a0600240268ee106320c740cb8c3d156a0d8c316870f1ec6018a004cd5f1a322d5c5838ab5007200941168c3507da30a2002cc1f17c600546ac801d000a395c6d2819503fe0c843678d5f0002002461e8b07156a0d8c4bf8c3e801307bc303809b0486038c34b857106ea390a002c00504ce35441aa40059ab200140d8817b1b5e08540f48d2f023500160c08d59000a39940f44005850600241738d5f000a30a40fa85cc800b00140c6817e800b0014000800905ce0c646af8d030b9a174c2f9845f0a22059403683e31d962ad2002c00905b20b9400282e7000217342e985f30139002600e8d5103f5000e13f804c8003359c004803d0632326400080030d7e31fc0ec80131baa00b400c803903fe30a4230802b03a5004e732803c800337cc00480010026006c5ab8b07187a2ad463f803900de0d8c0ec8043186900060048c99007a0c64135800080232ac45cb8aae801300246ea82831c3603040ff805318fd00260048017185100266f9834118fe09ac6ac8d0103b20044009802f088a174458d800880033a34000401b9aa200dc18c81571e2a00c400d4015802a2f8a005c461001500c601f8d51193224f2017c0c11b7a29b46b840258326065c0ca81ff045a32cc047401182da0042011c2090c5e0fcc30f85570e3a04342bf4001800200ea00dc00101f9006600081ba802f000468f40118002325a007c00100690036000800e8017000406b4009800202aa003c001000d0016000811e80070254006400180063014004807d17860044004805b183e006c0008005189e027c1318c4080132e1c00280010012002c13a8023002e00647b08b91065a065c0ce8c3d156a013c74a8ed507060e045b18025187e3b7c1b9808718690096000800500ee3874620402380122f8a005c0031809002600a80038016000c01f86bf030600040588023184e00240238b808047008c01f8025032e1af2012c00b007e00040588047007e357c00080b1010203fc012802f1bde007c000402f801600fc0c1800914b50096005803f03060d4c1af8cbb005e00240128a5a805f00040588d01014637d2012ce07001700fc35f8c3d183e008c1ac803f1abe03040058f1d07d60fcc61a8b57007200745838f7f187d008e0018c288017307c0018c29007e357c0608183156a39c4620835f016a30d449587cd160e00745ab400383d600fc35e81ab035a01541b380511abe1afc00080b1000a1ca402380030102002c01785490126104405e858b03f20cf40c8808514f2009408e400b800202c4023805506ce0da402880f70066147438383191e2a01ac04c4009806230140048d5f156a) (ReplayFast.packedGroup 3 0x9c61e8101028e30d42a28c3e8007000c5834009800a307c5f18015002200b400c81b10012002c0008c2916a22c3c5a98f59001e2d22005cc290362065c0008d5f1a06004c1ad8cdf0e5e037400540138162340c5588aaf00460d64559897d00ba28da008cbe3002a307c00280190362065c00480011abe005c00d8c290002357c681862f0d86004c078801d00222acc78c804c803b18bc361862d0e1e0d6c7658cdf00520ccc1f8848700b213146dc86310a5e2e8406f8b80803730a404b8b0f1492007c58a4017802e2f8a00cc0011abe340c316869d031e07fc6d940138c5e1b34635862f0d9a010455740098d9e)) (q (ReplayFast.packedGroup 2 0xe602803f02de00060008327000d00065f18015183e001400480031abe30a4000835906b6009c55d400196ae00046af8d03185209bc13c828304fe009c07a804d0712008407886c70e5e1b0c1f383f108c20ccc262813f156a3b445c388eb00ae097a001c00917c6005460f80011abe000c6f08d03156a) (ReplayFast.packedGroup 0 0x1800101da2ad400680c70001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25409 : (runProg 6 (evenMask 217) (s25409,get4 s25409 0) p25409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h57 h66 h67 h69 h72 h85 h89 h105 h114 h115 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u41 := (R u57 (R u49 (R u25 Z2913 25) 49) 57)
  have u16 := (R (R (R (R Z6649 u41 41) u61 61) u105 105) u125 125)
  have u80 := (R (R (R (R Z6650 u41 41) u61 61) u105 105) u125 125)
  have u64 := (R (R (R (R Z6651 u41 41) u61 61) u105 105) u125 125)
  have u128 := (R (R (R (R Z6652 u41 41) u61 61) u105 105) u125 125)
  have u21 := (R (R (R (R (R Z7672 u41 41) u61 61) u85 85) u105 105) u125 125)
  have good : Claims4 f s25409 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4212,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1149 21),Z5603,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2010,Z7608,Z2010,Z2010⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4410,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u123 Z1405 123),Z6802,(R u123 Z1405 123),(R u123 Z1405 123)⟩,(R u48 Z2249 48),Z3491⟩,⟨⟨Z621,Z4604,Z621,Z621⟩,⟨(R u96 Z1600 96),Z7010,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2431 112),Z3759⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5140,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1863,(R (R Z7272 u41 41) u105 105),Z1863,Z1863⟩,Z2815,(R Z4030 u72 72)⟩⟩,⟨⟨⟨Z159,Z4264,Z159,Z159⟩,⟨(R Z1197 u85 85),Z5797,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2028,Z7755,Z2028,Z2028⟩,Z3320⟩,⟨⟨Z498,Z4464,Z498,Z498⟩,⟨(R u96 Z1445 96),Z6850,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2287 112),Z3528⟩,⟨⟨(R Z670 u69 69),Z4686,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1649 96),Z7086,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2517 113),Z3828⟩,⟨⟨Z995,Z5328,Z995,Z995⟩,⟨(R Z1920 u69 69),(R (R Z7377 u41 41) u105 105),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2864 u64 64),Z4074⟩⟩,⟨⟨⟨Z267,Z4310,Z267,Z267⟩,⟨(R u96 Z1242 96),Z6735,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R (R (R Z7829 u41 41) u61 61) u105 105) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3372⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4514,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,(R (R Z6880 u61 61) u125 125),Z1519,Z1519⟩,(R u48 Z2351 48),Z3639⟩,⟨⟨(R Z721 u80 80),(R Z4767 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,Z7133,Z1765,Z1765⟩,(R (R Z2678 u114 114) u115 115),Z3877⟩,⟨⟨Z1030,Z5411,Z1030,Z1030⟩,⟨Z1954,(R (R Z7470 u41 41) u105 105),Z1954,Z1954⟩,(R Z2892 u128 128),Z4128⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4358,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u122 Z1348 122),Z6766,(R u122 Z1348 122),(R u122 Z1348 122)⟩,Z2189,Z3434⟩,⟨⟨(R Z588 u16 16),Z4556,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 Z1557 96),Z6950,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2390 112),Z3680⟩,⟨⟨(R Z771 u80 80),Z4996,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1832,(R (R Z7181 u41 41) u105 105),Z1832,Z1832⟩,Z2774,(R Z3990 u72 72)⟩,⟨⟨(R u21 Z1105 21),Z5473,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1976,(R (R Z7548 u41 41) u105 105),Z1976,Z1976⟩,(R u123 (R Z3048 u121 121) 123),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4224,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1164 21),Z5617,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2016,Z7619,Z2016,Z2016⟩,(R u122 Z3203 122)⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨(R u32 Z1414 32),Z6810,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2259 48),Z3498⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4616,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z7022,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2435 112),Z3763⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5158,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1867,(R (R Z7286 u61 61) u125 125),Z1867,Z1867⟩,Z2823,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4274,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1206 32),Z5846,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),(R (R (R (R Z7781 u41 41) u61 61) u105 105) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3324⟩,⟨⟨(R Z507 u66 66),Z4472,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1452 96),Z6857,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2318 u41 41) u61 61),Z3566⟩,⟨⟨(R Z693 u16 16),Z4702,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2646,Z3854⟩,⟨⟨Z1010,Z5351,Z1010,Z1010⟩,⟨Z1925,(R (R Z7394 u61 61) u125 125),Z1925,Z1925⟩,Z2869,Z4084⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4322,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u57 (R u25 Z1258 25) 57),(R (R Z6741 u41 41) u105 105),(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,Z2154,Z3388⟩,⟨⟨Z545,Z4522,Z545,Z545⟩,⟨(R u32 Z1523 32),Z6897,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2362 48),Z3645⟩,⟨⟨Z741,(R Z4812 u72 72),Z741,Z741⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7145 u41 41) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2731 u85 85) u125 125),Z3881⟩,⟨⟨Z1038,Z5432,Z1038,Z1038⟩,⟨Z1958,Z7491,Z1958,Z1958⟩,(R u122 Z2991 122),Z4138⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z4374,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u122 Z1352 122),Z6773,(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u123 Z2223 123),Z3452⟩,⟨⟨Z594,Z4566,Z594,Z594⟩,⟨(R u96 Z1561 96),Z6954,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2403 48),Z3710⟩,⟨⟨(R Z775 u80 80),Z5079,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1846,Z7205,Z1846,Z1846⟩,(R Z2781 u114 114),(R Z4006 u72 72)⟩,⟨⟨Z1134,Z5493,Z1134,Z1134⟩,⟨Z1988,(R (R Z7556 u61 61) u125 125),Z1988,Z1988⟩,(R (R (R Z3073 u58 58) u59 59) u64 64),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4238,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,Z5631,Z1181,Z1181⟩,⟨Z2020,(R (R Z7629 u61 61) u125 125),Z2020,Z2020⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z480 u9 9),Z4436,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1424 32),Z6814,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2273 112),Z3505⟩,⟨⟨Z651,Z4642,Z651,Z651⟩,⟨(R u96 Z1608 96),Z7049,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2472 112),Z3800⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5171,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1871,(R (R Z7313 u41 41) u105 105),Z1871,Z1871⟩,(R Z2835 u115 115),Z4054⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4282,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u32 Z1215 32),Z6718,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R (R Z7798 u41 41) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3328⟩,⟨⟨Z512,Z4482,Z512,Z512⟩,⟨Z1466,(R (R Z6864 u41 41) u105 105),Z1466,Z1466⟩,(R (R Z2342 u105 105) u125 125),Z3616⟩,⟨⟨Z702,Z4710,Z702,Z702⟩,⟨(R (R Z1735 u33 33) u50 50),Z7099,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z2652 u50 50) u51 51),Z3862⟩,⟨⟨Z1019,Z5372,Z1019,Z1019⟩,⟨Z1934,(R (R Z7422 u61 61) u125 125),Z1934,Z1934⟩,Z2876,Z4096⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4334,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,⟨Z1307,(R (R Z6747 u61 61) u125 125),Z1307,Z1307⟩,(R u122 Z2176 122),Z3395⟩,⟨⟨Z557,Z4536,Z557,Z557⟩,⟨(R u32 Z1533 32),Z6912,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2376 112),Z3661⟩,⟨⟨Z761,(R Z4854 u72 72),Z761,Z761⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7152 u41 41) u105 105),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2750,Z3885⟩,⟨⟨(R u21 Z1044 21),Z5442,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1966,Z7525,Z1966,Z1966⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4148⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4384,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u25 Z1362 25),Z6787,(R u25 Z1362 25),(R u25 Z1362 25)⟩,Z2233,Z3460⟩,⟨⟨Z605,Z4578,Z605,Z605⟩,⟨(R u32 Z1576 32),Z6965,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2407 48),Z3719⟩,⟨⟨Z894,Z5091,Z894,Z894⟩,⟨Z1851,Z7221,Z1851,Z1851⟩,(R Z2786 u114 114),(R Z4014 u72 72)⟩,⟨⟨Z1140,Z5516,Z1140,Z1140⟩,⟨Z1995,Z7589,Z1995,Z1995⟩,(R u123 (R u122 Z3080 122) 123),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4256,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z5718,Z1193,Z1193⟩,⟨Z2024,Z7742,Z2024,Z2024⟩,(R u123 Z3256 123)⟩,⟨⟨Z488,Z4446,Z488,Z488⟩,⟨(R u32 Z1431 32),Z6842,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2280 112),Z3519⟩,⟨⟨(R Z665 u69 69),Z4662,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1643 96),(R (R Z7067 u61 61) u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2478 112),Z3821⟩,⟨⟨Z990,Z5318,Z990,Z990⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7328,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2840,Z4064⟩⟩,⟨⟨⟨Z258,Z4294,Z258,Z258⟩,⟨(R u96 Z1229 96),Z6725,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R (R Z7818 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3337⟩,⟨⟨Z531,Z4506,Z531,Z531⟩,⟨(R (R Z1513 u85 85) u89 89),Z6870,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2347 u105 105) u125 125),Z3620⟩,⟨⟨Z706,Z4730,Z706,Z706⟩,⟨(R Z1759 u114 114),(R (R Z7106 u61 61) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z2674,Z3873⟩,⟨⟨Z1024,Z5389,Z1024,Z1024⟩,⟨Z1948,(R (R Z7460 u61 61) u125 125),Z1948,Z1948⟩,Z2885,Z4114⟩⟩,⟨⟨⟨Z310,Z4344,Z310,Z310⟩,⟨(R u25 Z1315 25),Z6755,(R u25 Z1315 25),(R u25 Z1315 25)⟩,Z2180,Z3418⟩,⟨⟨(R Z563 u67 67),Z4548,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z6941,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2386 112),Z3670⟩,⟨⟨Z765,Z4911,Z765,Z765⟩,⟨Z1821,Z7159,Z1821,Z1821⟩,(R Z2758 u53 53),(R Z3978 u72 72)⟩,⟨⟨Z1095,Z5456,Z1095,Z1095⟩,⟨Z1970,(R (R Z7539 u41 41) u105 105),Z1970,Z1970⟩,(R u123 Z3035 123),Z4156⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4394,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u123 Z1395 123),Z6798,(R u123 Z1395 123),(R u123 Z1395 123)⟩,Z2242,Z3465⟩,⟨⟨(R Z614 u80 80),Z4588,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 Z1580 32),(R (R Z6994 u41 41) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2411 48),Z3733⟩,⟨⟨Z920,Z5118,Z920,Z920⟩,⟨Z1856,Z7252,Z1856,Z1856⟩,Z2797,(R Z4022 u72 72)⟩,⟨⟨(R Z1144 u85 85),Z5571,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2004,Z7600,Z2004,Z2004⟩,(R u122 Z3092 122),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4218,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1159 21),Z5607,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2013,(R (R Z7614 u41 41) u105 105),Z2013,Z2013⟩,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u123 Z1406 123),(R (R Z6805 u61 61) u125 125),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u48 Z2253 48),Z3493⟩,⟨⟨Z622,Z4606,Z622,Z622⟩,⟨(R u96 Z1601 96),Z7011,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2432 112),Z3760⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨Z1864,(R (R Z7273 u41 41) u105 105),Z1864,Z1864⟩,Z2816,(R Z4034 u72 72)⟩⟩,⟨⟨⟨Z160,Z4266,Z160,Z160⟩,⟨(R Z1200 u85 85),Z5801,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2029,(R (R Z7765 u61 61) u125 125),Z2029,Z2029⟩,Z3321⟩,⟨⟨Z501,Z4466,Z501,Z501⟩,⟨(R u96 Z1446 96),Z6851,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2292,Z3540⟩,⟨⟨Z671,Z4688,Z671,Z671⟩,⟨(R u96 Z1652 96),Z7087,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z3829⟩,⟨⟨Z997,Z5335,Z997,Z997⟩,⟨(R Z1922 u69 69),(R (R Z7378 u41 41) u105 105),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2865 u64 64),Z4078⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4314,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1245 96),Z6738,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2079 u72 72),Z7833,(R Z2079 u72 72),(R Z2079 u72 72)⟩,Z3380⟩,⟨⟨Z539,Z4516,Z539,Z539⟩,⟨(R u32 Z1520 32),Z6887,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2352 48),Z3641⟩,⟨⟨(R Z723 u80 80),(R Z4793 u72 72),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1770,(R (R Z7138 u41 41) u105 105),Z1770,Z1770⟩,(R u113 Z2708 113),Z3878⟩,⟨⟨Z1031,Z5420,Z1031,Z1031⟩,⟨Z1955,(R (R (R (R Z7473 u41 41) u61 61) u105 105) u125 125),Z1955,Z1955⟩,(R u122 Z2984 122),Z4130⟩⟩,⟨⟨⟨Z346,Z4362,Z346,Z346⟩,⟨(R u122 Z1349 122),Z6769,(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R Z2211 u41 41),Z3437⟩,⟨⟨(R Z590 u16 16),Z4558,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1558 96),Z6951,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2399,Z3684⟩,⟨⟨(R Z772 u80 80),Z5014,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1834,(R (R Z7195 u41 41) u105 105),Z1834,Z1834⟩,Z2775,(R Z3994 u72 72)⟩,⟨⟨Z1114,Z5480,Z1114,Z1114⟩,⟨Z1977,(R (R (R (R Z7551 u41 41) u61 61) u105 105) u125 125),Z1977,Z1977⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4230,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z5620,Z1167,Z1167⟩,⟨Z2017,(R (R Z7622 u61 61) u125 125),Z2017,Z2017⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z475,Z4430,Z475,Z475⟩,⟨(R u32 Z1418 32),(R (R Z6811 u41 41) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2260 48),Z3500⟩,⟨⟨Z645,Z4618,Z645,Z645⟩,⟨(R u96 Z1605 96),Z7027,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2436 112),Z3764⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5160,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1868,(R (R Z7300 u41 41) u105 105),Z1868,Z1868⟩,Z2827,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4276,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1209 32),Z6714,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z7782,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3325⟩,⟨⟨(R Z509 u66 66),Z4474,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1456 96),Z6858,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2319 u61 61),Z3613⟩,⟨⟨(R Z694 u16 16),Z4704,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2647,Z3859⟩,⟨⟨Z1016,Z5362,Z1016,Z1016⟩,⟨Z1929,(R (R Z7404 u41 41) u105 105),Z1929,Z1929⟩,Z2870,Z4086⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4326,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u57 (R u25 Z1261 25) 57),Z6742,(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,(R (R Z2157 u41 41) u58 58),Z3392⟩,⟨⟨Z548,Z4526,Z548,Z548⟩,⟨(R u32 Z1530 32),Z6907,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2363 48),Z3649⟩,⟨⟨(R Z747 u16 16),(R Z4833 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1796,Z7146,Z1796,Z1796⟩,Z2734,Z3882⟩,⟨⟨Z1039,Z5434,Z1039,Z1039⟩,⟨Z1959,Z7497,Z1959,Z1959⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4140⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u72 72),Z4378,(R (R Z351 u67 67) u72 72),(R (R Z351 u67 67) u72 72)⟩,⟨(R u122 Z1353 122),(R (R Z6778 u61 61) u125 125),(R u122 Z1353 122),(R u122 Z1353 122)⟩,Z2224,Z3454⟩,⟨⟨Z595,Z4568,Z595,Z595⟩,⟨Z1572,Z6955,Z1572,Z1572⟩,(R u48 Z2404 48),Z3712⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5080,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R (R Z7208 u41 41) u105 105),Z1847,Z1847⟩,(R Z2782 u114 114),(R Z4008 u72 72)⟩,⟨⟨Z1137,Z5498,Z1137,Z1137⟩,⟨Z1989,Z7557,Z1989,Z1989⟩,(R (R (R Z3075 u58 58) u59 59) u64 64),Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z5646,Z1184,Z1184⟩,⟨Z2021,Z7737,Z2021,Z2021⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z483 u9 9),Z4438,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1425 32),(R (R Z6817 u61 61) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2274 112),Z3506⟩,⟨⟨Z654,Z4646,Z654,Z654⟩,⟨Z1624,Z7055,Z1624,Z1624⟩,(R u112 Z2473 112),Z3810⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5173,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1873,Z7314,Z1873,Z1873⟩,(R Z2836 u115 115),Z4058⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4286,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u32 Z1218 32),Z6721,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z7799 u41 41) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3331⟩,⟨⟨Z518,Z4490,Z518,Z518⟩,⟨(R u25 (R u21 Z1471 21) 25),(R (R Z6865 u41 41) u105 105),(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,(R (R Z2344 u105 105) u125 125),Z3617⟩,⟨⟨Z703,Z4714,Z703,Z703⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7100 u41 41) u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2671,Z3863⟩,⟨⟨Z1021,Z5382,Z1021,Z1021⟩,⟨Z1936,Z7445,Z1936,Z1936⟩,Z2878,Z4098⟩⟩,⟨⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u25 Z1309 25),Z6750,(R u25 Z1309 25),(R u25 Z1309 25)⟩,Z2177,Z3397⟩,⟨⟨(R Z559 u67 67),Z4538,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),(R (R Z6916 u61 61) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2377 112),Z3663⟩,⟨⟨Z762,(R Z4871 u72 72),Z762,Z762⟩,⟨Z1818,(R (R Z7153 u41 41) u105 105),Z1818,Z1818⟩,Z2754,Z3886⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5443,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1967,Z7526,Z1967,Z1967⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4150⟩⟩,⟨⟨⟨(R Z375 u16 16),Z4386,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u25 Z1371 25),Z6793,(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u123 Z2234 123),Z3462⟩,⟨⟨Z606,Z4582,Z606,Z606⟩,⟨(R u32 Z1577 32),Z6966,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2408 48),Z3721⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5093,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1852,Z7223,Z1852,Z1852⟩,Z2787,(R Z4016 u72 72)⟩,⟨⟨Z1141,Z5520,Z1141,Z1141⟩,⟨Z1996,Z7591,Z1996,Z1996⟩,(R u123 (R u122 Z3081 122) 123),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4258,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,Z5724,Z1194,Z1194⟩,⟨Z2025,(R (R Z7749 u41 41) u105 105),Z2025,Z2025⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z489,Z4450,Z489,Z489⟩,⟨(R u32 Z1432 32),Z6843,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2281 112),Z3521⟩,⟨⟨(R Z666 u69 69),Z4666,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z7075 u41 41) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2481 112),Z3823⟩,⟨⟨Z991,Z5321,Z991,Z991⟩,⟨Z1899,Z7353,Z1899,Z1899⟩,Z2841,Z4066⟩⟩,⟨⟨⟨Z261,Z4298,Z261,Z261⟩,⟨(R u96 Z1232 96),Z6726,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R Z7819 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3339⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4508,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R Z6873 u61 61) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,Z2348,Z3632⟩,⟨⟨Z714,Z4732,Z714,Z714⟩,⟨(R (R Z1761 u66 66) u114 114),Z7129,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R Z2675 u114 114) u115 115),Z3874⟩,⟨⟨Z1025,Z5392,Z1025,Z1025⟩,⟨Z1950,(R (R Z7461 u41 41) u105 105),Z1950,Z1950⟩,(R Z2887 u128 128),Z4118⟩⟩,⟨⟨⟨Z320,Z4346,Z320,Z320⟩,⟨Z1324,(R (R Z6757 u41 41) u105 105),Z1324,Z1324⟩,(R u122 Z2181 122),Z3424⟩,⟨⟨(R Z564 u67 67),Z4550,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),(R (R Z6945 u61 61) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2387 112),Z3672⟩,⟨⟨Z766,Z4937,Z766,Z766⟩,⟨Z1822,Z7163,Z1822,Z1822⟩,(R (R Z2759 u50 50) u53 53),(R Z3982 u72 72)⟩,⟨⟨(R u21 Z1100 21),Z5457,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1971,Z7541,Z1971,Z1971⟩,(R u123 Z3044 123),Z4158⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4398,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u123 Z1396 123),(R (R Z6799 u41 41) u105 105),(R u123 Z1396 123),(R u123 Z1396 123)⟩,(R u48 Z2243 48),Z3467⟩,⟨⟨(R Z616 u80 80),Z4590,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1581 32),Z6996,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2428 112),Z3735⟩,⟨⟨(R Z931 u114 114),Z5119,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1857,(R (R Z7265 u41 41) u105 105),Z1857,Z1857⟩,Z2807,(R Z4024 u72 72)⟩,⟨⟨(R Z1145 u85 85),Z5597,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2006,Z7601,Z2006,Z2006⟩,Z3158,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1160 21),Z5609,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2014,(R (R (R (R Z7617 u41 41) u61 61) u105 105) u125 125),Z2014,Z2014⟩,(R u122 Z3201 122)⟩,⟨⟨Z470,Z4416,Z470,Z470⟩,⟨(R Z1407 u89 89),Z6808,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2254 48),Z3495⟩,⟨⟨Z628,Z4610,Z628,Z628⟩,⟨(R u96 Z1602 96),(R (R Z7017 u41 41) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2433 112),Z3761⟩,⟨⟨Z941,Z5150,Z941,Z941⟩,⟨Z1865,(R (R Z7274 u41 41) u105 105),Z1865,Z1865⟩,Z2821,(R Z4038 u72 72)⟩⟩,⟨⟨⟨Z161,Z4268,Z161,Z161⟩,⟨Z1201,Z5818,Z1201,Z1201⟩,⟨Z2030,Z7770,Z2030,Z2030⟩,Z3322⟩,⟨⟨Z504,Z4468,Z504,Z504⟩,⟨(R u96 Z1450 96),Z6852,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2295,Z3560⟩,⟨⟨Z676,Z4694,Z676,Z676⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7088 u41 41) u105 105),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2628,Z3830⟩,⟨⟨Z999,Z5339,Z999,Z999⟩,⟨(R Z1923 u69 69),(R (R Z7379 u41 41) u105 105),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2866 u64 64),Z4080⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4318,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1250 u72 72),Z6739,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2136,Z3384⟩,⟨⟨Z541,Z4518,Z541,Z541⟩,⟨(R u32 Z1521 32),Z6888,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2359 48),Z3642⟩,⟨⟨Z724,(R Z4794 u72 72),Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7139,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2713 113),Z3879⟩,⟨⟨Z1036,Z5422,Z1036,Z1036⟩,⟨Z1956,(R (R Z7482 u61 61) u125 125),Z1956,Z1956⟩,(R u122 Z2985 122),Z4132⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z4366,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1350,Z6770,Z1350,Z1350⟩,(R (R Z2212 u41 41) u59 59),Z3446⟩,⟨⟨(R Z591 u16 16),Z4562,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 Z1559 96),(R (R Z6952 u41 41) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2401,Z3707⟩,⟨⟨(R Z773 u80 80),Z5015,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1843,(R (R Z7201 u61 61) u125 125),Z1843,Z1843⟩,Z2776,(R Z3998 u72 72)⟩,⟨⟨Z1121,Z5483,Z1121,Z1121⟩,⟨Z1978,Z7552,Z1978,Z1978⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4234,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1173,Z5624,Z1173,Z1173⟩,⟨Z2018,Z7623,Z2018,Z2018⟩,Z3211⟩,⟨⟨Z477,Z4432,Z477,Z477⟩,⟨(R u32 Z1419 32),Z6812,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2261 48),Z3501⟩,⟨⟨Z647,Z4632,Z647,Z647⟩,⟨(R u96 Z1606 96),(R (R Z7030 u61 61) u125 125),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2437 112),Z3794⟩,⟨⟨Z967,Z5164,Z967,Z967⟩,⟨Z1869,(R (R Z7306 u61 61) u125 125),Z1869,Z1869⟩,Z2833,(R Z4048 u72 72)⟩⟩,⟨⟨⟨Z187,Z4278,Z187,Z187⟩,⟨(R u32 Z1210 32),Z6716,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),Z7783,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3326⟩,⟨⟨(R Z510 u66 66),Z4476,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1457 96),Z6859,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2330,Z3614⟩,⟨⟨(R Z695 u16 16),Z4706,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,Z7097,Z1712,Z1712⟩,Z2648,Z3860⟩,⟨⟨Z1017,Z5364,Z1017,Z1017⟩,⟨Z1930,(R (R Z7410 u61 61) u125 125),Z1930,Z1930⟩,Z2872,Z4090⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4330,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u57 (R u25 Z1267 25) 57),Z6743,(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,(R (R Z2159 u41 41) u58 58),Z3393⟩,⟨⟨Z550,Z4530,Z550,Z550⟩,⟨(R u32 Z1531 32),Z6909,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2364 48),Z3651⟩,⟨⟨(R Z748 u16 16),(R Z4850 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7147,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2748,Z3883⟩,⟨⟨Z1040,Z5435,Z1040,Z1040⟩,⟨Z1960,(R (R Z7500 u61 61) u125 125),Z1960,Z1960⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4142⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4380,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1354 u89 89),Z6784,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u123 Z2225 123),Z3455⟩,⟨⟨Z599,Z4570,Z599,Z599⟩,⟨(R u32 Z1573 32),(R (R Z6958 u61 61) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2405 48),Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5083,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,Z7209,Z1848,Z1848⟩,(R Z2783 u114 114),(R Z4010 u72 72)⟩,⟨⟨Z1138,Z5502,Z1138,Z1138⟩,⟨Z1990,(R (R Z7560 u61 61) u125 125),Z1990,Z1990⟩,(R (R Z3077 u59 59) u64 64),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4250,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,Z5662,Z1191,Z1191⟩,⟨Z2022,(R (R Z7740 u61 61) u125 125),Z2022,Z2022⟩,(R u123 Z3254 123)⟩,⟨⟨(R Z484 u9 9),Z4442,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1426 32),Z6840,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2275 112),Z3510⟩,⟨⟨Z657,Z4654,Z657,Z657⟩,⟨(R u32 Z1629 32),(R (R Z7061 u41 41) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2474 112),Z3813⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5186,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7325 u41 41) u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2838 u115 115),Z4060⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4288,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z6722,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z7802 u41 41) u61 61) u105 105) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3333⟩,⟨⟨Z519,Z4494,Z519,Z519⟩,⟨(R u25 (R u21 Z1477 21) 25),(R (R (R (R Z6868 u41 41) u61 61) u105 105) u125 125),(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,(R Z2345 u125 125),Z3618⟩,⟨⟨Z704,Z4718,Z704,Z704⟩,⟨(R (R Z1737 u33 33) u50 50),Z7101,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2672,Z3866⟩,⟨⟨Z1022,Z5383,Z1022,Z1022⟩,⟨Z1941,(R (R Z7446 u41 41) u105 105),Z1941,Z1941⟩,Z2879,Z4102⟩⟩,⟨⟨⟨Z308,Z4338,Z308,Z308⟩,⟨(R u25 Z1312 25),Z6751,(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R u122 Z2178 122),Z3399⟩,⟨⟨(R Z560 u67 67),Z4542,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z6925 u41 41) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2378 112),Z3665⟩,⟨⟨Z763,(R Z4875 u72 72),Z763,Z763⟩,⟨Z1819,(R (R Z7154 u41 41) u105 105),Z1819,Z1819⟩,(R (R Z2755 u50 50) u53 53),(R Z3974 u72 72)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5446,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1968,Z7533,Z1968,Z1968⟩,(R u123 Z3031 123),Z4152⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4388,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u25 Z1374 25),Z6796,(R u25 Z1374 25),(R u25 Z1374 25)⟩,(R u123 Z2235 123),Z3463⟩,⟨⟨(R Z612 u80 80),Z4584,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 Z1578 32),Z6967,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2409 48),Z3722⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5101,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1853,Z7249,Z1853,Z1853⟩,Z2795,(R Z4018 u72 72)⟩,⟨⟨(R Z1142 u85 85),Z5531,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2001,Z7593,Z2001,Z2001⟩,(R u123 (R u122 Z3082 122) 123),Z4190⟩⟩⟩,⟨⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨(R Z1195 u85 85),Z5725,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2026,(R (R Z7750 u41 41) u105 105),Z2026,Z2026⟩,Z3317⟩,⟨⟨Z491,Z4454,Z491,Z491⟩,⟨(R u96 Z1440 96),Z6844,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2285 112),Z3524⟩,⟨⟨(R Z668 u69 69),Z4678,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),(R (R Z7081 u61 61) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3825⟩,⟨⟨Z992,Z5322,Z992,Z992⟩,⟨Z1911,(R (R Z7369 u61 61) u125 125),Z1911,Z1911⟩,(R Z2861 u64 64),Z4068⟩⟩,⟨⟨⟨Z262,Z4302,Z262,Z262⟩,⟨(R u96 Z1236 96),Z6732,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R (R (R (R Z7822 u41 41) u61 61) u105 105) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3351⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4510,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z6874,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u48 Z2349 48),Z3633⟩,⟨⟨Z715,(R Z4752 u72 72),Z715,Z715⟩,⟨(R (R Z1762 u66 66) u114 114),Z7131,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R Z2676 u114 114) u115 115),Z3875⟩,⟨⟨Z1028,Z5396,Z1028,Z1028⟩,⟨Z1951,(R (R Z7467 u61 61) u125 125),Z1951,Z1951⟩,(R Z2890 u128 128),Z4122⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4350,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1333 u58 58),Z6758,(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u122 Z2182 122),Z3427⟩,⟨⟨Z565,Z4552,Z565,Z565⟩,⟨(R u96 Z1549 96),Z6946,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2388 112),Z3675⟩,⟨⟨Z767,Z4946,Z767,Z767⟩,⟨Z1827,(R (R Z7166 u61 61) u125 125),Z1827,Z1827⟩,Z2762,(R Z3986 u72 72)⟩,⟨⟨(R u21 Z1101 21),Z5458,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1972,(R (R Z7545 u61 61) u125 125),Z1972,Z1972⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z4160⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4402,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6800,Z1403,Z1403⟩,(R u48 Z2247 48),Z3488⟩,⟨⟨(R Z617 u80 80),Z4596,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u32 Z1582 32),Z7004,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2429 112),Z3756⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5122,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1859,Z7266,Z1859,Z1859⟩,(R (R Z2810 u51 51) u53 53),(R Z4026 u72 72)⟩,⟨⟨(R Z1146 u85 85),Z5599,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2007,(R (R Z7604 u61 61) u125 125),Z2007,Z2007⟩,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4222,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u21 Z1161 21),Z5611,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2015,Z7618,Z2015,Z2015⟩,(R u122 Z3202 122)⟩,⟨⟨Z471,Z4418,Z471,Z471⟩,⟨Z1413,Z6809,Z1413,Z1413⟩,(R u48 Z2255 48),Z3496⟩,⟨⟨Z634,Z4614,Z634,Z634⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7021 u41 41) u61 61) u105 105) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2434 112),Z3762⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5157,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1866,(R (R (R (R Z7277 u41 41) u61 61) u105 105) u125 125),Z1866,Z1866⟩,Z2822,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4270,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u32 Z1203 32),Z5822,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),(R (R Z7776 u41 41) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3323⟩,⟨⟨(R Z506 u66 66),Z4470,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1451 96),(R (R Z6856 u41 41) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2316 u41 41) u61 61),Z3564⟩,⟨⟨(R Z692 u16 16),Z4698,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7089,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2645,Z3831⟩,⟨⟨Z1005,Z5346,Z1005,Z1005⟩,⟨Z1924,(R (R (R (R Z7382 u41 41) u61 61) u105 105) u125 125),Z1924,Z1924⟩,Z2867,Z4082⟩⟩,⟨⟨⟨Z293,Z4320,Z293,Z293⟩,⟨(R u25 Z1255 25),Z6740,(R u25 Z1255 25),(R u25 Z1255 25)⟩,Z2151,Z3385⟩,⟨⟨Z544,Z4520,Z544,Z544⟩,⟨(R u32 Z1522 32),Z6896,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2361 48),Z3644⟩,⟨⟨Z735,(R Z4802 u72 72),Z735,Z735⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7141,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2719 113),Z3880⟩,⟨⟨Z1037,Z5430,Z1037,Z1037⟩,⟨Z1957,(R (R Z7485 u61 61) u125 125),Z1957,Z1957⟩,(R u122 Z2988 122),Z4134⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z4370,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R u122 Z1351 122),(R (R Z6772 u41 41) u105 105),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R Z2214 u59 59),Z3451⟩,⟨⟨Z593,Z4564,Z593,Z593⟩,⟨(R u96 Z1560 96),Z6953,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2402 48),Z3708⟩,⟨⟨(R Z774 u80 80),Z5073,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1845,Z7202,Z1845,Z1845⟩,Z2780,(R Z4002 u72 72)⟩,⟨⟨Z1133,Z5487,Z1133,Z1133⟩,⟨Z1984,Z7553,Z1984,Z1984⟩,Z3052,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,Z5627,Z1180,Z1180⟩,⟨Z2019,(R (R Z7626 u61 61) u125 125),Z2019,Z2019⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z478,Z4434,Z478,Z478⟩,⟨(R u32 Z1420 32),Z6813,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2269 112),Z3503⟩,⟨⟨Z648,Z4634,Z648,Z648⟩,⟨(R u96 Z1607 96),(R (R Z7046 u41 41) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3799⟩,⟨⟨(R Z984 u115 115),Z5167,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1870,Z7307,Z1870,Z1870⟩,(R Z2834 u115 115),Z4050⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4280,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u32 Z1212 32),Z6717,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R (R Z7797 u41 41) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3327⟩,⟨⟨(R Z511 u66 66),Z4480,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1458 96),(R (R Z6863 u41 41) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2336,Z3615⟩,⟨⟨(R Z697 u16 16),Z4708,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1723,Z7098,Z1723,Z1723⟩,(R (R Z2651 u50 50) u51 51),Z3861⟩,⟨⟨Z1018,Z5365,Z1018,Z1018⟩,⟨Z1931,Z7419,Z1931,Z1931⟩,Z2873,Z4094⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4332,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z6744,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,(R Z2162 u58 58),Z3394⟩,⟨⟨Z551,Z4534,Z551,Z551⟩,⟨(R u32 Z1532 32),(R (R Z6910 u41 41) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2375 112),Z3656⟩,⟨⟨(R Z749 u16 16),(R Z4851 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7148,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2749,Z3884⟩,⟨⟨Z1041,Z5438,Z1041,Z1041⟩,⟨Z1963,Z7523,Z1963,Z1963⟩,(R u122 (R Z2995 u121 121) 122),Z4146⟩⟩,⟨⟨⟨Z354,Z4382,Z354,Z354⟩,⟨Z1360,(R (R Z6786 u41 41) u105 105),Z1360,Z1360⟩,(R u123 Z2232 123),Z3456⟩,⟨⟨Z600,Z4574,Z600,Z600⟩,⟨(R u32 Z1575 32),Z6963,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2406 48),Z3718⟩,⟨⟨Z883,Z5089,Z883,Z883⟩,⟨Z1850,(R (R Z7220 u41 41) u105 105),Z1850,Z1850⟩,(R Z2785 u114 114),(R Z4012 u72 72)⟩,⟨⟨Z1139,Z5511,Z1139,Z1139⟩,⟨Z1993,(R (R Z7563 u61 61) u125 125),Z1993,Z1993⟩,(R (R Z3078 u58 58) u64 64),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4254,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,Z5717,Z1192,Z1192⟩,⟨Z2023,(R (R Z7741 u41 41) u105 105),Z2023,Z2023⟩,(R u123 Z3255 123)⟩,⟨⟨Z486,Z4444,Z486,Z486⟩,⟨(R u32 Z1430 32),(R (R Z6841 u41 41) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2279 112),Z3517⟩,⟨⟨Z660,Z4658,Z660,Z660⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z7064,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u112 Z2477 112),Z3817⟩,⟨⟨Z989,Z5316,Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7326,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2839 u115 115),Z4062⟩⟩,⟨⟨⟨Z247,Z4290,Z247,Z247⟩,⟨(R u32 Z1221 32),(R (R Z6724 u41 41) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z7804,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3335⟩,⟨⟨Z522,Z4498,Z522,Z522⟩,⟨(R u25 (R u21 Z1483 21) 25),Z6869,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,(R (R Z2346 u105 105) u125 125),Z3619⟩,⟨⟨Z705,Z4722,Z705,Z705⟩,⟨Z1749,Z7103,Z1749,Z1749⟩,Z2673,Z3868⟩,⟨⟨Z1023,Z5385,Z1023,Z1023⟩,⟨Z1943,Z7455,Z1943,Z1943⟩,Z2882,Z4106⟩⟩,⟨⟨⟨Z309,Z4342,Z309,Z309⟩,⟨(R u25 Z1313 25),Z6754,(R u25 Z1313 25),(R u25 Z1313 25)⟩,(R u122 Z2179 122),Z3417⟩,⟨⟨(R Z562 u67 67),Z4546,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),Z6938,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2385 112),Z3668⟩,⟨⟨Z764,(R Z4878 u72 72),Z764,Z764⟩,⟨Z1820,(R (R (R (R Z7157 u41 41) u61 61) u105 105) u125 125),Z1820,Z1820⟩,(R (R Z2757 u50 50) u53 53),(R Z3976 u72 72)⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5453,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1969,Z7534,Z1969,Z1969⟩,(R u123 Z3032 123),Z4154⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4390,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1394,Z6797,Z1394,Z1394⟩,(R Z2237 u105 105),Z3464⟩,⟨⟨(R Z613 u80 80),Z4586,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1579 32),Z6993,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2410 48),Z3724⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5114,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1854,(R (R Z7250 u41 41) u105 105),Z1854,Z1854⟩,Z2796,(R Z4020 u72 72)⟩,⟨⟨(R Z1143 u85 85),Z5537,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2002,Z7599,Z2002,Z2002⟩,(R u123 Z3086 123),Z4194⟩⟩⟩,⟨⟨⟨⟨Z158,Z4262,Z158,Z158⟩,⟨(R Z1196 u85 85),Z5733,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2027,(R (R (R (R Z7753 u41 41) u61 61) u105 105) u125 125),Z2027,Z2027⟩,Z3319⟩,⟨⟨Z497,Z4462,Z497,Z497⟩,⟨(R u96 Z1444 96),(R (R Z6849 u41 41) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2286 112),Z3525⟩,⟨⟨(R Z669 u69 69),Z4682,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1648 96),Z7082,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2516 113),Z3826⟩,⟨⟨Z993,Z5326,Z993,Z993⟩,⟨(R Z1919 u69 69),(R (R Z7370 u41 41) u105 105),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2862 u64 64),Z4070⟩⟩,⟨⟨⟨Z263,Z4306,Z263,Z263⟩,⟨(R u96 Z1238 96),Z6734,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R (R (R (R Z7826 u41 41) u61 61) u105 105) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3352⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4512,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R Z6877 u61 61) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u48 Z2350 48),Z3635⟩,⟨⟨(R Z720 u80 80),(R Z4755 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7132,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R Z2677 u114 114) u115 115),Z3876⟩,⟨⟨Z1029,Z5398,Z1029,Z1029⟩,⟨Z1953,(R (R Z7468 u41 41) u105 105),Z1953,Z1953⟩,(R Z2891 u128 128),Z4126⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4354,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1347,Z6765,Z1347,Z1347⟩,(R Z2184 u105 105),Z3433⟩,⟨⟨Z567,Z4554,Z567,Z567⟩,⟨(R u96 Z1556 96),Z6949,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2389 112),Z3677⟩,⟨⟨Z768,Z4951,Z768,Z768⟩,⟨Z1828,(R (R Z7169 u61 61) u125 125),Z1828,Z1828⟩,Z2768,(R Z3988 u72 72)⟩,⟨⟨(R u21 Z1102 21),Z5459,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1974,(R (R Z7546 u41 41) u105 105),Z1974,Z1974⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z4162⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4406,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u123 Z1404 123),Z6801,(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u48 Z2248 48),Z3489⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨(R u96 Z1599 96),(R (R Z7009 u41 41) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2430 112),Z3758⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5139,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1860,Z7267,Z1860,Z1860⟩,(R (R Z2813 u51 51) u53 53),(R Z4028 u72 72)⟩,⟨⟨Z1148,Z5600,Z1148,Z1148⟩,⟨Z2009,Z7607,Z2009,Z2009⟩,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25409 ok25409)
